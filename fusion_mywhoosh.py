#!/usr/bin/env python3
"""Fusionne une activité de montre Garmin et la même sortie MyWhoosh en un seul fichier FIT.

Le fichier de la montre sert de base : les données propres à Garmin (Training Effect,
charge, respiration, appareil...) sont conservées. On y ajoute depuis MyWhoosh la
puissance, la cadence, la vitesse, la distance, l'altitude, le tracé virtuel et les laps.

  python fusion_mywhoosh.py                      fait tout, puis s'arrête
  python fusion_mywhoosh.py --sans-remplacer     prépare les fichiers sans toucher à Garmin Connect
  python fusion_mywhoosh.py connexion            change de compte ou de source MyWhoosh
  python fusion_mywhoosh.py fusionner montre.fit mywhoosh.fit [-o sortie.fit]

La sortie MyWhoosh (.gpx ou .fit) est cherchée à côté de ce script, dans le dossier de
l'application MyWhoosh (demandé une fois s'il n'est pas trouvé) et sur intervals.icu. Un GPX ne contient pas de laps : si le FIT de
la même sortie est présent aussi, c'est lui qui est utilisé.

Le premier lancement demande les identifiants. Ensuite, à chaque lancement : récupération
des deux activités, sauvegarde des originaux dans « originaux », fusion dans « fusions »,
puis remplacement de l'activité de la montre sur Garmin Connect.

« fusionner » n'a besoin que de Python. Le reste : pip install garminconnect
"""
import argparse
import base64
import getpass
import gzip
import hashlib
import io
import json
import os
import struct
import sys
import time
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from bisect import bisect_right
from collections import namedtuple
from datetime import datetime, timedelta, timezone
from math import asin, cos, radians, sin, sqrt
from pathlib import Path

EPOQUE_FIT = 631065600  # 1989-12-31T00:00:00Z
DOSSIER = Path(__file__).resolve().parent       # originaux, fusions et suivi : dans le projet
PRIVE = Path.home() / ".fusion_mywhoosh"        # jetons et clé API : hors du projet (git)
JOURS = 7               # ancienneté maximale des sorties traitées automatiquement
ATTENTE = 15            # minutes d'attente si la montre n'est pas encore synchronisée
TROU_MAX = 5            # secondes sans donnée MyWhoosh avant de considérer une pause


class Erreur(Exception):
    pass


# ---------------------------------------------------------------- Format FIT

ENUM, UINT8, UINT16, SINT32, UINT32 = 0x00, 0x02, 0x84, 0x85, 0x86
TYPES = {  # type de base : (taille, code struct, valeur « absente »)
    0x00: (1, "B", 0xFF), 0x01: (1, "b", 0x7F), 0x02: (1, "B", 0xFF),
    0x83: (2, "h", 0x7FFF), 0x84: (2, "H", 0xFFFF), 0x85: (4, "i", 0x7FFFFFFF),
    0x86: (4, "I", 0xFFFFFFFF), 0x0A: (1, "B", 0), 0x8B: (2, "H", 0), 0x8C: (4, "I", 0),
}
FILE_ID, SPORT, SESSION, LAP, RECORD, EVENT, TEMPS_ZONE = 0, 12, 18, 19, 20, 21, 216
TS = 253

# ordre : '<' ou '>' ; champs : ((num, taille, type), ...) ; dev : champs développeur
Def = namedtuple("Def", "ordre num champs dev")


class Msg:
    __slots__ = ("d", "brut")

    def __init__(self, d, brut):
        self.d, self.brut = d, brut

    def lire(self, num):
        """Valeur brute (sans échelle) d'un champ simple, None si absente."""
        pos = 0
        for n, taille, typ in self.d.champs:
            if n == num:
                t = TYPES.get(typ)
                if not t or t[0] != taille:
                    return None
                v = struct.unpack_from(self.d.ordre + t[1], self.brut, pos)[0]
                return None if v == t[2] else v
            pos += taille
        return None

    def avec(self, valeurs):
        """Copie dont les champs {num: (type, valeur ou None)} sont remplacés ou ajoutés."""
        champs, donnees, pos = [], b"", 0
        for c in self.d.champs:
            if c[0] not in valeurs:
                champs.append(c)
                donnees += self.brut[pos:pos + c[1]]
            pos += c[1]
        for num, (typ, v) in valeurs.items():
            taille, code, absent = TYPES[typ]
            champs.append((num, taille, typ))
            donnees += struct.pack(self.d.ordre + code, absent if v is None else int(round(v)))
        return Msg(self.d._replace(champs=tuple(champs)), donnees + self.brut[pos:])


def crc16(data):
    table = (0x0000, 0xCC01, 0xD801, 0x1400, 0xF001, 0x3C00, 0x2800, 0xE401,
             0xA001, 0x6C00, 0x7800, 0xB401, 0x5000, 0x9C01, 0x8801, 0x4400)
    crc = 0
    for o in data:
        crc = (crc >> 4) ^ table[crc & 15] ^ table[o & 15]
        crc = (crc >> 4) ^ table[crc & 15] ^ table[o >> 4]
    return crc


def decompresser(data):
    """Accepte un .fit brut, gzippé, ou le .zip fourni par Garmin Connect."""
    if data[:2] == b"\x1f\x8b":
        data = gzip.decompress(data)
    if data[:4] == b"PK\x03\x04":
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            noms = [n for n in z.namelist() if n.lower().endswith(".fit")]
            if len(noms) != 1:
                raise Erreur("l'archive ne contient pas exactement un fichier FIT")
            data = z.read(noms[0])
    return data


def lire_fit(data):
    """Renvoie (octets de version de l'en-tête, liste de Msg)."""
    data = decompresser(data)
    if len(data) < 14 or data[8:12] != b".FIT":
        raise Erreur("ce n'est pas un fichier FIT")
    pos, fin = data[0], data[0] + struct.unpack_from("<I", data, 4)[0]
    if len(data) < fin + 2:
        raise Erreur("fichier FIT tronqué")
    if crc16(data[:fin]) != struct.unpack_from("<H", data, fin)[0]:
        raise Erreur("fichier FIT endommagé (somme de contrôle incorrecte)")
    defs, msgs, dernier_ts = {}, [], 0
    while pos < fin:
        h = data[pos]
        pos += 1
        if h & 0x80 or not h & 0x40:
            local = (h >> 5) & 3 if h & 0x80 else h & 15
            if local not in defs:
                raise Erreur("structure FIT invalide")
            d, taille = defs[local]
            m = Msg(d, data[pos:pos + taille])
            pos += taille
            if h & 0x80:  # horodatage compressé : on le réécrit en clair
                dernier_ts += ((h & 31) - dernier_ts) & 31
                m = m.avec({TS: (UINT32, dernier_ts)})
            else:
                dernier_ts = m.lire(TS) or dernier_ts
            msgs.append(m)
        else:
            ordre = ">" if data[pos + 1] else "<"
            num, n = struct.unpack_from(ordre + "HB", data, pos + 2)
            pos += 5
            champs = tuple(tuple(data[pos + 3 * i:pos + 3 * i + 3]) for i in range(n))
            pos += 3 * n
            dev = ()
            if h & 0x20:
                n = data[pos]
                dev = tuple(tuple(data[pos + 1 + 3 * i:pos + 4 + 3 * i]) for i in range(n))
                pos += 1 + 3 * n
            defs[h & 15] = (Def(ordre, num, champs, dev), sum(c[1] for c in champs + dev))
    return data[1:4], msgs


def ecrire_fit(version, msgs):
    corps, places, prochain = bytearray(), {}, 0
    for m in msgs:
        if m.d not in places:
            local, prochain = prochain, (prochain + 1) % 16
            places = {d: l for d, l in places.items() if l != local}
            places[m.d] = local
            d = m.d
            corps.append(0x40 | (0x20 if d.dev else 0) | local)
            corps += struct.pack(d.ordre + "BBHB", 0, d.ordre == ">", d.num, len(d.champs))
            for c in d.champs:
                corps += bytes(c)
            if d.dev:
                corps.append(len(d.dev))
                for c in d.dev:
                    corps += bytes(c)
        corps.append(places[m.d])
        corps += m.brut
    tete = bytes([14]) + version + struct.pack("<I", len(corps)) + b".FIT"
    tout = tete + struct.pack("<H", crc16(tete)) + bytes(corps)
    return tout + struct.pack("<H", crc16(tout))


# ------------------------------------------------------------------- Fusion

Point = namedtuple("Point", "lat lon alt fc cad dist vit puis")
# alt, dist et vit restent dans l'unité brute du FIT : (m+500)*5, cm et mm/s


def points(msgs):
    """{horodatage: Point} des enregistrements d'un fichier."""
    r = {}
    for m in msgs:
        if m.d.num == RECORD and m.lire(TS) is not None:
            def premier(a, b):
                v = m.lire(a)
                return m.lire(b) if v is None else v
            r[m.lire(TS)] = Point(m.lire(0), m.lire(1), premier(78, 2), m.lire(3), m.lire(4),
                                  m.lire(5), premier(73, 6), m.lire(7))
    return r


def est_gpx(data):
    return b"<gpx" in data[:2000]


def lire_gpx(data):
    """Convertit un GPX en messages FIT ; distance et vitesse sont calculées sur le tracé."""
    try:
        racine = ET.fromstring(data.strip())
    except ET.ParseError as e:
        raise Erreur(f"GPX illisible ({e})")
    noms = {"hr": "fc", "heartrate": "fc", "cad": "cad", "cadence": "cad", "power": "puis",
            "watts": "puis", "powerinwatts": "puis", "ele": "alt"}
    pts = {}
    for e in racine.iter():
        if e.tag.rpartition("}")[2] != "trkpt":
            continue
        v, heure = {}, None
        for x in e.iter():
            nom, texte = x.tag.rpartition("}")[2].lower(), (x.text or "").strip()
            if nom == "time" and texte:
                # Sans fuseau indiqué, l'heure est prise comme heure locale de l'ordinateur
                heure = int(datetime.fromisoformat(texte.replace("Z", "+00:00")).timestamp())
            elif nom in noms and texte:
                try:
                    v[noms[nom]] = float(texte)
                except ValueError:
                    pass
        if heure is not None:
            v["pos"] = float(e.get("lat")), float(e.get("lon"))
            pts[heure - EPOQUE_FIT] = v
    if not pts:
        raise Erreur("ce GPX ne contient aucun point horodaté")
    instants, dist, cumul = sorted(pts), 0.0, []
    for i, t in enumerate(instants):
        if i:
            (a, b), (c, d) = (map(radians, pts[k]["pos"]) for k in (instants[i - 1], t))
            h = sin((c - a) / 2) ** 2 + cos(a) * cos(c) * sin((d - b) / 2) ** 2
            dist += 2 * 6371008.8 * asin(sqrt(h))
        cumul.append(dist)
    trace = dist > 0
    msgs, dernier = [], len(instants) - 1
    borne = lambda x, maxi: None if x is None else min(max(x, 0), maxi)
    for i, t in enumerate(instants):
        v = pts[t]
        a, b = max(i - 2, 0), min(i + 2, dernier)
        vit = (cumul[b] - cumul[a]) / (instants[b] - instants[a]) if b > a else 0
        lat, lon = (round(x * 2 ** 31 / 180) if trace else None for x in v["pos"])
        msgs.append(Msg(Def("<", RECORD, (), ()), b"").avec({
            TS: (UINT32, t), 0: (SINT32, lat), 1: (SINT32, lon), 3: (UINT8, borne(v.get("fc"), 254)),
            4: (UINT8, borne(v.get("cad"), 254)), 7: (UINT16, borne(v.get("puis"), 65534)),
            5: (UINT32, cumul[i] * 100 if trace else None), 73: (UINT32, vit * 1000 if trace else None),
            78: (UINT32, (v["alt"] + 500) * 5 if v.get("alt", -999) > -500 else None)}))
    return msgs


def lire_mywhoosh(data):
    """Messages d'une sortie MyWhoosh, FIT ou GPX."""
    return lire_gpx(data) if est_gpx(data) else lire_fit(data)[1]


def trouver_decalage(montre, virtuel, limite=120):
    """Secondes à ajouter aux heures MyWhoosh pour les caler sur la montre.

    La FC de MyWhoosh vient de la montre : les deux courbes doivent se superposer.
    Renvoie (décalage, corrélation), ou (0, None) si le calage n'est pas fiable.
    """
    a = {t: p.fc for t, p in montre.items() if p.fc}
    b = {t: p.fc for t, p in virtuel.items() if p.fc}
    meilleur = (0.0, 0, None)
    for dec in range(-limite, limite + 1):
        paires = [(a[t + dec], v) for t, v in b.items() if t + dec in a]
        n = len(paires)
        if n < 120 or n < 0.5 * min(len(a), len(b)):
            continue
        mx, my = sum(p[0] for p in paires) / n, sum(p[1] for p in paires) / n
        sx = sum((p[0] - mx) ** 2 for p in paires)
        sy = sum((p[1] - my) ** 2 for p in paires)
        if sx < 9 * n or sy < 9 * n:  # FC trop plate pour servir de repère
            continue
        r = sum((p[0] - mx) * (p[1] - my) for p in paires) / (sx * sy) ** 0.5
        note = r - 0.0002 * abs(dec)
        if r >= 0.9 and note > meilleur[0]:
            meilleur = (note, dec, r)
    return meilleur[1], meilleur[2]


def pauses_montre(msgs):
    """Intervalles (arrêt, reprise) du chronomètre de la montre."""
    r, arret = [], None
    for m in msgs:
        if m.d.num == EVENT and m.lire(0) == 0:
            if m.lire(1) in (1, 4) and arret is None:
                arret = m.lire(TS)
            elif m.lire(1) == 0 and arret is not None:
                r.append((arret, m.lire(TS)))
                arret = None
    return r


def moyenne(v):
    return sum(v) / len(v) if v else None


def puissance_normalisee(serie):
    """serie : [(t, watts)] ; moyenne glissante de 30 s sur une grille à la seconde."""
    if len(serie) < 60:
        return None
    par_s = []
    for (t, p), (suivant, _) in zip(serie, serie[1:] + [(serie[-1][0] + 1, 0)]):
        par_s += [p] * (suivant - t if suivant - t <= TROU_MAX else 1)
    somme = sum(par_s[:30])
    total, n = (somme / 30) ** 4, 1
    for i in range(30, len(par_s)):
        somme += par_s[i] - par_s[i - 30]
        total, n = total + (somme / 30) ** 4, n + 1
    return (total / n) ** 0.25


def bilan(final, debut, fin, duree_ms):
    """Totaux et moyennes des points de [debut, fin]."""
    pts = [(t, p) for t, p in final if debut <= t <= fin]
    if not pts:
        return None
    puis = [(t, p.puis) for t, p in pts if p.puis is not None]
    vals = lambda c: [getattr(p, c) for _, p in pts if getattr(p, c) is not None]
    alts, vits, cads = vals("alt"), vals("vit"), [c for c in vals("cad") if c]
    avant = [p.dist for t, p in final if t <= debut and p.dist is not None]
    dists = vals("dist")
    dist = dists[-1] - (avant[-1] if avant else 0) if dists else None
    travail = sum(p * min(b - t, TROU_MAX) for (t, p), (b, _) in
                  zip(puis, puis[1:] + [(puis[-1][0] + 1, 0)])) if puis else None
    diffs = [b - a for a, b in zip(alts, alts[1:])]
    geo = [(p.lat, p.lon) for _, p in pts if p.lat is not None and p.lon is not None]
    return dict(
        dist=dist, vmoy=dist * 10 / (duree_ms / 1000) if dist and duree_ms else None,
        vmax=max(vits, default=None), cmoy=moyenne(cads), cmax=max(cads, default=None),
        pmoy=moyenne([p for _, p in puis]), pmax=max((p for _, p in puis), default=None),
        np=puissance_normalisee(puis), travail=travail,
        dplus=sum(d for d in diffs if d > 0) / 5 if alts else None,
        dmoins=-sum(d for d in diffs if d < 0) / 5 if alts else None,
        amoy=moyenne(alts), amin=min(alts, default=None), amax=max(alts, default=None),
        debut=geo[0] if geo else (None, None), fin=geo[-1] if geo else (None, None),
        ne=(max(g[0] for g in geo), max(g[1] for g in geo)) if geo else (None, None),
        so=(min(g[0] for g in geo), min(g[1] for g in geo)) if geo else (None, None))


# Numéros de champ de chaque statistique dans un message SESSION, puis LAP
CHAMPS_BILAN = {
    "dist": (9, 9, UINT32), "vmoy": (124, 110, UINT32), "vmax": (125, 111, UINT32),
    "cmoy": (18, 17, UINT8), "cmax": (19, 18, UINT8),
    "pmoy": (20, 19, UINT16), "pmax": (21, 20, UINT16), "np": (34, 33, UINT16),
    "travail": (48, 41, UINT32), "dplus": (22, 21, UINT16), "dmoins": (23, 22, UINT16),
    "amoy": (126, 112, UINT32), "amin": (127, 113, UINT32), "amax": (128, 114, UINT32),
}
CHAMPS_GEO = {"debut": ((3, 4), (3, 4)), "fin": ((38, 39), (5, 6)),
              "ne": ((29, 30), (27, 28)), "so": ((31, 32), (29, 30))}
ANCIENS = ((14, 15, 49, 50, 71), (13, 14, 42, 43, 62))  # doublons 16 bits vitesse/altitude


def fusionner(data_montre, data_mw, decalage=None, carte=True, garder_type=False):
    """Renvoie (octets du FIT fusionné, résumé)."""
    version, msgs = lire_fit(data_montre)
    msgs_mw = lire_mywhoosh(data_mw)
    if sum(m.d.num == SESSION for m in msgs) != 1:
        raise Erreur("le fichier de la montre doit contenir une seule activité terminée")
    montre, virtuel = points(msgs), points(msgs_mw)
    if not montre:
        raise Erreur("aucun enregistrement dans le fichier de la montre")
    if not any(p.puis is not None or p.dist is not None for p in virtuel.values()):
        raise Erreur("aucune puissance ni distance dans le fichier MyWhoosh")

    corr = None
    if decalage is None:
        decalage, corr = trouver_decalage(montre, virtuel)
    virtuel = {t + decalage: p for t, p in virtuel.items()}
    instants = sorted(virtuel)
    debut, fin = min(montre), max(montre)
    communs = [t for t in instants if debut <= t <= fin]
    if len(communs) < 60:
        h = lambda t: datetime.fromtimestamp(t + EPOQUE_FIT, timezone.utc).strftime("%d/%m %H:%M:%S")
        raise Erreur(f"les deux fichiers ne se recouvrent pas (UTC) : montre {h(debut)} à {h(fin)}, "
                     f"MyWhoosh {h(instants[0])} à {h(instants[-1])}. "
                     "Si c'est bien la même sortie, précise --decalage en secondes.")

    # La distance repart de zéro si MyWhoosh a démarré avant la montre
    base = next((virtuel[t].dist for t in reversed(instants)
                 if t < debut and virtuel[t].dist is not None), 0)
    # Montre déjà appairée au home trainer : sa puissance et sa cadence sont conservées
    moitie = len(montre) / 2
    garde_puis = sum(p.puis is not None for p in montre.values()) > moitie
    garde_cad = sum(p.cad is not None for p in montre.values()) > moitie

    dernier = {"dist": 0, "alt": None}
    vide = Point(*[None] * 8)

    def composer(t, m):
        """Point final à l'instant t ; m = point de la montre, None s'il est ajouté."""
        i = bisect_right(instants, t) - 1
        frais = i >= 0 and t - instants[i] <= TROU_MAX
        v = virtuel[instants[i]] if frais else vide
        m = m or vide
        if v.dist is not None:
            dernier["dist"] = max(dernier["dist"], v.dist - base)
        if v.alt is not None:
            dernier["alt"] = v.alt
        return Point(v.lat if carte else None, v.lon if carte else None, dernier["alt"],
                     m.fc or v.fc,
                     m.cad if garde_cad else v.cad,
                     dernier["dist"], v.vit if frais else 0,
                     m.puis if garde_puis else v.puis)

    def champs(t, p):
        r = {TS: (UINT32, t), 3: (UINT8, p.fc), 4: (UINT8, p.cad), 5: (UINT32, p.dist),
             7: (UINT16, p.puis), 73: (UINT32, p.vit), 78: (UINT32, p.alt)}
        if carte:
            r.update({0: (SINT32, p.lat), 1: (SINT32, p.lon)})
        return r

    pauses = pauses_montre(msgs)
    # Enregistrement « intelligent » : on ajoute les secondes que la montre n'a pas écrites
    a_ajouter = [t for t in communs if t not in montre and not any(a < t < b for a, b in pauses)]
    sortie, final, k = [], [], 0
    for m in msgs:
        t = m.lire(TS)
        if m.d.num == RECORD and t is not None:
            while k < len(a_ajouter) and a_ajouter[k] < t:
                ta = a_ajouter[k]
                p = composer(ta, None)
                final.append((ta, p))
                sortie.append(Msg(Def("<", RECORD, (), ()), b"").avec(champs(ta, p)))
                k += 1
            p = composer(t, montre[t])
            final.append((t, p))
            m = m.avec({**champs(t, p), 6: (UINT16, None), 2: (UINT16, None)})
        sortie.append(m)

    # Un seul lap côté MyWhoosh n'apporte rien : on garde alors ceux de la montre
    session = next(m for m in sortie if m.d.num == SESSION)
    t0 = session.lire(2)
    laps = laps_mywhoosh(msgs_mw, decalage, t0,
                         max(fin, session.lire(TS), t0 + (session.lire(7) or 0) // 1000))
    laps_mw = len(laps) > 1
    if laps_mw:
        sortie = remplacer_laps(sortie, laps, pauses, garder_type)

    resume = None
    for i, m in enumerate(sortie):
        if m.d.num in (SESSION, LAP):
            j = m.d.num == LAP
            t0, t1 = m.lire(2), m.lire(TS)
            t1 = max(t1, t0 + (m.lire(7) or 0) // 1000)
            b = bilan(final, t0, t1, m.lire(8) or m.lire(7))
            if not b:
                continue
            maj = {n: (UINT16, None) for n in ANCIENS[j]}
            if j and laps_mw:
                fc = [p.fc for t, p in final if t0 <= t <= t1 and p.fc]
                if fc:
                    maj.update({15: (UINT8, moyenne(fc)), 16: (UINT8, max(fc)), 63: (UINT8, min(fc))})
            for cle, c in CHAMPS_BILAN.items():
                if b[cle] is not None:
                    maj[c[j]] = (c[2], b[cle])
            if carte and b["debut"][0] is not None:
                for cle, paires in CHAMPS_GEO.items():
                    for num, v in zip(paires[j], b[cle]):
                        maj[num] = (SINT32, v)
            if not garder_type:
                maj[39 if j else 6] = (ENUM, 58)  # virtual_activity
            sortie[i] = m.avec(maj)
            if not j:
                resume = dict(b, duree=(m.lire(8) or 0) / 1000)
        elif m.d.num == SPORT and not garder_type:
            sortie[i] = m.avec({1: (ENUM, 58)})

    fcs = [p.fc for _, p in final if p.fc]
    resume.update(decalage=decalage, corr=corr, fc=moyenne(fcs), ajoutes=len(a_ajouter),
                  laps=sum(m.d.num == LAP for m in sortie), laps_mw=laps_mw, gpx=est_gpx(data_mw),
                  perdu_avant=sum(t < debut for t in instants),
                  perdu_apres=sum(t > fin for t in instants))
    return ecrire_fit(version, sortie), resume


def laps_mywhoosh(msgs_mw, decalage, debut, fin):
    """[(début, fin, message)] des laps MyWhoosh, jointifs et étendus à toute l'activité."""
    laps, precedent = [], debut
    for m in msgs_mw:
        if m.d.num == LAP and m.lire(TS) is not None:
            t1 = m.lire(TS) + decalage
            t0 = m.lire(2) + decalage if m.lire(2) is not None else precedent
            precedent = max(t0, t1)
            if t0 < fin and precedent > debut and precedent > t0:
                laps.append((t0, m))
    laps.sort(key=lambda x: x[0])
    laps = [x for i, x in enumerate(laps) if i == 0 or x[0] > laps[i - 1][0]]
    bornes = [debut] + [t for t, _ in laps[1:]] + [fin]
    return [(bornes[i], bornes[i + 1], m) for i, (_, m) in enumerate(laps)]


def remplacer_laps(sortie, laps, pauses, garder_type):
    """Retire les laps de la montre et insère ceux de MyWhoosh à leur place chronologique."""
    nouveaux = []
    for i, (t0, t1, m) in enumerate(laps):
        arret = sum(max(0, min(b, t1) - max(a, t0)) for a, b in pauses)
        nouveaux.append((t1, Msg(Def("<", LAP, (), ()), b"").avec({
            254: (UINT16, i), TS: (UINT32, t1), 2: (UINT32, t0),
            7: (UINT32, (t1 - t0) * 1000), 8: (UINT32, (t1 - t0 - arret) * 1000),
            0: (ENUM, 9), 1: (ENUM, 1), 23: (ENUM, m.lire(23)), 24: (ENUM, m.lire(24)),
            25: (ENUM, 2), 39: (ENUM, None if garder_type else 58), 71: (UINT16, m.lire(71))})))
    r = []
    for m in sortie:
        if m.d.num == LAP or (m.d.num == TEMPS_ZONE and m.lire(0) == LAP):
            continue
        while nouveaux and (m.d.num == SESSION or m.d.num == RECORD and m.lire(TS) > nouveaux[0][0]):
            r.append(nouveaux.pop(0)[1])
        if m.d.num == SESSION:
            m = m.avec({25: (UINT16, 0), 26: (UINT16, len(laps))})
        r.append(m)
    return r


def afficher(r):
    nb = lambda v, u, d=0: "—" if v is None else f"{v:.{d}f} {u}"
    print(f"  Durée {int(r['duree'] // 60)} min · distance {nb(r['dist'] and r['dist'] / 1e5, 'km', 2)}"
          f" · D+ {nb(r['dplus'], 'm')}")
    print(f"  FC moy. {nb(r['fc'], 'bpm')} · puissance moy. {nb(r['pmoy'], 'W')}"
          f" (normalisée {nb(r['np'], 'W')}) · cadence {nb(r['cmoy'], 'tr/min')}")
    print(f"  Laps : {r['laps']}, " + ("repris de MyWhoosh" if r["laps_mw"] else
          "ceux de la montre " + (
              "(un GPX ne contient pas les laps MyWhoosh)" if r["gpx"] else
              "(MyWhoosh n'en a pas enregistré plusieurs)")))
    if r["pmoy"] is None:
        print("  ⚠ Aucune puissance dans le fichier MyWhoosh.")
    if r["corr"]:
        print(f"  Calage par la FC : {r['decalage']:+d} s (corrélation {r['corr']:.3f})")
    else:
        print(f"  Décalage appliqué : {r['decalage']:+d} s, sans calage par la FC")
    if r["perdu_avant"] + r["perdu_apres"] > 10:
        print(f"  ⚠ Hors de l'enregistrement de la montre, donc perdu : {r['perdu_avant']} points "
              f"MyWhoosh au début, {r['perdu_apres']} à la fin. Lance la montre en premier, "
              "arrête-la en dernier.")


# ------------------------------------------------------------ Automatisation

def charger(p):
    return json.loads(p.read_text("utf-8")) if p.exists() else {}


def sauver(p, contenu):
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name + ".tmp")
    tmp.touch(mode=0o600)
    tmp.write_text(json.dumps(contenu, indent=1), "utf-8")
    tmp.replace(p)


def dossiers_mywhoosh():
    """Dossiers dont le nom contient « whoosh », là où l'application a l'habitude d'écrire."""
    maison = Path.home()
    if sys.platform == "darwin":
        parents = [maison / "Library/Containers", maison / "Library/Application Support",
                   maison / "Library/Application Support/Epic", maison / "Documents", maison]
    else:
        local = Path(os.environ.get("LOCALAPPDATA", maison / "AppData/Local"))
        parents = [local / "Packages", local, local.parent / "LocalLow", local.parent / "Roaming",
                   maison / "Documents", maison / "Saved Games", maison]
        if os.environ.get("OneDrive"):
            parents += [Path(os.environ["OneDrive"]), Path(os.environ["OneDrive"]) / "Documents"]
    r = []
    for p in parents:
        try:
            r += [d for d in p.iterdir() if "whoosh" in d.name.lower() and d.is_dir()]
        except OSError:
            pass
    return r


def fichiers_activite(racine, profondeur=8):
    """Fichiers .gpx et .fit sous racine, hors dossiers de ce programme."""
    r = []
    for chemin, sous, noms in os.walk(racine):
        ici = Path(chemin)
        if ici.resolve() in (DOSSIER.resolve(), PRIVE.resolve()):
            sous[:] = []
            continue
        if len(ici.relative_to(racine).parts) >= profondeur:
            sous[:] = []
        r += [ici / n for n in noms if n.lower().endswith((".gpx", ".fit"))]
    return r


def recents(fichiers):
    return [f for f in fichiers if time.time() - f.stat().st_mtime < JOURS * 86400]


def choisir_dossier():
    """Fenêtre de sélection du dossier MyWhoosh ; None si annulée ou impossible."""
    try:
        import tkinter
        from tkinter import filedialog
        fenetre = tkinter.Tk()
    except Exception:
        return None
    fenetre.withdraw()
    fenetre.attributes("-topmost", True)
    choix = filedialog.askdirectory(parent=fenetre, mustexist=True,
                                    title="Choisis le dossier où MyWhoosh enregistre ses fichiers GPX")
    fenetre.destroy()
    return Path(choix) if choix else None


def fichiers_application(config):
    """Fichiers récents de l'application MyWhoosh. Demande le dossier une seule fois si besoin."""
    if config.get("dossier_mywhoosh"):
        racine = Path(config["dossier_mywhoosh"])
        if racine.is_dir():
            return recents(fichiers_activite(racine, 3))
        print(f"Le dossier MyWhoosh n'existe plus : {racine}")
    trouves = recents([f for d in dossiers_mywhoosh() for f in fichiers_activite(d)])
    if trouves:
        print("Dossier MyWhoosh : " + ", ".join(sorted({str(f.parent) for f in trouves})))
        return trouves
    if config.get("intervals") or config.get("dossier_refuse"):
        return []
    print("Dossier MyWhoosh non trouvé : indique-le dans la fenêtre qui s'ouvre (une seule fois).")
    racine = choisir_dossier()
    if racine and racine.resolve() == DOSSIER.resolve():
        racine = None
    if not racine:
        print("Aucun dossier choisi. Tu peux toujours déposer tes fichiers à côté du script.")
        config["dossier_refuse"] = True
        sauver(PRIVE / "config.json", config)
        return []
    fichiers = fichiers_activite(racine, 3)
    if not fichiers:
        print(f"Aucun fichier .gpx ou .fit dans {racine} : je te le redemanderai au prochain lancement.")
        return []
    config.pop("dossier_refuse", None)
    config["dossier_mywhoosh"] = str(racine)
    sauver(PRIVE / "config.json", config)
    print(f"Dossier MyWhoosh mémorisé : {racine}")
    return recents(fichiers)


def intervals(chemin, cle):
    jeton = base64.b64encode(f"API_KEY:{cle}".encode()).decode()
    req = urllib.request.Request("https://intervals.icu/api/v1" + chemin, headers={
        "Authorization": "Basic " + jeton, "User-Agent": "fusion-mywhoosh"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return r.read()


def sauvegarder(nom, data):
    """Range un original dans « originaux », sans jamais écraser une sauvegarde existante."""
    p = DOSSIER / "originaux" / nom
    p.parent.mkdir(parents=True, exist_ok=True)
    if not p.exists():
        tmp = p.with_suffix(".tmp")
        tmp.write_bytes(data)
        tmp.replace(p)
    return p


def nom_sortie(t):
    return datetime.fromtimestamp(t).strftime("%Y-%m-%d_%Hh%M")


def sorties_mywhoosh(config):
    """Sauvegarde les sorties MyWhoosh trouvées et renvoie [(début, fin, chemin)], récentes d'abord."""
    dossier, trouvees, manuels = DOSSIER / "originaux", [], set()

    def ajouter(f, manuel=False):
        while time.time() - f.stat().st_mtime < 20 and not manuel:  # peut-être en cours d'écriture
            time.sleep(5)
        data = f.read_bytes()
        ident = hashlib.sha256(data).hexdigest()[:8]
        trouvees.append((ident, f.name, data))
        if manuel:
            manuels.add(ident)

    # 1. Fichiers déposés à côté du script : pris en compte quelle que soit leur date
    for f in sorted(DOSSIER.iterdir()):
        if f.is_file() and any(x in f.name.lower() for x in (".gpx", ".fit", ".dms")):
            ajouter(f, manuel=True)
    # 2. Dossier de l'application MyWhoosh
    for f in fichiers_application(config):
        ajouter(f)
    # 3. intervals.icu
    if config.get("intervals"):
        jour = lambda n: (datetime.now() + timedelta(days=n)).strftime("%Y-%m-%d")
        try:
            for a in json.loads(intervals(
                    f"/athlete/0/activities?oldest={jour(-JOURS)}&newest={jour(1)}", config["intervals"])):
                origine = f"{a.get('source')} {a.get('device_name')} {a.get('name')}".lower()
                if ("whoosh" in origine and a.get("file_type") in ("fit", "gpx")
                        and not list(dossier.glob(f"*_mywhoosh_{a['id']}.*"))):
                    trouvees.append((a["id"], a.get("name"), decompresser(
                        intervals(f"/activity/{a['id']}/file", config["intervals"]))))
        except OSError as e:
            print(f"intervals.icu injoignable ({e}), je continue sans.")

    for ident, nom, data in trouvees:
        try:
            msgs = lire_mywhoosh(data)
        except (Erreur, ValueError, TypeError) as e:
            print(f"{nom} ignoré : {e}")
            continue
        if any(m.d.num == FILE_ID and m.lire(1) == 1 for m in msgs):
            print(f"{nom} ignoré : il vient d'un appareil Garmin, pas de MyWhoosh.")
            continue
        pts = points(msgs)
        if not pts:
            print(f"{nom} ignoré : aucun point enregistré.")
            continue
        sauvegarder(f"{nom_sortie(min(pts) + EPOQUE_FIT)}_mywhoosh_{ident}"
                    f"{'.gpx' if est_gpx(data) else '.fit'}", data)
    r = []
    for f in dossier.glob("*_mywhoosh_*.*"):
        manuel = f.stem.rpartition("_")[2] in manuels
        # Tri rapide sur la date du nom avant de décoder le fichier
        if f.suffix in (".fit", ".gpx") and (manuel or f.name[:10] >= (
                datetime.now() - timedelta(days=JOURS)).strftime("%Y-%m-%d")):
            pts = points(lire_mywhoosh(f.read_bytes()))
            r.append((min(pts) + EPOQUE_FIT, max(pts) + EPOQUE_FIT, f))
    # Même sortie en double : le FIT, qui contient les laps, passe avant le GPX
    r.sort(key=lambda x: x[2].suffix != ".fit")
    uniques = []
    for x in r:
        if not any(abs(x[0] - y[0]) < 120 for y in uniques):
            uniques.append(x)
    return sorted(uniques, key=lambda x: x[0], reverse=True)


def certificats_sans_accent():
    """Sous Windows, libcurl ne sait pas ouvrir ses certificats si le chemin contient un accent
    (C:\\Users\\Stéphane...). On lui en fournit une copie dans un dossier au nom simple."""
    import certifi
    source = Path(certifi.where())
    if str(source).isascii() or os.environ.get("SSL_CERT_FILE") or os.environ.get("CURL_CA_BUNDLE"):
        return
    copie = Path(os.environ.get("PROGRAMDATA", "C:\\ProgramData")) / "fusion_mywhoosh" / "cacert.pem"
    try:
        copie.parent.mkdir(parents=True, exist_ok=True)
        if not copie.exists() or copie.read_bytes() != source.read_bytes():
            copie.write_bytes(source.read_bytes())
    except OSError as e:
        raise Erreur(f"impossible de copier les certificats dans {copie.parent} ({e})")
    os.environ["CURL_CA_BUNDLE"] = str(copie)


def ouvrir_garmin(email=None, mdp=None):
    try:
        certificats_sans_accent()  # avant l'import, qui fige le chemin des certificats
        from garminconnect import Garmin
    except ImportError:
        raise Erreur("module manquant : pip install garminconnect")
    g = Garmin(email, mdp, prompt_mfa=lambda: input("Code de vérification Garmin : ").strip())
    try:
        g.login(str(PRIVE / "jetons_garmin"))
    except Exception as e:
        raise Erreur(f"connexion à Garmin impossible ({e}). Relance « connexion » si besoin.")
    return g


def activites(g, t0, t1, sauf=None):
    """Activités Garmin qui recouvrent au moins la moitié de [t0, t1] (secondes unix)."""
    jour = lambda t: datetime.fromtimestamp(t, timezone.utc)
    r = []
    for a in g.get_activities_by_date((jour(t0) - timedelta(days=1)).strftime("%Y-%m-%d"),
                                      (jour(t1) + timedelta(days=1)).strftime("%Y-%m-%d")):
        d = datetime.fromisoformat(a["startTimeGMT"]).replace(tzinfo=timezone.utc).timestamp()
        f = d + (a.get("elapsedDuration") or a.get("duration") or 0)
        if min(f, t1) - max(d, t0) >= 0.5 * (t1 - t0) and a["activityId"] != sauf:
            r.append(a)
    return r


def terminer_remplacement(g, etat):
    """Met en ligne la fusion ; en cas d'échec, remet l'original. Reprend après une coupure."""
    e = etat["en_cours"]

    def presente():
        for _ in range(4):
            trouvees = activites(g, e["t0"], e["t1"], sauf=e["ancien"])
            if trouvees:
                return trouvees[0]
            time.sleep(8)
        return None

    if not e.get("supprime"):
        try:
            g.delete_activity(e["ancien"])
        except Exception as ex:
            if any(a["activityId"] == e["ancien"] for a in activites(g, e["t0"], e["t1"])):
                del etat["en_cours"]
                sauver(DOSSIER / "etat.json", etat)
                raise Erreur(f"suppression refusée par Garmin, rien n'a changé ({ex})")
        e["supprime"] = True
        sauver(DOSSIER / "etat.json", etat)
        time.sleep(5)
    nouvelle = presente() if e.get("envoye") else None
    for chemin, essais in ((e["fusion"], 3), (e["original"], 3)):
        for _ in range(essais):
            if nouvelle:
                break
            e["envoye"] = chemin
            sauver(DOSSIER / "etat.json", etat)
            try:
                g.upload_activity(chemin)
            except Exception as ex:
                print(f"  Envoi refusé : {ex}")
            nouvelle = presente()
    if not nouvelle:
        raise Erreur(f"l'activité n'est plus sur Garmin Connect. Importe ce fichier à la main : "
                     f"{e['fusion']} (original : {e['original']})")
    reussi = e["envoye"] == e["fusion"]
    if e.get("nom"):
        try:
            g.set_activity_name(str(nouvelle["activityId"]), e["nom"])
        except Exception:
            pass
    etat["faites"].append(e["t0"])
    del etat["en_cours"]
    sauver(DOSSIER / "etat.json", etat)
    print("  Activité remplacée sur Garmin Connect." if reussi else
          "  ⚠ Fusion refusée par Garmin : l'activité d'origine a été remise en ligne.")


def activites_montre(g, t0, t1):
    """[(activité, fichier FIT)] enregistrés par un appareil Garmin pendant [t0, t1]."""
    r = []
    for a in activites(g, t0, t1):
        brut = decompresser(g.download_activity(a["activityId"], g.ActivityDownloadFormat.ORIGINAL))
        entete = next((m for m in lire_fit(brut)[1] if m.d.num == FILE_ID), None)
        if entete and entete.lire(1) == 1:  # fabricant Garmin
            r.append((a, brut))
    return r


def traiter(g, etat, config, t0, t1, fichier, remplacer):
    nom = nom_sortie(t0)
    print(f"Sortie MyWhoosh du {nom}")
    limite = time.time() + ATTENTE * 60
    candidates = activites_montre(g, t0, t1)
    if not candidates and time.time() - t1 < 2 * 3600:
        print(f"  En attente de la montre sur Garmin Connect ({ATTENTE} min maximum)...")
        while not candidates and time.time() < limite:
            time.sleep(30)
            candidates = activites_montre(g, t0, t1)
    if not candidates:
        h = lambda t: datetime.fromtimestamp(t).strftime("%d/%m/%Y %H:%M")
        print(f"  Aucune activité de la montre sur Garmin Connect entre {h(t0)} et {h(t1)}.\n"
              "  Synchronise la montre, puis relance. Si ces heures sont fausses, dis-le à Claude.")
        return
    if len(candidates) > 1:
        print("  Plusieurs activités Garmin au même moment : je ne touche à rien. "
              "Garde celle de la montre et supprime l'autre.")
        return
    a, brut = candidates[0]
    sortie = DOSSIER / "fusions" / f"{nom}_fusion.fit"
    if sortie.exists() and sortie.read_bytes() == brut:
        print("  La fusion est déjà sur Garmin Connect.")
        etat["faites"].append(t0)
        sauver(DOSSIER / "etat.json", etat)
        return
    pts = points(lire_fit(brut)[1]).values()
    if sum(p.lat is not None for p in pts) > len(pts) / 2:
        print("  L'activité Garmin a déjà un tracé GPS (sortie en extérieur ou déjà fusionnée) : "
              "je n'y touche pas.")
        return
    original = sauvegarder(f"{nom}_montre_{a['activityId']}.fit", brut)
    data, resume = fusionner(brut, fichier.read_bytes(), carte=config.get("carte", True))
    sortie.parent.mkdir(parents=True, exist_ok=True)
    sortie.write_bytes(data)
    afficher(resume)
    print(f"  Originaux : {original.name} et {fichier.name}")
    print(f"  Fusion : {sortie}")
    if remplacer:
        etat["en_cours"] = dict(ancien=a["activityId"], nom=a.get("activityName"), t0=t0, t1=t1,
                                fusion=str(sortie), original=str(original))
        sauver(DOSSIER / "etat.json", etat)
        terminer_remplacement(g, etat)


def tout_faire(remplacer):
    if not (PRIVE / "config.json").exists():
        connexion()
    config, etat = charger(PRIVE / "config.json"), charger(DOSSIER / "etat.json")
    etat.setdefault("faites", [])
    g = None
    if etat.get("en_cours"):
        g = ouvrir_garmin()
        terminer_remplacement(g, etat)
    sorties = sorties_mywhoosh(config)
    a_traiter = [(t0, t1, f) for t0, t1, f in sorties
                 if t1 - t0 >= 60 and not any(abs(t0 - x) < 120 for x in etat["faites"])]
    if not sorties:
        print(f"Aucune sortie MyWhoosh de moins de {JOURS} jours. Pour une plus ancienne, dépose son fichier ici :\n  {DOSSIER}")
    elif not a_traiter:
        print("Aucune nouvelle sortie MyWhoosh : tout a déjà été traité.")
    for t0, t1, f in a_traiter:
        g = g or ouvrir_garmin()
        try:
            traiter(g, etat, config, t0, t1, f, remplacer)
        except Erreur as e:
            if etat.get("en_cours"):
                raise
            print(f"  Échec : {e}")


def connexion():
    config = charger(PRIVE / "config.json")
    print("Garmin Connect (le mot de passe n'est pas enregistré, seul un jeton l'est)")
    ouvrir_garmin(input("  E-mail : ").strip(), getpass.getpass("  Mot de passe : "))
    print("  Connecté.")
    print("\nMyWhoosh sur cet ordinateur : appuie simplement sur Entrée.")
    print("MyWhoosh sur tablette, téléphone ou Apple TV : colle ta clé API intervals.icu.")
    cle = getpass.getpass("  Clé API intervals.icu (Entrée pour s'en passer) : ").strip()
    if cle:
        intervals("/athlete/0/activities?oldest=2026-01-01&newest=2026-01-02", cle)
        config["intervals"] = cle
    else:
        config.pop("intervals", None)
    config.pop("dossier_mywhoosh", None)  # sera recherché, ou redemandé, au prochain lancement
    config.pop("dossier_refuse", None)
    sauver(PRIVE / "config.json", config)
    print(f"Connexion enregistrée. Les activités seront rangées dans {DOSSIER}\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--sans-remplacer", action="store_true",
                    help="préparer la fusion sans rien changer sur Garmin Connect")
    sp = ap.add_subparsers(dest="cmd")
    f = sp.add_parser("fusionner")
    f.add_argument("montre", type=Path)
    f.add_argument("mywhoosh", type=Path)
    f.add_argument("-o", "--sortie", type=Path)
    f.add_argument("--decalage", type=int, help="secondes à ajouter aux heures MyWhoosh")
    f.add_argument("--sans-carte", action="store_true", help="ne pas copier le tracé virtuel")
    f.add_argument("--garder-type", action="store_true", help="ne pas passer en « cyclisme virtuel »")
    sp.add_parser("connexion")
    sys.stdout.reconfigure(errors="replace")  # consoles Windows anciennes
    a = ap.parse_args()
    try:
        if a.cmd == "fusionner":
            data, resume = fusionner(a.montre.read_bytes(), a.mywhoosh.read_bytes(), a.decalage,
                                     not a.sans_carte, a.garder_type)
            sortie = a.sortie or a.montre.with_name(a.montre.stem + "_fusion.fit")
            if sortie.resolve() in (a.montre.resolve(), a.mywhoosh.resolve()):
                raise Erreur("la sortie écraserait un fichier d'origine")
            sortie.write_bytes(data)
            print(sortie)
            afficher(resume)
        elif a.cmd == "connexion":
            connexion()
        else:
            tout_faire(not a.sans_remplacer)
    except KeyboardInterrupt:
        pass
    except Erreur as e:
        sys.exit(f"Erreur : {e}")
    except Exception as e:  # réseau, Garmin ou intervals.icu : relancer suffit en général
        sys.exit(f"Erreur ({type(e).__name__}) : {e}")


if __name__ == "__main__":
    main()