@echo off
setlocal
title Fusion MyWhoosh - Garmin
chcp 65001 >nul
cd /d "%~dp0"
set "PYTHONUTF8=1"
set "VENV=%USERPROFILE%\.fusion_mywhoosh\venv"
set "PYV=%VENV%\Scripts\python.exe"
set "TESTV=import sys; sys.exit(sys.version_info < (3, 12))"

if not exist "fusion_mywhoosh.py" goto sans_script
"%PYV%" -c "import garminconnect" >nul 2>nul
if not errorlevel 1 goto lancer

rem --- Premier lancement : installation ---
set "PY=py -3"
%PY% -c "%TESTV%" >nul 2>nul
if not errorlevel 1 goto installer
set "PY=python"
%PY% -c "%TESTV%" >nul 2>nul
if not errorlevel 1 goto installer
echo Python 3.12 ou plus recent est introuvable.
echo Installe-le depuis https://www.python.org/downloads/ puis relance ce fichier.
goto fin

:installer
echo Premiere utilisation : installation en cours, une minute ou deux...
%PY% -m venv --clear "%VENV%"
if errorlevel 1 goto echec
"%PYV%" -m pip install --quiet --disable-pip-version-check garminconnect
if errorlevel 1 goto echec
echo Installation terminee.
echo.

:lancer
echo La fusion complete demarre dans 5 secondes.
echo Pour un simple test, sans rien changer sur Garmin Connect, appuie sur T.
set "OPTION="
choice.exe /c TL /n /t 5 /d L >nul
if "%ERRORLEVEL%"=="1" set "OPTION=--sans-remplacer"
echo.
if defined OPTION echo MODE TEST : Garmin Connect ne sera pas modifie.
"%PYV%" fusion_mywhoosh.py %OPTION%
goto fin

:sans_script
echo Place ce fichier dans le meme dossier que fusion_mywhoosh.py
goto fin

:echec
echo L'installation a echoue. Verifie ta connexion Internet puis relance ce fichier.

:fin
echo.
echo Appuie sur une touche pour fermer.
pause >nul
