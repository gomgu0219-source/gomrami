@echo off
cd /d "%~dp0"
where python >nul 2>nul
if errorlevel 1 (
  echo [!] Python is not installed. Install it from https://www.python.org/downloads/
  echo     and check "Add python.exe to PATH" during setup, then run this again.
  pause
  exit /b 1
)
set PYTHONUTF8=1
python build.py
pause
