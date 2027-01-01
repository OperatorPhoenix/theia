@echo off
setlocal
cd /d "%~dp0"
set "PYTHONPATH=%~dp0src;%~dp0..\theia-communities\src;%~dp0..\theia-swarms\src;%~dp0..\theia-silicon\src"
echo Starting THEIA Start-Here Hands-On Walkthrough (100%% offline)...
python -B -O -m theia_dynamics start-here
if errorlevel 1 (
  echo.
  echo Could not launch THEIA Start Here. Make sure Python 3.10+ and numpy are installed:
  echo pip install numpy arche-dynamics
  pause
)
