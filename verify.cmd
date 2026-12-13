@echo off
setlocal
set "GitBash="
set "GitBin="
for %%G in (git.exe) do set "GitBin=%%~dp$PATH:G"
if defined GitBin if exist "%GitBin%..\bin\bash.exe" set "GitBash=%GitBin%..\bin\bash.exe"
if not defined GitBash if exist "%ProgramFiles%\Git\bin\bash.exe" set "GitBash=%ProgramFiles%\Git\bin\bash.exe"
if not defined GitBash if exist "%LocalAppData%\Programs\Git\bin\bash.exe" set "GitBash=%LocalAppData%\Programs\Git\bin\bash.exe"
if not defined GitBash (
  echo Git for Windows is needed. See ONBOARDING.md for installation or the Git Bash command.
  exit /b 3
)
if not "%~2"=="" exit /b 2
set "Mode=%~1"
if not defined Mode set "Mode=verify"
"%GitBash%" --noprofile --norc "%~dp0verify.sh" "%Mode%"
exit /b %ERRORLEVEL%
