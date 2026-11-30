$env:PYTHONDONTWRITEBYTECODE = "1"
Write-Host "Starting Math Big Bang v2 Live Explorer on http://127.0.0.1:8799 ..." -ForegroundColor Cyan
python "$PSScriptRoot\server.py" --host 127.0.0.1 --port 8799
