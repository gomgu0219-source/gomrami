#!/bin/bash
cd "$(dirname "$0")"
if ! command -v python3 >/dev/null 2>&1; then
  echo "[!] python3 가 없습니다. https://www.python.org/downloads/ 에서 설치 후 다시 실행하세요."
  read -n 1 -s -r -p "아무 키나 누르세요"
  exit 1
fi
python3 build.py
read -n 1 -s -r -p "아무 키나 누르면 닫힙니다"
