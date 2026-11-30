# -*- coding: utf-8 -*-
"""곰람이 실행 파일 만들기 (Windows: 곰람이.exe / macOS: 곰람이.app)"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)


def run(cmd):
    print(">", " ".join(cmd))
    subprocess.check_call(cmd)


def main():
    run([sys.executable, "-m", "pip", "install", "--upgrade", "PySide6", "pyinstaller", "pillow"])

    cmd = [sys.executable, "-m", "PyInstaller", "--noconfirm", "--clean", "--windowed",
           "--name", "곰람이", "gomrami.py"]
    # 기본 소리·기본 캐릭터를 실행 파일 안에 넣음
    cmd[4:4] = ["--add-data", f"{os.path.join(HERE, 'default_assets')}{os.pathsep}default_assets"]
    if sys.platform == "win32":
        cmd.insert(4, "--onefile")
    elif sys.platform == "darwin":
        cmd[4:4] = ["--osx-bundle-identifier", "com.gomrami.widget"]

    # firebase_config.json 이 채워져 있으면 실행 파일 안에 넣음 → 친구에게 실행 파일만 주면 됨
    fb_path = os.path.join(HERE, "firebase_config.json")
    try:
        with open(fb_path, encoding="utf-8") as f:
            fb = json.load(f)
        if fb.get("apiKey") and fb.get("databaseURL"):
            cmd[4:4] = ["--add-data", f"{fb_path}{os.pathsep}."]
            print("친구 기능 설정(firebase_config.json)을 포함합니다.")
        else:
            print("firebase_config.json 이 비어 있어 친구 기능 없이 만듭니다.")
    except Exception:
        print("firebase_config.json 이 없어 친구 기능 없이 만듭니다.")

    # 실행 파일 아이콘: default_assets/icon.png (다른 그림으로 바꾸면 그 그림이 아이콘이 됨)
    icon_png = os.path.join(HERE, "default_assets", "icon.png")
    if os.path.exists(icon_png):
        try:
            from PIL import Image
            img = Image.open(icon_png).convert("RGBA")
            side = max(img.size)                     # 정사각형으로 (빈 곳은 투명)
            sq = Image.new("RGBA", (side, side), (0, 0, 0, 0))
            sq.paste(img, ((side - img.width) // 2, (side - img.height) // 2))
            os.makedirs(os.path.join(HERE, "build"), exist_ok=True)
            if sys.platform == "darwin":
                icon_file = os.path.join(HERE, "build", "icon.icns")
                sq.resize((1024, 1024)).save(icon_file)
            else:
                icon_file = os.path.join(HERE, "build", "icon.ico")
                sq.resize((256, 256)).save(icon_file, sizes=[(16, 16), (24, 24), (32, 32), (48, 48),
                                                             (64, 64), (128, 128), (256, 256)])
            cmd[4:4] = ["--icon", icon_file]
            print("아이콘을 넣습니다:", icon_png)
        except Exception as e:
            print("아이콘을 만들지 못해 기본 아이콘으로 만듭니다:", e)

    run(cmd)
    out = os.path.join(HERE, "dist", "곰람이.exe" if sys.platform == "win32" else "곰람이.app")
    print("\n완료:", out)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        print("\n실패했습니다:", e)
        sys.exit(1)
