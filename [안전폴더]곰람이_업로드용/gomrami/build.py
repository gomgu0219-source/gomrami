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


SMOKE = r"""
import datetime, os, sys
os.environ["QT_QPA_PLATFORM"] = "offscreen"
sys.argv = ["gomrami"]
import gomrami as g
from PySide6.QtGui import QColor, QPixmap
from PySide6.QtWidgets import QApplication
app = QApplication([])
g.Win32.init()
print("proc_ok", g.Win32.proc_ok, "idle", g.Win32.idle_seconds())
print("fg", g.Win32.foreground_exe())
print("wins", len(g.Win32.top_windows()))
print("desc", g.Win32.file_description(sys.executable))
print("np", repr(g.read_now_playing()), g._WINRT)
class O:
    pass
o = O()
o.usage = {"days": {datetime.date.today().isoformat(): {"python.exe": 3700, "a.exe": 20}}, "names": {"python.exe": "Python"}}
o.cfg = {"track_usage": True}
w = g.UsageWindow(o)
for i in range(4):
    w.cb.setCurrentIndex(i)
w.grab()
class S:
    pass
s = S()
s.uid, s.name = "u1", "friend"
o.net, o.doodles = None, {}
saved = []
o.add_sticker_data = lambda data: saved.append(len(data)) or True
g.QMessageBox.information = staticmethod(lambda *a, **k: None)
g.QMessageBox.warning = staticmethod(lambda *a, **k: None)
g.QInputDialog.getMultiLineText = staticmethod(lambda *a, **k: ("hello\n글자", True))
import tempfile
png = os.path.join(tempfile.gettempdir(), "gomrami_smoke.png")
g.QFileDialog.getSaveFileName = staticmethod(lambda *a, **k: (png, "png"))
d = g.DoodleWindow(o, s)
d.show()
for tool, _label in g.DOODLE_TOOLS:                  # 모든 도구로 그려 보기
    d._pick_tool(tool)
    d.canvas.press((100, 100, 80))
    d.canvas.move((400, 600, 50))
    d.canvas.move((800, 300, 100))
    d.canvas.release()
    d.canvas.grab()
d.on_remote("put", "/", {"k1": {"b": "brush", "c": "#1e88e5", "w": 20, "a": 60, "l": 2, "p": "1,1,100 300,700,50", "t": 5, "i": "aa"}})
d.on_remote("put", "/k2", {"c": "#43a047", "w": 12, "p": "50,50 60,60", "t": 9})
d.on_remote("put", "/k3", {"b": "text", "c": "#000000", "w": 30, "l": 1, "p": "500,500,100", "tx": "hi", "t": 11, "i": "bb"})
d.on_remote("put", "/k4", {"b": "del", "ids": "aa", "t": 12})
d.on_remote("put", "/k1", None)
d.on_remote("patch", "/", {"k5": {"p": "5,5 6,6"}})
d.canvas.grab()
d._save_sticker()
assert saved and saved[0] > 100, saved
d._save_image()
assert os.path.exists(png) and os.path.getsize(png) > 1000
print("strokes", len(d.all_strokes()))
d.close()
s2 = S()
s2.size = 80
pm = QPixmap(80, 80)
pm.fill(QColor("#c08040"))
s2.scaled = pm
s2._head_box = lambda: (0.1, 0.5, 0.8)
o.default_pm = pm
o._seek_end = lambda *a: None
for _ in range(8):
    pw = g.PeekWindow(o, s2)
    pw.grab()
    pw.close()
import types
from PySide6.QtCore import QRect, QRectF
from PySide6.QtGui import QFont
f = O()
for n in ("_status_base", "hover_rect", "np_line", "np_of", "has_hover_info", "hover_font",
          "status_font", "_avoid", "_bubble_bodies", "weather_line", "status_rects"):
    setattr(f, n, types.MethodType(getattr(g.Gomrami, n), f))
sp = S()
sp.status, sp.np, sp.bubble_text, sp.bubble_path, sp.hiding, sp.size, sp.online = "공부중", "아주아주 긴 노래 제목 - 아주아주 긴 가수 이름", "", None, False, 80, True
sp.slot = QRect(0, 0, 80, 80)
sp.image_rect = lambda: QRectF(100, 500, 80, 80)
f.me, f._hovering, f.flipped, f.bfont = sp, None, False, QFont()
f.focus_left, f.friend_gap, f.width, f.sprites = (lambda s: 0), (lambda: 0), (lambda: 1920), (lambda: [sp])
f.cfg, f.weather_now = {}, None
r, t = f._status_base(sp)
assert t == "공부중 🎵", t
assert f.hover_rect()[0] is None
f.cfg = {"weather": True, "weather_place": "서울"}
f._hovering = sp
r, t = f.hover_rect()
assert r is not None and sp.np in t, t
assert f._status_base(sp)[0] is None
sp.status = ""
f._hovering = None
assert f._status_base(sp)[1] == "🎵"
print("np hover ok", repr(t))
from PySide6.QtGui import QPainter, QImage
for n in ("_deco_key", "deco_off", "_deco_shift", "deco_rects", "_set_deco_off", "event_badge_rect", "hat_rect",
          "cake_rect", "event_hat", "_add_deco_actions", "_reset_deco", "_arm_deco", "_text_overflow"):
    setattr(f, n, types.MethodType(getattr(g.Gomrami, n), f))
f.event, f.is_bday, f.hover_rect = "newyear", (lambda s: True), (lambda: (None, ""))
sp.uid, sp.bubble_text = "", ""
h0 = f.hat_rect(sp)
f._set_deco_off(sp, "hat", 20, -30)
assert f.cfg["deco_pos"]["me"]["hat"] == [0.25, -0.375], f.cfg["deco_pos"]
h1 = f.hat_rect(sp)
assert abs(h1.left() - h0.left() - 20) < 0.01 and abs(h1.top() - h0.top() + 30) < 0.01, (h0, h1)
f._set_deco_off(sp, "hat", 9999, 9999)
assert f.deco_off(sp, "hat") == (80 * g.DECO_LIM, 80 * g.DECO_LIM)
assert [k for k, _r in f.deco_rects(sp)] == ["cake", "hat"], f.deco_rects(sp)
f._set_deco_off(sp, "hat", 0, 0)
assert "me" not in f.cfg["deco_pos"], f.cfg
f._set_deco_off(sp, "cake", 0, -60)
f.height = lambda: 700
assert f._text_overflow() >= 0
class SP:
    pass
fs = SP()
fs.w, fs.size, fs.uid = f, 80, "f1"
fs._head_box = lambda: (0.1, 0.5, 0.8)
fs._paint_hat = types.MethodType(g.Sprite._paint_hat, fs)
img = QImage(200, 200, QImage.Format.Format_ARGB32)
img.fill(0)
for ev, fl in (("newyear", False), ("xmas", True)):
    f.event, f.flipped = ev, fl
    f._set_deco_off(fs, "hat", 10, 10)
    pt = QPainter(img)
    fs._paint_hat(pt, 50, 100, 80, 80)
    pt.end()
from PySide6.QtWidgets import QMenu
g.save_config = lambda c: None
f.place = lambda: None
mn = QMenu()
f._add_deco_actions(mn, sp)
print("deco menu", [a.text() for a in mn.actions()])
f._reset_deco(sp)
assert "me" not in f.cfg["deco_pos"]
print("deco ok")
print("SMOKE OK")
"""


def smoke_test():
    """새 기능이 Windows에서 실제로 도는지 화면 없이 확인 (실패하면 빌드 중단)"""
    path = os.path.join(HERE, "build", "smoke_test.py")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(SMOKE)
    env = dict(os.environ, PYTHONPATH=HERE)
    print("> smoke test")
    subprocess.check_call([sys.executable, path], env=env, cwd=os.path.join(HERE, "build"))


def main():
    run([sys.executable, "-m", "pip", "install", "--upgrade", "PySide6", "pyinstaller", "pillow"])
    winrt_ok = False
    if sys.platform == "win32":                      # 지금 듣는 노래 (Windows 미디어 정보). 안 되면 창 제목으로 대신함
        try:
            run([sys.executable, "-m", "pip", "install", "--upgrade", "winrt-runtime", "winrt-Windows.Foundation",
                 "winrt-Windows.Foundation.Collections", "winrt-Windows.Media.Control"])
            winrt_ok = True
        except subprocess.CalledProcessError as e:
            print("winrt 설치 실패 (창 제목으로 대신함):", e)
        smoke_test()

    cmd = [sys.executable, "-m", "PyInstaller", "--noconfirm", "--clean", "--windowed",
           "--name", "곰람이", "gomrami.py"]
    # 기본 소리·기본 캐릭터를 실행 파일 안에 넣음
    cmd[4:4] = ["--add-data", f"{os.path.join(HERE, 'default_assets')}{os.pathsep}default_assets"]
    if sys.platform == "win32":
        cmd.insert(4, "--onefile")
        if winrt_ok:
            cmd[4:4] = ["--collect-all", "winrt"]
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
