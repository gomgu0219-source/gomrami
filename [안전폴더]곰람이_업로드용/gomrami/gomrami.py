# -*- coding: utf-8 -*-
"""
곰람이 - 작업 표시줄 시계 위에 앉아 정각마다 시간을 알려주는 캐릭터 위젯

- 캐릭터는 시계 위에 고정 (드래그로 좌우 이동), 정각마다 말풍선 + 뻐꾸기 소리
- 클릭하면 키캡처럼 눌렸다가 '뵤잉' 튕김
- 캐릭터 이미지 교체 가능 (PNG 투명 배경 / 움직이는 GIF)
- 친구 코드로 친구 연결: 콕 찌르기 / 친구 캐릭터 같이 띄우기 / 한마디 보내기 / 접속 상태
- 컴퓨터 시작 시 자동 실행 (Windows / macOS), 중복 실행 방지, 전체 화면일 때 숨김
"""
import base64
import copy
import datetime
import hashlib
import io
import unicodedata
import http.client
import json
import math
import os
import queue
import random
import re
import shutil
import struct
import subprocess
import sys
import threading
import time
import urllib.parse
import zipfile
import urllib.request
import wave
from html import escape as html_escape

from PySide6.QtCore import (QBuffer, QByteArray, QDate, QDateTime, QEasingCurve, QEvent, QIODevice, QLockFile, QMimeData, QObject, QProcess,
                            QPointF, QRect, QRectF, QSize, Qt, QTimer, QUrl, QVariantAnimation, Signal)
from PySide6.QtGui import (QColor, QCursor, QDesktopServices, QFont, QFontMetrics, QGuiApplication, QIcon, QImage, QImageReader, QMovie,
                           QKeySequence, QPainter, QPainterPath, QPen, QPixmap, QRegion, QTextCharFormat, QTextCursor,
                           QTextDocument, QTransform)
from PySide6.QtWidgets import (QApplication, QCheckBox, QColorDialog, QComboBox, QDateEdit, QDateTimeEdit, QDialog, QFileDialog, QFormLayout, QFrame,
                               QGridLayout, QHBoxLayout, QInputDialog, QLabel, QLineEdit, QListWidget, QListWidgetItem, QPushButton, QScrollArea,
                               QSlider, QSpinBox, QStackedWidget, QTabWidget, QTextBrowser, QTextEdit, QToolButton, QVBoxLayout,
                               QMenu, QMessageBox, QToolTip, QWidget)

try:
    from PySide6.QtMultimedia import QSoundEffect
except Exception:          # 멀티미디어 모듈이 없으면 예전 방식으로 재생
    QSoundEffect = None
try:
    from PySide6.QtMultimedia import QAudioOutput, QMediaPlayer   # mp3 등 wav 가 아닌 소리
except Exception:
    QMediaPlayer = QAudioOutput = None
try:
    from PySide6.QtMultimedia import QMediaDevices                 # 지금 기본 스피커 찾기
except Exception:
    QMediaDevices = None

APP_NAME = "곰람이"
APP_ID = "Gomrami"
APP_VERSION = "1.0.64"
UPDATE_BUBBLE = "업데이트 해야해!"      # 새 버전이 있을 때 말풍선 (누르면 바로 업데이트)
UPDATE_READY = "🎁 새 버전"              # 새 버전을 받아 둠 말풍선 앞부분 (누르면 지금 바로 바꿈)
UPDATE_FAIL = "⚠️ 업데이트를 받지 못했어요."   # 업데이트 실패 말풍선 앞부분 (누르면 다운로드 페이지)
UPDATE_REPO = "gomgu0219-source/gomrami"                  # 자동 업데이트할 GitHub 저장소 (예: "아이디/gomrami"). 비우면 업데이트 확인 안 함
UPDATE_ASSET = "Gomrami.exe"      # 릴리스에 올라가는 exe 이름

if getattr(sys, "frozen", False):
    APP_DIR = os.path.dirname(os.path.abspath(sys.executable))
    if sys.platform == "darwin" and ".app/Contents/MacOS" in APP_DIR:
        # .app 내부에는 쓰지 않고 사용자 폴더에 저장
        DATA_DIR = os.path.expanduser(f"~/Library/Application Support/{APP_ID}")
    else:
        DATA_DIR = APP_DIR
else:
    APP_DIR = os.path.dirname(os.path.abspath(__file__))
    DATA_DIR = APP_DIR

CONFIG_PATH = os.path.join(DATA_DIR, "config.json")
CONFIG_BAK = os.path.join(DATA_DIR, "config.backup.json")   # 설정 백업 (설정 파일이 깨지면 여기서 되살림)
ASSET_DIR = os.path.join(DATA_DIR, "assets")
LOG_PATH = os.path.join(DATA_DIR, "gomrami.log")
LOCK_PATH = os.path.join(DATA_DIR, "gomrami.lock")
HISTORY_DIR = os.path.join(DATA_DIR, "history")
CHAT_IMG_DIR = os.path.join(HISTORY_DIR, "images")   # 대화창에서 주고받은 그림
STICKER_DIR = os.path.join(DATA_DIR, "stickers")     # 내가 만든 이모티콘
AVATAR_DIR = os.path.join(DATA_DIR, "avatars")       # 프사 (내 것 me.png, 친구 것 uid.png)
MY_AVATAR = os.path.join(AVATAR_DIR, "me.png")
AVATAR_SIDE = 128
PRESET_DIR = os.path.join(DATA_DIR, "presets")       # 저장해 둔 캐릭터 (그림·소리·설정 묶음)
PRESET_FILE_KEYS = ("image", "chime_sound", "click_sound", "message_sound", "send_msg_sound", "friend_click_sound")
PRESET_VALUE_KEYS = ("size", "chime_text", "chime_count", "volume", "click_emoji", "breathe", "type_bounce", "poke_text",
                     "fur", "fur_color", "status", "greet_text", "hifive_text", "cheer_text", "pet_mood", "pet_text",
                     "dizzy_text", "lines")
MSG_MAX = 150
IMG_B64_MAX = 380_000      # 한 번에 보낼 수 있는 그림 크기 (base64 글자 수)
CHAT_IMG_SIDE = 640        # 보내는 사진의 긴 쪽 최대(px)
STICKER_SIDE = 160         # 이모티콘 긴 쪽 최대(px)
STICKER_MAX = 40
BUBBLE_W = 240
WRAP_FLAGS = Qt.AlignmentFlag.AlignCenter.value | Qt.TextFlag.TextWordWrap.value   # 상태 메시지·날씨 칸: 길면 줄바꿈
STATUS_MAX = 30            # 상태 메시지 최대 글자 수
HIFIVE_WINDOW = 5.0        # 서로 이 초 안에 누르면 하이파이브
GREET_FRESH_MS = 120_000   # 이보다 오래된 '켜짐' 알림에는 인사 안 함 (꺼져 있는 동안 쌓인 것)
PET_DEFAULT = {"love": "좋아 💕", "angry": "흥! 💢"}   # 쓰다듬기 반응별 기본 문구
EMOTES = ("😂", "😭", "😡", "😴", "😍", "👍", "🤔", "😳")     # 감정표현 버튼
GIFTS = ("🍪", "🍓", "🍰", "🍩", "🍫", "🍙")                    # 선물
RPS = ("✌️", "✊", "🖐️")                                        # 가위바위보 (가위, 바위, 보)
RPS_BEATS = {"✌️": "🖐️", "✊": "✌️", "🖐️": "✊"}                # 이기는 쪽 → 지는 쪽
RPS_PROMPT = "✊ 가위바위보 하자! (눌러서 내기)"
NOTE_MAX = 40
PAT_TEXT = "토닥토닥…"
# 내가 정하는 대사 (내 캐릭터가 말함, 친구 화면에도 그대로). {이름} {일} {선물} 을 쓰면 바꿔 넣음
LINE_DEFAULTS = {"welcome": "오랜만이야! 🥹", "kiss_emoji": "💋", "kiss_face": "😳", "kiss": "쪽! 💋",
                 "pat": "토닥토닥… 💤", "gift": "냠냠! {선물}", "win": "이겼다! 🎉", "lose": "졌다… 😢", "draw": "비겼다!",
                 "hug": "꼬옥 🫂", "scare": "왁!", "scared": "으악! 😱", "snow": "차가워! 🥶", "pinch": "아야야! 😣",
                 "hands": "헤헤 🤝", "yawn": "하아암~ 🥱", "clap": "짝짝짝! 👏"}
SHARED_LINES = ("kiss_face", "kiss", "pat", "gift", "win", "lose", "draw",
                "hug", "scare", "scared", "snow", "pinch", "hands", "yawn", "clap")
LINE_FIELDS = (("welcome", "오랜만에 친구가 오면", 40), ("kiss_emoji", "뽀뽀 보낼 때 이모지", 12),
               ("kiss_face", "뽀뽀 받으면 표정", 12), ("kiss", "뽀뽀 받으면 대사", 30), ("pat", "토닥토닥 받으면", 30),
               ("gift", "선물 받으면", 30), ("win", "가위바위보 이기면", 30), ("lose", "가위바위보 지면", 30),
               ("draw", "가위바위보 비기면", 30), ("hug", "안기면", 30), ("scare", "놀래킬 때", 30),
               ("scared", "놀라면", 30), ("snow", "눈뭉치 맞으면", 30), ("pinch", "볼 꼬집히면", 30),
               ("hands", "손잡으면", 30), ("yawn", "하품할 때", 30), ("clap", "박수칠 때", 30))
REACTIONS = (("💋", "뽀뽀", "kiss"), ("🫂", "안아주기", "hug"), ("😱", "놀래키기", "scare"), ("❄️", "눈뭉치", "snow"),
             ("🤏", "볼 꼬집기", "pinch"), ("🤝", "손잡기", "hands"), ("🥱", "하품 옮기기", "yawn"), ("👏", "박수", "clap"))
HANDS_S = 8.0                     # 손잡기 시간 (초)
# 명절 이벤트. 설날·추석 당일 양력 날짜 (한국천문연구원 음력 자료, 2029년부터는 자료가 나오면 추가)
LUNAR_HOLIDAYS = {2027: ("02-07", "09-15"), 2028: ("01-27", "10-03")}
EVENTS = {
    "xmas": {"name": "크리스마스", "hat": "santa", "fall": "snow", "badge": "", "gift": "🎁", "burst": ("🎄", "⭐", "❄️")},
    "newyear": {"name": "연말·새해", "hat": "party", "fall": "confetti", "badge": "", "gift": "🎁", "burst": ("🎉", "🎊", "✨")},
    "seol": {"name": "설날", "hat": "", "fall": "snow", "badge": "🧧", "gift": "🧧", "burst": ("🧧", "🪙", "✨")},
    "chuseok": {"name": "추석", "hat": "", "fall": "leaf", "badge": "🌕", "gift": "🎁", "burst": ("🌕", "🍂", "✨")},
}
EVENT_FIELDS = (("ev_xmas", "크리스마스 인사", 40), ("ev_yearend", "연말 인사 (12/27~31)", 40),
                ("ev_newyear", "새해 인사 (1/1~3)", 40), ("ev_seol", "설날 인사", 40), ("ev_chuseok", "추석 인사", 40),
                ("ev_open", "선물 상자 열 때", 30))
LINE_DEFAULTS.update({"ev_xmas": "메리 크리스마스! 🎄", "ev_yearend": "올 한 해 고마웠어요! ✨",
                      "ev_newyear": "새해 복 많이 받으세요! 🎉", "ev_seol": "새해 복 많이 받으세요! 🙇",
                      "ev_chuseok": "풍성한 한가위 보내요! 🌕", "ev_open": "와! {선물} 고마워!"})
GIFT_ITEMS = {                    # 명절 선물로 고를 수 있는 물건
    "xmas": ("🧸", "🍪", "🧦", "🧣", "☕", "🍰", "⛄", "🕯️"),
    "newyear": ("🍾", "🎈", "🍰", "🎆", "🌅", "🍀", "🧁", "🎀"),
    "seol": ("🧧", "🪙", "🍊", "🪁", "🍵", "🥣", "🍡", "🍀"),
    "chuseok": ("🍐", "🍎", "🍇", "🌰", "🍯", "🍡", "🥩", "🍶"),
}
GIFT_ITEM_SET = {i for v in GIFT_ITEMS.values() for i in v}
GIFT_LOG_MAX = 300
LINE_DEFAULTS.update({"seek": "찾았다! 🙈", "caught": "들켰다! 😝", "hidewin": "여기 있었지롱~ 😜", "hide": "어디 숨었게? 🙈",
                      "doodle": "같이 그리자! ✏️"})
SHARED_LINES = SHARED_LINES + ("seek", "caught", "hidewin", "doodle", "hide")
LINE_FIELDS = LINE_FIELDS + (("hide", "숨바꼭질 숨을 때", 30), ("seek", "숨바꼭질 찾았을 때", 30), ("caught", "숨바꼭질 들켰을 때", 30),
                             ("hidewin", "숨바꼭질 못 찾았을 때", 30), ("doodle", "같이 그리자고 할 때", 30))
CONFETTI_COLORS = ("#e53935", "#fdd835", "#43a047", "#1e88e5", "#8e24aa", "#fb8c00")


def current_event(d=None):
    """오늘 하는 명절 이벤트 (없으면 None)"""
    d = d or datetime.date.today()
    md = (d.month, d.day)
    if (12, 20) <= md <= (12, 26):
        return "xmas"
    if md >= (12, 27) or md <= (1, 3):
        return "newyear"
    for key, mmdd in zip(("seol", "chuseok"), LUNAR_HOLIDAYS.get(d.year, ())):
        day = datetime.date(d.year, int(mmdd[:2]), int(mmdd[3:]))
        if abs((d - day).days) <= 1:                 # 전날·당일·다음날
            return key
    return None

LONG_AWAY_S = 2 * 24 * 3600       # 이만큼 못 보다가 친구가 오면 "오랜만이야!" 하고 반김
QA_MAX = 60
IMPORT_DIR = os.path.join(DATA_DIR, "_import_pending")   # 불러온 설정은 다시 켤 때 적용
BACKUP_ITEMS = ("config.json", "assets", "history", "stickers", "avatars", "presets")
HOTKEYS = {1: (0x47, "Ctrl+Alt+G", "캐릭터 숨기기·보이기"),
           2: (0x43, "Ctrl+Alt+C", "최근 대화창 열기")}
QUESTIONS = (
    "오늘 점심 뭐 먹었어?", "요즘 제일 많이 듣는 노래는?", "오늘 기분을 날씨로 말하면?", "지금 제일 먹고 싶은 건?",
    "요즘 빠져 있는 거 있어?", "이번 주말에 뭐 하고 싶어?", "오늘 제일 웃겼던 일은?", "최근에 산 것 중 제일 잘 산 건?",
    "지금 책상 위에 뭐 있어?", "어릴 때 꿈이 뭐였어?", "요즘 자주 보는 영상은?", "오늘 몇 시에 일어났어?",
    "가 보고 싶은 여행지는?", "요즘 고민 있어?", "제일 좋아하는 계절은?", "오늘 한 일 중에 제일 뿌듯한 건?",
    "요즘 자주 쓰는 말은?", "인생 영화 하나만!", "지금 듣고 싶은 말은?", "최애 간식은?",
    "오늘 하늘 봤어? 어땠어?", "잠들기 전에 주로 뭐 해?", "요즘 갖고 싶은 거?", "제일 좋아하는 색은?",
    "오늘 누구랑 제일 많이 얘기했어?", "스트레스 풀 때 뭐 해?", "나를 동물로 표현하면?", "올해 꼭 해 보고 싶은 거?",
    "요즘 응원하고 싶은 사람?", "최근에 감동받은 일?", "아침형? 저녁형?", "민초 vs 반민초?",
    "부먹 vs 찍먹?", "오늘의 TMI 하나!", "요즘 하는 게임 있어?", "지금 몇 % 충전된 상태야?",
    "가장 기억에 남는 생일은?", "요즘 잘 자고 있어?", "오늘 날 칭찬해 줄 점 하나!", "내일 기대되는 일?",
)
THROW_MIN_SPEED = 1300.0          # 이보다 빠르게 휙 놓으면 던지기 (픽셀/초)
HOLD_LAUNCH_MS = 5_000           # 캐릭터를 5초 꾹 누르면 위로 발사 (이스터에그)
PET_REVERSALS, PET_WINDOW = 4, 1.5   # 1.5초 안에 마우스를 좌우로 4번 문지르면 쓰다듬기
TAP_COUNT, TAP_WINDOW = 5, 2.5   # 2.5초 안에 5번 우다다 누르면 어지러워함
WEATHER_REFRESH_MS = 30 * 60 * 1000
WEATHER_HOVER_DEFAULT = "{이모지} {기온}° {날씨} · {시각}"            # 캐릭터에 마우스를 올리면 뜨는 문구 (친구에게도)
WEATHER_HOVER_OLD = "{이모지} {기온}° {날씨} · {인사}"                # 1.0.24 기본 문구 (바꾸지 않았으면 새 기본으로)

SIZES = (("작게", 56), ("보통", 80), ("크게", 110))
GIF_SHARE_LIMIT = 200_000     # 이 크기 이하 GIF는 친구에게도 움직이는 그대로 보임
CHIME_COUNTS = (("시각 수만큼", 0), ("1번", 1), ("2번", 2), ("3번", 3), ("5번", 5), ("소리 없이 말풍선만", -1))
VOLUMES = (("작게", 0.35), ("보통", 0.7), ("크게", 1.0))
TYPE_BOUNCES = (("끄기", 0.0), ("약하게", 0.08), ("보통", 0.14), ("세게", 0.22))
SOUND_EXTS = (".wav", ".mp3", ".ogg", ".m4a", ".flac")
FRIEND_SIZES = (("나와 같게", 0),) + SIZES
FRIEND_GAP_MAX = 300      # 친구와 간격 최대(px)
FRIEND_GAP_MIN = -100     # 그림 여백이 넓으면 겹쳐서 붙일 수 있게
DECO_LIM = 1.2            # 모자·장식을 옮길 수 있는 거리 (캐릭터 크기의 배수)
FRIEND_PREF_DEFAULT = {"size": 0, "msg_time": 30, "sound": True, "sound_mode": "friend", "custom_sound": "",
                       "anniv": "", "ddays": []}
SOUND_SHARE_LIMIT = 200_000   # 이 크기 이하 소리만 친구에게 전달됨

DEFAULT_CONFIG = {
    "name": "",
    "image": "",                      # 비어 있으면 기본 캐릭터
    "size": 80,
    "offsets": {},                    # 드래그로 정한 위치 (작업 표시줄 방향별)
    "offset_y": 0,                    # 작업 표시줄 선에서 띄울 거리(px). 음수면 살짝 겹침
    "friend_gap": 8,                  # 내 곰람이와 친구 곰람이 사이 간격(px)
    "seat_order": [],                 # 자리 순서 (왼쪽부터, 내 곰람이는 "me")
    "seat_dx": {},                    # 친구 캐릭터마다 직접 옮긴 거리 (px, +는 오른쪽)
    "deco_pos": {},                   # 캐릭터마다 직접 옮긴 모자·장식 위치 (캐릭터 크기 기준 비율)
    "stickers": [],                   # 내가 만든 이모티콘 파일 이름
    "screen": "",                     # 표시할 모니터 이름 (비우면 주 모니터)
    "chime_text": "{오전오후} {시}시예요!",
    "poke_text": "콕!",                # 친구를 찌를 때 친구 화면에 뜨는 문구   # 정각 알림 말투. {오전오후} {시} {24시} 사용 가능
    "chime_sound": "assets/cuckoo.wav",
    "click_sound": "assets/boing.wav",     # 내 곰람이를 누를 때
    "friend_click_sound": "",              # 친구 곰람이를 누를 때 (비우면 내 곰람이와 같은 소리)
    "chime_count": 0,                 # 정각 알람 횟수. 0 = 시각 수만큼, -1 = 소리 없이 말풍선만
    "message_sound": "",              # 받은 메시지 기본 알림음 (비우면 클릭 소리)
    "send_msg_sound": "",             # 내가 보낸 메시지가 친구에게 들리는 소리 (비우면 친구 쪽 기본 소리)
    "friend_prefs": {},               # 친구별 설정: 크기, 메시지 표시 시간, 알림 소리
    "volume": 0.7,
    "click_emoji": "❤️",               # 캐릭터를 누르면 튀어나오는 이모지 (띄어쓰기로 여러 개, 비우면 끔)
    "breathe": True,                  # 가만히 있을 때 말랑말랑 숨쉬기
    "fur": True,                      # 누르면 털 날리기
    "fur_color": "#c8a27a",           # 털 색
    "status": "",                     # 상태 메시지 (친구에게도 보임)
    "greet_text": "왔다!",             # 내가 켜면 친구 화면에서 내 곰람이가 하는 인사
    "hifive_text": "하이파이브!",       # 하이파이브할 때 내 곰람이 말풍선 (친구 화면에도)
    "night_mode": True,               # 밤에 꾸벅꾸벅 졸기
    "night_start": 0,                 # 밤 모드 시작 시각 (0~23시)
    "night_end": 6,                   # 밤 모드 끝 시각 (0~23시, 시작보다 작으면 다음 날)
    "dizzy_text": "어지러워…",          # 우다다 연타했을 때 말풍선
    "wake_minutes": 10,               # 졸 때 눌러서 깨우면 깨어 있는 시간(분)
    "birthday": "",                   # 내 생일 "MM-DD" (친구에게도 보임)
    "events": True,                   # 명절 이벤트 (모자·장식·눈·인사)
    "gift_boxes": [],                 # 친구가 보낸 명절 선물 상자 (아직 안 연 것)
    "focus_minutes": 25,              # 집중 타이머 길이(분)
    "cheer_text": "화이팅!",           # 친구에게 보내는 응원 문구
    "pet_self_text": "헤헤 💕",         # 내 캐릭터를 쓰다듬을 때 말풍선
    "pet_text": "좋아 💕",             # 친구가 내 캐릭터를 쓰다듬을 때 말풍선 (친구 화면에도)
    "pet_mood": "love",                # 친구가 쓰다듬으면 love=좋아함, angry=화냄
    "friendship": {},                 # 친구 uid -> {"p": 우정 점수, "lv": 레벨}
    "weather": False,                 # 날씨·시각 칸 (캐릭터에 마우스를 올리면 보임, 친구에게도)
    "weather_hover": WEATHER_HOVER_DEFAULT,
    "weather_place": "",              # 날씨 지역 (예: 서울특별시, 수원시)
    "weather_geo": {},                # 찾은 지역 좌표 (다시 안 찾도록)
    "type_bounce": 0.14,              # 키보드 칠 때 도잉도잉 세기 (0 = 끔)
    "autostart": True,
    "show_online": True,              # 친구에게 접속 중으로 보이기
    "share_np": True,                 # 듣고 있는 노래를 캐릭터 위에 (친구에게도)
    "track_usage": True,              # 프로그램 사용 시간 기록 (내 컴퓨터에만)
    "share_typing": True,             # 키보드 칠 때 뵤잉을 친구 화면에도 (오프라인이면 안 보냄)
    "auto_update": True,              # 켤 때·12시간마다 새 버전 확인
    "unread": {},                     # 친구 uid -> 안 읽은 메시지 수
    "emojis": ["😀", "😂", "🥹", "😍", "😭", "😡", "😴", "🤔",
               "👍", "👏", "🙏", "❤️", "🎉", "🐈‍⬛", "🐕", "🐻", "🐰", "🍀"],   # 대화창 이모지 버튼
    "refresh_token": "",
    "uid": "",
    "code": "",
}


# ---------------------------------------------------------------- 공통 유틸

def log(msg):
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        if os.path.exists(LOG_PATH) and os.path.getsize(LOG_PATH) > 200_000:
            os.remove(LOG_PATH)
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(f"[{datetime.datetime.now():%Y-%m-%d %H:%M:%S}] {msg}\n")
    except Exception:
        pass


def resolve_path(p):
    if not p:
        return ""
    return p if os.path.isabs(p) else os.path.join(DATA_DIR, p)


def _read_json_dict(path):
    with open(path, "r", encoding="utf-8") as f:
        d = json.load(f)
    if not isinstance(d, dict):
        raise ValueError("설정 형식이 아님")
    return d


def load_config():
    cfg = copy.deepcopy(DEFAULT_CONFIG)
    data = None
    for path in (CONFIG_PATH, CONFIG_BAK):
        if not os.path.exists(path):
            continue
        try:
            data = _read_json_dict(path)
        except Exception as e:
            data = None
            log(f"설정 파일을 못 읽음 ({os.path.basename(path)}): {e}")
            if path == CONFIG_PATH:              # 깨진 파일은 지우지 않고 따로 남겨 둠
                try:
                    shutil.copyfile(path, os.path.join(DATA_DIR, f"config.broken_{int(time.time())}.json"))
                except OSError:
                    pass
            continue
        if path == CONFIG_BAK:
            log("설정 파일이 깨져 있어서 백업에서 되살렸어요")
        break
    if data:
        cfg.update(data)
    if not (isinstance(data, dict) and "pet_mood" in data) and cfg.get("pet_text") == PET_DEFAULT["angry"]:
        cfg["pet_text"] = PET_DEFAULT["love"]       # 예전 기본(화냄) 문구 → 새 기본(좋아함)
    if cfg.get("pet_mood") not in PET_DEFAULT:
        cfg["pet_mood"] = "love"
    if not isinstance(cfg.get("offsets"), dict):
        cfg["offsets"] = {}
    if cfg.get("size") not in [v for _, v in SIZES]:
        cfg["size"] = 80
    if not isinstance(cfg.get("unread"), dict):
        cfg["unread"] = {}
    if not isinstance(cfg.get("emojis"), list) or not cfg["emojis"]:
        cfg["emojis"] = list(DEFAULT_CONFIG["emojis"])
    added = cfg.get("emojis_added") if isinstance(cfg.get("emojis_added"), list) else []
    for e in ("🐈‍⬛", "🐰", "🍀"):        # 새로 넣은 이모지는 예전 설정에도 한 번만 추가 (지운 건 다시 안 넣음)
        if e not in added:
            added.append(e)
            if e not in cfg["emojis"]:
                cfg["emojis"].append(e)
    cfg["emojis_added"] = added
    if cfg.get("weather_hover") == WEATHER_HOVER_OLD:
        cfg["weather_hover"] = WEATHER_HOVER_DEFAULT
    if not isinstance(cfg.get("friend_prefs"), dict):
        cfg["friend_prefs"] = {}
    if not isinstance(cfg.get("gift_boxes"), list):
        cfg["gift_boxes"] = []
    if cfg.get("chime_count") not in [v for _, v in CHIME_COUNTS]:
        cfg["chime_count"] = 0
    if cfg.get("type_bounce") not in [v for _, v in TYPE_BOUNCES]:
        cfg["type_bounce"] = 0.14
    try:
        cfg["volume"] = min(1.0, max(0.0, float(cfg.get("volume", 0.7))))
    except (TypeError, ValueError):
        cfg["volume"] = 0.7
    cfg.pop("offset_x", None)        # 예전 버전 설정
    return cfg


def _write_text_safely(path, text):
    """디스크에 확실히 쓴 다음 바꿔치기 (컴퓨터가 갑자기 꺼져도 빈 파일이 되지 않게)"""
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


_cfg_saved = {"text": None, "bak": 0.0}


def save_config(cfg):
    try:
        text = json.dumps(cfg, ensure_ascii=False, indent=2)
    except Exception as e:
        log(f"설정 저장 실패: {e}")
        return
    if text == _cfg_saved["text"]:              # 바뀐 게 없으면 다시 쓰지 않음
        return
    try:
        os.makedirs(DATA_DIR, exist_ok=True)
        _write_text_safely(CONFIG_PATH, text)
        _cfg_saved["text"] = text
        now = time.monotonic()
        if now - _cfg_saved["bak"] > 300 or not os.path.exists(CONFIG_BAK):   # 백업은 5분에 한 번
            _write_text_safely(CONFIG_BAK, text)
            _cfg_saved["bak"] = now
    except Exception as e:
        log(f"설정 저장 실패: {e}")


def _history_path(uid):
    return os.path.join(HISTORY_DIR, re.sub(r"[^A-Za-z0-9_-]", "_", uid) + ".json")


def load_history(uid):
    try:
        with open(_history_path(uid), "r", encoding="utf-8") as f:
            h = json.load(f)
        return h if isinstance(h, list) else []
    except Exception:
        return []


def append_history(uid, mine, text, img=None, sticker=False):
    """대화 기록 저장 (친구별 최근 1000개). img 는 CHAT_IMG_DIR 안 파일 이름"""
    try:
        h = load_history(uid)
        item = {"t": time.time(), "me": bool(mine), "text": text}
        if img:
            item["img"] = img
            if sticker:
                item["stk"] = True
        h.append(item)
        os.makedirs(HISTORY_DIR, exist_ok=True)
        tmp = _history_path(uid) + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(h[-1000:], f, ensure_ascii=False)
        os.replace(tmp, _history_path(uid))
    except Exception as e:
        log(f"대화 기록 저장 실패: {e}")


def _has_transparency(img):
    """그림에 투명한 부분이 있는지 (작게 줄여서 빠르게 확인)"""
    if not img.hasAlphaChannel():
        return False
    try:
        small = img.scaled(128, 128, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.FastTransformation)
        a8 = small.convertToFormat(QImage.Format.Format_Alpha8)
        raw = bytes(a8.constBits())[:a8.sizeInBytes()]
        bpl, w = a8.bytesPerLine(), a8.width()
        for y in range(a8.height()):
            if raw[y * bpl:y * bpl + w].strip(b"\xff"):
                return True
        return False
    except Exception:
        return True                       # 확인이 안 되면 투명 배경을 지키는 쪽(PNG)으로


def read_image(path):
    """사진 방향(EXIF)까지 맞춰서 그림 읽기"""
    r = QImageReader(path)
    r.setAutoTransform(True)
    return r.read()


def make_avatar(img, side=AVATAR_SIDE):
    """그림 → 가운데를 정사각형으로 잘라 동그란 프사(PNG 바이트). 실패하면 None"""
    if img is None or img.isNull():
        return None
    n = min(img.width(), img.height())
    sq = img.copy((img.width() - n) // 2, (img.height() - n) // 2, n, n).scaled(
        side, side, Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation)
    out = QImage(side, side, QImage.Format.Format_ARGB32_Premultiplied)
    out.fill(Qt.GlobalColor.transparent)
    p = QPainter(out)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    path = QPainterPath()
    path.addEllipse(QRectF(0, 0, side, side))
    p.setClipPath(path)
    p.drawImage(0, 0, sq)
    p.end()
    ba = QByteArray()
    buf = QBuffer(ba)
    buf.open(QIODevice.OpenModeFlag.WriteOnly)
    out.save(buf, "PNG")
    buf.close()
    return bytes(ba.data()) or None


def default_avatar_path():
    """프사를 안 정한 친구에게 쓰는 기본 프사 (카톡처럼 회색 사람 모양). 한 번 만들어 둠"""
    path = os.path.join(AVATAR_DIR, "_default.png")
    if os.path.isfile(path):
        return path
    side = AVATAR_SIDE
    img = QImage(side, side, QImage.Format.Format_ARGB32_Premultiplied)
    img.fill(Qt.GlobalColor.transparent)
    p = QPainter(img)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    clip = QPainterPath()
    clip.addEllipse(QRectF(0, 0, side, side))
    p.setClipPath(clip)
    p.fillRect(QRectF(0, 0, side, side), QColor("#c9d3de"))
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(QColor("#ffffff"))
    p.drawEllipse(QRectF(side * 0.33, side * 0.2, side * 0.34, side * 0.34))          # 머리
    p.drawEllipse(QRectF(side * 0.16, side * 0.6, side * 0.68, side * 0.62))          # 어깨
    p.end()
    try:
        os.makedirs(AVATAR_DIR, exist_ok=True)
        img.save(path, "PNG")
    except Exception as e:
        log(f"기본 프사 만들기 실패: {e}")
        return ""
    return path if os.path.isfile(path) else ""


def encode_chat_image(img, side):
    """QImage → (파일 내용, base64). 투명하면 PNG 그대로, 크기 제한에 들 때까지 줄임. 실패하면 None"""
    if img is None or img.isNull():
        return None
    img = img.convertToFormat(QImage.Format.Format_ARGB32)
    alpha = _has_transparency(img)
    if not alpha:                         # 투명한 곳이 없으면 흰 배경으로 (JPG 저장용)
        flat = QImage(img.size(), QImage.Format.Format_RGB32)
        flat.fill(QColor("white"))
        p = QPainter(flat)
        p.drawImage(0, 0, img)
        p.end()
        img = flat
    s = side
    while s >= 48:
        sc = img if max(img.width(), img.height()) <= s else img.scaled(
            s, s, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
        tries = (("PNG", -1),) if alpha else (("PNG", -1), ("JPG", 88), ("JPG", 75))
        for fmt, q in tries:
            ba = QByteArray()
            buf = QBuffer(ba)
            buf.open(QIODevice.OpenModeFlag.WriteOnly)
            sc.save(buf, fmt, q)
            buf.close()
            data = bytes(ba.data())
            b64 = base64.b64encode(data).decode("ascii")
            if data and len(b64) <= IMG_B64_MAX:
                return data, b64
        s = int(s * 0.75)
    return None


def save_chat_image(data):
    """받거나 보낸 그림을 대화 그림 폴더에 저장하고 파일 이름을 돌려줌"""
    ext = ".png" if data[:4] == b"\x89PNG" else ".jpg"
    name = hashlib.sha1(data).hexdigest()[:20] + ext
    os.makedirs(CHAT_IMG_DIR, exist_ok=True)
    path = os.path.join(CHAT_IMG_DIR, name)
    if not os.path.exists(path):
        with open(path, "wb") as f:
            f.write(data)
    return name


def load_firebase_config():
    """firebase_config.json 을 데이터 폴더 → 실행 파일 폴더 → exe 내장 순으로 찾음"""
    dirs = [DATA_DIR, APP_DIR]
    if hasattr(sys, "_MEIPASS"):
        dirs.append(sys._MEIPASS)
    for d in dirs:
        p = os.path.join(d, "firebase_config.json")
        if os.path.exists(p):
            try:
                with open(p, "r", encoding="utf-8") as f:
                    fb = json.load(f)
            except Exception as e:
                log(f"firebase_config.json 읽기 실패: {e}")
                continue
            key = str(fb.get("apiKey", "")).strip()
            url = str(fb.get("databaseURL", "")).strip().rstrip("/")
            if key and url:
                return {"apiKey": key, "databaseURL": url}
    return None


# ---------------------------------------------------------------- 소리

def bundled_path(name):
    """exe 안에 들어 있는 기본 파일 (기본 소리, 기본 캐릭터)"""
    base = getattr(sys, "_MEIPASS", None) or APP_DIR
    p = os.path.join(base, "default_assets", name)
    return p if os.path.exists(p) else ""


def _write_wav(path, samples, rate=22050):
    with wave.open(path, "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(rate)
        w.writeframes(b"".join(struct.pack("<h", int(max(-1.0, min(1.0, s)) * 32000)) for s in samples))


def _cuckoo_samples(rate=22050):
    out = []
    for freq, dur in ((740, 0.22), (587, 0.34)):
        n = int(rate * dur)
        for i in range(n):
            t = i / rate
            env = min(1.0, i / (rate * 0.01)) * math.exp(-3.0 * t / dur)
            s = math.sin(2 * math.pi * freq * t) + 0.25 * math.sin(4 * math.pi * freq * t)
            out.append(0.45 * env * s)
        out += [0.0] * int(rate * 0.05)
    return out


def _boing_samples(rate=22050):
    out, phase = [], 0.0
    dur = 0.6
    for i in range(int(rate * dur)):
        t = i / rate
        f = 170 + 330 * (1 - math.exp(-9 * t)) + 70 * math.sin(2 * math.pi * 20 * t) * math.exp(-2.5 * t)
        phase += 2 * math.pi * f / rate
        env = min(1.0, i / (rate * 0.004)) * math.exp(-4.5 * t)
        out.append(0.55 * env * math.sin(phase))
    return out


def _old_default_bytes(gen):
    """예전 버전이 만들던 기본 소리 (바꾸지 않은 사람만 새 기본 소리로 교체하려고 비교)"""
    import io
    buf = io.BytesIO()
    _write_wav(buf, gen())
    return buf.getvalue()


def ensure_default_sounds():
    os.makedirs(ASSET_DIR, exist_ok=True)
    for name, gen in (("cuckoo.wav", _cuckoo_samples), ("boing.wav", _boing_samples)):
        p = os.path.join(ASSET_DIR, name)
        src = bundled_path(name)
        try:
            if not os.path.exists(p):
                if src:
                    shutil.copyfile(src, p)
                else:
                    _write_wav(p, gen())
            elif src:
                with open(p, "rb") as f:
                    if f.read() == _old_default_bytes(gen):   # 예전 기본 소리 그대로면 새 기본 소리로
                        shutil.copyfile(src, p)
        except Exception as e:
            log(f"기본 소리 준비 실패({name}): {e}")


_players = {}      # (경로, 수정 시각) -> (종류, 재생기, 출력)
APP_LOCK = {"lk": None}            # 중복 실행 방지 잠금 (업데이트할 때 새 곰람이에게 넘겨줌)


def _play_fallback(p):
    try:
        if sys.platform == "win32":
            import winsound
            winsound.PlaySound(p, winsound.SND_FILENAME | winsound.SND_ASYNC | winsound.SND_NODEFAULT)
        elif sys.platform == "darwin":
            subprocess.Popen(["afplay", p], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        else:
            for player in ("paplay", "aplay"):
                if shutil.which(player):
                    subprocess.Popen([player, p], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    return
            QApplication.beep()
    except Exception as e:
        log(f"소리 재생 실패: {e}")


def _player_for(p):
    """소리마다 따로 재생기를 둬서 뻐꾸기와 뵤잉이 겹쳐도 서로 끊지 않음"""
    try:
        key = (p, os.path.getmtime(p))
    except OSError:
        return None
    pl = _players.get(key)
    if pl is None:
        if p.lower().endswith(".wav") and QSoundEffect is not None:
            e = QSoundEffect()
            e.setSource(QUrl.fromLocalFile(p))
            pl = ("fx", e, None)
        elif QMediaPlayer is not None:
            player, out = QMediaPlayer(), QAudioOutput()
            player.setAudioOutput(out)
            player.setSource(QUrl.fromLocalFile(p))
            pl = ("mp", player, out)
        else:
            pl = ("fallback", None, None)
        _players[key] = pl
    return pl


def preload_sound(path):
    p = resolve_path(path)
    if p and os.path.exists(p):
        _player_for(p)


def sound_duration_ms(path):
    """소리 길이 (모르면 0)"""
    p = resolve_path(path)
    if not p or not os.path.exists(p):
        return 0
    if p.lower().endswith(".wav"):
        try:
            with wave.open(p) as w:
                return int(w.getnframes() * 1000 / max(1, w.getframerate()))
        except Exception:
            return 0
    pl = _player_for(p)
    if pl and pl[0] == "mp":
        d = pl[1].duration()
        return int(d) if d > 0 else 2000
    return 0


def _sync_audio_device(kind, obj, out):
    """재생기는 만들 때의 스피커에 묶여 있음. 컴퓨터 켜자마자 실행됐거나 이어폰·스피커가 바뀌었으면
    지금 기본 스피커로 다시 연결 (안 하면 소리가 안 남)"""
    if QMediaDevices is None or obj is None:
        return
    try:
        dev = QMediaDevices.defaultAudioOutput()
        if dev.isNull():
            return
        if kind == "fx" and obj.audioDevice() != dev:
            obj.setAudioDevice(dev)
        elif kind == "mp" and out is not None and out.device() != dev:
            out.setDevice(dev)
    except Exception as e:
        log(f"스피커 다시 연결 실패: {e}")


_sound_errs = set()


def play_sound(path, volume=0.7):
    p = resolve_path(path)
    if not p or not os.path.exists(p):
        QApplication.beep()
        return
    kind, obj, out = _player_for(p) or ("fallback", None, None)
    _sync_audio_device(kind, obj, out)
    if kind == "fx" and obj.status() != QSoundEffect.Status.Error:
        obj.setVolume(volume)
        obj.play()
    elif kind == "mp" and obj.error() == QMediaPlayer.Error.NoError:
        out.setVolume(volume)
        obj.setPosition(0)
        obj.play()
    else:
        if kind != "fallback" and p not in _sound_errs:     # 한 파일당 한 번만 기록
            _sound_errs.add(p)
            log(f"소리 재생기 오류 → 대체 방식으로 재생: {os.path.basename(p)}")
        _play_fallback(p)


def stop_sound(path):
    p = resolve_path(path)
    for (pp, _), (kind, obj, _o) in list(_players.items()):
        if pp == p and obj is not None:
            obj.stop()
    if sys.platform == "win32":
        try:
            import winsound
            winsound.PlaySound(None, 0)
        except Exception:
            pass


# ---------------------------------------------------------------- 자동 실행

def autostart_command():
    if getattr(sys, "frozen", False):
        return [sys.executable]
    exe = sys.executable
    if sys.platform == "win32":
        cand = os.path.join(os.path.dirname(exe), "pythonw.exe")
        if os.path.exists(cand):
            exe = cand
    return [exe, os.path.abspath(__file__)]


def autostart_id():
    """폴더마다 다른 이름으로 등록 → 곰람이를 여러 폴더에 두면 모두 자동 실행됨"""
    folder = os.path.normcase(os.path.abspath(APP_DIR))
    return f"{APP_ID}_{hashlib.md5(folder.encode('utf-8')).hexdigest()[:8]}"


def _homes_path():
    return os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), APP_ID, "homes.json")


def remember_home():
    """이 곰람이 exe 위치를 기록 → 새로 받은 파일이 예전 설정을 찾을 수 있게"""
    if not (getattr(sys, "frozen", False) and sys.platform == "win32"):
        return
    try:
        p = _homes_path()
        try:
            with open(p, "r", encoding="utf-8") as f:
                homes = [h for h in json.load(f) if isinstance(h, str)]
        except Exception:
            homes = []
        me = os.path.abspath(sys.executable)
        homes = [me] + [h for h in homes if os.path.normcase(h) != os.path.normcase(me)]
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8") as f:
            json.dump(homes[:20], f, ensure_ascii=False)
    except Exception as e:
        log(f"위치 기록 실패: {e}")


def find_installs():
    """설정(config.json)이 있는 다른 곰람이 exe 목록 (자동 실행 등록 + 위치 기록에서 찾음)"""
    found = []
    try:
        with open(_homes_path(), "r", encoding="utf-8") as f:
            found += [h for h in json.load(f) if isinstance(h, str)]
    except Exception:
        pass
    try:
        import winreg
        key = winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Run")
        try:
            i = 0
            while True:
                try:
                    name, val, _ = winreg.EnumValue(key, i)
                except OSError:
                    break
                i += 1
                if str(name).startswith(APP_ID) and isinstance(val, str):
                    m = re.match(r'\s*"([^"]+)"', val)
                    found.append(m.group(1) if m else val.strip())
        finally:
            winreg.CloseKey(key)
    except Exception:
        pass
    here = os.path.normcase(os.path.abspath(APP_DIR))
    out, seen = [], set()
    for exe in found:
        exe = os.path.abspath(exe)
        d = os.path.dirname(exe)
        k = os.path.normcase(exe)
        if k in seen or os.path.normcase(d) == here or not exe.lower().endswith(".exe"):
            continue
        seen.add(k)
        if os.path.isfile(exe) and os.path.isfile(os.path.join(d, "config.json")):
            out.append(exe)
    out.sort(key=lambda e: os.path.getmtime(os.path.join(os.path.dirname(e), "config.json")), reverse=True)
    return out


_EMOJI_CACHE = {}
_EMOJI_FONT = []           # [ImageFont] 또는 [None] (못 찾으면)


def _emoji_font():
    """Windows 컬러 이모지 글꼴(Segoe UI Emoji)을 Pillow로 열기"""
    if not _EMOJI_FONT:
        font = None
        try:
            from PIL import ImageFont
            cands = [os.path.join(os.environ.get("WINDIR", r"C:\Windows"), "Fonts", "seguiemj.ttf"),
                     "/System/Library/Fonts/Apple Color Emoji.ttc",
                     "/usr/share/fonts/truetype/noto/NotoColorEmoji.ttf"]
            for fp in cands:
                if not os.path.exists(fp):
                    continue
                for size in (96, 109, 160):          # 글꼴마다 쓸 수 있는 크기가 달라서 차례로 시도
                    try:
                        font = ImageFont.truetype(fp, size)
                        break
                    except Exception:
                        continue
                if font:
                    break
        except Exception as e:
            log(f"이모지 글꼴 열기 실패: {e}")
        _EMOJI_FONT.append(font)
    return _EMOJI_FONT[0]


def _emoji_image(text, font):
    from PIL import Image, ImageDraw
    d = ImageDraw.Draw(Image.new("RGBA", (1, 1)))
    bb = d.textbbox((0, 0), text, font=font, embedded_color=True)
    w, h = bb[2] - bb[0], bb[3] - bb[1]
    if w <= 0 or h <= 0:
        return None
    img = Image.new("RGBA", (w + 4, h + 4), (0, 0, 0, 0))
    ImageDraw.Draw(img).text((2 - bb[0], 2 - bb[1]), text, font=font, embedded_color=True)
    box = img.getbbox()                     # 빈 가장자리는 잘라냄 (이모지가 작아 보이지 않게)
    if box and (box[2] - box[0], box[3] - box[1]) != img.size:
        img = img.crop((max(0, box[0] - 2), max(0, box[1] - 2), min(img.width, box[2] + 2), min(img.height, box[3] + 2)))
    return img


_NOTDEF = []               # 글꼴에 없는 글자를 그렸을 때 나오는 네모 그림
_RAQM = []


def _pil_has_raqm():
    if not _RAQM:
        try:
            from PIL import features
            _RAQM.append(bool(features.check("raqm")))
        except Exception:
            _RAQM.append(False)
    return _RAQM[0]


def _qt_emoji_pixmap(text, px=96):
    """여러 글자를 이어 붙인 이모지(🐈‍⬛ 같은)는 Windows 글꼴 엔진으로 그려야 한 개로 합쳐짐"""
    f = QFont()
    f.setFamilies(["Segoe UI Emoji", "Apple Color Emoji", "Noto Color Emoji"])
    f.setPixelSize(px)
    fm = QFontMetrics(f)
    w = max(1, fm.horizontalAdvance(text)) + 8
    h = fm.height() + 8
    img = QImage(w, h, QImage.Format.Format_ARGB32_Premultiplied)
    img.fill(Qt.GlobalColor.transparent)
    p = QPainter(img)
    p.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.TextAntialiasing)
    p.setFont(f)
    p.drawText(4, 4 + fm.ascent(), text)
    p.end()
    pm = QPixmap.fromImage(img)
    return None if pm.isNull() else pm


def fit_rect(pm, r):
    """그림 비율을 지키면서 r 칸 가운데에 맞춘 자리 (이모지가 찌그러지지 않게)"""
    w, h = max(1, pm.width()), max(1, pm.height())
    k = min(r.width() / w, r.height() / h)
    return QRectF(r.center().x() - w * k / 2, r.center().y() - h * k / 2, w * k, h * k)


def emoji_pixmap(text):
    """이모지를 컬러 그림으로 (Qt 글자 그리기에서 네모로 나오는 문제를 피함). 글꼴에 없거나 실패하면 None"""
    if text in _EMOJI_CACHE:
        return _EMOJI_CACHE[text]
    pm = None
    font = _emoji_font()
    if "\u200d" in text and not _pil_has_raqm():      # 이어 붙인 이모지는 Qt로
        try:
            pm = _qt_emoji_pixmap(text)
        except Exception as e:
            log(f"이모지 그리기 실패(Qt): {e}")
            pm = None
        if pm is not None:
            _EMOJI_CACHE[text] = pm
            return pm
    if font is not None:
        try:
            if not _NOTDEF:
                nd = _emoji_image("\U0010FFFD", font)
                _NOTDEF.append((nd.size, nd.tobytes()) if nd is not None else None)
            ptxt = text                     # ⚙️ 처럼 뒤에 붙는 모양 지정 글자(FE0F)는 Pillow가 빈 칸으로 그려서 빼고 그림
            if "\u200d" not in text and len(text.replace("\ufe0f", "").replace("\ufe0e", "")) == 1:
                ptxt = text.replace("\ufe0f", "").replace("\ufe0e", "")
            img = _emoji_image(ptxt, font)
            if img is not None and _NOTDEF[0] is not None and (img.size, img.tobytes()) == _NOTDEF[0]:
                img = None                      # 글꼴에 없는 이모지
            if img is not None:
                if img.getbbox():
                    buf = io.BytesIO()
                    img.save(buf, "PNG")
                    pm = QPixmap()
                    if not pm.loadFromData(buf.getvalue()):
                        pm = None
        except Exception as e:
            log(f"이모지 그리기 실패: {e}")
            pm = None
    _EMOJI_CACHE[text] = pm
    return pm


# ---- 이모지 고르기 창 (Windows 이모지 패널로 넣으면 일부 이모지가 빠지는 문제를 피함)
EMOJI_FAVORITES = ("❤️ 🧡 💛 💚 💙 💜 🖤 🤍 🤎 🩷 🩵 🩶 💕 💖 💗 💓 💞 💘 ✨ ⭐ 🌟 💫 🎉 🎶 👍 👏 🙏 😊 😂 🥰 😍 😘 😭 🥺 😎 😴 "
                   "🐈 🐈‍⬛ 🐕 🐶 🐱 🐻 🐻‍❄️ 🐰 🐹 🐥 🐧 🐾 🌸 🌷 🍀 🌈 ☕ 🍚 🍓 🍰 🔥 ❤️‍🔥 ❤️‍🩹 💤 🫶 🦴").split()
EMOJI_GROUPS = (
    ("표정·사람", ((0x1F600, 0x1F64F), (0x1F910, 0x1F92F), (0x1F970, 0x1F97F), (0x1F9D0, 0x1F9DF),
                (0x1F440, 0x1F487), (0x1F90C, 0x1F90F), (0x1F930, 0x1F94F), (0x1FAE0, 0x1FAFF), (0x1F9B0, 0x1F9BF))),
    ("동물·자연", ((0x1F400, 0x1F43F), (0x1F980, 0x1F9AF), (0x1F330, 0x1F343), (0x1FAB0, 0x1FABF),
                (0x1F300, 0x1F32F), (0x1FA90, 0x1FAAF))),
    ("음식", ((0x1F344, 0x1F37F), (0x1F950, 0x1F96F), (0x1F9C0, 0x1F9CF), (0x1FAD0, 0x1FADF))),
    ("활동·물건", ((0x1F380, 0x1F3FA), (0x1F4A0, 0x1F4FF), (0x1F500, 0x1F5FF), (0x1F680, 0x1F6FF),
                (0x1FA70, 0x1FA8F), (0x1F3FC, 0x1F3FF))),
    ("하트·기호", ((0x1F488, 0x1F49F), (0x2600, 0x27BF), (0x2B00, 0x2BFF), (0x2300, 0x23FF))),
)
_EMOJI_LIST = []


def emoji_catalog():
    """[(분류 이름, [이모지…])] — 분류마다 유니코드 이모지 전부 (글꼴에 없는 건 그릴 때 숨김)"""
    if _EMOJI_LIST:
        return _EMOJI_LIST
    _EMOJI_LIST.append(("자주 쓰는", list(EMOJI_FAVORITES)))
    for name, ranges in EMOJI_GROUPS:
        items = []
        for a, b in ranges:
            for cp in range(a, b + 1):
                if 0x1F3FB <= cp <= 0x1F3FF:      # 피부색 조각은 빼기
                    continue
                ch = chr(cp)
                if unicodedata.category(ch) != "So" or not unicodedata.name(ch, ""):
                    continue
                items.append(ch + "\ufe0f" if cp < 0x10000 else ch)
        _EMOJI_LIST.append((name, items))
    return _EMOJI_LIST


class EmojiPicker(QWidget):
    """이모지를 그림으로 보여주고, 누르면 picked 신호로 알려줌"""
    picked = Signal(str)

    def __init__(self, parent=None, title="이모지 고르기"):
        super().__init__(parent, Qt.WindowType.Window)
        self.setWindowTitle(title)
        self.resize(420, 380)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(8, 8, 8, 8)
        lay.addWidget(_hint("누르면 바로 들어가요. 여러 개 골라도 돼요."))
        self.tabs = QTabWidget()
        lay.addWidget(self.tabs, 1)
        self.lists = []
        self.pending = []
        for name, items in emoji_catalog():
            lw = QListWidget()
            lw.setViewMode(QListWidget.ViewMode.IconMode)
            lw.setIconSize(QSize(28, 28))
            lw.setGridSize(QSize(38, 38))
            lw.setResizeMode(QListWidget.ResizeMode.Adjust)
            lw.setMovement(QListWidget.Movement.Static)
            lw.setUniformItemSizes(True)
            lw.itemClicked.connect(lambda it: self.picked.emit(it.data(Qt.ItemDataRole.UserRole)))
            for e in items:
                it = QListWidgetItem()
                it.setData(Qt.ItemDataRole.UserRole, e)
                it.setToolTip(" ".join(unicodedata.name(c, "").lower() for c in e if unicodedata.name(c, "")))
                it.setSizeHint(QSize(36, 36))
                lw.addItem(it)
            self.tabs.addTab(lw, name)
            self.lists.append(lw)
        self.timer = QTimer(self)
        self.timer.setInterval(10)
        self.timer.timeout.connect(self._fill)
        self.tabs.currentChanged.connect(lambda *_: self.timer.start())
        self.timer.start()

    def _fill(self):
        """그림은 조금씩 나눠서 그림 (지금 보이는 분류부터)"""
        order = [self.tabs.currentIndex()] + [i for i in range(len(self.lists)) if i != self.tabs.currentIndex()]
        done = 0
        for i in order:
            lw = self.lists[i]
            for row in range(lw.count()):
                it = lw.item(row)
                if it.data(Qt.ItemDataRole.UserRole + 1):
                    continue
                it.setData(Qt.ItemDataRole.UserRole + 1, True)
                pm = emoji_pixmap(it.data(Qt.ItemDataRole.UserRole))
                if pm is None:
                    it.setHidden(True)            # 이 컴퓨터 글꼴에 없는 이모지
                else:
                    it.setIcon(QIcon(pm))
                done += 1
                if done >= 25:
                    return
        self.timer.stop()


def emoji_row_pixmap(items, px=22):
    """이모지 여러 개를 한 줄 그림으로 (설정 미리보기)"""
    pms = [emoji_pixmap(t) for t in items[:12]]
    pms = [p.scaledToHeight(px, Qt.TransformationMode.SmoothTransformation) for p in pms if p is not None]
    if not pms:
        return None
    w = sum(p.width() for p in pms) + 4 * (len(pms) - 1)
    out = QPixmap(max(1, w), px)
    out.fill(Qt.GlobalColor.transparent)
    pa = QPainter(out)
    x = 0
    for p in pms:
        pa.drawPixmap(x, 0, p)
        x += p.width() + 4
    pa.end()
    return out


def _preset_folder(name):
    safe = re.sub(r'[\\/:*?"<>|]', "_", name).strip(" .") or "캐릭터"
    return os.path.join(PRESET_DIR, safe)


def list_presets():
    try:
        names = []
        for d in sorted(os.listdir(PRESET_DIR)):
            p = os.path.join(PRESET_DIR, d, "preset.json")
            if os.path.isfile(p):
                try:
                    with open(p, "r", encoding="utf-8") as f:
                        names.append((json.load(f).get("name") or d, d))
                except Exception:
                    continue
        return names
    except OSError:
        return []


def save_preset(cfg, name):
    """지금 그림·소리·알림 설정을 이름 붙여 저장 (파일도 같이 복사)"""
    folder = _preset_folder(name)
    tmp = folder + ".tmp"
    shutil.rmtree(tmp, ignore_errors=True)
    os.makedirs(tmp, exist_ok=True)
    data = {"name": name, "files": {}, "values": {k: cfg.get(k) for k in PRESET_VALUE_KEYS}}
    for k in PRESET_FILE_KEYS:
        src = resolve_path(cfg.get(k))
        if src and os.path.isfile(src):
            fn = k + os.path.splitext(src)[1].lower()
            shutil.copyfile(src, os.path.join(tmp, fn))
            data["files"][k] = fn
        else:
            data["files"][k] = ""
    with open(os.path.join(tmp, "preset.json"), "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
    shutil.rmtree(folder, ignore_errors=True)
    os.replace(tmp, folder)


def load_preset_into(cfg, folder_name):
    """저장한 캐릭터를 지금 설정으로 (파일은 assets 폴더로 복사)"""
    folder = os.path.join(PRESET_DIR, folder_name)
    with open(os.path.join(folder, "preset.json"), "r", encoding="utf-8") as f:
        data = json.load(f)
    os.makedirs(ASSET_DIR, exist_ok=True)
    stamp = int(time.time())
    for k in PRESET_FILE_KEYS:
        fn = (data.get("files") or {}).get(k) or ""
        src = os.path.join(folder, fn) if fn else ""
        if not src or not os.path.isfile(src):
            cfg[k] = DEFAULT_CONFIG.get(k, "")
            continue
        ext = os.path.splitext(fn)[1].lower()
        if k == "image":
            name = "my_character.gif" if ext == ".gif" else "my_character" + ext
        else:
            name = f"preset_{k}_{stamp}{ext}"
        shutil.copyfile(src, os.path.join(ASSET_DIR, name))
        cfg[k] = f"assets/{name}"
    for k, v in (data.get("values") or {}).items():
        if k in PRESET_VALUE_KEYS and v is not None:
            cfg[k] = v
    return data.get("name") or folder_name


def fresh_env():
    """새 곰람이 exe를 켤 때 쓸 환경 변수. 지금 곰람이의 임시 폴더 정보를 물려주면
    새 곰람이가 그 폴더를 같이 쓰다가, 지금 곰람이가 꺼질 때 폴더가 지워져서 고장 남"""
    env = {k: v for k, v in os.environ.items()
           if not (k.upper().startswith("_MEI") or k.upper().startswith("_PYI"))}
    env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
    return env


def adopt_existing_install():
    """새로 받은 exe를 처음 켰을 때: 예전 곰람이를 찾으면 그 자리에 새 exe를 넣고 설정 그대로 실행.
    True 를 돌려주면 지금 실행은 여기서 끝냄"""
    if not (getattr(sys, "frozen", False) and sys.platform == "win32") or "--updated" in sys.argv:
        return False
    if os.path.exists(CONFIG_PATH):            # 이 폴더에 이미 설정이 있으면 그대로 사용
        return False
    cands = find_installs()
    if not cands:
        return False
    new_one = "새 곰람이로 따로 시작 (설정 없이)"
    if len(cands) == 1:
        r = QMessageBox.question(None, APP_NAME,
                                 f"쓰던 곰람이를 찾았어요.\n{os.path.dirname(cands[0])}\n\n"
                                 "설정·친구·대화 기록을 그대로 두고 이 새 파일로 바꿀까요?\n"
                                 "(아니요를 누르면 새 곰람이로 따로 시작해요)")
        if r != QMessageBox.StandardButton.Yes:
            return False
        target = cands[0]
    else:
        items = [os.path.dirname(c) for c in cands] + [new_one]
        item, ok = QInputDialog.getItem(None, APP_NAME, "어느 곰람이를 이 새 파일로 바꿀까요?\n(설정·친구·대화 기록은 그대로예요)",
                                        items, 0, False)
        if not ok or item == new_one:
            return False
        target = cands[items.index(item)]
    tdir = os.path.dirname(target)
    lk = QLockFile(os.path.join(tdir, "gomrami.lock"))
    lk.setStaleLockTime(0)
    if not lk.tryLock(300):
        QMessageBox.information(None, APP_NAME, "쓰던 곰람이가 아직 켜져 있어요.\n"
                                "곰람이를 우클릭 → 종료한 다음, 이 파일을 다시 실행해 주세요.")
        return True
    lk.unlock()
    try:
        tmp = os.path.join(tdir, f".{APP_ID}_new.exe")
        shutil.copyfile(sys.executable, tmp)
        os.replace(tmp, target)
    except OSError as e:
        QMessageBox.warning(None, APP_NAME, f"파일을 바꾸지 못했어요.\n{e}")
        return True
    flags = 0x00000008 | 0x00000200            # DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP
    try:
        subprocess.Popen([target, "--updated"], creationflags=flags | 0x01000000, close_fds=True, cwd=tdir,
                         env=fresh_env())
    except OSError:
        try:
            subprocess.Popen(["explorer.exe", target], close_fds=True, cwd=tdir, env=fresh_env())
        except OSError:
            subprocess.Popen([target, "--updated"], creationflags=flags, close_fds=True, cwd=tdir, env=fresh_env())
    return True


def set_autostart(enable):
    try:
        if sys.platform == "win32":
            import winreg
            key = winreg.OpenKey(winreg.HKEY_CURRENT_USER,
                                 r"Software\Microsoft\Windows\CurrentVersion\Run", 0,
                                 winreg.KEY_SET_VALUE | winreg.KEY_QUERY_VALUE)
            try:
                cmd = " ".join(f'"{c}"' for c in autostart_command())
                # 예전 버전이 하나의 이름으로 등록해 둔 것이 이 곰람이를 가리키면 정리
                try:
                    old, _ = winreg.QueryValueEx(key, APP_ID)
                    if os.path.normcase(old) == os.path.normcase(cmd):
                        winreg.DeleteValue(key, APP_ID)
                except FileNotFoundError:
                    pass
                if enable:
                    winreg.SetValueEx(key, autostart_id(), 0, winreg.REG_SZ, cmd)
                else:
                    try:
                        winreg.DeleteValue(key, autostart_id())
                    except FileNotFoundError:
                        pass
            finally:
                winreg.CloseKey(key)
            return True
        if sys.platform == "darwin":
            import plistlib
            label = f"com.{autostart_id().lower()}.widget"
            path = os.path.expanduser(f"~/Library/LaunchAgents/{label}.plist")
            old = os.path.expanduser(f"~/Library/LaunchAgents/com.{APP_ID.lower()}.widget.plist")
            try:
                if os.path.exists(old):
                    with open(old, "rb") as f:
                        if plistlib.load(f).get("ProgramArguments") == autostart_command():
                            os.remove(old)
            except Exception:
                pass
            if enable:
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "wb") as f:
                    plistlib.dump({
                        "Label": label,
                        "ProgramArguments": autostart_command(),
                        "RunAtLoad": True,
                        "WorkingDirectory": APP_DIR,
                    }, f)
            elif os.path.exists(path):
                os.remove(path)
            return True
    except Exception as e:
        log(f"자동 실행 설정 실패: {e}")
    return False


def mac_hide_dock_icon():
    """macOS: 독(Dock)에 아이콘이 뜨지 않게 함"""
    try:
        import ctypes
        import ctypes.util
        objc = ctypes.cdll.LoadLibrary(ctypes.util.find_library("objc"))
        objc.objc_getClass.restype = ctypes.c_void_p
        objc.objc_getClass.argtypes = [ctypes.c_char_p]
        objc.sel_registerName.restype = ctypes.c_void_p
        objc.sel_registerName.argtypes = [ctypes.c_char_p]
        addr = ctypes.cast(objc.objc_msgSend, ctypes.c_void_p).value
        get = ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p)(addr)
        setp = ctypes.CFUNCTYPE(ctypes.c_bool, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_long)(addr)
        app = get(objc.objc_getClass(b"NSApplication"), objc.sel_registerName(b"sharedApplication"))
        setp(app, objc.sel_registerName(b"setActivationPolicy:"), 1)  # Accessory
    except Exception as e:
        log(f"독 아이콘 숨기기 실패: {e}")


# ---------------------------------------------------------------- Windows 작업 표시줄 / 전체 화면 감지

# ---------------------------------------------------------------- 지금 듣는 노래 · 사용 시간

NP_MAX = 60                       # 지금 듣는 노래 글자 수
NP_SHOW = 24                      # 캐릭터 위에 보일 때 글자 수
USAGE_PATH = os.path.join(DATA_DIR, "usage.json")
USAGE_STEP = 5                    # 사용 시간 확인 간격 (초)
USAGE_IDLE_S = 300                # 이만큼 아무것도 안 누르면 자리 비움으로 보고 안 셈 (전체 화면은 셈)
USAGE_KEEP_DAYS = 62
_WINRT = {"ok": None}


def _np_gsmtc():
    """Windows 미디어 정보(재생 중인 곡). 쓸 수 없으면 None"""
    if _WINRT["ok"] is False:
        return None
    try:
        import asyncio
        from winrt.windows.media.control import GlobalSystemMediaTransportControlsSessionManager as _MM
    except Exception as e:
        _WINRT["ok"] = False
        log(f"미디어 정보 기능이 없어서 창 제목으로 대신 찾음: {e}")
        return None

    async def go():
        mgr = await _MM.request_async()
        for ses in list(mgr.get_sessions()):
            info = ses.get_playback_info()
            if info is None or int(info.playback_status) != 4:     # 4 = 재생 중
                continue
            props = await ses.try_get_media_properties_async()
            t = (props.title or "").strip()
            a = (props.artist or "").strip()
            if t:
                return f"{t} - {a}" if a and a not in t else t
        return ""
    try:
        r = asyncio.run(go())
        _WINRT["ok"] = True
        return r
    except Exception as e:
        if _WINRT["ok"] is None:
            log(f"미디어 정보 읽기 실패: {e}")
        return None


def _np_titles():
    """창 제목으로 찾기 (유튜브·유튜브 뮤직·스포티파이)"""
    for h, t in Win32.top_windows():
        t = re.sub(r"^\(\d+\)\s*", "", t).strip()
        m = re.match(r"^(.+?) - YouTube( Music)?(\s|$)", t)
        if m and m.group(1).strip() not in ("YouTube", "YouTube Music"):
            return m.group(1).strip()
        if t and not t.startswith("Spotify") and os.path.basename(Win32.exe_of_hwnd(h)).lower() == "spotify.exe":
            return t
    return ""


def read_now_playing():
    if sys.platform != "win32":
        return ""
    r = _np_gsmtc()
    if r is None:
        r = _np_titles() if Win32.ok else ""
    return " ".join(str(r or "").split())[:NP_MAX]


def load_usage():
    u = {"days": {}, "names": {}}
    try:
        d = _read_json_dict(USAGE_PATH)
        if isinstance(d.get("days"), dict):
            u["days"] = {k: {a: float(b) for a, b in v.items() if isinstance(b, (int, float))}
                         for k, v in d["days"].items() if isinstance(v, dict) and re.fullmatch(r"\d{4}-\d\d-\d\d", k)}
        if isinstance(d.get("names"), dict):
            u["names"] = {k: str(v)[:60] for k, v in d["names"].items() if isinstance(v, str)}
    except Exception:
        pass
    return u


def save_usage(u):
    try:
        cut = (datetime.date.today() - datetime.timedelta(days=USAGE_KEEP_DAYS)).isoformat()
        for k in [k for k in u["days"] if k < cut]:
            del u["days"][k]
        os.makedirs(DATA_DIR, exist_ok=True)
        _write_text_safely(USAGE_PATH, json.dumps(u, ensure_ascii=False))
    except Exception as e:
        log(f"사용 시간 저장 실패: {e}")


def fmt_dur(sec):
    m = int(sec // 60)
    h, m = divmod(m, 60)
    if h:
        return f"{h}시간 {m}분"
    return f"{m}분" if m else "1분 미만"


class Win32:
    """Windows 전용 기능. 다른 OS나 실패 시에는 None/False 를 돌려줌."""
    ok = False

    @classmethod
    def init(cls):
        if sys.platform != "win32" or cls.ok:
            return
        try:
            import ctypes
            from ctypes import wintypes
            cls.ct, cls.wt = ctypes, wintypes
            u, s = ctypes.windll.user32, ctypes.windll.shell32

            class APPBARDATA(ctypes.Structure):
                _fields_ = [("cbSize", wintypes.DWORD), ("hWnd", wintypes.HWND),
                            ("uCallbackMessage", wintypes.UINT), ("uEdge", wintypes.UINT),
                            ("rc", wintypes.RECT), ("lParam", wintypes.LPARAM)]

            class MONITORINFO(ctypes.Structure):
                _fields_ = [("cbSize", wintypes.DWORD), ("rcMonitor", wintypes.RECT),
                            ("rcWork", wintypes.RECT), ("dwFlags", wintypes.DWORD)]

            cls.APPBARDATA, cls.MONITORINFO = APPBARDATA, MONITORINFO
            u.FindWindowW.restype = wintypes.HWND
            u.FindWindowW.argtypes = [wintypes.LPCWSTR, wintypes.LPCWSTR]
            u.FindWindowExW.restype = wintypes.HWND
            u.FindWindowExW.argtypes = [wintypes.HWND, wintypes.HWND, wintypes.LPCWSTR, wintypes.LPCWSTR]
            u.GetWindowRect.restype = wintypes.BOOL
            u.GetWindowRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
            u.GetForegroundWindow.restype = wintypes.HWND
            u.GetForegroundWindow.argtypes = []
            u.GetClassNameW.restype = ctypes.c_int
            u.GetClassNameW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
            u.IsWindowVisible.restype = wintypes.BOOL
            u.IsWindowVisible.argtypes = [wintypes.HWND]
            u.MonitorFromWindow.restype = wintypes.HMONITOR
            u.MonitorFromWindow.argtypes = [wintypes.HWND, wintypes.DWORD]
            u.GetMonitorInfoW.restype = wintypes.BOOL
            u.GetMonitorInfoW.argtypes = [wintypes.HMONITOR, ctypes.POINTER(MONITORINFO)]
            s.SHAppBarMessage.restype = ctypes.c_size_t
            s.SHAppBarMessage.argtypes = [wintypes.DWORD, ctypes.POINTER(APPBARDATA)]
            cls.user32, cls.shell32 = u, s
            cls.ok = True
        except Exception as e:
            log(f"Windows 기능 초기화 실패: {e}")
            return

        try:                                            # 사용 시간·노래 찾기용
            import ctypes
            from ctypes import wintypes
            u, k = cls.user32, ctypes.windll.kernel32

            class LASTINPUTINFO(ctypes.Structure):
                _fields_ = [("cbSize", wintypes.UINT), ("dwTime", wintypes.DWORD)]
            cls.LASTINPUTINFO = LASTINPUTINFO
            cls.WNDENUMPROC = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
            u.GetWindowThreadProcessId.restype = wintypes.DWORD
            u.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
            u.GetWindowTextLengthW.restype = ctypes.c_int
            u.GetWindowTextLengthW.argtypes = [wintypes.HWND]
            u.GetWindowTextW.restype = ctypes.c_int
            u.GetWindowTextW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
            u.EnumWindows.restype = wintypes.BOOL
            u.EnumWindows.argtypes = [cls.WNDENUMPROC, wintypes.LPARAM]
            u.GetLastInputInfo.restype = wintypes.BOOL
            u.GetLastInputInfo.argtypes = [ctypes.POINTER(LASTINPUTINFO)]
            k.OpenProcess.restype = wintypes.HANDLE
            k.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
            k.CloseHandle.restype = wintypes.BOOL
            k.CloseHandle.argtypes = [wintypes.HANDLE]
            k.QueryFullProcessImageNameW.restype = wintypes.BOOL
            k.QueryFullProcessImageNameW.argtypes = [wintypes.HANDLE, wintypes.DWORD, wintypes.LPWSTR,
                                                     ctypes.POINTER(wintypes.DWORD)]
            k.GetTickCount.restype = wintypes.DWORD
            k.GetTickCount.argtypes = []
            cls.kernel32 = k
            cls.proc_ok = True
        except Exception as e:
            log(f"사용 시간 기능 초기화 실패: {e}")

    proc_ok = False

    @classmethod
    def idle_seconds(cls):
        """마지막으로 키보드·마우스를 쓴 뒤 지난 시간"""
        if not cls.proc_ok:
            return 0.0
        try:
            li = cls.LASTINPUTINFO()
            li.cbSize = cls.ct.sizeof(li)
            if not cls.user32.GetLastInputInfo(cls.ct.byref(li)):
                return 0.0
            return ((cls.kernel32.GetTickCount() - li.dwTime) & 0xFFFFFFFF) / 1000.0
        except Exception:
            return 0.0

    @classmethod
    def exe_of_hwnd(cls, hwnd):
        if not cls.proc_ok or not hwnd:
            return ""
        try:
            ct, wt = cls.ct, cls.wt
            pid = wt.DWORD()
            cls.user32.GetWindowThreadProcessId(hwnd, ct.byref(pid))
            h = cls.kernel32.OpenProcess(0x1000, False, pid.value)      # 정보 읽기만
            if not h:
                return ""
            try:
                buf = ct.create_unicode_buffer(1024)
                n = wt.DWORD(1024)
                if cls.kernel32.QueryFullProcessImageNameW(h, 0, buf, ct.byref(n)):
                    return buf.value
            finally:
                cls.kernel32.CloseHandle(h)
        except Exception:
            pass
        return ""

    @classmethod
    def foreground_exe(cls):
        if not cls.proc_ok:
            return ""
        return cls.exe_of_hwnd(cls.user32.GetForegroundWindow())

    @classmethod
    def top_windows(cls):
        """보이는 창들의 (창, 제목)"""
        if not cls.proc_ok:
            return []
        ct, u = cls.ct, cls.user32
        out = []

        def cb(h, _l):
            try:
                if u.IsWindowVisible(h):
                    n = u.GetWindowTextLengthW(h)
                    if 0 < n < 1000:
                        buf = ct.create_unicode_buffer(n + 1)
                        u.GetWindowTextW(h, buf, n + 1)
                        out.append((h, buf.value))
            except Exception:
                pass
            return True
        try:
            u.EnumWindows(cls.WNDENUMPROC(cb), 0)
        except Exception:
            pass
        return out

    @classmethod
    def file_description(cls, path):
        """프로그램 이름 (파일 설명). 없으면 빈 값"""
        if not cls.proc_ok or not path:
            return ""
        try:
            ct, wt = cls.ct, cls.wt
            v = ct.windll.version
            v.GetFileVersionInfoSizeW.restype = wt.DWORD
            v.GetFileVersionInfoSizeW.argtypes = [wt.LPCWSTR, ct.POINTER(wt.DWORD)]
            v.GetFileVersionInfoW.restype = wt.BOOL
            v.GetFileVersionInfoW.argtypes = [wt.LPCWSTR, wt.DWORD, wt.DWORD, ct.c_void_p]
            v.VerQueryValueW.restype = wt.BOOL
            v.VerQueryValueW.argtypes = [ct.c_void_p, wt.LPCWSTR, ct.POINTER(ct.c_void_p), ct.POINTER(wt.UINT)]
            size = v.GetFileVersionInfoSizeW(path, None)
            if not size:
                return ""
            buf = ct.create_string_buffer(size)
            if not v.GetFileVersionInfoW(path, 0, size, buf):
                return ""
            p, ln = ct.c_void_p(), wt.UINT()
            langs = []
            if v.VerQueryValueW(buf, "\\VarFileInfo\\Translation", ct.byref(p), ct.byref(ln)) and ln.value >= 4 and p.value:
                arr = (wt.WORD * (ln.value // 2)).from_address(p.value)
                langs = [(arr[i], arr[i + 1]) for i in range(0, len(arr) - 1, 2)]
            for lang, cp in langs + [(0x0412, 0x04B0), (0x0409, 0x04B0), (0x0409, 0x04E4)]:
                q = f"\\StringFileInfo\\{lang:04x}{cp:04x}\\FileDescription"
                if v.VerQueryValueW(buf, q, ct.byref(p), ct.byref(ln)) and ln.value > 1 and p.value:
                    s = ct.wstring_at(p.value).strip()
                    if s:
                        return s[:60]
        except Exception:
            pass
        return ""

    @classmethod
    def register_hotkey(cls, hwnd, hid, vk):
        """Ctrl+Alt+글자 전역 단축키"""
        if not cls.ok:
            return False
        try:
            u = cls.user32
            u.RegisterHotKey.restype = cls.wt.BOOL
            u.RegisterHotKey.argtypes = [cls.wt.HWND, cls.ct.c_int, cls.wt.UINT, cls.wt.UINT]
            return bool(u.RegisterHotKey(hwnd, hid, 0x0001 | 0x0002 | 0x4000, vk))   # ALT|CONTROL|NOREPEAT
        except Exception as e:
            log(f"단축키 등록 실패: {e}")
            return False

    @classmethod
    def unregister_hotkey(cls, hwnd, hid):
        if cls.ok:
            try:
                cls.user32.UnregisterHotKey(hwnd, hid)
            except Exception:
                pass

    @classmethod
    def _rect(cls, hwnd):
        rc = cls.wt.RECT()
        if hwnd and cls.user32.GetWindowRect(hwnd, cls.ct.byref(rc)):
            return (rc.left, rc.top, rc.right, rc.bottom)
        return None

    @classmethod
    def taskbar(cls):
        """주 모니터 작업 표시줄: 방향, 실제 위치(자동 숨김으로 내려가 있으면 그 위치), 전체 크기"""
        if not cls.ok:
            return None
        try:
            abd = cls.APPBARDATA()
            abd.cbSize = cls.ct.sizeof(cls.APPBARDATA)
            if not cls.shell32.SHAppBarMessage(5, cls.ct.byref(abd)):      # ABM_GETTASKBARPOS
                return None
            edge = {0: "left", 1: "top", 2: "right", 3: "bottom"}.get(abd.uEdge, "bottom")
            full = (abd.rc.left, abd.rc.top, abd.rc.right, abd.rc.bottom)
            autohide = bool(cls.shell32.SHAppBarMessage(4, cls.ct.byref(abd)) & 1)   # ABM_GETSTATE
            rect = cls._rect(cls.user32.FindWindowW("Shell_TrayWnd", None)) or full
            return {"edge": edge, "full": full, "rect": rect, "autohide": autohide}
        except Exception:
            return None

    @classmethod
    def clock_center_x(cls):
        """Windows 10 시계 가운데 x (물리 픽셀). Windows 11 은 찾을 수 없어서 None"""
        if not cls.ok:
            return None
        try:
            tray = cls.user32.FindWindowW("Shell_TrayWnd", None)
            notify = cls.user32.FindWindowExW(tray, None, "TrayNotifyWnd", None) if tray else None
            clock = cls.user32.FindWindowExW(notify, None, "TrayClockWClass", None) if notify else None
            if clock and cls.user32.IsWindowVisible(clock):
                r = cls._rect(clock)
                if r and r[2] > r[0]:
                    return (r[0] + r[2]) / 2
        except Exception:
            pass
        return None

    @classmethod
    def is_fullscreen(cls, own_hwnd):
        """곰람이가 있는 모니터를 전체 화면 프로그램(영상, 게임 등)이 덮고 있는지"""
        if not cls.ok:
            return False
        try:
            u = cls.user32
            fg = u.GetForegroundWindow()
            if not fg or fg == own_hwnd:
                return False
            buf = cls.ct.create_unicode_buffer(256)
            u.GetClassNameW(fg, buf, 256)
            if buf.value in ("Progman", "WorkerW", "Shell_TrayWnd", "Shell_SecondaryTrayWnd",
                             "Windows.UI.Core.CoreWindow", "XamlExplorerHostIslandWindow"):
                return False
            mon = u.MonitorFromWindow(fg, 2)
            if mon != u.MonitorFromWindow(own_hwnd, 2):
                return False
            mi = cls.MONITORINFO()
            mi.cbSize = cls.ct.sizeof(cls.MONITORINFO)
            r = cls._rect(fg)
            if not r or not u.GetMonitorInfoW(mon, cls.ct.byref(mi)):
                return False
            m = mi.rcMonitor
            return r[0] <= m.left and r[1] <= m.top and r[2] >= m.right and r[3] >= m.bottom
        except Exception:
            return False


# ---------------------------------------------------------------- 친구 서버 (Firebase REST)

class HttpError(Exception):
    def __init__(self, code, body):
        super().__init__(f"HTTP {code} {body[:300]}")
        self.code = code
        self.body = body


def describe_error(e):
    return str(e) if isinstance(e, HttpError) else f"{type(e).__name__}: {e}"


class Http:
    """호스트별 연결을 재사용(keep-alive)해서 트래픽을 줄임. 한 스레드에서만 사용."""

    def __init__(self, timeout=15):
        self.timeout = timeout
        self.conns = {}

    def _conn(self, scheme, host):
        key = (scheme, host)
        c = self.conns.get(key)
        if c is None:
            cls = http.client.HTTPSConnection if scheme == "https" else http.client.HTTPConnection
            c = cls(host, timeout=self.timeout)
            self.conns[key] = c
        return c

    def request(self, method, url, body=None, headers=None, redirects=2):
        u = urllib.parse.urlsplit(url)
        path = u.path + ("?" + u.query if u.query else "")
        for attempt in (1, 2):
            c = self._conn(u.scheme, u.netloc)
            try:
                c.request(method, path, body=body, headers=headers or {})
                r = c.getresponse()
                data = r.read()
                break
            except (http.client.HTTPException, OSError):
                c.close()
                self.conns.pop((u.scheme, u.netloc), None)
                if attempt == 2:
                    raise
        if r.status in (301, 302, 307, 308) and redirects and r.getheader("Location"):
            return self.request(method, urllib.parse.urljoin(url, r.getheader("Location")),
                                body, headers, redirects - 1)
        txt = data.decode("utf-8", "replace")
        if r.status >= 400:
            raise HttpError(r.status, txt)
        return txt


# ---------------------------------------------------------------- 날씨 (Open-Meteo: 무료, 키 없음, CC BY 4.0)

def _has_hangul(t):
    return any("\uac00" <= ch <= "\ud7a3" for ch in t)


def find_weather_place(place):
    """지역 이름 → {"q", "lat", "lon", "name", "admin"} (못 찾으면 None).
    한글은 '서울', '부산'처럼 줄여 써도 찾도록 시·광역시 등을 붙여서도 찾아봄"""
    h = Http(timeout=15)
    names = [place]
    if _has_hangul(place) and not re.search(r"(시|군|도)$", place):
        names += [place + x for x in ("시", "특별시", "광역시", "특별자치시", "군")]
    for nm in names:
        for cc in (("KR", "") if _has_hangul(nm) else ("",)):
            q = {"name": nm, "count": 1, "language": "ko", "format": "json"}
            if cc:
                q["countryCode"] = cc
            txt = h.request("GET", "https://geocoding-api.open-meteo.com/v1/search?" + urllib.parse.urlencode(q))
            d = json.loads(txt or "{}")
            res = d.get("results") if isinstance(d, dict) else None
            if isinstance(res, list) and res and isinstance(res[0], dict):
                r = res[0]
                try:
                    lat, lon = round(float(r["latitude"]), 4), round(float(r["longitude"]), 4)
                except (KeyError, TypeError, ValueError):
                    continue
                return {"q": place, "lat": lat, "lon": lon,
                        "name": str(r.get("name") or nm)[:40], "admin": str(r.get("admin1") or "")[:40]}
    return None


def fetch_current_weather(lat, lon):
    """지금 날씨 → {"temp": 기온(°C) 또는 None, "code": WMO 날씨 코드 또는 None}"""
    q = {"latitude": lat, "longitude": lon, "current": "temperature_2m,weather_code,is_day", "timezone": "auto"}
    d = json.loads(Http(timeout=15).request("GET", "https://api.open-meteo.com/v1/forecast?" + urllib.parse.urlencode(q)) or "{}")
    c = d.get("current") if isinstance(d, dict) else None
    c = c if isinstance(c, dict) else {}
    t, code, day = c.get("temperature_2m"), c.get("weather_code"), c.get("is_day")
    return {"temp": float(t) if isinstance(t, (int, float)) else None,
            "code": int(code) if isinstance(code, (int, float)) else None,
            "day": bool(day) if isinstance(day, (int, float)) else True}


def describe_weather(code, day=True):
    """WMO 날씨 코드 → (이모지, 한글 날씨)"""
    if code is None:
        return "❔", "날씨 모름"
    if code == 0:
        return ("☀️" if day else "🌙"), "맑음"
    if code in (1, 2):
        return ("🌤️" if day else "☁️"), "구름 조금"
    if code == 3:
        return "☁️", "흐림"
    if code in (45, 48):
        return "🌫️", "안개"
    if 51 <= code <= 57:
        return "🌦️", "이슬비"
    if 61 <= code <= 67:
        return "🌧️", "비"
    if 71 <= code <= 77:
        return "❄️", "눈"
    if 80 <= code <= 82:
        return "🌦️", "소나기"
    if code in (85, 86):
        return "🌨️", "눈 소나기"
    if 95 <= code <= 99:
        return "⛈️", "뇌우"
    return "🌡️", "날씨"


def clean_wx(wx):
    """친구가 올린 날씨 정보를 안전한 값만 남겨서 (없거나 이상하면 None)"""
    if not isinstance(wx, dict):
        return None
    def num(v):
        return float(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else None
    t, c, tz = num(wx.get("temp")), num(wx.get("code")), num(wx.get("tz"))
    return {"place": str(wx.get("place") or "")[:40] if isinstance(wx.get("place"), str) else "",
            "temp": t, "code": int(c) if c is not None else None, "day": bool(wx.get("day", True)),
            "hover": str(wx.get("hover"))[:60] if isinstance(wx.get("hover"), str) else "",
            "tz": int(max(-840, min(840, tz))) if tz is not None else None}


def time_greeting(hour):
    if 5 <= hour < 11:
        return "좋은 아침이에요"
    if 11 <= hour < 17:
        return "좋은 오후예요"
    if 17 <= hour < 22:
        return "좋은 저녁이에요"
    return "늦은 밤이에요"


def nl(text):
    """직접 정하는 문구에서 / 를 줄바꿈으로"""
    return "\n".join(" ".join(line.split()) for line in str(text or "").split("/")).strip("\n")


def clock_text(dt):
    h = dt.hour
    return f"{'오전' if h < 12 else '오후'} {h % 12 or 12}:{dt.minute:02d}"


def fill_weather_text(template, place, cur, dt):
    """{이모지} {날씨} {기온} {지역} {인사} {시각} 을 채움 (dt = 그 사람 쪽 지금 시각)"""
    hour = dt.hour
    emo, desc = describe_weather(cur.get("code") if cur else None, cur.get("day", True) if cur else True)
    temp = cur.get("temp") if cur else None
    vals = {"{이모지}": emo, "{날씨}": desc, "{기온}": "?" if temp is None else f"{temp:.0f}",
            "{지역}": place or "", "{인사}": time_greeting(hour), "{시각}": clock_text(dt)}
    out = str(template or "")
    for k, v in vals.items():
        out = out.replace(k, v)
    return " ".join(out.split())


class FirebaseNet:
    """Firebase 익명 로그인 + Realtime Database REST.
    - 일반 요청은 작업 스레드 하나에서 처리 (연결 재사용)
    - 받은 편지함(콕/메시지/친구 신청)은 실시간 스트림 연결 하나로 받음 → 반복 요청 없음
    결과는 on_event(name, *args) 로 전달 (백그라운드 스레드에서 호출됨)."""

    AUTH_SIGNUP = "https://identitytoolkit.googleapis.com/v1/accounts:signUp"
    AUTH_REFRESH = "https://securetoken.googleapis.com/v1/token"
    ONLINE_MS = 150_000
    CODE_CHARS = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"

    def __init__(self, api_key, db_url, refresh_token, on_event):
        self.api_key = api_key
        self.db_url = db_url.rstrip("/")
        self.refresh_token = refresh_token or ""
        self.on_event = on_event
        self.id_token = ""
        self.token_exp = 0.0
        self.uid = ""
        self.code = ""
        self.ready = False
        self.offset_ms = 0.0
        self.img_cache = {}          # uid -> (ver, b64)
        self.sticker_cache = {}      # uid -> (ver, [파일 경로])
        self.avatar_cache = {}       # uid -> (ver, 프사 파일 경로)
        self.sound_cache = {}        # uid -> (ver, {kind: path})
        self.friend_uids = []
        self.visible = True          # 친구에게 접속 중으로 보이기
        self.alive = False           # 서버와 연결이 살아 있는지 (내 곰람이 접속 표시용)
        self._seen = []              # 이미 처리한 메시지 키 (중복 방지)
        self._seen_set = set()
        self._start_args = None
        self._last_start_try = 0.0
        self.http = Http()           # 작업 스레드 전용
        self.auth_http = Http()      # 로그인 갱신 전용 (token_lock 안에서만)
        self.token_lock = threading.Lock()
        self.q = queue.Queue()
        self.pending = set()
        self.rerun = set()
        self.lock = threading.Lock()
        threading.Thread(target=self._loop, daemon=True).start()
        threading.Thread(target=self._stream_loop, daemon=True).start()

    # ---- 작업 큐
    def submit(self, fn, *args, key=None):
        with self.lock:
            if key and key in self.pending:
                self.rerun.add(key)      # 진행 중이면 끝난 뒤 한 번 더
                return
            if key:
                self.pending.add(key)
        self.q.put((key, fn, args))

    def _loop(self):
        while True:
            key, fn, args = self.q.get()
            try:
                fn(*args)
            except Exception as e:
                if fn.__name__ in ("_heartbeat", "_start"):
                    self.alive = False
                self.on_event("error", fn.__name__.lstrip("_"), describe_error(e))
            finally:
                if key:
                    with self.lock:
                        again = key in self.rerun
                        self.rerun.discard(key)
                        if not again:
                            self.pending.discard(key)
                    if again:
                        self.q.put((key, fn, args))

    # ---- HTTP
    @staticmethod
    def _call(h, method, url, data=None, form=False):
        headers, body = {}, None
        if data is not None:
            if form:
                body = urllib.parse.urlencode(data).encode()
                headers["Content-Type"] = "application/x-www-form-urlencoded"
            else:
                body = json.dumps(data).encode()
                headers["Content-Type"] = "application/json"
        txt = h.request(method, url, body, headers)
        return json.loads(txt) if txt else None

    def _ensure_token(self):
        with self.token_lock:
            if self.id_token and time.time() < self.token_exp - 300:
                return
            if self.refresh_token:
                try:
                    r = self._call(self.auth_http, "POST", f"{self.AUTH_REFRESH}?key={self.api_key}",
                                   {"grant_type": "refresh_token", "refresh_token": self.refresh_token}, form=True)
                    self.id_token = r["id_token"]
                    self.refresh_token = r["refresh_token"]
                    self.uid = r["user_id"]
                    self.token_exp = time.time() + int(r.get("expires_in", 3600))
                    self.on_event("auth", self.uid, self.refresh_token)
                    return
                except HttpError as e:
                    if e.code != 400:
                        raise
                    log(f"저장된 로그인 정보가 만료되어 새로 만듭니다: {describe_error(e)}")
            r = self._call(self.auth_http, "POST", f"{self.AUTH_SIGNUP}?key={self.api_key}",
                           {"returnSecureToken": True})
            self.id_token = r["idToken"]
            self.refresh_token = r["refreshToken"]
            self.uid = r["localId"]
            self.token_exp = time.time() + int(r.get("expiresIn", 3600))
            self.on_event("auth", self.uid, self.refresh_token)

    def _db_url(self, path):
        return f"{self.db_url}/{path}.json?auth={urllib.parse.quote(self.id_token)}"

    def _db(self, method, path, data=None, h=None):
        self._ensure_token()
        return self._call(h or self.http, method, self._db_url(path), data)

    def _now_server_ms(self):
        return time.time() * 1000 + self.offset_ms

    def _update_offset(self, server_ms):
        if isinstance(server_ms, (int, float)) and server_ms > 0:
            self.offset_ms = server_ms - time.time() * 1000

    # ---- 받은 편지함 실시간 스트림
    def _stream_loop(self):
        backoff = 2
        while True:
            if not self.ready:
                time.sleep(2)
                continue
            conn = None
            try:
                self._ensure_token()
                url = self._db_url(f"inbox/{self.uid}")
                for _ in range(3):          # 리다이렉트 대응
                    u = urllib.parse.urlsplit(url)
                    cls = http.client.HTTPSConnection if u.scheme == "https" else http.client.HTTPConnection
                    conn = cls(u.netloc, timeout=45)   # 서버가 30초마다 keep-alive 를 보냄
                    conn.request("GET", f"{u.path}?{u.query}", headers={"Accept": "text/event-stream"})
                    resp = conn.getresponse()
                    if resp.status in (301, 302, 307, 308) and resp.getheader("Location"):
                        url = urllib.parse.urljoin(url, resp.getheader("Location"))
                        conn.close()
                        continue
                    break
                if resp.status != 200:
                    raise HttpError(resp.status, resp.read().decode("utf-8", "replace"))
                backoff = 2
                event = None
                for raw in iter(resp.readline, b""):
                    line = raw.decode("utf-8", "replace").rstrip("\r\n")
                    if line.startswith("event:"):
                        event = line[6:].strip()
                    elif line.startswith("data:"):
                        if event in ("put", "patch"):
                            try:
                                d = json.loads(line[5:].strip())
                            except ValueError:
                                d = None
                            if isinstance(d, dict):
                                self._stream_data(d.get("path") or "/", d.get("data"))
                        elif event in ("auth_revoked", "cancel"):
                            break               # 로그인 만료 → 새 토큰으로 다시 연결
            except Exception as e:
                log(f"실시간 연결 끊김: {describe_error(e)}")
            finally:
                if conn:
                    conn.close()
            time.sleep(backoff)
            backoff = min(10, backoff * 2)

    def _stream_data(self, path, data):
        """스트림으로 온 메시지를 서버에 다시 묻지 않고 바로 처리 (지연 줄이기)"""
        parts = [x for x in path.split("/") if x]
        if not parts:
            msgs = {k: v for k, v in data.items() if isinstance(v, dict)} if isinstance(data, dict) else {}
        elif len(parts) == 1 and isinstance(data, dict):
            msgs = {parts[0]: data}
        else:
            msgs = {}
            if data is not None:
                self.submit(self._poll_inbox, key="inbox")
        if msgs:
            self._deliver(msgs)

    def _deliver(self, d):
        """처음 보는 메시지만 전달하고, 서버에서는 지움"""
        new = {}
        with self.lock:
            for k in sorted(d):
                if k in self._seen_set:
                    continue
                self._seen_set.add(k)
                self._seen.append(k)
                new[k] = d[k]
            while len(self._seen) > 1000:
                self._seen_set.discard(self._seen.pop(0))
        if d:
            self.submit(self._delete_inbox, list(d))
        msgs = [v for v in new.values() if isinstance(v, dict) and isinstance(v.get("from"), str)]
        if msgs:
            self.on_event("inbox", msgs)

    def _delete_inbox(self, keys):
        self._db("PATCH", f"inbox/{self.uid}", {k: None for k in keys})

    # ---- 공개 API (메인 스레드에서 호출)
    def start(self, name, code, img_b64, img_ver, sounds=None, sound_ver=""):
        self._start_args = [name, code, img_b64, img_ver, sounds or {}, sound_ver]
        self.submit(self._start, key="start")

    def tick_inbox(self):
        """연결 실패 시 재시도 + 스트림이 놓친 것 대비용 (1분 간격)"""
        if not self.ready:
            if self._start_args and time.time() - self._last_start_try > 20:
                self.submit(self._start, key="start")
            return
        self.submit(self._poll_inbox, key="inbox")

    def tick_friends(self):
        if self.ready:
            self.submit(self._refresh_friends, key="friends")

    def heartbeat(self):
        if self.ready:
            self.submit(self._heartbeat, key="heartbeat")

    def set_name(self, name):
        if self._start_args:
            self._start_args[0] = name
        if self.ready:
            self.submit(self._db, "PUT", f"users/{self.uid}/profile/name", name)

    def set_emoji(self, text):
        """누르면 나오는 이모지를 친구들도 보게 올리기"""
        if self.ready:
            self.submit(self._upload_emoji, str(text or "")[:60])

    def set_stickers(self, items):
        """내가 만든 이모티콘을 올려서 친구도 나와의 대화창에서 쓰게"""
        if self.ready:
            self.submit(self._upload_stickers, dict(items))

    def _upload_stickers(self, items):
        ver = hashlib.sha1("|".join(sorted(items)).encode("utf-8")).hexdigest()[:12] if items else ""
        if items:
            self._db("PUT", f"users/{self.uid}/stickers", items)
        else:
            self._db("DELETE", f"users/{self.uid}/stickers")
        self._db("PUT", f"users/{self.uid}/profile/sticker_ver", ver)
        if self.visible:
            self._announce("hello")

    def set_avatar(self, b64):
        """프사 올리기 (빈 값이면 지움)"""
        if self.ready:
            self.submit(self._upload_avatar, b64 or "", key="avatar")

    def _upload_avatar(self, b64):
        ver = hashlib.sha1(b64.encode("ascii")).hexdigest()[:12] if b64 else ""
        if b64:
            self._db("PUT", f"users/{self.uid}/avatar", b64)
        else:
            self._db("DELETE", f"users/{self.uid}/avatar")
        self._db("PUT", f"users/{self.uid}/profile/avatar_ver", ver)
        if self.visible:
            self._announce("hello")

    def _friend_avatar(self, fuid, ver):
        """친구 프사를 받아서 파일로 (바뀌었을 때만). 없으면 빈 값"""
        if not ver:
            return ""
        cached = self.avatar_cache.get(fuid)
        if cached and cached[0] == ver and os.path.isfile(cached[1]):
            return cached[1]
        b64 = self._db("GET", f"users/{fuid}/avatar")
        if not isinstance(b64, str) or not b64 or len(b64) > IMG_B64_MAX:
            return ""
        try:
            data = base64.b64decode(b64, validate=True)
        except Exception:
            return ""
        if data[:4] != b"\x89PNG" and data[:2] != b"\xff\xd8":
            return ""
        os.makedirs(AVATAR_DIR, exist_ok=True)
        path = os.path.join(AVATAR_DIR, re.sub(r"[^A-Za-z0-9_-]", "_", fuid)[:64] + "_" + ver + ".png")
        if not os.path.isfile(path):
            with open(path, "wb") as f:
                f.write(data)
        self.avatar_cache[fuid] = (ver, path)
        return path

    def _friend_stickers(self, fuid, ver):
        """친구가 만든 이모티콘을 받아서 파일로 저장 (바뀌었을 때만)"""
        if not ver:
            return []
        cached = self.sticker_cache.get(fuid)
        if cached and cached[0] == ver and all(os.path.isfile(p) for p in cached[1]):
            return cached[1]
        d = self._db("GET", f"users/{fuid}/stickers") or {}
        folder = os.path.join(STICKER_DIR, "friends", re.sub(r"[^A-Za-z0-9_-]", "_", fuid)[:64])
        os.makedirs(folder, exist_ok=True)
        paths = []
        for k, b64 in sorted(d.items())[:STICKER_MAX] if isinstance(d, dict) else []:
            if not re.fullmatch(r"[A-Za-z0-9_-]{1,40}", str(k)) or not isinstance(b64, str) or len(b64) > IMG_B64_MAX:
                continue
            try:
                data = base64.b64decode(b64, validate=True)
            except Exception:
                continue
            ext = ".png" if data[:4] == b"\x89PNG" else ".jpg" if data[:2] == b"\xff\xd8" else ""
            if not ext:
                continue
            path = os.path.join(folder, k + ext)
            if not os.path.isfile(path):
                with open(path, "wb") as f:
                    f.write(data)
            paths.append(path)
        self.sticker_cache[fuid] = (ver, paths)
        return paths

    def set_status(self, text):
        """상태 메시지를 친구들도 보게 올리기"""
        if self.ready:
            self.submit(self._upload_status, str(text or "")[:STATUS_MAX])

    def set_texts(self, greet, hifive, pet="", petm="love", dizzy=""):
        """인사·하이파이브·쓰다듬기·연타 문구(와 쓰다듬기 반응)를 친구들도 보게 올리기"""
        if self.ready:
            self.submit(self._upload_texts, str(greet or "")[:20], str(hifive or "")[:20], str(pet or "")[:30],
                        "angry" if petm == "angry" else "love", str(dizzy or "")[:30])

    def _upload_texts(self, greet, hifive, pet, petm="love", dizzy=""):
        self._db("PATCH", f"users/{self.uid}/profile",
                 {"greet": greet, "hifive": hifive, "pet": pet, "petm": petm, "dizzy": dizzy})

    def send_keys(self, fuids, n, strength):
        """키보드 친 횟수만 묶어서 친구에게 (어떤 키인지는 안 보냄). 접속 중으로 보일 때만"""
        if self.ready and self.visible and fuids:
            self.submit(self._send_keys, list(fuids), int(n), float(strength), key="keys")

    def _send_keys(self, fuids, n, strength):
        if not self.visible:
            return
        for fuid in fuids:
            # 예전 버전과 서버 규칙에 맞추려고 '켜짐' 알림에 횟수를 실어 보냄
            data = {"from": self.uid, "type": "hello", "kb": max(1, min(n, 40)),
                    "kv": round(max(0.02, min(0.4, strength)), 2), "ts": {".sv": "timestamp"}}
            try:
                self._db("POST", f"inbox/{fuid}", data)
            except Exception as e:
                log(f"키보드 공유 실패: {describe_error(e)}")

    def send_event(self, fuid, ev, text=None):
        """쓰다듬기·응원 같은 알림 (예전 버전·서버 규칙에 맞추려고 '켜짐' 알림에 실어 보냄)"""
        if self.ready and self.visible:
            self.submit(self._send_event, fuid, ev, (text or "")[:60] or None)

    def _send_event(self, fuid, ev, text):
        data = {"from": self.uid, "type": "hello", "ev": ev, "ts": {".sv": "timestamp"}}
        if text:
            data["text"] = text
        self._db("POST", f"inbox/{fuid}", data)

    # ---- 지금 듣는 노래 (바뀔 때만 올리고, 친구들은 원래 1분마다 받아 가는 프로필로 봄)
    def set_np(self, text):
        if self.ready:
            self.submit(self._upload_np, text if self.visible else "", key="np")

    def _upload_np(self, text):
        if text:
            self._db("PUT", f"users/{self.uid}/profile/np", {"t": text[:NP_MAX], "ts": {".sv": "timestamp"}})
        else:
            self._db("DELETE", f"users/{self.uid}/profile/np")

    # ---- 같이 낙서장 (내 그림은 users/나/doodle/친구 에, 친구 그림은 users/친구/doodle/나 를 실시간으로 봄)
    def doodle_load(self, fuid):
        if self.ready:
            self.submit(self._doodle_load, fuid)

    def _doodle_load(self, fuid):
        d = self._db("GET", f"users/{self.uid}/doodle/{fuid}")
        self.on_event("doodle_mine", fuid, d if isinstance(d, dict) else {})

    def doodle_add(self, fuid, stroke):
        if self.ready:
            data = dict(stroke)
            data["t"] = {".sv": "timestamp"}
            self.submit(self._db, "POST", f"users/{self.uid}/doodle/{fuid}", data)

    def doodle_clear(self, fuid):
        if self.ready:
            self.submit(self._db, "DELETE", f"users/{self.uid}/doodle/{fuid}")

    def watch(self, path, tag):
        """경로 하나를 실시간으로 지켜봄. 돌려준 것을 set() 하면 멈춤"""
        stop = threading.Event()
        threading.Thread(target=self._watch_loop, args=(path, tag, stop), daemon=True).start()
        return stop

    def _watch_loop(self, path, tag, stop):
        backoff = 2
        while not stop.is_set():
            if not self.ready:
                time.sleep(1)
                continue
            conn = None
            try:
                self._ensure_token()
                url = self._db_url(path)
                for _ in range(3):
                    u = urllib.parse.urlsplit(url)
                    cls = http.client.HTTPSConnection if u.scheme == "https" else http.client.HTTPConnection
                    conn = cls(u.netloc, timeout=45)
                    conn.request("GET", f"{u.path}?{u.query}", headers={"Accept": "text/event-stream"})
                    resp = conn.getresponse()
                    if resp.status in (301, 302, 307, 308) and resp.getheader("Location"):
                        url = urllib.parse.urljoin(url, resp.getheader("Location"))
                        conn.close()
                        continue
                    break
                if resp.status != 200:
                    raise HttpError(resp.status, resp.read().decode("utf-8", "replace"))
                backoff = 2
                event = None
                for raw in iter(resp.readline, b""):
                    if stop.is_set():
                        break
                    line = raw.decode("utf-8", "replace").rstrip("\r\n")
                    if line.startswith("event:"):
                        event = line[6:].strip()
                    elif line.startswith("data:"):
                        if event in ("put", "patch"):
                            try:
                                d = json.loads(line[5:].strip())
                            except ValueError:
                                d = None
                            if isinstance(d, dict):
                                self.on_event("watch", tag, event, d.get("path") or "/", d.get("data"))
                        elif event in ("auth_revoked", "cancel"):
                            break
            except Exception as e:
                if not stop.is_set():
                    log(f"실시간 보기 끊김: {describe_error(e)}")
            finally:
                if conn:
                    conn.close()
            if stop.is_set():
                break
            time.sleep(backoff)
            backoff = min(10, backoff * 2)

    def set_bday(self, mmdd):
        if self.ready:
            self.submit(self._upload_prof_key, "bday", mmdd or None)

    def set_prof(self, key, val):
        """프로필 값 하나를 친구들도 보게 올리기 (None 이면 지움)"""
        if self.ready:
            self.submit(self._upload_prof_key, key, val)

    def set_focus(self, end_ms):
        if self.ready:
            self.submit(self._upload_prof_key, "focus", int(end_ms) if end_ms else None)

    def _upload_prof_key(self, key, val):
        if val is None:
            self._db("DELETE", f"users/{self.uid}/profile/{key}")
        else:
            self._db("PUT", f"users/{self.uid}/profile/{key}", val)
        if self.visible:
            self._announce("hello")

    def set_sleep(self, on):
        """조는 중인지 친구들도 보게 올리기"""
        if self.ready:
            self.submit(self._upload_sleep, bool(on))

    def _upload_sleep(self, on):
        self._db("PUT", f"users/{self.uid}/profile/sleep", on)
        if self.visible:
            self._announce("hello")

    def set_wx(self, wx):
        """내 날씨·문구를 친구들도 보게 올리기 (None 이면 지움)"""
        if self.ready:
            self.submit(self._upload_wx, dict(wx) if wx else None)

    def _upload_wx(self, wx):
        if wx:
            self._db("PUT", f"users/{self.uid}/profile/wx", wx)
        else:
            self._db("DELETE", f"users/{self.uid}/profile/wx")

    def _upload_status(self, text):
        self._db("PUT", f"users/{self.uid}/profile/status", text)
        if self.visible:
            self._announce("hello")

    def set_fur(self, color):
        """털 색을 친구들도 보게 올리기 (빈 값이면 털 안 날림)"""
        if self.ready:
            self.submit(self._upload_fur, str(color or "")[:9])

    def _upload_fur(self, color):
        self._db("PUT", f"users/{self.uid}/profile/fur", color)
        if self.visible:
            self._announce("hello")

    def _upload_emoji(self, text):
        self._db("PUT", f"users/{self.uid}/profile/emoji", text)
        if self.visible:
            self._announce("hello")

    def set_sounds(self, sounds, sound_ver):
        if self._start_args:
            self._start_args[4:6] = [sounds, sound_ver]
        if self.ready:
            self.submit(self._upload_sounds, sounds, sound_ver)

    def set_image(self, img_b64, img_ver):
        if self._start_args:
            self._start_args[2:4] = [img_b64, img_ver]
        if self.ready:
            self.submit(self._upload_image, img_b64, img_ver)

    def add_friend(self, code):
        self.submit(self._add_friend, code)

    def accept_friend(self, fuid):
        self.submit(self._accept_friend, fuid)

    def remove_friend(self, fuid, notify=True):
        self.submit(self._remove_friend, fuid, notify)

    def poke(self, fuid, text=None):
        self.submit(self._send, fuid, "poke", (text or "")[:20] or None)

    def message(self, fuid, text, img=None, sticker=False):
        self.submit(self._send, fuid, "msg", (text or "")[:MSG_MAX] or None, None, img, sticker)

    def set_visible(self, visible):
        """친구에게 접속 중으로 보일지 (끄면 항상 오프라인으로 보임)"""
        changed = self.visible != visible
        self.visible = visible
        if self.ready and changed:
            self.submit(self._heartbeat)
            self.submit(self._announce, "hello" if visible else "bye")

    def _announce(self, typ):
        for fuid in list(self.friend_uids):
            try:
                self._send(fuid, typ, None)
            except Exception as e:
                log(f"접속 알림 실패: {describe_error(e)}")

    def go_offline(self, timeout=4.0):
        """종료 시 친구들에게 바로 '나감'을 알리고 오프라인으로 표시 (최대 timeout초 대기)"""
        if not self.ready:
            return

        def work():
            h = Http(timeout=3)
            try:
                self._db("PUT", f"users/{self.uid}/profile/last_seen", 0, h=h)
                if self.visible:
                    for fuid in list(self.friend_uids):
                        self._send(fuid, "bye", None, h=h)
            except Exception as e:
                log(f"오프라인 표시 실패: {describe_error(e)}")
        t = threading.Thread(target=work, daemon=True)
        t.start()
        t.join(timeout)

    # ---- 작업 (작업 스레드)
    def _start(self):
        self._last_start_try = time.time()
        name, code, img_b64, img_ver, sounds, sound_ver = self._start_args
        self._ensure_token()
        if not code or self._db("GET", f"codes/{code}") != self.uid:
            code = self._claim_code()
        if img_b64:
            self._db("PUT", f"users/{self.uid}/image", img_b64)
        else:
            self._db("DELETE", f"users/{self.uid}/image")
        if sounds:
            self._db("PUT", f"users/{self.uid}/sounds", sounds)
        else:
            self._db("DELETE", f"users/{self.uid}/sounds")
        r = self._db("PATCH", f"users/{self.uid}/profile",
                     {"name": name, "code": code, "image_ver": img_ver, "sound_ver": sound_ver,
                      "last_seen": {".sv": "timestamp"} if self.visible else 0})
        if isinstance(r, dict) and self.visible:
            self._update_offset(r.get("last_seen"))
        self.code = code
        self.ready = True
        self.alive = True
        self.on_event("ready", self.uid, code)
        self._refresh_friends()
        self._poll_inbox()
        if self.visible:
            self._announce("hello")              # 친구들에게 '켜짐'을 바로 알림
        else:
            self._heartbeat()

    def _claim_code(self):
        for _ in range(10):
            c = "".join(random.choice(self.CODE_CHARS) for _ in range(6))
            try:
                self._db("PUT", f"codes/{c}", self.uid)
                return c
            except HttpError as e:
                if e.code in (401, 403):      # 이미 누가 쓰는 코드
                    continue
                raise
        raise RuntimeError("친구 코드 생성 실패")

    def _upload_image(self, img_b64, img_ver):
        self._upload_image_only(img_b64, img_ver)
        if self.visible:
            self._announce("hello")        # 친구들이 바로 새 그림을 받아 가도록

    def _upload_image_only(self, img_b64, img_ver):
        if img_b64:
            self._db("PUT", f"users/{self.uid}/image", img_b64)
        else:
            self._db("DELETE", f"users/{self.uid}/image")
        self._db("PUT", f"users/{self.uid}/profile/image_ver", img_ver)

    def _upload_sounds(self, sounds, sound_ver):
        if sounds:
            self._db("PUT", f"users/{self.uid}/sounds", sounds)
        else:
            self._db("DELETE", f"users/{self.uid}/sounds")
        self._db("PUT", f"users/{self.uid}/profile/sound_ver", sound_ver)
        if self.visible:
            self._announce("hello")        # 친구들이 바로 새 소리를 받아 가도록

    def _friend_sounds(self, fuid, sver):
        """친구가 정한 콕·메시지 소리를 받아서 파일로 저장 (바뀌었을 때만)"""
        if not sver:
            return {}
        cached = self.sound_cache.get(fuid)
        if cached and cached[0] == sver:
            return cached[1]
        data = self._db("GET", f"users/{fuid}/sounds") or {}
        paths = {}
        folder = os.path.join(ASSET_DIR, "friends")
        os.makedirs(folder, exist_ok=True)
        for kind in ("poke", "msg"):
            v = data.get(kind) if isinstance(data, dict) else None
            if not isinstance(v, dict):
                continue
            ext = str(v.get("ext") or "").lower()
            if ext not in SOUND_EXTS or not isinstance(v.get("b64"), str):
                continue
            try:
                raw = base64.b64decode(v["b64"])
            except Exception:
                continue
            name = f"{fuid[:12]}_{kind}_{sver[:8]}{ext}"
            path = os.path.join(folder, name)
            if not os.path.exists(path):
                with open(path, "wb") as f:
                    f.write(raw)
            for old in os.listdir(folder):          # 예전 버전 정리 (재생 중이면 다음에)
                if old.startswith(f"{fuid[:12]}_{kind}_") and old != name:
                    try:
                        os.remove(os.path.join(folder, old))
                    except OSError:
                        pass
            paths[kind] = path
        self.sound_cache[fuid] = (sver, paths)
        return paths

    def _heartbeat(self):
        if self.visible:
            r = self._db("PUT", f"users/{self.uid}/profile/last_seen", {".sv": "timestamp"})
        else:
            self._db("PUT", f"users/{self.uid}/profile/last_seen", 0)
            r = self._db("PUT", f"users/{self.uid}/clock", {".sv": "timestamp"})   # 서버 시간만 확인
        self._update_offset(r)
        self.alive = True

    def _refresh_friends(self):
        fr = self._db("GET", f"users/{self.uid}/friends") or {}
        self.friend_uids = list(fr) if isinstance(fr, dict) else []
        now = self._now_server_ms()
        result = {}
        for fuid in self.friend_uids:
            prof = self._db("GET", f"users/{fuid}/profile") or {}
            ver = str(prof.get("image_ver") or "")
            if ver:
                cached = self.img_cache.get(fuid)
                if not cached or cached[0] != ver:
                    b64 = self._db("GET", f"users/{fuid}/image") or ""
                    self.img_cache[fuid] = (ver, b64 if isinstance(b64, str) else "")
                b64 = self.img_cache[fuid][1]
            else:
                b64 = ""
            try:
                fsounds = self._friend_sounds(fuid, str(prof.get("sound_ver") or ""))
            except Exception as e:
                log(f"친구 소리 받기 실패: {describe_error(e)}")
                fsounds = {}
            last = prof.get("last_seen") or 0
            em = prof.get("emoji")
            fur = prof.get("fur")
            st = prof.get("status")
            gt, ht, pt = prof.get("greet"), prof.get("hifive"), prof.get("pet")
            wx = prof.get("wx")
            npv = prof.get("np")
            np_t = ""
            if isinstance(npv, dict) and isinstance(npv.get("t"), str) and isinstance(npv.get("ts"), (int, float)) \
                    and now - npv["ts"] < 6 * 60000:              # 6분 넘게 안 바뀌었으면 (곰람이가 꺼졌으면) 안 보임
                np_t = " ".join(npv["t"].split())[:NP_MAX]
            try:
                fav = self._friend_avatar(fuid, str(prof.get("avatar_ver") or ""))
            except Exception as e:
                log(f"친구 프사 받기 실패: {describe_error(e)}")
                fav = (self.avatar_cache.get(fuid) or ("", ""))[1]
            try:
                fst = self._friend_stickers(fuid, str(prof.get("sticker_ver") or ""))
            except Exception as e:
                log(f"친구 이모티콘 받기 실패: {describe_error(e)}")
                fst = (self.sticker_cache.get(fuid) or ("", []))[1]
            result[fuid] = {
                "status": str(st)[:STATUS_MAX] if isinstance(st, str) else "",
                "wx": clean_wx(wx),
                "np": np_t,
                "sleep": prof.get("sleep") is True,
                "bday": prof.get("bday") if isinstance(prof.get("bday"), str) and re.fullmatch(r"\d\d-\d\d", prof.get("bday")) else "",
                "focus": int(prof.get("focus")) if isinstance(prof.get("focus"), (int, float)) and not isinstance(prof.get("focus"), bool) else 0,
                "greet": str(gt)[:20] if isinstance(gt, str) else "",
                "hifive": str(ht)[:20] if isinstance(ht, str) else "",
                "pet": str(pt)[:30] if isinstance(pt, str) else "",
                "petm": "angry" if prof.get("petm") == "angry" else "love",
                "dizzy": str(prof.get("dizzy"))[:30] if isinstance(prof.get("dizzy"), str) else "",
                "lines": ({k: str(v)[:30] for k, v in prof["lines"].items() if k in SHARED_LINES and isinstance(v, str)}
                          if isinstance(prof.get("lines"), dict) else {}),
                "qa": ({"d": str(prof["qa"].get("d"))[:10], "a": str(prof["qa"].get("a"))[:QA_MAX]}
                       if isinstance(prof.get("qa"), dict) and isinstance(prof["qa"].get("a"), str) else None),
                "stickers": fst,
                "avatar": fav,
                "fur": str(fur)[:9] if isinstance(fur, str) else None,
                "emoji": str(em)[:60] if isinstance(em, str) else None,   # None = 예전 버전 친구
                "sounds": fsounds,
                "name": str(prof.get("name") or "?")[:20],
                "online": isinstance(last, (int, float)) and now - last < self.ONLINE_MS,
                "image_ver": ver,
                "image_b64": b64,
            }
        self.on_event("friends", result)

    def _poll_inbox(self):
        d = self._db("GET", f"inbox/{self.uid}")
        if isinstance(d, dict) and d:
            self._deliver(d)

    def _add_friend(self, code):
        code = code.strip().upper()
        if not re.fullmatch(r"[A-Z0-9]{4,10}", code):
            self.on_event("add_result", False, "코드 형식이 올바르지 않아요")
            return
        if not self.ready:
            self.on_event("add_result", False, "아직 서버에 연결 중이에요")
            return
        fuid = self._db("GET", f"codes/{code}")
        if not fuid:
            self.on_event("add_result", False, "없는 코드예요")
            return
        if fuid == self.uid:
            self.on_event("add_result", False, "내 코드예요")
            return
        self._db("PUT", f"users/{self.uid}/friends/{fuid}", True)
        self._send(fuid, "friend", None)
        self.on_event("add_result", True, "")
        self._refresh_friends()

    def _accept_friend(self, fuid):
        self._db("PUT", f"users/{self.uid}/friends/{fuid}", True)
        self._refresh_friends()

    def _remove_friend(self, fuid, notify):
        self._db("DELETE", f"users/{self.uid}/friends/{fuid}")
        if notify:
            self._send(fuid, "unfriend", None)
        self._refresh_friends()

    def _send(self, fuid, typ, text, h=None, img=None, sticker=False):
        data = {"from": self.uid, "type": typ, "ts": {".sv": "timestamp"}}
        if text:
            data["text"] = text
        if img:
            data["img"] = img
            if sticker:
                data["stk"] = True
        self._db("POST", f"inbox/{fuid}", data, h=h)


# ---------------------------------------------------------------- 자동 업데이트 (GitHub 릴리스)

def _ver_tuple(v):
    return tuple(int(x) for x in re.findall(r"\d+", str(v))[:4]) or (0,)


class Updater(QObject):
    """GitHub 최신 릴리스를 확인해서 새 버전이 있으면 알려주고, 받아서 스스로 교체.
    UPDATE_REPO 가 비어 있으면 아무것도 하지 않음."""
    found = Signal(str, str, str, str)      # 버전, exe 주소, 설명, 릴리스 페이지
    none = Signal(str)                      # 확인했지만 새 버전 없음 / 실패 (수동 확인일 때만)
    downloaded = Signal(str)                # 받은 파일 경로
    failed = Signal(str)

    def __init__(self):
        super().__init__()
        self.busy = False

    @staticmethod
    def enabled():
        return bool(UPDATE_REPO)

    def _get(self, url, timeout=20):
        req = urllib.request.Request(url, headers={"User-Agent": f"{APP_ID}/{APP_VERSION}",
                                                   "Accept": "application/vnd.github+json"})
        return urllib.request.urlopen(req, timeout=timeout)

    def check(self, manual=False):
        if not self.enabled() or (self.busy and not manual):     # '지금 확인'은 자동 확인 중이어도 다시 확인
            if manual and not self.enabled():
                self.none.emit("업데이트 주소가 아직 설정되지 않았어요.")
            return
        self.busy = True
        self.last_manual = manual

        def work():
            try:
                # api.github.com 은 시간당 횟수 제한이 있어서, 최신 릴리스 페이지가 넘겨주는 주소로 버전을 알아냄
                with self._get(f"https://github.com/{UPDATE_REPO}/releases/latest") as r:
                    final = r.geturl()
                m = re.search(r"/releases/tag/v?([0-9][0-9A-Za-z.\-]*)", final or "")
                ver = m.group(1) if m else ""
                url = f"https://github.com/{UPDATE_REPO}/releases/download/v{ver}/{UPDATE_ASSET}"
                page = f"https://github.com/{UPDATE_REPO}/releases/tag/v{ver}"
                if ver and _ver_tuple(ver) > _ver_tuple(APP_VERSION):
                    if not self._asset_ready(url):       # 릴리스는 올라왔는데 exe를 아직 만드는 중
                        log(f"새 버전 {ver} 파일 준비 중 (나중에 다시 확인)")
                        if manual:
                            self.none.emit(f"새 버전 {ver}을(를) 만드는 중이에요.\n몇 분 뒤에 다시 확인할게요.")
                        return
                    self.found.emit(ver, url, "", page)
                elif manual:
                    self.none.emit(f"지금이 최신 버전이에요. ({APP_VERSION})")
            except Exception as e:
                log(f"업데이트 확인 실패: {e}")
                if manual:
                    self.none.emit("업데이트를 확인하지 못했어요. 인터넷 연결을 확인해 주세요.")
            finally:
                self.busy = False
        threading.Thread(target=work, daemon=True).start()

    def _asset_ready(self, url):
        try:
            req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": f"{APP_ID}/{APP_VERSION}"})
            with urllib.request.urlopen(req, timeout=20) as r:
                return 200 <= r.status < 400
        except urllib.error.HTTPError as e:
            return e.code not in (404, 410)
        except Exception:
            return True                                  # 확인이 안 되면 받아 보기

    def download(self, url):
        if getattr(self, "dl_busy", False):            # 이미 받는 중이면 또 받지 않음
            return
        self.dl_busy = True

        def work():
            dest = os.path.join(APP_DIR, f".{APP_ID}_update.exe")
            tmp = dest + ".part"
            err = ""
            for attempt in range(3):                     # 끊기면 조금 쉬었다가 두 번 더
                try:
                    req = urllib.request.Request(url, headers={"User-Agent": f"{APP_ID}/{APP_VERSION}",
                                                               "Accept": "application/octet-stream"})
                    with urllib.request.urlopen(req, timeout=60) as r, open(tmp, "wb") as f:
                        shutil.copyfileobj(r, f, 1024 * 256)
                    with open(tmp, "rb") as f:
                        head = f.read(2)
                    if os.path.getsize(tmp) < 1_000_000 or head != b"MZ":
                        raise RuntimeError("받은 파일이 곰람이 프로그램이 아니에요")
                    os.replace(tmp, dest)
                    self.dl_busy = False
                    self.downloaded.emit(dest)
                    return
                except PermissionError as e:
                    err = f"폴더에 쓸 수 없음: {e}"
                    break                                # 다시 해도 안 되니 그만
                except Exception as e:
                    err = str(e)
                    log(f"업데이트 받기 실패 ({attempt + 1}/3): {e}")
                    time.sleep(5 * (attempt + 1))
            try:
                if os.path.exists(tmp):
                    os.remove(tmp)
            except OSError:
                pass
            self.dl_busy = False
            log(f"업데이트 받기 실패: {err}")
            self.failed.emit(err)
        threading.Thread(target=work, daemon=True).start()

    @staticmethod
    def folder_writable():
        """곰람이 폴더에 파일을 만들 수 있는지 (Program Files 같은 곳이면 업데이트를 못 덮어씀)"""
        test = os.path.join(APP_DIR, f".{APP_ID}_write_test")
        try:
            with open(test, "w") as f:
                f.write("ok")
            os.remove(test)
            return True
        except OSError:
            return False

    @staticmethod
    def can_replace_self():
        return sys.platform == "win32" and getattr(sys, "frozen", False)

    @staticmethod
    def old_path():
        return os.path.join(APP_DIR, f".{APP_ID}_old.exe")

    @staticmethod
    def cleanup_old():
        """지난 업데이트에서 비켜 둔 예전 exe 지우기"""
        try:
            if os.path.exists(Updater.old_path()):
                os.remove(Updater.old_path())
        except OSError:
            pass

    @staticmethod
    def replace_and_restart(new_path):
        """실행 중인 exe는 이름만 바꿀 수 있으니: 지금 exe를 옆으로 비키고 → 새 exe를 그 자리에 → 새 exe 실행"""
        cur = sys.executable
        old = Updater.old_path()
        Updater.cleanup_old()
        if os.path.exists(old):
            old = os.path.join(APP_DIR, f".{APP_ID}_old_{int(time.time())}.exe")
        os.replace(cur, old)
        try:
            os.replace(new_path, cur)
        except OSError:
            os.replace(old, cur)                  # 실패하면 원래대로
            raise
        args = [cur, "--updated"]
        base = 0x00000008 | 0x00000200            # DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP
        try:
            subprocess.Popen(args, creationflags=base | 0x01000000, close_fds=True, cwd=APP_DIR,
                             env=fresh_env())   # + 작업 묶음에서 빠져나오기
        except OSError:
            try:
                subprocess.Popen(["explorer.exe", cur], close_fds=True, cwd=APP_DIR, env=fresh_env())
            except OSError:
                subprocess.Popen(args, creationflags=base, close_fds=True, cwd=APP_DIR, env=fresh_env())


# ---------------------------------------------------------------- 위치 계산

def compute_placement(plat, g, ag, tb=None, dpr=1.0):
    """캐릭터가 앉을 선을 계산.
    g, ag : (x, y, w, h) 모니터 전체 / 작업 영역 (논리 픽셀)
    tb    : Win32.taskbar() 결과 (물리 픽셀) 또는 None
    반환  : (mode, line, ref, ltr)
      mode = bottom(작업 표시줄 위에 앉음) / top(위쪽 선에 거꾸로 매달림) / left / right(세로 작업 표시줄 옆 화면 바닥에 앉음)
      line = 앉는(매달리는) 선의 y,  ref = 가로 위치 기준선의 x,  ltr = 기준선이 왼쪽이면 True"""
    gx, gy, gw, gh = g
    ax, ay, aw, ah = ag
    gr, gb, ar, ab = gx + gw, gy + gh, ax + aw, ay + ah
    if plat == "darwin":                       # 맥: 메뉴 막대 시계 아래에 매달림
        return "top", ay, gr, False
    if tb:
        r = [v / dpr for v in tb["rect"]]       # 실제 위치 (자동 숨김이면 내려간 위치)
        f = [v / dpr for v in tb["full"]]       # 펼쳐졌을 때 위치
        e = tb["edge"]
        if e == "bottom":
            return "bottom", min(gb, r[1]), gr, False
        if e == "top":
            return "top", max(gy, r[3]), gr, False
        if e == "left":
            return "left", gb, max(ax, f[2]), True
        if e == "right":
            return "right", gb, min(ar, f[0]), False
    gaps = {"bottom": gb - ab, "top": ay - gy, "left": ax - gx, "right": gr - ar}
    e = max(gaps, key=gaps.get)
    if gaps[e] <= 0:
        e = "bottom"
    if e == "bottom":
        return "bottom", ab, gr, False
    if e == "top":
        return "top", ay, gr, False
    if e == "left":
        return "left", ab, ax, True
    return "right", ab, ar, False


# ---------------------------------------------------------------- 그림

def make_default_pixmap():
    """기본 캐릭터: exe 안의 default_assets/character.png (없으면 그려서 만듦)"""
    p = bundled_path("character.png")
    if p:
        pm = QPixmap(p)
        if not pm.isNull():
            return pm
    return draw_fallback_pixmap()


def draw_fallback_pixmap(px=256):
    """기본 그림 파일이 없을 때: 작업 표시줄 위로 빼꼼 나온 동글이"""
    pm = QPixmap(px, px)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    s = px / 100.0
    black = QColor("#111111")
    line = QPen(black, 5.5 * s, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)

    # 머리
    p.setPen(line)
    p.setBrush(QColor("white"))
    p.drawEllipse(QRectF(16 * s, 4 * s, 68 * s, 82 * s))

    # 눈
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(QColor("#7a7a7a"))
    p.drawEllipse(QPointF(40 * s, 45 * s), 3.6 * s, 3.6 * s)
    p.drawEllipse(QPointF(62 * s, 45 * s), 3.6 * s, 3.6 * s)

    # 입
    p.setPen(line)
    p.setBrush(Qt.BrushStyle.NoBrush)
    mouth = QPainterPath()
    mouth.moveTo(28 * s, 52 * s)
    mouth.quadTo(52 * s, 82 * s, 76 * s, 52 * s)
    p.drawPath(mouth)

    # 손 (윗부분만 둥글게, 아래는 작업 표시줄 윗선에 걸침)
    p.setBrush(QColor("white"))
    for x in (6, 68):
        hand = QPainterPath()
        hand.moveTo(x * s, 96 * s)
        hand.cubicTo((x - 2) * s, 70 * s, (x + 28) * s, 70 * s, (x + 26) * s, 96 * s)
        p.drawPath(hand)
    p.end()
    return pm


def pixmap_to_b64(pm, max_side=128):
    small = pm.scaled(max_side, max_side, Qt.AspectRatioMode.KeepAspectRatio,
                      Qt.TransformationMode.SmoothTransformation)
    buf = QBuffer()
    buf.open(QIODevice.OpenModeFlag.WriteOnly)
    small.save(buf, "PNG")
    data = bytes(buf.data())
    buf.close()
    return base64.b64encode(data).decode("ascii")


def is_animated_gif(data):
    if not data or not data.startswith(b"GIF8"):
        return False
    buf = QBuffer()
    buf.setData(QByteArray(data))
    buf.open(QIODevice.OpenModeFlag.ReadOnly)
    m = QMovie(buf)
    ok = m.isValid() and m.frameCount() != 1     # frameCount 가 0(모름)이어도 움직이는 것으로 취급
    buf.close()
    return ok


TEXT_FLAGS = Qt.TextFlag.TextWordWrap.value | Qt.AlignmentFlag.AlignHCenter.value


class Sprite(QObject):
    """화면에 그려지는 캐릭터 하나 (나 또는 친구)"""

    def __init__(self, widget, pixmap, size, uid=None, name=""):
        super().__init__(widget)
        self.w = widget
        self.uid = uid
        self.name = name
        self.online = True
        self.image_ver = None
        self.status = ""             # 상태 메시지
        self.np = ""                 # 지금 듣는 노래
        self.hiding = False          # 숨바꼭질로 숨은 중
        self.wx = None               # 친구가 올린 날씨·문구 (마우스를 올리면 보임)
        self.bday = ""               # 친구 생일 "MM-DD"
        self.focus_end = 0           # 집중 끝나는 서버 시각(ms), 0이면 집중 안 함
        self.lean = 0                # 같이 잘 때 기대는 방향 (-1 왼쪽, 1 오른쪽)
        self.launching = False       # 위로 발사 중 (따로 띄운 창에서 그림)
        self.motion = None           # (종류, 시작 시각, 길이, 방향) — 인사·하이파이브
        self.sleeping = False        # 밤 모드로 조는 중
        self.size = size
        self.base = pixmap
        self.scaled = pixmap
        self.movie = None
        self._mbuf = None
        self.squash = 0.0
        self.slot = QRectF()
        self.bubble_text = None
        self.bubble_path = None
        self.bubble_text_rect = QRectF()
        self.bubble_rect = QRectF()
        self.bubble_queue = []
        self.bubble_timer = QTimer(self)
        self.bubble_timer.setSingleShot(True)
        self.bubble_timer.timeout.connect(self.clear_bubble)
        self.anim = QVariantAnimation(self)
        self.anim.valueChanged.connect(self._on_anim)
        self._rescale()

    def _on_anim(self, v):
        self.squash = float(v)
        self.w.update()

    # 이미지
    def set_pixmap(self, pm):
        self._stop_movie()
        self.base = pm
        self._rescale()
        self.w.update()

    def set_movie(self, data):
        """움직이는 GIF (bytes). 실패하면 False"""
        self._stop_movie()
        buf = QBuffer(self)
        buf.setData(QByteArray(data))
        buf.open(QIODevice.OpenModeFlag.ReadOnly)
        movie = QMovie(buf, QByteArray(), self)
        if not movie.isValid():
            buf.close()
            return False
        self._mbuf, self.movie = buf, movie
        movie.frameChanged.connect(self._on_frame)
        movie.start()
        self._on_frame()
        return True

    def _stop_movie(self):
        if self.movie is not None:
            self.movie.stop()
            self.movie.deleteLater()
            self.movie = None
        if self._mbuf is not None:
            self._mbuf.close()
            self._mbuf.deleteLater()
            self._mbuf = None

    def _on_frame(self, *_):
        if self.movie is None:
            return
        pm = self.movie.currentPixmap()
        if not pm.isNull():
            self.base = pm
            self._rescale()
            self.w.update()

    def set_size(self, size):
        self.size = size
        self._rescale()

    def _rescale(self):
        dpr = max(1.0, self.w.devicePixelRatioF())
        t = max(8, int(self.size * dpr))
        self.scaled = self.base.scaled(t, t, Qt.AspectRatioMode.KeepAspectRatio,
                                       Qt.TransformationMode.SmoothTransformation)

    def draw_size(self):
        iw, ih = max(1, self.scaled.width()), max(1, self.scaled.height())
        k = min(self.size / iw, self.size / ih)
        return iw * k, ih * k

    def image_rect(self):
        """눌림 효과 없는 상태의 그림 영역"""
        dw, dh = self.draw_size()
        cx = self.slot.center().x()
        if self.w.flipped:
            return QRectF(cx - dw / 2, self.slot.top(), dw, dh)
        return QRectF(cx - dw / 2, self.slot.bottom() - dh, dw, dh)

    # 키캡 눌림 / 뵤잉
    def press(self):
        self.anim.stop()
        self.anim.setStartValue(self.squash)
        self.anim.setEndValue(0.22)
        self.anim.setDuration(80)
        self.anim.setEasingCurve(QEasingCurve(QEasingCurve.Type.OutQuad))
        self.anim.start()

    def release(self):
        self.anim.stop()
        curve = QEasingCurve(QEasingCurve.Type.OutElastic)
        curve.setAmplitude(1.0)
        curve.setPeriod(0.28)
        self.anim.setStartValue(self.squash if self.squash > 0.05 else 0.22)
        self.anim.setEndValue(0.0)
        self.anim.setDuration(850)
        self.anim.setEasingCurve(curve)
        self.anim.start()

    def settle(self):
        """소리 없이 원래 모양으로 (드래그 시작 시)"""
        self.anim.stop()
        self.anim.setStartValue(self.squash)
        self.anim.setEndValue(0.0)
        self.anim.setDuration(120)
        self.anim.setEasingCurve(QEasingCurve(QEasingCurve.Type.OutQuad))
        self.anim.start()

    def bop(self, strength):
        """키보드 칠 때 작게 도잉"""
        self.anim.stop()
        curve = QEasingCurve(QEasingCurve.Type.OutElastic)
        curve.setAmplitude(1.0)
        curve.setPeriod(0.3)
        self.anim.setStartValue(max(strength, self.squash))
        self.anim.setEndValue(0.0)
        self.anim.setDuration(450)
        self.anim.setEasingCurve(curve)
        self.anim.start()

    def boing(self):
        self.squash = 0.22
        self.release()

    # 인사 · 하이파이브 · 졸기 움직임 (그림 한 장을 기울이고 띄워서 만듦)
    def start_motion(self, kind, dur, direction=0):
        self.motion = (kind, time.monotonic(), dur, direction)
        self.w.motion_started(dur)

    def motion_offset(self):
        """(기울기 각도, 좌우 이동, 위로 뜨는 양)"""
        rot = dx = up = 0.0
        now = time.monotonic()
        if self.motion:
            kind, t0, dur, d = self.motion
            k = (now - t0) / dur
            if k >= 1:
                self.motion = None
            elif kind == "wave":          # 손 흔들듯 좌우로 갸웃갸웃 + 살짝 폴짝
                rot = 14 * math.sin(k * math.pi * 6) * (1 - k)
                up = self.size * 0.08 * abs(math.sin(k * math.pi * 3))
            elif kind == "charge":        # 꾹 누르는 중: 점점 세게 부르르 (발사 준비)
                dx = self.size * 0.05 * k * math.sin(now * 70)
                rot = 3 * k * math.sin(now * 55)
            elif kind == "angry":         # 친구 캐릭터 쓰다듬기: 부들부들 화냄
                dx = self.size * 0.06 * math.sin(k * math.pi * 18) * (1 - k * 0.5)
                up = self.size * 0.06 * abs(math.sin(k * math.pi * 3))
                rot = 4 * math.sin(k * math.pi * 18)
            elif kind == "happy":         # 쓰다듬기: 좋아서 살랑살랑
                rot = 8 * math.sin(k * math.pi * 4) * (1 - k)
                up = self.size * 0.05 * abs(math.sin(k * math.pi * 4))
            elif kind == "dizzy":         # 우다다 연타: 비틀비틀
                rot = 24 * math.sin(k * math.pi * 10) * (1 - k)
                dx = self.size * 0.07 * math.sin(k * math.pi * 14) * (1 - k)
            elif kind == "walk":          # 같이 산책: 나란히 통통 걸어갔다가 돌아옴
                dx = (1 if d >= 0 else -1) * self.size * 0.15 * math.sin(k * math.pi * 2)
                up = self.size * 0.05 * abs(math.sin(k * math.pi * 16))
                rot = 5 * math.sin(k * math.pi * 16)
            elif kind == "sad":           # 가위바위보 졌을 때: 시무룩
                e = math.sin(math.pi * k)
                rot = -7 * e
                up = -self.size * 0.04 * e
            elif kind == "hug":           # 안아주기: 서로 쪽으로 다가가 꼭
                e = math.sin(math.pi * k)
                dx = d * self.size * 0.22 * e
                up = self.size * 0.03 * e
                rot = d * 8 * e
            elif kind == "jump":          # 놀래키기 당함: 깜짝 펄쩍
                up = self.size * 0.45 * math.sin(math.pi * k)
                rot = 12 * math.sin(k * math.pi * 6) * (1 - k)
            elif kind == "shiver":        # 눈 털어내기: 부르르
                dx = self.size * 0.05 * math.sin(now * 70) * (1 - k)
            elif kind == "cold":          # 눈 덮인 채 오들오들
                dx = self.size * 0.012 * math.sin(now * 45)
            elif kind == "sway":          # 손잡고 살랑살랑
                rot = 6 * math.sin(now * 3.5)
                up = self.size * 0.02 * abs(math.sin(now * 3.5))
            elif kind == "yawn":          # 하품: 쭉 늘어지며 뒤로 젖힘
                e = math.sin(math.pi * k)
                up = self.size * 0.05 * e
                rot = -5 * e
            elif kind == "hifive":        # 친구 쪽으로 폴짝 뛰며 기울기
                e = math.sin(math.pi * max(0.0, k))
                dx = d * self.size * 0.2 * e
                up = self.size * 0.22 * e
                rot = d * 16 * e
        if self.sleeping and self.motion is None and (self.online or not self.uid):      # 꾸벅꾸벅
            ph = now * 2 * math.pi / 2.8
            rot = 6 * math.sin(ph)
            if self.lean:                                # 옆 친구도 자면 서로 기대어 잠
                rot = self.lean * 12 + 3 * math.sin(ph)
                dx = self.lean * self.size * 0.1
            up = -self.size * 0.02 * (0.5 + 0.5 * math.sin(ph * 2))
        return rot, dx, up

    def motion_stretch(self):
        """볼 꼬집기: 옆으로 쭉 늘어났다가 띠용 돌아옴 (0~1)"""
        if not self.motion or self.motion[0] != "stretch":
            return 0.0
        _kind, t0, dur, _d = self.motion
        k = (time.monotonic() - t0) / dur
        if k >= 1:
            return 0.0
        return math.sin(math.pi * k) if k < 0.5 else math.cos((k - 0.5) * math.pi * 8) * (1 - k) * 2

    def _paint_snow(self, p, x, y, w, h):
        """눈뭉치 맞음: 하얀 눈이 덮여 있음"""
        left = getattr(self, "snow_until", 0.0) - time.monotonic()
        if left <= 0:
            return
        p.save()
        p.setOpacity(0.88 * min(1.0, left / 0.3))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(255, 255, 255))
        for fx, fy, fr in ((0.3, 0.2, 0.3), (0.62, 0.16, 0.34), (0.46, 0.38, 0.38), (0.22, 0.55, 0.26),
                           (0.74, 0.5, 0.3), (0.5, 0.7, 0.3)):
            r = fr * min(w, h)
            p.drawEllipse(QRectF(x + fx * w - r / 2, y + fy * h - r / 2, r, r))
        p.restore()

    def _head_box(self):
        """그림에서 실제로 보이는 머리 꼭대기 (투명한 여백 빼고) → (위 비율, 가운데 x 비율, 폭 비율)"""
        img_w, img_h = self.scaled.width(), self.scaled.height()
        key = (img_w, img_h)
        now = time.monotonic()
        if getattr(self, "_head_key", None) == key and now - getattr(self, "_head_t", 0.0) < 5:
            return self._head
        res = (0.0, 0.5, 1.0)
        img = self.scaled.toImage()
        if img_w > 0 and img_h > 0 and img.hasAlphaChannel():
            step = max(1, min(img_w, img_h) // 60)
            top = None
            for yy in range(0, img_h, step):
                if any(img.pixelColor(xx, yy).alpha() > 60 for xx in range(0, img_w, step)):
                    top = yy
                    break
            if top is not None:
                xs = [xx for yy in range(top, min(img_h, top + max(step, img_h // 4)), step)
                      for xx in range(0, img_w, step) if img.pixelColor(xx, yy).alpha() > 60]
                res = (top / img_h, (min(xs) + max(xs)) / 2 / img_w, max(0.3, (max(xs) - min(xs) + step) / img_w))
        self._head_key, self._head_t, self._head = key, now, res
        return res

    def _paint_hat(self, p, x, y, w, h):
        """명절 이벤트 모자 (그림 왼쪽 위가 x, y. 머리 위쪽은 -y 방향)"""
        kind = self.w.event_hat()
        if not kind:
            return
        ht, hx, hw = self._head_box()
        s = min(w, h) * max(0.55, min(1.0, hw))
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        ox, oy = self.w.deco_off(self, "hat")      # 직접 옮긴 위치
        p.translate(ox, -oy if self.w.flipped else oy)
        p.translate(x + hx * w + s * 0.06, y + ht * h + s * 0.08)
        p.rotate(10)
        lw = max(1.0, s * 0.014)
        if kind == "santa":                       # 산타 모자
            bw = s * 0.62
            cone = QPainterPath(QPointF(-bw * 0.42, 0))
            cone.quadTo(QPointF(-bw * 0.1, -s * 0.5), QPointF(s * 0.32, -s * 0.34))
            cone.quadTo(QPointF(s * 0.12, -s * 0.2), QPointF(bw * 0.42, 0))
            cone.closeSubpath()
            p.setPen(QPen(QColor(120, 10, 10), lw))
            p.setBrush(QColor("#d32f2f"))
            p.drawPath(cone)
            p.setPen(QPen(QColor(205, 205, 205), lw))
            p.setBrush(QColor(255, 255, 255))
            p.drawRoundedRect(QRectF(-bw / 2, -s * 0.07, bw, s * 0.14), s * 0.07, s * 0.07)
            r = s * 0.085
            p.drawEllipse(QRectF(s * 0.32 - r, -s * 0.34 - r, 2 * r, 2 * r))
        else:                                     # 고깔모자
            bw = s * 0.42
            tip = QPointF(s * 0.02, -s * 0.5)
            cone = QPainterPath(QPointF(-bw / 2, 0))
            cone.lineTo(tip)
            cone.lineTo(QPointF(bw / 2, 0))
            cone.quadTo(QPointF(0, s * 0.07), QPointF(-bw / 2, 0))
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor("#7e57c2"))
            p.drawPath(cone)
            p.save()
            p.setClipPath(cone)
            p.setPen(QPen(QColor("#ffd54f"), s * 0.06))
            for i in range(-4, 5):
                yy = -s * 0.25 + i * s * 0.13
                p.drawLine(QPointF(-s * 0.4, yy + s * 0.12), QPointF(s * 0.4, yy - s * 0.12))
            p.restore()
            p.setPen(QPen(QColor(70, 40, 120), lw))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawPath(cone)
            r = s * 0.065
            p.setPen(QPen(QColor(200, 140, 0), lw))
            p.setBrush(QColor("#ffca28"))
            p.drawEllipse(QRectF(tip.x() - r, tip.y() - r, 2 * r, 2 * r))
        p.restore()

    def paint(self, p):
        if self.launching or self.hiding:
            return
        dw, dh = self.draw_size()
        sq = max(-0.35, min(0.3, self.squash + self.w.breath(self)))
        w, h = dw * (1 + sq * 0.6), dh * (1 - sq)
        st = self.motion_stretch()
        if st:
            w, h = w * (1 + 0.55 * st), h * (1 - 0.15 * st)
        cx = self.slot.center().x()
        src = QRectF(0, 0, self.scaled.width(), self.scaled.height())
        rot, dx, up = self.motion_offset()
        p.setOpacity(1.0 if self.online else 0.4)
        p.save()
        if self.w.flipped:      # 위쪽 선에 거꾸로 매달림 (손이 선에 닿도록 뒤집음)
            top = self.slot.top()
            p.translate(cx + dx, top + up)
            p.rotate(-rot)
            p.save()
            p.translate(-w / 2, h)
            p.scale(1, -1)
            p.drawPixmap(QRectF(0, 0, w, h), self.scaled, src)
            self._paint_snow(p, 0, 0, w, h)
            self._paint_hat(p, 0, 0, w, h)
            p.restore()
            dot_y = top + dh
        else:
            bottom = self.slot.bottom()
            p.translate(cx + dx, bottom - up)
            p.rotate(rot)
            p.drawPixmap(QRectF(-w / 2, -h, w, h), self.scaled, src)
            self._paint_snow(p, -w / 2, -h, w, h)
            self._paint_hat(p, -w / 2, -h, w, h)
            dot_y = bottom - dh
        p.restore()
        p.setOpacity(1.0)
        if self.uid or getattr(self.w, "net", None):   # 접속 상태 점 (친구, 그리고 친구 기능을 쓰면 내 곰람이도)
            d = max(7.0, self.size * 0.15)
            p.setPen(QPen(QColor("white"), 1.5))
            p.setBrush(QColor("#38c75a") if self.online else QColor("#9e9e9e"))
            p.drawEllipse(QRectF(cx + dw / 2 - d, dot_y - (d if self.w.flipped else 0), d, d))

    # 말풍선
    def set_bubble(self, text, ms, queue=False):
        """queue=True 면 지금 말풍선이 끝난 뒤에 순서대로 보여줌"""
        if queue and self.bubble_text:
            self.bubble_queue.append((text, ms))
            return
        self.bubble_text = text
        if ms > 0:
            self.bubble_timer.start(ms)
        else:                       # 누를 때까지 떠 있음
            self.bubble_timer.stop()
        self.w.place()              # 긴 말풍선이면 창 높이도 맞춤

    def clear_bubble(self):
        if self.bubble_queue:
            text, ms = self.bubble_queue.pop(0)
            self.bubble_text = None
            self.set_bubble(text, ms)
            return
        self.bubble_text = None
        self.bubble_path = None
        self.bubble_rect = QRectF()
        self.w.place()


class KeyHook:
    """Windows: 어떤 프로그램에서든 키를 누르면 알려줌.
    어떤 키를 눌렀는지는 기록하지 않고 '눌렸다'는 사실만 씀. 꾹 누르고 있는 반복 입력은 무시."""

    def __init__(self, on_press):
        self.on_press = on_press
        self.hook = None
        self.down = set()
        self._proc = None

    def start(self):
        if sys.platform != "win32" or self.hook:
            return bool(self.hook)
        try:
            import ctypes
            from ctypes import wintypes
            u, k = ctypes.windll.user32, ctypes.windll.kernel32
            LRESULT = ctypes.c_ssize_t
            HOOKPROC = ctypes.WINFUNCTYPE(LRESULT, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM)

            class KBD(ctypes.Structure):
                _fields_ = [("vkCode", wintypes.DWORD), ("scanCode", wintypes.DWORD), ("flags", wintypes.DWORD),
                            ("time", wintypes.DWORD), ("dwExtraInfo", ctypes.c_size_t)]

            u.SetWindowsHookExW.restype = wintypes.HHOOK
            u.SetWindowsHookExW.argtypes = [ctypes.c_int, HOOKPROC, wintypes.HINSTANCE, wintypes.DWORD]
            u.CallNextHookEx.restype = LRESULT
            u.CallNextHookEx.argtypes = [wintypes.HHOOK, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM]
            u.UnhookWindowsHookEx.argtypes = [wintypes.HHOOK]
            k.GetModuleHandleW.restype = wintypes.HMODULE
            k.GetModuleHandleW.argtypes = [wintypes.LPCWSTR]

            def proc(code, wparam, lparam):
                try:
                    if code == 0:
                        vk = ctypes.cast(lparam, ctypes.POINTER(KBD)).contents.vkCode
                        if wparam in (0x100, 0x104):          # WM_KEYDOWN / WM_SYSKEYDOWN
                            if vk not in self.down:
                                self.down.add(vk)
                                self.on_press()
                        elif wparam in (0x101, 0x105):        # WM_KEYUP / WM_SYSKEYUP
                            self.down.discard(vk)
                except Exception:
                    pass
                return u.CallNextHookEx(None, code, wparam, lparam)

            self._u = u
            self._proc = HOOKPROC(proc)            # 참조를 들고 있어야 함
            self.hook = u.SetWindowsHookExW(13, self._proc, k.GetModuleHandleW(None), 0)   # WH_KEYBOARD_LL
            if not self.hook:
                log("키보드 감지를 켜지 못했어요")
            return bool(self.hook)
        except Exception as e:
            log(f"키보드 감지 실패: {e}")
            self.hook = None
            return False

    def stop(self):
        if self.hook:
            try:
                self._u.UnhookWindowsHookEx(self.hook)
            except Exception:
                pass
            self.hook = None
            self.down.clear()


STYLE = """
    QWidget { background: #f4f1ec; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', 'Segoe UI Emoji', 'Apple Color Emoji', 'Noto Color Emoji', sans-serif; font-size: 10pt; }
    QTabWidget::pane { border: 1px solid #ddd6cc; border-radius: 8px; background: #fbf9f6; top: -1px; }
    QTabBar::tab { background: #e9e3da; padding: 7px 14px; border-top-left-radius: 8px; border-top-right-radius: 8px;
                   margin-right: 2px; }
    QTabBar::tab:selected { background: #fbf9f6; font-weight: bold; }
    QLineEdit, QComboBox, QSpinBox { background: #ffffff; border: 1px solid #cfc6b8; border-radius: 6px; padding: 4px 6px; }
    QLineEdit { font-family: 'Segoe UI Emoji', 'Malgun Gothic', 'Apple SD Gothic Neo', 'Apple Color Emoji', 'Noto Color Emoji', sans-serif; }
    QPushButton { background: #7d6a5a; color: white; border: none; border-radius: 6px; padding: 5px 12px; }
    QPushButton:hover { background: #6a594b; }
    QPushButton#danger { background: #c0574b; }
    QPushButton#light { background: #e3dbcf; color: #4a3f36; }
    QLabel#hint { color: #9a8f82; font-size: 9pt; }
    QLabel#title { font-weight: bold; color: #5a4a3d; padding-top: 10px; padding-bottom: 2px; font-size: 11pt;
                   border-bottom: 1px solid #ddd6cc; }
    QListWidget#nav { background: #ebe5dc; border: none; border-radius: 10px; padding: 6px; font-size: 10.5pt;
                      font-family: 'Segoe UI Emoji', 'Malgun Gothic', 'Apple SD Gothic Neo', sans-serif; }
    QListWidget#nav::item { padding: 9px 8px; border-radius: 8px; color: #4a3f36; }
    QListWidget#nav::item:hover { background: #ded5c8; }
    QListWidget#nav::item:selected { background: #7d6a5a; color: white; }
"""


def checkbox_style():
    """체크 상자를 진하게: 갈색 테두리, 체크하면 갈색 바탕에 흰 체크"""
    check = bundled_path("check.svg").replace("\\", "/")
    img = f"image: url({check});" if check else ""
    return ("QCheckBox { spacing: 8px; color: #3b3129; }"
            "QCheckBox::indicator { width: 18px; height: 18px; border: 2px solid #7d6a5a; border-radius: 4px;"
            " background: #ffffff; }"
            "QCheckBox::indicator:hover { border-color: #5a4a3d; }"
            f"QCheckBox::indicator:checked {{ background: #7d6a5a; {img} }}")


def _row(*widgets):
    box = QWidget()
    lay = QHBoxLayout(box)
    lay.setContentsMargins(0, 0, 0, 0)
    for w in widgets:
        if isinstance(w, str):
            lay.addStretch(1)
        else:
            lay.addWidget(w)
    return box


def _hint(text):
    lb = QLabel(text)
    lb.setObjectName("hint")
    lb.setWordWrap(True)
    return lb


class SettingsWindow(QWidget):
    """모든 설정을 한 창에서. 창을 닫으면 자동으로 저장·적용."""

    SOUND_ROWS = (("정각 알람음", "chime_sound", "custom_chime"),
                  ("내 곰람이 누를 때 (친구도 들음)", "click_sound", "custom_click"),
                  ("받은 메시지 기본 소리", "message_sound", "custom_msg"),
                  ("내 메시지 소리 (친구가 들음)", "send_msg_sound", "custom_smsg"))

    def __init__(self, owner):
        super().__init__(None, Qt.WindowType.Window)
        self.o = owner
        self.setWindowTitle(f"{APP_NAME} 설정")
        self.resize(600, 580)
        scr = QGuiApplication.primaryScreen()
        if scr is not None:                # 화면이 작으면 창도 화면 안에 들어오게
            self.resize(600, max(320, min(580, scr.availableGeometry().height() - 80)))
        self.setStyleSheet(STYLE + checkbox_style())
        self.fedits = {}            # 친구 uid -> 바꾼 설정 (닫을 때 저장)
        self.cur_uid = None
        lay = QVBoxLayout(self)
        lay.setContentsMargins(12, 12, 12, 12)
        body = QHBoxLayout()               # 왼쪽 메뉴를 누르면 오른쪽에 그 설정만 보임
        body.setSpacing(10)
        self.nav = QListWidget()
        self.nav.setObjectName("nav")
        self.nav.setFixedWidth(150)
        self.stack = QStackedWidget()
        self.nav.currentRowChanged.connect(self.stack.setCurrentIndex)
        body.addWidget(self.nav)
        body.addWidget(self.stack, 1)
        lay.addLayout(body, 1)
        self._build_character()
        self._build_alarm()
        self._build_sound()
        self._build_friends()
        self._build_general()
        bottom = _row(_hint("창을 닫으면 자동으로 저장돼요."), "stretch")
        btn = QPushButton("저장하고 닫기")
        btn.clicked.connect(self.close)
        bottom.layout().addWidget(btn)
        lay.addWidget(bottom)

    # ---------- 탭 만들기
    def _tab(self, name, key):
        page = QWidget()
        form = QFormLayout(page)
        form.setContentsMargins(14, 14, 14, 14)
        form.setVerticalSpacing(10)
        form.setLabelAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        sc = QScrollArea()                 # 내용이 길어도 아래 '저장하고 닫기' 버튼이 항상 보이게
        sc.setWidgetResizable(True)
        sc.setFrameShape(QFrame.Shape.NoFrame)
        sc.setWidget(page)
        sc.setProperty("key", key)
        self.stack.addWidget(sc)
        it = QListWidgetItem(name)
        it.setData(Qt.ItemDataRole.UserRole, key)
        self.nav.addItem(it)
        if self.nav.count() == 1:
            self.nav.setCurrentRow(0)
        return form

    @staticmethod
    def _section(f, text):
        t = QLabel(text)
        t.setObjectName("title")
        f.addRow(t)

    def _build_character(self):
        f = self._tab("🐻  캐릭터", "character")
        self._section(f, "모습")
        self.preview = QLabel()
        self.preview.setFixedSize(96, 96)
        self.preview.setAlignment(Qt.AlignmentFlag.AlignCenter)
        b1, b2 = QPushButton("이미지 바꾸기…"), QPushButton("기본 캐릭터로")
        b2.setObjectName("light")
        b1.clicked.connect(lambda: (self.o._change_image(), self._refresh_preview()))
        b2.clicked.connect(lambda: (self.o._reset_image(), self._refresh_preview()))
        f.addRow(self.preview, _row(b1, b2, "stretch"))
        f.addRow("", _hint("PNG(배경 투명 추천)나 GIF. 그림 맨 아래가 작업 표시줄 선에 닿아요."))
        self.size_cb = QComboBox()
        for label, v in SIZES:
            self.size_cb.addItem(f"{label} ({v}px)", v)
        f.addRow("크기", self.size_cb)
        self._section(f, "저장한 캐릭터")
        self.preset_cb = QComboBox()
        self.preset_cb.setMinimumWidth(120)
        pl, pd = QPushButton("불러오기"), QPushButton("삭제")
        pl.setObjectName("light")
        pd.setObjectName("light")
        pl.clicked.connect(self._load_preset)
        pd.clicked.connect(self._delete_preset)
        f.addRow("저장한 캐릭터", _row(self.preset_cb, pl, pd))
        ps = QPushButton("지금 캐릭터 저장…")
        ps.clicked.connect(self._save_preset)
        f.addRow("", _row(ps, "stretch"))
        f.addRow("", _hint("그림·소리·알림 횟수·음량·이모지·말풍선 문구·놀기 대사 같은 지금 설정을 통째로 저장해 두고 다시 불러올 수 있어요."))
        self._section(f, "화면 위치")
        self.screen_cb = QComboBox()
        f.addRow("표시할 모니터", self.screen_cb)
        rp = QPushButton("위치 초기화")
        rp.setObjectName("light")
        rp.clicked.connect(self.o._reset_position)
        f.addRow("위치", _row(rp, "stretch"))
        f.addRow("", _hint("좌우 위치는 캐릭터를 잡고 끌어서 옮겨요."))

        f = self._tab("✨  움직임", "motion")
        self._section(f, "평소 움직임")
        self.breathe_ck = QCheckBox("가만히 있을 때 말랑말랑 숨쉬기")
        f.addRow("", self.breathe_ck)
        self.kb_cb = QComboBox()
        for label, v in TYPE_BOUNCES:
            self.kb_cb.addItem(label, v)
        if sys.platform != "win32":
            self.kb_cb.setEnabled(False)
        f.addRow("키보드 칠 때 도잉도잉", self.kb_cb)
        self._section(f, "누를 때")
        self.emoji_edit = QLineEdit()
        self.emoji_edit.setMaxLength(60)
        self.emoji_edit.setPlaceholderText("예: ❤️ 💕 ✨")
        self.emoji_edit.setStyleSheet("QLineEdit { font-family: 'Segoe UI Emoji', 'Apple Color Emoji', "
                                      "'Noto Color Emoji', 'Malgun Gothic'; font-size: 12pt; }")
        self.emoji_prev = QLabel()
        self.emoji_prev.setMinimumHeight(24)
        self.emoji_edit.textChanged.connect(self._emoji_preview)
        pick = QPushButton("고르기…")
        pick.setObjectName("light")
        pick.clicked.connect(self._pick_click_emoji)
        f.addRow("누르면 나오는 이모지", _row(self.emoji_edit, pick))
        f.addRow("미리보기", self.emoji_prev)
        f.addRow("", _hint("띄어쓰기로 여러 개 넣으면 섞여서 나와요. 비우면 안 나와요."))
        self.fur_ck = QCheckBox("누르면 털 날리기")
        self.fur_btn = QPushButton()
        self.fur_btn.setObjectName("light")
        self.fur_btn.setFixedWidth(110)
        self.fur_btn.clicked.connect(self._pick_fur_color)
        self._fur_color = DEFAULT_CONFIG["fur_color"]
        f.addRow("", _row(self.fur_ck, self.fur_btn, "stretch"))
        self.dizzy_edit = QLineEdit()
        self.dizzy_edit.setMaxLength(30)
        pv_dizzy = QPushButton("미리보기")
        pv_dizzy.setObjectName("light")
        pv_dizzy.clicked.connect(lambda: self.o.play_dizzy(self.dizzy_edit.text().strip()))
        f.addRow("연타 반응 문구", _row(self.dizzy_edit, self._emoji_btn(self.dizzy_edit), pv_dizzy))
        f.addRow("", _hint("2초 안에 6번 우다다 누르면 비틀비틀하며 하는 말이에요."))
        f = self._tab("🌙  하루", "daily")
        self._section(f, "밤 모드")
        self.night_ck = QCheckBox("밤 모드 (밤에 꾸벅꾸벅 졸기)")
        f.addRow("", self.night_ck)
        self.night_from, self.night_to = QSpinBox(), QSpinBox()
        for sp in (self.night_from, self.night_to):
            sp.setButtonSymbols(QSpinBox.ButtonSymbols.NoButtons)
            sp.setRange(0, 23)
            sp.setSuffix(" 시")
            sp.setFixedWidth(64)
        pv_sleep = QPushButton("미리보기")
        pv_sleep.setObjectName("light")
        pv_sleep.clicked.connect(self.o.preview_sleep)
        f.addRow("조는 시간", _row(self.night_from, QLabel("부터"), self.night_to, QLabel("까지"), "stretch", pv_sleep))
        self.wake_sp = QSpinBox()
        self.wake_sp.setButtonSymbols(QSpinBox.ButtonSymbols.NoButtons)
        self.wake_sp.setRange(1, 180)
        self.wake_sp.setSuffix(" 분")
        self.wake_sp.setFixedWidth(70)
        f.addRow("깨우면", _row(self.wake_sp, QLabel("동안 깨어 있기"), "stretch"))
        f.addRow("", _hint("24시간제, 자정을 넘겨도 돼요 (예: 23시~7시). 친구 화면에도 보이고, 옆자리 친구도 자면 서로 기대어 자요."))
        self._section(f, "집중 타이머")
        self.focus_sp = QSpinBox()
        self.focus_sp.setButtonSymbols(QSpinBox.ButtonSymbols.NoButtons)
        self.focus_sp.setRange(1, 180)
        self.focus_sp.setSuffix(" 분")
        self.focus_sp.setFixedWidth(70)
        f.addRow("길이", _row(self.focus_sp, "stretch"))
        f.addRow("", _hint("내 캐릭터 우클릭 → 집중 시작. 남은 시간이 머리 위에 떠요 (친구도 보여요)."))
        self._section(f, "생일")
        self.bday_m, self.bday_d = QSpinBox(), QSpinBox()
        for sp, hi, suf in ((self.bday_m, 12, " 월"), (self.bday_d, 31, " 일")):
            sp.setButtonSymbols(QSpinBox.ButtonSymbols.NoButtons)
            sp.setRange(0, hi)
            sp.setSpecialValueText("—")
            sp.setSuffix(suf)
            sp.setFixedWidth(64)
        f.addRow("내 생일", _row(self.bday_m, self.bday_d, "stretch"))
        f.addRow("", _hint("생일엔 🎂가 붙고 축하해 줘요 (친구도 보여요). 안 넣으려면 — 로 두세요."))
        self._section(f, "날씨·시각")
        self.weather_ck = QCheckBox("캐릭터에 마우스를 올리면 날씨·시각 보여주기")
        f.addRow("", self.weather_ck)
        self.weather_edit = QLineEdit()
        self.weather_edit.setMaxLength(40)
        self.weather_edit.setPlaceholderText("예: 서울, 수원시, 부산광역시")
        f.addRow("날씨 지역", self.weather_edit)
        self.weather_lb = _hint("")
        f.addRow("", self.weather_lb)
        self.whover_edit = QLineEdit()
        self.whover_edit.setMaxLength(60)
        f.addRow("마우스 올리면", _row(self.whover_edit, self._emoji_btn(self.whover_edit)))
        f.addRow("", _hint("넣을 수 있는 것: {이모지} {날씨} {기온} {지역} {시각} {인사},  / 는 줄바꿈\n"
                           "친구도 내 캐릭터에 마우스를 올려 볼 수 있어요 (지역 이름 포함).\n"
                           "날씨 정보: Open-Meteo.com (무료, CC BY 4.0)"))

    def _build_alarm(self):
        f = self._tab("⏰  정각 알림", "alarm")
        self.chime_text = QLineEdit()
        self.chime_text.setMaxLength(60)
        f.addRow("알림 말투", _row(self.chime_text, self._emoji_btn(self.chime_text)))
        f.addRow("", _hint("{오전오후} → 오전·오후,  {시} → 1~12,  {24시} → 0~23,  / → 줄바꿈\n예) {오전오후} {시}시다곰!"))
        self.count_cb = QComboBox()
        for label, v in CHIME_COUNTS:
            self.count_cb.addItem(label, v)
        f.addRow("알람 횟수", self.count_cb)
        f.addRow("", _hint("알람이 울리는 중에 캐릭터나 말풍선을 누르면 꺼져요."))

    def _build_sound(self):
        f = self._tab("🔊  소리", "sound")
        self.vol_cb = QComboBox()
        for label, v in VOLUMES:
            self.vol_cb.addItem(label, v)
        f.addRow("음량", self.vol_cb)
        self.sound_labels = {}
        for label, key, base in self.SOUND_ROWS:
            name = QLabel()
            self.sound_labels[key] = name
            ch, pl = QPushButton("바꾸기…"), QPushButton("듣기")
            pl.setObjectName("light")
            ch.clicked.connect(lambda _=False, k=key, b=base: (self.o._choose_sound(k, b), self._refresh_sounds()))
            pl.clicked.connect(lambda _=False, k=key: self._play(k))
            f.addRow(label, _row(name, "stretch", pl, ch))
        f.addRow("", _hint("wav, mp3, ogg, m4a, flac. 친구에게 들리는 소리는 200KB 이하만 전달돼요."))
        rs = QPushButton("기본 소리로 되돌리기")
        rs.setObjectName("light")
        rs.clicked.connect(lambda: (self.o._reset_sounds(), self._refresh_sounds()))
        f.addRow("", _row(rs, "stretch"))

    def _build_friends(self):
        f = self._tab("👥  친구", "friends")
        self.friend_form = f
        if not self.o.net:
            f.addRow(_hint("친구 기능이 꺼져 있어요. firebase_config.json을 넣고 exe를 다시 만들어야 해요."))
            return
        self._section(f, "친구 맺기")
        self.code_lb = QLabel()
        cp = QPushButton("복사")
        cp.setObjectName("light")
        cp.clicked.connect(self.o._copy_code)
        f.addRow("내 친구 코드", _row(self.code_lb, "stretch", cp))
        self.add_edit = QLineEdit()
        self.add_edit.setPlaceholderText("친구 코드 입력")
        ab = QPushButton("추가")
        ab.clicked.connect(self._add_friend)
        self.add_edit.returnPressed.connect(self._add_friend)
        f.addRow("친구 추가", _row(self.add_edit, ab))
        self.name_edit = QLineEdit()
        self.name_edit.setMaxLength(20)
        f.addRow("내 이름", self.name_edit)
        self.avatar_lb = QLabel()
        self.avatar_lb.setFixedSize(48, 48)
        av_ch, av_rm = QPushButton("바꾸기…"), QPushButton("지우기")
        av_rm.setObjectName("light")
        av_ch.clicked.connect(self._pick_avatar)
        av_rm.clicked.connect(lambda: (self.o.clear_my_avatar(), self._refresh_avatar()))
        f.addRow("내 프사", _row(self.avatar_lb, av_ch, av_rm, "stretch"))
        f.addRow("", _hint("친구의 대화창에서 내 메시지 옆에 동그랗게 보여요."))
        self._section(f, "보이기")
        self.online_ck = QCheckBox("친구에게 접속 중으로 보이기")
        f.addRow("", self.online_ck)
        self.share_typing_ck = QCheckBox("키보드 칠 때 뵤잉을 친구 화면에도 보여주기")
        f.addRow("", self.share_typing_ck)
        f.addRow("", _hint("친 횟수만 보내고 어떤 키인지는 안 보내요. 오프라인으로 보일 땐 항상 꺼져요."))
        self.np_ck = QCheckBox("🎵 듣고 있는 노래를 캐릭터 위에 보여주기 (친구에게도)")
        f.addRow("", self.np_ck)
        f.addRow("", _hint("재생 중인 곡 제목만 보여요. 오프라인으로 보일 땐 친구에게 안 보내요."))
        self.gap_sl = QSlider(Qt.Orientation.Horizontal)
        self.gap_sl.setRange(FRIEND_GAP_MIN, FRIEND_GAP_MAX)
        self.gap_sp = QSpinBox()
        self.gap_sp.setButtonSymbols(QSpinBox.ButtonSymbols.NoButtons)   # 화살표 버튼이 깨져 보여서 숨김
        self.gap_sp.setRange(FRIEND_GAP_MIN, FRIEND_GAP_MAX)
        self.gap_sp.setSuffix(" px")
        self.gap_sl.valueChanged.connect(self.gap_sp.setValue)
        self.gap_sp.valueChanged.connect(self.gap_sl.setValue)
        self.gap_sp.valueChanged.connect(self._gap_changed)
        f.addRow("친구와 간격", _row(self.gap_sl, self.gap_sp))
        f.addRow("", _hint("움직이면 바로 화면에 보여요. 그림 여백 때문에 멀어 보이면 - 로 줄여서 겹칠 수 있어요.\n"
                           "친구 캐릭터 하나만 옮기려면 Shift 누른 채 좌우로 끌거나, 더보기 → '이 캐릭터만 옮기기'."))
        f = self._tab("💬  말풍선 문구", "texts")
        f.addRow(_hint("문구에 / 를 넣으면 줄바꿈, 😀 버튼으로 이모지를 넣어요. 모두 친구 화면에도 보여요."))
        self._section(f, "내 캐릭터 위")
        self.status_edit = QLineEdit()
        self.status_edit.setMaxLength(STATUS_MAX)
        self.status_edit.setPlaceholderText("예: 공부 중, 잠깐 자리 비움")
        f.addRow("상태 메시지", _row(self.status_edit, self._emoji_btn(self.status_edit)))
        f.addRow("", _hint("캐릭터 머리 위에 늘 떠 있어요."))
        self._section(f, "친구에게")
        self.poke_edit = QLineEdit()
        self.poke_edit.setMaxLength(20)
        f.addRow("콕 문구", _row(self.poke_edit, self._emoji_btn(self.poke_edit)))
        self.greet_edit = QLineEdit()
        self.greet_edit.setMaxLength(20)
        pv_greet = QPushButton("미리보기")
        pv_greet.setObjectName("light")
        pv_greet.clicked.connect(lambda: self.o.preview_greet(self.greet_edit.text().strip()))
        f.addRow("켤 때 인사", _row(self.greet_edit, self._emoji_btn(self.greet_edit), pv_greet))
        f.addRow("", _hint("내가 곰람이를 켜면 친구 화면에서 손 흔들며 하는 말이에요."))
        self.hifive_edit = QLineEdit()
        self.hifive_edit.setMaxLength(20)
        pv_hf = QPushButton("미리보기")
        pv_hf.setObjectName("light")
        pv_hf.clicked.connect(lambda: self.o._play_high_five(None, self.hifive_edit.text().strip()))
        f.addRow("하이파이브 문구", _row(self.hifive_edit, self._emoji_btn(self.hifive_edit), pv_hf))
        f.addRow("", _hint("친구와 5초 안에 서로 누르면 하이파이브!"))
        self.cheer_edit = QLineEdit()
        self.cheer_edit.setMaxLength(40)
        f.addRow("응원 문구", _row(self.cheer_edit, self._emoji_btn(self.cheer_edit)))
        f.addRow("", _hint("친구 캐릭터 우클릭 → 응원하기 📣"))
        self._section(f, "쓰다듬기")
        self.pet_mood_cb = QComboBox()
        self.pet_mood_cb.addItem("좋아함 💕", "love")
        self.pet_mood_cb.addItem("화냄 💢", "angry")
        self.pet_mood_cb.currentIndexChanged.connect(self._pet_mood_changed)
        f.addRow("친구가 쓰다듬으면 반응", self.pet_mood_cb)
        self.pet_edit = QLineEdit()
        self.pet_edit.setMaxLength(30)
        f.addRow("친구가 쓰다듬으면", _row(self.pet_edit, self._emoji_btn(self.pet_edit)))
        f.addRow("", _hint("캐릭터 위에서 마우스를 좌우로 문지르면 쓰다듬기.\n"
                           "친구가 내 캐릭터를 쓰다듬으면 위에서 고른 반응과 문구가 양쪽 화면에 떠요."))
        self._section(f, "놀기 대사")
        self.line_edits = {}
        for key, label, mx in LINE_FIELDS:
            ed = QLineEdit()
            ed.setMaxLength(mx)
            self.line_edits[key] = ed
            f.addRow(label, _row(ed, self._emoji_btn(ed)))
        f.addRow("", _hint("내 캐릭터가 하는 말이에요. 친구 화면에도 그대로 떠요. '/'는 줄바꿈.\n"
                           "{이름} → 친구 이름, {일} → 못 본 날 수 (오랜만), {선물} → 받은 선물 이모지"))
        self._section(f, "명절 이벤트")
        self.event_ck = QCheckBox("명절 이벤트 켜기 (모자·장식·눈·인사)")
        f.addRow("", self.event_ck)
        for key, label, mx in EVENT_FIELDS:
            ed = QLineEdit()
            ed.setMaxLength(mx)
            self.line_edits[key] = ed
            f.addRow(label, _row(ed, self._emoji_btn(ed)))
        f.addRow("", _hint("크리스마스 12/20~26 · 연말·새해 12/27~1/3 · 설날·추석은 전날~다음날.\n"
                           "인사는 그날 처음 켤 때 내 캐릭터가 해요. 선물 상자는 친구 우클릭 → 🎮 놀기에서 보내요.\n"
                           "'선물 상자 열 때'는 선물을 보낸 친구 화면에 떠요. {선물} → 받은 물건, {이름} → 보낸 친구 이름"))
        f = self._tab("🧸  친구별 설정", "friend_each")
        self.friend_cb = QComboBox()
        self.friend_cb.currentIndexChanged.connect(self._friend_changed)
        f.addRow("친구", self.friend_cb)
        self.f_size = QComboBox()
        for label, v in FRIEND_SIZES:
            self.f_size.addItem(label, v)
        f.addRow("크기", self.f_size)
        self.f_time = QSpinBox()
        self.f_time.setButtonSymbols(QSpinBox.ButtonSymbols.NoButtons)
        self.f_time.setRange(0, 3600)
        self.f_time.setSuffix(" 초")
        self.f_time.setSpecialValueText("누를 때까지")
        f.addRow("메시지 표시 시간", self.f_time)
        self.f_mode = QComboBox()
        for label, v in (("친구가 정한 소리", "friend"), ("내 기본 소리", "mine"), ("직접 고른 소리", "custom")):
            self.f_mode.addItem(label, v)
        pick = QPushButton("직접 고르기…")
        pick.setObjectName("light")
        pick.clicked.connect(self._pick_friend_sound)
        f.addRow("알림음", _row(self.f_mode, pick))
        self.f_sound = QCheckBox("콕·메시지 알림 소리 켜기")
        f.addRow("", self.f_sound)
        self._section(f, "기념일 · 디데이")
        self.f_anniv = QDateEdit()
        self.f_anniv.setCalendarPopup(True)
        self.f_anniv.setDisplayFormat("yyyy-MM-dd")
        f.addRow("우리 기념일", self.f_anniv)
        f.addRow("", _hint("이 날을 1일로 함께한 날을 세요 (처음엔 친구가 된 날).\n100일·200일…, 1주년·2주년…에 같이 축하해요."))
        self.dd_name = QLineEdit()
        self.dd_name.setMaxLength(20)
        self.dd_name.setPlaceholderText("이름 (예: 여행)")
        self.dd_date = QDateEdit()
        self.dd_date.setCalendarPopup(True)
        self.dd_date.setDisplayFormat("yyyy-MM-dd")
        self.dd_date.setDate(QDate.currentDate())
        dd_add = QPushButton("추가")
        dd_add.clicked.connect(self._dd_add)
        f.addRow("디데이", _row(self.dd_name, self.dd_date, dd_add))
        self.dd_list = QListWidget()
        self.dd_list.setFixedHeight(84)
        dd_del = QPushButton("지우기")
        dd_del.setObjectName("light")
        dd_del.clicked.connect(self._dd_del)
        f.addRow("", _row(self.dd_list, dd_del))
        f.addRow("", _hint("디데이 날에 같이 축하하고, 캐릭터에 마우스를 올리거나 우클릭 → 📅 기념일에서 볼 수 있어요."))
        self._dd_cur = []
        chat, delete = QPushButton("대화하기"), QPushButton("친구 삭제")
        delete.setObjectName("danger")
        chat.clicked.connect(self._chat)
        delete.clicked.connect(self._delete_friend)
        f.addRow("", _row(chat, "stretch", delete))
        self.friend_widgets = [self.f_size, self.f_time, self.f_mode, pick, self.f_sound, chat, delete,
                               self.f_anniv, self.dd_name, self.dd_date, dd_add, self.dd_list, dd_del]

    def _build_general(self):
        f = self._tab("⚙️  일반", "general")
        self.auto_ck = QCheckBox("컴퓨터 시작 시 자동 실행")
        f.addRow(self.auto_ck)
        self.usage_ck = QCheckBox("⏱️ 프로그램 사용 시간 기록 (내 컴퓨터에만 저장)")
        if sys.platform == "win32":
            f.addRow(self.usage_ck)
        self.upd_ck = QCheckBox("새 버전 자동으로 확인")
        chk = QPushButton("지금 확인")
        chk.setObjectName("light")
        chk.clicked.connect(lambda: (self.o.me.set_bubble("새 버전 확인 중…", 2500), self.o.updater.check(manual=True)))
        f.addRow(_row(self.upd_ck, "stretch", chk))
        f.addRow(_hint(f"지금 버전: {APP_VERSION}"))
        self.hotkey_ck = QCheckBox("단축키 쓰기")
        f.addRow(self.hotkey_ck)
        f.addRow(_hint("\n".join(f"{name}: {desc}" for _vk, name, desc in HOTKEYS.values())))
        exp, imp = QPushButton("설정 내보내기…"), QPushButton("설정 불러오기…")
        exp.setObjectName("light")
        imp.setObjectName("light")
        exp.clicked.connect(lambda: self.o.export_backup(self))
        imp.clicked.connect(lambda: self.o.import_backup(self))
        f.addRow(_row(exp, imp, "stretch"))
        f.addRow(_hint("설정·대화 기록·친구·캐릭터를 파일 하나로 옮겨요 (새 컴퓨터로 옮길 때).\n"
                       "로그인 정보도 들어 있으니 다른 사람에게 주지 마세요."))
        q = QPushButton(f"{APP_NAME} 종료")
        q.setObjectName("danger")
        q.clicked.connect(self.o._quit)
        f.addRow(_row(q, "stretch"))

    # ---------- 값 채우기
    def reload(self):
        c = self.o.cfg
        self._refresh_preview()
        self._refresh_avatar()
        self._fill_presets()
        self._set_cb(self.size_cb, c["size"])
        self._set_cb(self.kb_cb, float(c.get("type_bounce", 0.14)))
        self.emoji_edit.setText(c.get("click_emoji", DEFAULT_CONFIG["click_emoji"]) or "")
        self.breathe_ck.setChecked(bool(c.get("breathe", True)))
        self.fur_ck.setChecked(bool(c.get("fur", True)))
        self._set_fur_color(c.get("fur_color") or DEFAULT_CONFIG["fur_color"])
        self.night_ck.setChecked(bool(c.get("night_mode", True)))
        self.dizzy_edit.setText(c.get("dizzy_text") or "어지러워…")
        self.wake_sp.setValue(self.o.wake_minutes())
        bd = c.get("birthday") or ""
        mm, dd = (int(bd[:2]), int(bd[3:])) if re.fullmatch(r"\d\d-\d\d", bd) else (0, 0)
        self.bday_m.setValue(mm)
        self.bday_d.setValue(dd)
        try:
            self.focus_sp.setValue(max(1, min(180, int(c.get("focus_minutes", 25)))))
        except (TypeError, ValueError):
            self.focus_sp.setValue(25)
        a, b = self.o.night_range()
        self.night_from.setValue(a)
        self.night_to.setValue(b)
        self.weather_ck.setChecked(bool(c.get("weather", False)))
        self.weather_edit.setText(c.get("weather_place") or "")
        self.whover_edit.setText(c.get("weather_hover") or WEATHER_HOVER_DEFAULT)
        self._weather_hint()
        self.screen_cb.clear()
        primary = QGuiApplication.primaryScreen()
        for i, sc in enumerate(QGuiApplication.screens(), 1):
            self.screen_cb.addItem(f"{i}번 모니터" + (" (주 모니터)" if sc == primary else ""),
                                   "" if sc == primary else sc.name())
        self._set_cb(self.screen_cb, c.get("screen") or "")
        self.screen_cb.setEnabled(self.screen_cb.count() > 1)
        self.chime_text.setText(c.get("chime_text") or DEFAULT_CONFIG["chime_text"])
        self._set_cb(self.count_cb, int(c.get("chime_count", 0)))
        self._set_cb(self.vol_cb, float(c.get("volume", 0.7)))
        self._refresh_sounds()
        self.auto_ck.setChecked(bool(c.get("autostart")))
        self.upd_ck.setChecked(bool(c.get("auto_update", True)))
        self.usage_ck.setChecked(bool(c.get("track_usage", True)))
        self.event_ck.setChecked(bool(c.get("events", True)))
        self.hotkey_ck.setChecked(bool(c.get("hotkeys", True)))
        if self.o.net:
            self.code_lb.setText(c.get("code") or "(연결 중)")
            self.name_edit.setText(c.get("name", ""))
            self.poke_edit.setText(c.get("poke_text") or "콕!")
            self.status_edit.setText(c.get("status") or "")
            self.greet_edit.setText(c.get("greet_text") or "왔다!")
            self.hifive_edit.setText(c.get("hifive_text") or "하이파이브!")
            self.online_ck.setChecked(bool(c.get("show_online", True)))
            self.share_typing_ck.setChecked(bool(c.get("share_typing", True)))
            self.np_ck.setChecked(bool(c.get("share_np", True)))
            self.cheer_edit.setText(c.get("cheer_text") or "화이팅!")
            mood = c.get("pet_mood") if c.get("pet_mood") in PET_DEFAULT else "love"
            self.pet_mood_cb.blockSignals(True)
            self.pet_mood_cb.setCurrentIndex(max(0, self.pet_mood_cb.findData(mood)))
            self.pet_mood_cb.blockSignals(False)
            self.pet_edit.setText(c.get("pet_text") or PET_DEFAULT[mood])
            for key, ed in self.line_edits.items():
                ed.setText((c.get("lines") or {}).get(key) or LINE_DEFAULTS[key])
            self.gap_sp.setValue(self.o.friend_gap())
            self.fedits = {}
            self.cur_uid = None
            self.friend_cb.blockSignals(True)
            self.friend_cb.clear()
            for s in sorted(self.o.friends.values(), key=lambda x: x.name):
                self.friend_cb.addItem(f"{s.name} ({'접속 중' if s.online else '오프라인'})", s.uid)
            self.friend_cb.blockSignals(False)
            self._friend_changed()

    def select(self, key, uid=None):
        if key == "friends" and uid:
            key = "friend_each"
        for i in range(self.nav.count()):
            if self.nav.item(i).data(Qt.ItemDataRole.UserRole) == key:
                self.nav.setCurrentRow(i)
        if uid and self.o.net:
            i = self.friend_cb.findData(uid)
            if i >= 0:
                self.friend_cb.setCurrentIndex(i)

    @staticmethod
    def _set_cb(cb, value):
        i = cb.findData(value)
        if i >= 0:
            cb.setCurrentIndex(i)

    def _pick_avatar(self):
        path, _ = QFileDialog.getOpenFileName(self, "프사로 쓸 그림", os.path.expanduser("~"),
                                              "이미지 (*.png *.jpg *.jpeg *.gif *.bmp *.webp)")
        if path and self.o.set_my_avatar(path):
            self._refresh_avatar()

    def _refresh_avatar(self):
        if not hasattr(self, "avatar_lb"):
            return
        pm = QPixmap(MY_AVATAR) if os.path.isfile(MY_AVATAR) else QPixmap()
        if pm.isNull():
            self.avatar_lb.setText("없음")
            self.avatar_lb.setPixmap(QPixmap())
        else:
            self.avatar_lb.setPixmap(pm.scaled(48, 48, Qt.AspectRatioMode.KeepAspectRatio,
                                               Qt.TransformationMode.SmoothTransformation))

    def _refresh_preview(self):
        pm = self.o.me.base
        self.preview.setPixmap(pm.scaled(88, 88, Qt.AspectRatioMode.KeepAspectRatio,
                                         Qt.TransformationMode.SmoothTransformation))

    def _refresh_sounds(self):
        for _, key, _b in self.SOUND_ROWS:
            v = self.o.cfg.get(key) or ""
            if not v or v == DEFAULT_CONFIG.get(key):
                text = "기본"
            else:
                text = os.path.basename(v)
                if len(text) > 18:
                    text = text[:15] + "…"
            self.sound_labels[key].setText(text)

    def _play(self, key):
        path = self.o.cfg.get(key)
        if not path:
            path = (self.o.cfg.get("click_sound") if key != "send_msg_sound" else "")
        if path:
            self.o.sound(path)

    # ---------- 친구
    def _store_friend(self):
        if self.cur_uid:
            self.fedits[self.cur_uid] = {"size": self.f_size.currentData(), "msg_time": self.f_time.value(),
                                         "sound_mode": self.f_mode.currentData(), "sound": self.f_sound.isChecked(),
                                         "anniv": self.f_anniv.date().toString("yyyy-MM-dd"),
                                         "ddays": [dict(d) for d in self._dd_cur]}

    def _fill_dd(self):
        self.dd_list.clear()
        for d in self._dd_cur:
            try:
                tx = Gomrami.dday_text(datetime.date.fromisoformat(d["date"]))
            except (ValueError, KeyError):
                tx = ""
            self.dd_list.addItem(f"{d.get('name', '')} · {d.get('date', '')}  ({tx})")

    def _dd_add(self):
        name = self.dd_name.text().strip()[:20] or "디데이"
        self._dd_cur.append({"name": name, "date": self.dd_date.date().toString("yyyy-MM-dd")})
        self._dd_cur.sort(key=lambda d: d["date"])
        del self._dd_cur[20:]
        self.dd_name.clear()
        self._fill_dd()

    def _dd_del(self):
        i = self.dd_list.currentRow()
        if 0 <= i < len(self._dd_cur):
            self._dd_cur.pop(i)
            self._fill_dd()

    def _friend_changed(self, *_):
        self._store_friend()
        uid = self.friend_cb.currentData()
        self.cur_uid = uid
        for w in self.friend_widgets:
            w.setEnabled(bool(uid))
        if not uid:
            return
        pref = dict(self.o.fpref(uid))
        pref.update(self.fedits.get(uid, {}))
        self._set_cb(self.f_size, pref["size"])
        self.f_time.setValue(int(pref["msg_time"]))
        self._set_cb(self.f_mode, pref["sound_mode"])
        self.f_sound.setChecked(bool(pref["sound"]))
        a = QDate.fromString(str(pref.get("anniv") or self.o.friendship(uid).get("since") or ""), "yyyy-MM-dd")
        self.f_anniv.setDate(a if a.isValid() else QDate.currentDate())
        self._dd_cur = [dict(d) for d in (pref.get("ddays") or []) if isinstance(d, dict) and d.get("date")]
        self._fill_dd()

    def _pick_friend_sound(self):
        s = self.o.friends.get(self.cur_uid)
        if s:
            self.o._choose_friend_sound(s)
            if self.o.fpref(s.uid)["sound_mode"] == "custom":
                self._set_cb(self.f_mode, "custom")

    def _chat(self):
        s = self.o.friends.get(self.cur_uid)
        if s:
            self.o.open_chat(s)

    def _delete_friend(self):
        s = self.o.friends.get(self.cur_uid)
        if s:
            self._store_friend()
            self.o._remove_friend(s)
            if s.uid not in self.o.friends:
                self.fedits.pop(s.uid, None)
                self.cur_uid = None
                self.friend_cb.removeItem(self.friend_cb.currentIndex())

    def _add_friend(self):
        code = self.add_edit.text().strip()
        if code and self.o.net:
            self.o.net.add_friend(code)
            self.add_edit.clear()

    # ---------- 닫을 때 저장
    # ---- 저장한 캐릭터
    def _fill_presets(self, select=None):
        self.preset_cb.clear()
        for name, folder in list_presets():
            self.preset_cb.addItem(name, folder)
        if select is not None:
            i = self.preset_cb.findText(select)
            if i >= 0:
                self.preset_cb.setCurrentIndex(i)
        if self.preset_cb.count() == 0:
            self.preset_cb.addItem("(아직 없어요)", None)

    def _save_preset(self):
        self.apply()                          # 화면에서 바꾼 값까지 포함해서 저장
        cur = self.preset_cb.currentText() if self.preset_cb.currentData() else ""
        name, ok = QInputDialog.getText(self, APP_NAME, "저장할 이름", QLineEdit.EchoMode.Normal, cur)
        name = name.strip()[:30]
        if not ok or not name:
            return
        if os.path.exists(os.path.join(_preset_folder(name), "preset.json")):
            r = QMessageBox.question(self, APP_NAME, f"'{name}'이(가) 이미 있어요. 덮어쓸까요?")
            if r != QMessageBox.StandardButton.Yes:
                return
        try:
            save_preset(self.o.cfg, name)
        except Exception as e:
            QMessageBox.warning(self, APP_NAME, f"저장하지 못했어요.\n{e}")
            return
        self._fill_presets(name)
        self.o.me.set_bubble(f"'{name}' 저장했어요!", 2500)

    def _load_preset(self):
        folder = self.preset_cb.currentData()
        if not folder:
            return
        o = self.o
        try:
            name = load_preset_into(o.cfg, folder)
        except Exception as e:
            QMessageBox.warning(self, APP_NAME, f"불러오지 못했어요.\n{e}")
            return
        o.stop_alarm()
        save_config(o.cfg)
        for k in ("chime_sound", "click_sound", "message_sound", "send_msg_sound", "friend_click_sound"):
            if o.cfg.get(k):
                preload_sound(o.cfg[k])
        o._apply_type_bounce()
        o.load_my_image()
        o.relayout()
        if o.net:
            o.net.set_image(*o.my_image_payload())
            o.net.set_sounds(*o.my_sounds_payload())
            o.net.set_emoji(o.cfg.get("click_emoji", ""))
            o.net.set_fur(o.my_fur())
            c = o.cfg
            o.net.set_texts(c.get("greet_text") or "왔다!", c.get("hifive_text") or "하이파이브!",
                            c.get("pet_text") or PET_DEFAULT.get(c.get("pet_mood"), PET_DEFAULT["love"]),
                            c.get("pet_mood", "love"), c.get("dizzy_text") or "어지러워…")
            o.net.set_status(c.get("status") or "")
            o.share_lines()
        o.me.status = o.cfg.get("status") or ""
        o.place()
        self.reload()
        self._fill_presets(name)
        o.me.set_bubble(f"'{name}' 불러왔어요!", 2500)

    def _delete_preset(self):
        folder = self.preset_cb.currentData()
        if not folder:
            return
        name = self.preset_cb.currentText()
        r = QMessageBox.question(self, APP_NAME, f"저장한 캐릭터 '{name}'을(를) 지울까요?")
        if r != QMessageBox.StandardButton.Yes:
            return
        shutil.rmtree(os.path.join(PRESET_DIR, folder), ignore_errors=True)
        self._fill_presets()

    def _set_fur_color(self, color):
        self._fur_color = QColor(color).name() if QColor(color).isValid() else DEFAULT_CONFIG["fur_color"]
        light = QColor(self._fur_color).lightness() > 140
        self.fur_btn.setText("털 색 고르기")
        self.fur_btn.setStyleSheet(f"QPushButton {{ background: {self._fur_color}; color: {'#3a2f25' if light else 'white'}; }}")

    def _pick_fur_color(self):
        col = QColorDialog.getColor(QColor(self._fur_color), self, "털 색 고르기")
        if col.isValid():
            self._set_fur_color(col.name())
            self.fur_ck.setChecked(True)

    def _pet_mood_changed(self, *_):
        """반응을 바꾸면 기본 문구도 같이 바꿈 (직접 쓴 문구는 그대로)"""
        mood = self.pet_mood_cb.currentData() or "love"
        if self.pet_edit.text().strip() in ("",) + tuple(PET_DEFAULT.values()):
            self.pet_edit.setText(PET_DEFAULT[mood])

    def _emoji_btn(self, edit):
        """문구 칸 옆 이모지 버튼 (윈도우 이모지 창(Win+.)으로 넣으면 동물 등 일부 이모지가 깨져서)"""
        b = QPushButton("😀")
        b.setObjectName("light")
        b.setFixedWidth(38)
        b.setToolTip("이모지 넣기")
        b.setStyleSheet("QPushButton { font-family: 'Segoe UI Emoji', 'Apple Color Emoji', 'Noto Color Emoji'; padding: 3px 4px; }")
        b.clicked.connect(lambda: self._open_insert_picker(edit))
        return b

    def _open_insert_picker(self, edit):
        self._ins_target = edit
        if getattr(self, "_ins_picker", None) is None:
            self._ins_picker = EmojiPicker(self, "이모지 넣기")
            self._ins_picker.picked.connect(self._insert_emoji)
        self._ins_picker.show()
        self._ins_picker.raise_()
        self._ins_picker.activateWindow()

    def _insert_emoji(self, e):
        edit = getattr(self, "_ins_target", None)
        if edit is not None:
            edit.insert(e)            # 글자 수 제한(setMaxLength)을 넘으면 Qt가 알아서 안 넣음

    def _pick_click_emoji(self):
        if getattr(self, "_picker", None) is None:
            self._picker = EmojiPicker(self, "누르면 나오는 이모지 고르기")
            self._picker.picked.connect(lambda e: self.emoji_edit.setText((self.emoji_edit.text().strip() + " " + e).strip()))
        self._picker.show()
        self._picker.raise_()
        self._picker.activateWindow()

    def _emoji_preview(self, text):
        pm = emoji_row_pixmap(text.split())
        if pm is not None:
            self.emoji_prev.setPixmap(pm)
        else:
            self.emoji_prev.clear()

    def _weather_hint(self):
        c = self.o.cfg
        geo = c.get("weather_geo") or {}
        cur = getattr(self.o, "weather_now", None)
        if not c.get("weather") or not geo or geo.get("q") != (c.get("weather_place") or ""):
            self.weather_lb.setText("지역 이름을 넣고 창을 닫으면 찾아요.")
            return
        where = geo.get("name", "") + (f" ({geo['admin']})" if geo.get("admin") and geo.get("admin") != geo.get("name") else "")
        now = ""
        if cur and cur.get("temp") is not None:
            emo, desc = describe_weather(cur.get("code"), cur.get("day", True))
            now = f" · 지금 {emo} {desc} {cur['temp']:.0f}°C"
        self.weather_lb.setText(f"찾은 곳: {where}{now}")

    def _gap_changed(self, v):
        if v != self.o.friend_gap():
            self.o.cfg["friend_gap"] = v
            self.o.place()

    def apply(self):
        o, c = self.o, self.o.cfg
        relayout = False
        if self.size_cb.currentData() != c["size"]:
            c["size"] = self.size_cb.currentData()
            relayout = True
        if self.screen_cb.currentData() is not None and self.screen_cb.currentData() != (c.get("screen") or ""):
            c["screen"] = self.screen_cb.currentData()
            relayout = True
        c["type_bounce"] = self.kb_cb.currentData()
        new_emoji = " ".join(self.emoji_edit.text().split())[:60]
        if new_emoji != c.get("click_emoji") and o.net:
            o.net.set_emoji(new_emoji)
        c["click_emoji"] = new_emoji
        c["breathe"] = self.breathe_ck.isChecked()
        old_fur = o.my_fur()
        c["fur"] = self.fur_ck.isChecked()
        c["fur_color"] = self._fur_color
        if o.my_fur() != old_fur and o.net:
            o.net.set_fur(o.my_fur())
        c["night_mode"] = self.night_ck.isChecked()
        c["night_start"], c["night_end"] = self.night_from.value(), self.night_to.value()
        old_dz = c.get("dizzy_text") or "어지러워…"
        c["dizzy_text"] = self.dizzy_edit.text().strip()[:30] or "어지러워…"
        c["wake_minutes"] = self.wake_sp.value()
        c["focus_minutes"] = self.focus_sp.value()
        mm, dd = self.bday_m.value(), self.bday_d.value()
        bd = f"{mm:02d}-{dd:02d}" if mm and dd else ""
        if bd != (c.get("birthday") or ""):
            c["birthday"] = bd
            if o.net:
                o.net.set_bday(bd)
            o.place()
        o._update_sleep()
        c["weather_hover"] = self.whover_edit.text().strip()[:60] or WEATHER_HOVER_DEFAULT
        if not self.weather_ck.isChecked():
            o.weather_now = None
        place = " ".join(self.weather_edit.text().split())[:40]
        if self.weather_ck.isChecked() != bool(c.get("weather")) or place != (c.get("weather_place") or ""):
            c["weather"] = self.weather_ck.isChecked()
            c["weather_place"] = place
            o.weather_now = None
            o.refresh_weather()
        o.share_wx()
        o.update()
        o._apply_type_bounce()
        text = self.chime_text.text().strip()
        c["chime_text"] = text or DEFAULT_CONFIG["chime_text"]
        c["chime_count"] = self.count_cb.currentData()
        c["volume"] = self.vol_cb.currentData()
        if bool(self.auto_ck.isChecked()) != bool(c.get("autostart")):
            c["autostart"] = self.auto_ck.isChecked()
            set_autostart(c["autostart"])
        c["auto_update"] = self.upd_ck.isChecked()
        c["track_usage"] = self.usage_ck.isChecked()
        if self.event_ck.isChecked() != bool(c.get("events", True)):
            c["events"] = self.event_ck.isChecked()
            o._event_day = None
        if bool(c.get("hotkeys", True)) != self.hotkey_ck.isChecked():
            c["hotkeys"] = self.hotkey_ck.isChecked()
            o._unregister_hotkeys()
            o._register_hotkeys()
        if o.net:
            name = self.name_edit.text().strip()[:20]
            if name and name != c.get("name"):
                c["name"] = name
                o.net.set_name(name)
            c["poke_text"] = self.poke_edit.text().strip()[:20] or "콕!"
            o.set_status(self.status_edit.text())
            gt = self.greet_edit.text().strip()[:20] or "왔다!"
            ht = self.hifive_edit.text().strip()[:20] or "하이파이브!"
            pm = self.pet_mood_cb.currentData() or "love"
            pt = self.pet_edit.text().strip()[:30] or PET_DEFAULT[pm]
            if (gt, ht, pt, pm) != (c.get("greet_text") or "왔다!", c.get("hifive_text") or "하이파이브!",
                                    c.get("pet_text") or PET_DEFAULT[c.get("pet_mood", "love")], c.get("pet_mood", "love")) \
                    or c["dizzy_text"] != old_dz:
                c["greet_text"], c["hifive_text"], c["pet_text"], c["pet_mood"] = gt, ht, pt, pm
                o.net.set_texts(gt, ht, pt, pm, c["dizzy_text"])
            new_lines = {k: (ed.text().strip()[:dict((a, m) for a, _l, m in LINE_FIELDS + EVENT_FIELDS)[k]] or LINE_DEFAULTS[k])
                         for k, ed in self.line_edits.items()}
            if new_lines != {k: o.my_line(k) for k in LINE_DEFAULTS}:
                c["lines"] = new_lines
                o.share_lines()
            c["share_typing"] = self.share_typing_ck.isChecked()
            if self.np_ck.isChecked() != bool(c.get("share_np", True)):
                c["share_np"] = self.np_ck.isChecked()
                QTimer.singleShot(0, o._np_tick)
            c["cheer_text"] = self.cheer_edit.text().strip()[:40] or "화이팅!"
            vis = self.online_ck.isChecked()
            if vis != bool(c.get("show_online", True)):
                c["show_online"] = vis
                o.net.set_visible(vis)
            self._store_friend()
            for uid, d in self.fedits.items():
                before = o.fpref(uid)["size"]
                c["friend_prefs"].setdefault(uid, {}).update(d)
                if d.get("size") != before:
                    relayout = True
        save_config(c)
        if relayout:
            o.relayout()

    def closeEvent(self, e):
        try:
            self.apply()
            self.o.me.set_bubble("설정을 저장했어요!", 2000)
        except Exception as ex:
            log(f"설정 저장 실패: {ex}")
        super().closeEvent(e)


class RingMenu(QWidget):
    """캐릭터 머리 위로 동그란 버튼이 무지개처럼 펼쳐지는 메뉴 (우클릭). 바깥을 누르면 닫힘"""
    STEP = 27.0       # 버튼 사이 각도

    def __init__(self, center, items, title="", flipped=False, char_h=80.0, size=80):
        super().__init__(None, Qt.WindowType.Popup | Qt.WindowType.FramelessWindowHint
                         | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.NoDropShadowWindowHint)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose)
        self.setMouseTracking(True)
        self.items = items              # [(이모지, 이름, 할 일, 누를 수 있음)]
        self.title = title
        self.hover = -1
        n = len(items)
        self.D = D = int(max(30, min(42, size * 0.42)))            # 캐릭터 크기에 맞춘 버튼 지름
        self.STEP = 27.0 if n <= 7 else 24.0
        span = self.STEP * max(0, n - 1)
        # center = 캐릭터 발(뒤집혔으면 머리) 가운데. 버튼이 캐릭터를 가리지 않고, 서로 겹치지 않게
        R = max(char_h + D / 2 + 6, (D + 6) / math.radians(self.STEP) if n > 1 else 0)
        self.R, self.flipped = R, flipped
        side = int(2 * (R + D + 40))
        self.resize(side, side)
        scr = QGuiApplication.screenAt(center) or QGuiApplication.primaryScreen()
        ag = scr.geometry()
        x = min(max(ag.left(), center.x() - side // 2), ag.right() - side)
        y = min(max(ag.top(), center.y() - side // 2), ag.bottom() - side)
        self.move(x, y)
        c = QPointF(center.x() - x, center.y() - y)
        self.c = c
        self.pos_ = []
        for i in range(n):
            ang = math.radians(90 + span / 2 - (span / (n - 1)) * i) if n > 1 else math.radians(90)
            dy = R * math.sin(ang)
            self.pos_.append(QPointF(c.x() + R * math.cos(ang), c.y() + (dy if flipped else -dy)))
        self.font_ = QFont()
        self.font_.setFamilies(["Malgun Gothic", "Apple SD Gothic Neo", "Segoe UI Emoji", "sans-serif"])
        self.font_.setPointSize(9)
        self.font_.setBold(True)

    def _at(self, pt):
        for i, q in enumerate(self.pos_):
            if (pt.x() - q.x()) ** 2 + (pt.y() - q.y()) ** 2 <= (self.D / 2 + 3) ** 2:
                return i
        return -1

    def mouseMoveEvent(self, e):
        h = self._at(e.position())
        if h != self.hover:
            self.hover = h
            self.update()

    def mousePressEvent(self, e):
        i = self._at(e.position())
        self.close()
        if i >= 0 and self.items[i][3]:
            QTimer.singleShot(0, self.items[i][2])

    def keyPressEvent(self, e):
        if e.key() == Qt.Key.Key_Escape:
            self.close()

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform
                         | QPainter.RenderHint.TextAntialiasing)
        D = self.D
        for i, (emo, _name, _fn, ok) in enumerate(self.items):
            q = self.pos_[i]
            r = QRectF(q.x() - D / 2, q.y() - D / 2, D, D)
            p.setOpacity(1.0 if ok else 0.4)
            p.setPen(QPen(QColor(90, 75, 62, 200), 2.0))
            p.setBrush(QColor("#fff7e8") if i == self.hover and ok else QColor(255, 255, 255, 245))
            big = 4 if i == self.hover and ok else 0
            p.drawEllipse(r.adjusted(-big, -big, big, big))
            pm = emoji_pixmap(emo)
            if pm is not None:
                s = D * 0.6 + big
                p.drawPixmap(fit_rect(pm, QRectF(q.x() - s / 2, q.y() - s / 2, s, s)), pm, QRectF(pm.rect()))
        p.setOpacity(1.0)
        label = self.items[self.hover][1] if self.hover >= 0 else self.title
        if label:                                      # 버튼 무지개 바깥(위)에 지금 고른 버튼 이름
            p.setFont(self.font_)
            fm = QFontMetrics(self.font_)
            w, h = fm.horizontalAdvance(label) + 18, fm.height() + 8
            off = self.R + D / 2 + 6 + h / 2
            cy = self.c.y() + off if self.flipped else self.c.y() - off
            r = QRectF(self.c.x() - w / 2, cy - h / 2, w, h)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(60, 50, 42, 225))
            p.drawRoundedRect(r, h / 2, h / 2)
            p.setPen(QColor("white"))
            p.drawText(r, Qt.AlignmentFlag.AlignCenter.value, label)


class ThrowWindow(QWidget):
    """던지기: 놓은 속도로 날아가 화면 벽에 튕기다가 원래 자리로 돌아옴"""
    FLY_S, BACK_S, G, BOUNCE, MAX_V = 2.6, 0.7, 2600.0, 0.72, 4200.0

    def __init__(self, pm, start, vel, home, screen_geo, floor_geo, on_done):
        super().__init__(None, Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint
                         | Qt.WindowType.Tool | Qt.WindowType.WindowTransparentForInput
                         | Qt.WindowType.NoDropShadowWindowHint)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents)
        self.setAttribute(Qt.WidgetAttribute.WA_ShowWithoutActivating)
        self.pm, self.on_done = pm, on_done
        self.w, self.h = pm.width(), pm.height()
        self.side = int(math.hypot(self.w, self.h)) + 6
        self.resize(self.side, self.side)
        self.x, self.y = float(start.x()), float(start.y())          # 그림 왼쪽 위 (화면 좌표)
        cl = lambda v: max(-self.MAX_V, min(self.MAX_V, float(v)))
        self.vx, self.vy = cl(vel[0]), cl(vel[1])
        self.hx, self.hy = float(home.x()), float(home.y())
        self.sg, self.fg = screen_geo, floor_geo
        self.rot = 0.0
        self.phase = "fly"
        self.t0 = self.last = time.monotonic()
        self.timer = QTimer(self)
        self.timer.setInterval(16)
        self.timer.timeout.connect(self._tick)
        self.timer.start()
        self._place()
        self.show()

    def _place(self):
        self.move(int(self.x + self.w / 2 - self.side / 2), int(self.y + self.h / 2 - self.side / 2))
        self.update()

    def step(self, dt):
        """한 칸 움직이기 (벽·천장·바닥에 튕김). 다 놀았으면 True"""
        self.vy += self.G * dt
        self.x += self.vx * dt
        self.y += self.vy * dt
        left, right = self.sg.left(), self.sg.right() + 1 - self.w
        top, bottom = self.sg.top(), self.fg.bottom() + 1 - self.h
        if self.x < left:
            self.x, self.vx = left, abs(self.vx) * self.BOUNCE
        elif self.x > right:
            self.x, self.vx = right, -abs(self.vx) * self.BOUNCE
        if self.y < top:
            self.y, self.vy = top, abs(self.vy) * self.BOUNCE
        elif self.y > bottom:
            self.y, self.vy = bottom, -abs(self.vy) * self.BOUNCE
            self.vx *= 0.88                                  # 바닥에 닿으면 조금씩 느려짐
        self.rot += self.vx * 0.3 * dt
        return self.y >= bottom - 1 and abs(self.vy) < 140 and abs(self.vx) < 80

    def _tick(self):
        now = time.monotonic()
        dt = min(0.05, now - self.last)
        self.last = now
        if self.phase == "fly":
            if self.step(dt) or now - self.t0 > self.FLY_S:     # 다 튕겼으면 원래 자리로
                self.phase, self.t1 = "back", now
                self.fx, self.fy = self.x, self.y
                self.rot0 = ((self.rot + 180) % 360) - 180
        else:
            k = min(1.0, (now - self.t1) / self.BACK_S)
            e = k * k * (3 - 2 * k)
            self.x = self.fx + (self.hx - self.fx) * e
            self.y = self.fy + (self.hy - self.fy) * e - 120 * math.sin(math.pi * k)
            self.rot = self.rot0 * (1 - e)
            if k >= 1:
                self.timer.stop()
                self.close()
                QTimer.singleShot(0, self.on_done)
                return
        self._place()

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        p.translate(self.side / 2, self.side / 2)
        p.rotate(self.rot)
        p.drawPixmap(QRectF(-self.w / 2, -self.h / 2, self.w, self.h), self.pm, QRectF(self.pm.rect()))


class RocketWindow(QWidget):
    """5초 꾹 누르기 이스터에그: 캐릭터가 모니터 끝까지 슝 올라갔다가 내려옴"""

    def __init__(self, pm, x, y, edge, flipped, on_done):
        super().__init__(None, Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint
                         | Qt.WindowType.Tool | Qt.WindowType.WindowTransparentForInput
                         | Qt.WindowType.NoDropShadowWindowHint)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents)
        self.setAttribute(Qt.WidgetAttribute.WA_ShowWithoutActivating)
        self.pm, self.on_done, self.flipped = pm, on_done, flipped
        pad = int(pm.width() * 0.6) + 10
        top, bottom = (edge, y + pm.height()) if not flipped else (y, edge)
        self.setGeometry(int(x - pad), int(top), int(pm.width() + 2 * pad), int(max(pm.height() + 1, bottom - top)))
        self.pad = pad
        self.home = y - top                      # 원래 자리 (창 안 좌표)
        self.far = 0 if not flipped else (bottom - top - pm.height())
        self.t0 = time.monotonic()
        self.timer = QTimer(self)
        self.timer.setInterval(16)
        self.timer.timeout.connect(self.update)
        self.timer.start()
        self.show()

    UP, HOLD, DOWN = 0.75, 0.35, 0.9

    def pos_y(self, t):
        if t < self.UP:                                  # 슝~ 올라감 (점점 느려지며)
            k = 1 - (1 - t / self.UP) ** 3
            return self.home + (self.far - self.home) * k, "up"
        t -= self.UP
        if t < self.HOLD:                                # 꼭대기에서 잠깐 대롱대롱
            return self.far + (3 + math.sin(t * 30) * 3) * (-1 if self.flipped else 1), "top"
        t -= self.HOLD
        if t < self.DOWN:                                # 쭉 떨어짐
            k = (t / self.DOWN) ** 2
            return self.far + (self.home - self.far) * k, "down"
        return None, "end"

    def paintEvent(self, _):
        t = time.monotonic() - self.t0
        y, phase = self.pos_y(t)
        if y is None:
            self.timer.stop()
            self.close()
            QTimer.singleShot(0, self.on_done)
            return
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        w, h = self.pm.width(), self.pm.height()
        p.drawPixmap(QRectF(self.pad, y, w, h), self.pm, QRectF(self.pm.rect()))
        trail = {"up": "🔥", "top": "💫", "down": "💨"}[phase]
        pm = emoji_pixmap(trail)
        if pm is not None:
            sz = max(18.0, w * 0.4)
            ty = (y + h) if not self.flipped else (y - sz)
            if phase == "down":
                ty = (y - sz) if not self.flipped else (y + h)
            if phase == "top":
                ty = y - sz * 0.8 if not self.flipped else y + h
            p.drawPixmap(fit_rect(pm, QRectF(self.pad + w / 2 - sz / 2, ty, sz, sz)), pm, QRectF(pm.rect()))


class ImageViewer(QWidget):
    """대화창 그림을 누르면 크게 보기 (누르거나 Esc 로 닫힘)"""

    def __init__(self, path, on_copy, on_save):
        super().__init__(None, Qt.WindowType.Window)
        self.setWindowTitle("그림 보기")
        self.setStyleSheet("""
            QWidget { background: #1f1c1a; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', sans-serif; font-size: 10pt; }
            QLabel#hint { color: #a39888; }
            QPushButton { background: #4a4036; color: white; border: none; border-radius: 6px; padding: 5px 12px; }
            QPushButton:hover { background: #5d5145; }
        """)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(10, 10, 10, 10)
        self.lb = QLabel()
        self.lb.setAlignment(Qt.AlignmentFlag.AlignCenter)
        lay.addWidget(self.lb, 1)
        row = QHBoxLayout()
        hint = QLabel("그림을 누르거나 Esc를 누르면 닫혀요")
        hint.setObjectName("hint")
        row.addWidget(hint)
        row.addStretch(1)
        for text, fn in (("복사", on_copy), ("저장…", on_save), ("닫기", self.close)):
            b = QPushButton(text)
            b.clicked.connect(fn)
            row.addWidget(b)
        lay.addLayout(row)
        pm = QPixmap(path)
        scr = QGuiApplication.screenAt(QCursor.pos()) or QGuiApplication.primaryScreen()
        ag = scr.availableGeometry()
        if not pm.isNull():
            k = min(ag.width() * 0.85 / pm.width(), (ag.height() * 0.85 - 60) / pm.height(), 3.0)
            pm = pm.scaled(max(1, int(pm.width() * k)), max(1, int(pm.height() * k)),
                           Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
            self.lb.setPixmap(pm)
            w, h = max(360, pm.width() + 20), pm.height() + 70
        else:
            self.lb.setText("그림을 열 수 없어요")
            w, h = 360, 200
        self.resize(w, h)
        self.move(ag.center().x() - w // 2, ag.center().y() - h // 2)

    def mousePressEvent(self, e):
        if self.lb.geometry().contains(e.position().toPoint()):
            self.close()

    def keyPressEvent(self, e):
        if e.key() == Qt.Key.Key_Escape:
            self.close()
        else:
            super().keyPressEvent(e)


class QaLogWindow(QDialog):
    """오늘의 질문 모아보기 (최근 것부터). 오늘 질문의 친구 대답은 내가 대답해야 보임"""

    def __init__(self, owner):
        super().__init__(None)
        self.setWindowTitle("📚 오늘의 질문 모아보기")
        self.resize(420, 560)
        self.setStyleSheet("QDialog { background: #f4f1ec; } QTextBrowser { background: #ffffff; border: 1px solid #ddd6cc;"
                           " border-radius: 10px; padding: 8px; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', sans-serif; }")
        o = owner
        e = html_escape
        log = o.cfg.get("qa_log") or {}
        today = datetime.date.today().isoformat()
        parts = []
        for day in sorted(log, reverse=True):
            it = log[day] if isinstance(log[day], dict) else {}
            mine = str(it.get("me") or "")
            my_txt = e(mine) if mine else "<span style='color:#b5aa9c;'>(대답 안 함)</span>"
            lines = [f'<tr><td style="padding:2px 8px 2px 0; color:#7d6a5a;"><b>나</b></td>'
                     f'<td style="padding:2px 0;">{my_txt}</td></tr>']
            names = it.get("n") or {}
            for uid, ans in (it.get("f") or {}).items():
                fs = o.friends.get(uid)
                nm = fs.name if fs is not None else names.get(uid, "친구")
                shown = e(str(ans)) if (day != today or mine) else "<span style='color:#b5aa9c;'>🔒 내가 대답하면 보여요</span>"
                lines.append(f'<tr><td style="padding:2px 8px 2px 0; color:#7d6a5a;"><b>{e(nm)}</b></td>'
                             f'<td style="padding:2px 0;">{shown}</td></tr>')
            parts.append(f'<p style="color:#a39888; font-size:9pt; margin-bottom:2px;">{e(day)}</p>'
                         f'<p style="font-size:11pt; margin-top:0;"><b>❓ {e(str(it.get("q") or ""))}</b></p>'
                         f'<table cellspacing="0">{"".join(lines)}</table><hr>')
        if not parts:
            parts.append('<p style="color:#9a8f82;">아직 모인 질문이 없어요.<br>내 캐릭터 우클릭 → ❓ 오늘의 질문 → ✏️ 대답하기</p>')
        tb = QTextBrowser()
        tb.setHtml("".join(parts))
        lay = QVBoxLayout(self)
        lay.addWidget(tb)
        close = QPushButton("닫기")
        close.clicked.connect(self.accept)
        lay.addWidget(close)


class UsageWindow(QDialog):
    """프로그램 사용 시간 (내 컴퓨터에만 저장)"""

    PERIODS = (("오늘", 0), ("어제", 1), ("최근 7일", 7), ("최근 30일", 30))

    def __init__(self, owner):
        super().__init__(None)
        self.o = owner
        self.setWindowTitle("⏱️ 프로그램 사용 시간")
        self.resize(420, 560)
        self.setStyleSheet("QDialog { background: #f4f1ec; } QTextBrowser { background: #ffffff; border: 1px solid #ddd6cc;"
                           " border-radius: 10px; padding: 8px; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', sans-serif; }")
        lay = QVBoxLayout(self)
        self.cb = QComboBox()
        for label, key in self.PERIODS:
            self.cb.addItem(label, key)
        self.cb.currentIndexChanged.connect(self.refresh)
        lay.addWidget(self.cb)
        self.tb = QTextBrowser()
        lay.addWidget(self.tb)
        row = QHBoxLayout()
        clear = QPushButton("기록 모두 지우기")
        clear.setObjectName("light")
        clear.clicked.connect(self._clear)
        close = QPushButton("닫기")
        close.clicked.connect(self.accept)
        row.addWidget(clear)
        row.addStretch(1)
        row.addWidget(close)
        lay.addLayout(row)
        self.refresh()

    def _days(self):
        key = self.cb.currentData()
        today = datetime.date.today()
        if key == 0:
            return [today]
        if key == 1:
            return [today - datetime.timedelta(days=1)]
        return [today - datetime.timedelta(days=i) for i in range(key)]

    def refresh(self):
        e = html_escape
        u = self.o.usage
        if not self.o.cfg.get("track_usage", True):
            self.tb.setHtml('<p style="color:#9a8f82;">설정에서 \'프로그램 사용 시간 기록\'이 꺼져 있어요.</p>')
            return
        agg, used_days = {}, 0
        for d in self._days():
            day = u["days"].get(d.isoformat()) or {}
            if day:
                used_days += 1
            for k, v in day.items():
                agg[k] = agg.get(k, 0) + v
        total = sum(agg.values())
        if not total:
            self.tb.setHtml('<p style="color:#9a8f82;">아직 기록이 없어요.<br>곰람이가 켜져 있는 동안 앞에 띄운 프로그램 시간을 세요.</p>')
            return
        items = sorted(agg.items(), key=lambda kv: -kv[1])
        if len(items) > 20:
            rest = sum(v for _k, v in items[19:])
            items = items[:19] + [("__rest__", rest)]
        top = items[0][1]
        parts = [f'<p style="font-size:15pt; margin-bottom:0;"><b>{fmt_dur(total)}</b></p>']
        if self.cb.currentData() >= 7 and used_days:
            parts.append(f'<p style="color:#a39888; margin-top:0;">하루 평균 {fmt_dur(total / used_days)} (쓴 날 {used_days}일 기준)</p>')
        parts.append('<table width="100%" cellspacing="0" cellpadding="3">')
        for k, v in items:
            name = "그 밖의 프로그램" if k == "__rest__" else (u["names"].get(k) or os.path.splitext(k)[0])
            pct = max(1, int(v / top * 100))
            parts.append(f'<tr><td>{e(name)}</td><td align="right" style="color:#7a6f62;">{fmt_dur(v)}</td></tr>'
                         f'<tr><td colspan="2"><table width="100%" cellspacing="0" cellpadding="0"><tr>'
                         f'<td width="{pct}%" bgcolor="#f0a36b"><font size="1">&nbsp;</font></td>'
                         f'<td width="{100 - pct}%"></td></tr></table></td></tr>')
        parts.append('</table><p style="color:#b5aa9c; font-size:8pt;">앞에 띄워 둔 프로그램만 세고, 5분 넘게 아무것도 안 누르면 '
                     '자리 비움으로 보고 안 세요 (전체 화면 영상은 셈). 기록은 이 컴퓨터에만 있어요.</p>')
        self.tb.setHtml("".join(parts))

    def _clear(self):
        if QMessageBox.question(self, APP_NAME, "사용 시간 기록을 모두 지울까요? 되돌릴 수 없어요.") \
                != QMessageBox.StandardButton.Yes:
            return
        self.o.usage = {"days": {}, "names": {}}
        save_usage(self.o.usage)
        self.refresh()


class PeekWindow(QWidget):
    """숨바꼭질: 화면 가장자리에서 빼꼼 내다보는 친구 캐릭터"""

    def __init__(self, owner, s):
        super().__init__(None, Qt.WindowType.FramelessWindowHint | Qt.WindowType.Tool | Qt.WindowType.WindowStaysOnTopHint)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.setAttribute(Qt.WidgetAttribute.WA_ShowWithoutActivating)
        self.o, self.s = owner, s
        pm = s.scaled if not s.scaled.isNull() else owner.default_pm
        side = max(48, int(s.size))
        pm = pm.scaled(side, side, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
        ht = s._head_box()[0] if hasattr(s, "_head_box") else 0.0
        show = min(0.7, ht + 0.38)                  # 머리만 살짝 보이게
        scr = random.choice(QGuiApplication.screens() or [QGuiApplication.primaryScreen()])
        g = scr.availableGeometry()
        self.edge = random.choice(("left", "right", "top", "bottom"))
        rot = {"bottom": 0, "top": 180, "left": 90, "right": -90}[self.edge]
        self.img = pm.transformed(QTransform().rotate(rot), Qt.TransformationMode.SmoothTransformation)
        W, H = self.img.width(), self.img.height()
        if self.edge in ("top", "bottom"):
            vh = max(12, int(H * show))
            x = random.randint(g.left() + int(g.width() * 0.1), max(g.left() + int(g.width() * 0.1), g.right() - int(g.width() * 0.1) - W))
            y = g.bottom() - vh + 1 if self.edge == "bottom" else g.top()
            self.setGeometry(x, y, W, vh)
            self.base = QPointF(0, 0) if self.edge == "bottom" else QPointF(0, vh - H)
            self.out = QPointF(0, 1) if self.edge == "bottom" else QPointF(0, -1)
        else:
            vw = max(12, int(W * show))
            y = random.randint(g.top() + int(g.height() * 0.1), max(g.top() + int(g.height() * 0.1), g.bottom() - int(g.height() * 0.1) - H))
            x = g.left() if self.edge == "left" else g.right() - vw + 1
            self.setGeometry(x, y, vw, H)
            self.base = QPointF(vw - W, 0) if self.edge == "left" else QPointF(0, 0)
            self.out = QPointF(-1, 0) if self.edge == "left" else QPointF(1, 0)
        self.t0 = time.monotonic()
        self.timer = QTimer(self)
        self.timer.timeout.connect(self.update)
        self.timer.start(50)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def paintEvent(self, _e):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        el = time.monotonic() - self.t0
        amp = 3 if el < 45 else 8                   # 오래 못 찾으면 더 들썩들썩
        k = (math.sin(el * 2.2) + 1) / 2
        d = amp * k
        p.drawPixmap(self.base + self.out * d, self.img)

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self.o._seek_end(self, True)
        elif e.button() == Qt.MouseButton.RightButton:
            self.o._seek_end(self, False)


DOODLE_COLORS = ("#000000", "#555555", "#999999", "#ffffff", "#8d6e63", "#5d4037", "#ffd7ba", "#b71c1c", "#e53935", "#ff80ab",
                 "#fb8c00", "#fdd835", "#c0ca33", "#43a047", "#1b5e20", "#00acc1", "#81d4fa", "#1e88e5", "#1a237e", "#8e24aa")
DOODLE_ERASE = "#ffffff"          # 1.0.58까지의 지우개 색 (예전 그림 읽기용)
DOODLE_MAX_PTS = 300
DOODLE_LAYERS = 4
DOODLE_TEXT_MAX = 200
DOODLE_TOOLS = (("pen", "펜"), ("pencil", "연필"), ("brush", "붓"), ("marker", "마커"), ("line", "선 지우개"),
                ("erase", "정밀 지우개"), ("rect", "영역 지우개"), ("text", "글자"))


def parse_stroke(v):
    """서버에 저장된 항목 하나 → dict (상대가 보낸 값이므로 전부 범위 확인)"""
    if not isinstance(v, dict):
        return None

    def num(k, lo, hi, d):
        x = v.get(k)
        return max(lo, min(hi, int(x))) if isinstance(x, (int, float)) and not isinstance(x, bool) and x == x and abs(x) < 1e15 else d
    t = v.get("t") if isinstance(v.get("t"), (int, float)) else 0
    b = v.get("b") if v.get("b") in ("pen", "pencil", "brush", "marker", "erase", "rect", "text", "del") else "pen"
    i = str(v.get("i") or "")[:16]
    if b == "del":
        return {"b": b, "ids": str(v.get("ids") or "")[:4000].split(","), "t": t, "i": i}
    if not isinstance(v.get("p"), str):
        return None
    pts = []
    for tok in v["p"].split()[:DOODLE_MAX_PTS]:
        try:
            a = [int(x) for x in tok.split(",")]
            pts.append((max(-500, min(1500, a[0])), max(-500, min(1500, a[1])), max(1, min(100, a[2] if len(a) > 2 else 100))))
        except (ValueError, IndexError):
            continue
    if not pts:
        return None
    c = v.get("c") if isinstance(v.get("c"), str) and re.fullmatch(r"#[0-9a-fA-F]{6}", v["c"]) else "#000000"
    if "b" not in v and c == DOODLE_ERASE:
        b = "erase"
    return {"b": b, "c": c, "w": num("w", 1, 200, 12), "a": num("a", 5, 100, 100), "l": num("l", 0, DOODLE_LAYERS - 1, 0),
            "p": pts, "t": t, "i": i, "tx": str(v.get("tx") or "")[:DOODLE_TEXT_MAX], "f": str(v.get("f") or "")[:60],
            "o": num("o", 0, 1, 0), "bd": num("bd", 0, 1, 0)}


def doodle_text_path(st, sc):
    f = QFont(st["f"] or "Malgun Gothic")
    f.setPixelSize(max(4, int(st["w"] * sc)))
    f.setBold(bool(st["bd"]))
    path = QPainterPath()
    x, y = st["p"][0][0] * sc, st["p"][0][1] * sc
    for n, line in enumerate(st["tx"].split("\n")):
        path.addText(x, y + n * f.pixelSize() * 1.25, f, line)
    return path


_doodle_grain = []


def doodle_grain():
    """연필 질감 (구멍 난 무늬)"""
    if not _doodle_grain:
        rnd = random.Random(7)
        img = QImage(64, 64, QImage.Format.Format_ARGB32_Premultiplied)
        for x in range(64):
            for y in range(64):
                img.setPixelColor(x, y, QColor(0, 0, 0, rnd.choice((30, 110, 200, 255, 255))))
        _doodle_grain.append(img)
    return _doodle_grain[0]


def paint_stroke(img, st, side):
    """레이어 이미지 하나에 항목 하나를 그림"""
    sc, b = side / 1000.0, st["b"]
    p = QPainter(img)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    pts = [(x * sc, y * sc, pr / 100.0) for x, y, pr in st["p"]]
    if len(pts) == 1:
        pts = pts + [(pts[0][0] + 0.01, pts[0][1], pts[0][2])]
    path = QPainterPath(QPointF(pts[0][0], pts[0][1]))
    for x, y, _pr in pts[1:]:
        path.lineTo(x, y)
    round_cap, join = Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin
    if b == "rect":
        p.setCompositionMode(QPainter.CompositionMode.CompositionMode_Clear)
        p.fillRect(QRectF(QPointF(*pts[0][:2]), QPointF(*pts[-1][:2])).normalized(), Qt.GlobalColor.black)
    elif b == "erase":
        p.setCompositionMode(QPainter.CompositionMode.CompositionMode_DestinationOut)
        p.setPen(QPen(QColor(0, 0, 0, st["a"] * 255 // 100), max(1.0, st["w"] * sc), Qt.PenStyle.SolidLine, round_cap, join))
        p.drawPath(path)
    else:
        tmp = QImage(img.size(), QImage.Format.Format_ARGB32_Premultiplied)
        tmp.fill(Qt.GlobalColor.transparent)
        q = QPainter(tmp)
        q.setRenderHint(QPainter.RenderHint.Antialiasing)
        col, w, factor = QColor(st["c"]), st["w"] * sc, 1.0
        if b == "text":
            tp = doodle_text_path(st, sc)
            if st["o"]:                                     # 식자용 테두리
                edge = QColor("#000000" if col.lightness() > 160 else "#ffffff")
                q.strokePath(tp, QPen(edge, max(2.0, w * 0.18), Qt.PenStyle.SolidLine, round_cap, join))
            q.fillPath(tp, col)
        elif b == "marker":
            q.strokePath(path, QPen(col, max(1.0, w * 1.6), Qt.PenStyle.SolidLine, Qt.PenCapStyle.SquareCap, join))
            factor = 0.45
        else:
            n = len(pts)
            for k in range(1, n):
                pr = (pts[k - 1][2] + pts[k][2]) / 2
                if b == "brush":
                    width = w * (0.1 + 1.6 * pr) * min(1.0, 0.25 + k / 5, 0.25 + (n - k) / 5)   # 끝이 가늘어짐
                elif b == "pencil":
                    width = w * (0.3 + 0.4 * pr)
                else:
                    width = w * (0.15 + 0.85 * pr)
                q.setPen(QPen(col, max(1.0, width), Qt.PenStyle.SolidLine, round_cap, join))
                q.drawLine(QPointF(*pts[k - 1][:2]), QPointF(*pts[k][:2]))
            if b == "pencil":
                q.setCompositionMode(QPainter.CompositionMode.CompositionMode_DestinationIn)
                k = max(1.0, img.width() / DoodleCanvas.SIDE)
                q.scale(k, k)
                q.drawTiledPixmap(QRect(0, 0, int(img.width() / k) + 1, int(img.height() / k) + 1), QPixmap.fromImage(doodle_grain()))
                factor = 0.9
        q.end()
        p.setOpacity(st["a"] / 100.0 * factor)
        p.drawImage(0, 0, tmp)
    p.end()


def doodle_layers(strokes, side):
    imgs = []
    for _ in range(DOODLE_LAYERS):
        img = QImage(side, side, QImage.Format.Format_ARGB32_Premultiplied)
        img.fill(Qt.GlobalColor.transparent)
        imgs.append(img)
    for st in strokes:
        paint_stroke(imgs[st["l"]], st, side)
    return imgs


class DoodleCanvas(QWidget):
    SIDE = 360

    def __init__(self, win):
        super().__init__(win)
        self.win, self.cache, self.drag = win, None, None
        self.setFixedSize(self.SIDE, self.SIDE)
        self.setCursor(Qt.CursorShape.CrossCursor)

    def refresh(self):
        self.cache = None
        self.update()

    def paintEvent(self, _e):
        if self.cache is None:
            self.cache = doodle_layers(self.win.all_strokes(), self.SIDE)
        p = QPainter(self)
        p.fillRect(self.rect(), QColor("#ffffff"))
        cur = self.win.cur
        for n, img in enumerate(self.cache):
            if not self.win.layer_on[n].isChecked():
                continue
            if cur and cur["l"] == n:
                img = img.copy()
                paint_stroke(img, cur, self.SIDE)
            p.drawImage(0, 0, img)
        p.setPen(QPen(QColor("#ddd6cc"), 1))
        p.drawRect(QRectF(0.5, 0.5, self.SIDE - 1, self.SIDE - 1))

    def _pt(self, pos, pr):
        k = 1000.0 / self.SIDE
        return (max(0, min(1000, int(pos.x() * k))), max(0, min(1000, int(pos.y() * k))), max(1, min(100, int(pr * 100))))

    def press(self, pt):
        w = self.win
        if not w.layer_on[w.layer].isChecked():
            w.layer_on[w.layer].setChecked(True)
        if w.tool == "line":
            w.cur, self.drag = None, set()
            self.move(pt)
        elif w.tool == "text":
            hit = next((s for s in reversed(w.all_strokes()) if s["b"] == "text" and s["l"] == w.layer
                        and doodle_text_path(s, 1.0).boundingRect().contains(pt[0], pt[1])), None)
            self.drag = (hit, pt, pt)
        else:
            w.cur = w.new_stroke(pt)
            self.update()

    def move(self, pt):
        w = self.win
        if w.tool == "line" and isinstance(self.drag, set):
            r = w.sizes["line"] / 2
            for s in w.all_strokes():
                if s["l"] != w.layer or s["b"] in ("erase", "rect"):
                    continue
                if s["b"] == "text":
                    hit = doodle_text_path(s, 1.0).boundingRect().adjusted(-r, -r, r, r).contains(pt[0], pt[1])
                else:
                    hit, pts = False, s["p"]
                    for a, b in zip(pts, pts[1:] or pts):
                        dx, dy = b[0] - a[0], b[1] - a[1]
                        u = max(0, min(1, ((pt[0] - a[0]) * dx + (pt[1] - a[1]) * dy) / ((dx * dx + dy * dy) or 1)))
                        if math.hypot(pt[0] - a[0] - u * dx, pt[1] - a[1] - u * dy) <= r + s["w"] / 2:
                            hit = True
                            break
                if hit:
                    self.drag.add(s["i"])
                    w.hidden.add(s["i"])
                    self.refresh()
        elif w.tool == "text" and isinstance(self.drag, tuple):
            hit, start, _ = self.drag
            self.drag = (hit, start, pt)
            if hit:
                w.cur = dict(hit, p=[(hit["p"][0][0] + pt[0] - start[0], hit["p"][0][1] + pt[1] - start[1], 100)])
                self.update()
        elif w.cur:
            cur = w.cur
            if cur["b"] == "rect":
                cur["p"] = [cur["p"][0], pt]
            elif abs(pt[0] - cur["p"][-1][0]) + abs(pt[1] - cur["p"][-1][1]) >= 3:
                cur["p"].append(pt)
                if len(cur["p"]) >= DOODLE_MAX_PTS:          # 너무 길면 나눠서 올림
                    w.finish_stroke()
                    w.cur = w.new_stroke(pt)
            self.update()

    def release(self):
        w, drag, self.drag = self.win, self.drag, None
        if isinstance(drag, set):
            if drag:
                w.delete_ids(drag)
        elif isinstance(drag, tuple):
            hit, start, end = drag
            w.cur = None
            if hit and abs(end[0] - start[0]) + abs(end[1] - start[1]) >= 8:      # 끌기 = 글자 옮기기
                w.delete_ids({hit["i"]})
                w.add(dict(hit, i=w.new_id(), p=[(hit["p"][0][0] + end[0] - start[0], hit["p"][0][1] + end[1] - start[1], 100)]))
            else:
                tx, ok = QInputDialog.getMultiLineText(w, "글자", "넣을 글자 (최대 200자)", hit["tx"] if hit else "")
                tx = tx.strip()[:DOODLE_TEXT_MAX]
                if ok and hit and tx != hit["tx"]:
                    w.delete_ids({hit["i"]})
                    if tx:
                        w.add(dict(hit, i=w.new_id(), tx=tx))
                elif ok and tx and not hit:
                    w.add(dict(w.new_stroke(start), tx=tx))
        elif w.cur:
            w.finish_stroke()
        self.update()

    def tabletEvent(self, e):                                # 펜 태블릿: 필압
        t, pt = e.type(), self._pt(e.position(), e.pressure())
        if t == QEvent.Type.TabletPress:
            self.press(pt)
        elif t == QEvent.Type.TabletMove and e.buttons():
            self.move(pt)
        elif t == QEvent.Type.TabletRelease:
            self.release()
        e.accept()

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self.press(self._pt(e.position(), 0.6))

    def mouseMoveEvent(self, e):
        if e.buttons() & Qt.MouseButton.LeftButton:
            self.move(self._pt(e.position(), 0.6))

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton:
            self.release()


class DoodleWindow(QWidget):
    """친구랑 같이 낙서장 (서로 그린 것이 바로 보임)"""

    def __init__(self, owner, s):
        from PySide6.QtWidgets import QFontComboBox
        super().__init__(None)
        self.o, self.s, self.uid = owner, s, s.uid
        self.setWindowTitle(f"✏️ {s.name}랑 같이 그리기")
        self.setStyleSheet("QWidget { background: #f4f1ec; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', sans-serif; }"
                           " QPushButton:checked { background: #5a4a3a; color: #ffffff; }")
        self.mine, self.theirs, self.cur, self.hidden = {}, {}, None, set()
        self._n, self.color, self.tool, self.layer = 0, "#000000", "pen", 0
        self.sizes = {"pen": 8, "pencil": 8, "brush": 20, "marker": 24, "line": 16, "erase": 30, "rect": 10, "text": 60}
        lay = QVBoxLayout(self)
        self.layer_on = []
        self.canvas = DoodleCanvas(self)
        lay.addWidget(self.canvas, 0, Qt.AlignmentFlag.AlignHCenter)

        def button(box, text, fn, *pos):
            b = QPushButton(text)
            b.setObjectName("light")
            b.clicked.connect(lambda _=False: fn())
            box.addWidget(b, *pos)
            return b
        grid = QGridLayout()
        self.tool_btns = {}
        for n, (key, label) in enumerate(DOODLE_TOOLS):
            b = button(grid, label, lambda k=key: self._pick_tool(k), n // 4, n % 4)
            b.setCheckable(True)
            self.tool_btns[key] = b
        lay.addLayout(grid)
        colors = QGridLayout()
        for n, c in enumerate(DOODLE_COLORS):
            b = button(colors, "", lambda c=c: self._pick_color(c), n // 10, n % 10)
            b.setStyleSheet(f"background: {c}; border: 1px solid #b0a69a; min-width: 18px; min-height: 18px; padding: 0;")
        lay.addLayout(colors)
        self.custom = button(lay, "다른 색 고르기", self._custom_color)
        self.size_s, self.size_l = QSlider(Qt.Orientation.Horizontal), QLabel()
        self.alpha_s, self.alpha_l = QSlider(Qt.Orientation.Horizontal), QLabel()
        self.alpha_s.setRange(5, 100)
        self.alpha_s.setValue(100)
        for name, sl, val in (("굵기·크기", self.size_s, self.size_l), ("불투명도", self.alpha_s, self.alpha_l)):
            row = QHBoxLayout()
            row.addWidget(QLabel(name))
            row.addWidget(sl, 1)
            val.setFixedWidth(34)
            row.addWidget(val)
            lay.addLayout(row)
        self.size_s.valueChanged.connect(self._size_changed)
        self.alpha_s.valueChanged.connect(lambda v: self.alpha_l.setText(f"{v}%"))
        self.alpha_l.setText("100%")
        row = QHBoxLayout()
        self.font_box = QFontComboBox()
        self.font_box.setCurrentFont(QFont("Malgun Gothic"))
        self.bold, self.outline = QCheckBox("굵게"), QCheckBox("테두리")
        row.addWidget(self.font_box, 1)
        row.addWidget(self.bold)
        row.addWidget(self.outline)
        lay.addLayout(row)
        row = QHBoxLayout()
        row.addWidget(QLabel("레이어"))
        self.layer_box = QComboBox()
        self.layer_box.addItems([f"{n + 1}번" for n in range(DOODLE_LAYERS)])
        self.layer_box.currentIndexChanged.connect(lambda n: setattr(self, "layer", n))
        row.addWidget(self.layer_box)
        row.addWidget(QLabel("보기"))
        for n in range(DOODLE_LAYERS):
            c = QCheckBox(str(n + 1))
            c.setChecked(True)
            c.toggled.connect(lambda _=False: self.canvas.update())
            row.addWidget(c)
            self.layer_on.append(c)
        button(row, "레이어 비우기", self._clear_layer)
        lay.addLayout(row)
        row = QHBoxLayout()
        button(row, "모두 지우기", self._clear_all)
        button(row, "이모티콘으로 저장", self._save_sticker)
        button(row, "이미지 저장", self._save_image)
        row.addStretch(1)
        button(row, "닫기", self.close)
        lay.addLayout(row)
        self._pick_tool("pen")
        self.stop = None
        net = owner.net
        if net and net.ready and self.uid:
            self.stop = net.watch(f"users/{self.uid}/doodle/{net.uid}", "doodle:" + self.uid)
            net.doodle_load(self.uid)

    def _pick_tool(self, tool):
        self.tool = tool
        for k, b in self.tool_btns.items():
            b.setChecked(k == tool)
        v = self.sizes[tool]
        self.size_s.blockSignals(True)
        self.size_s.setRange(1, 200)
        self.size_s.setValue(v)
        self.size_s.blockSignals(False)
        self.size_l.setText(str(v))

    def _size_changed(self, v):
        self.sizes[self.tool] = v
        self.size_l.setText(str(v))

    def _pick_color(self, c):
        self.color = c
        self.custom.setStyleSheet(f"border-bottom: 5px solid {c};")
        if self.tool in ("line", "erase", "rect"):
            self._pick_tool("pen")

    def _custom_color(self):
        c = QColorDialog.getColor(QColor(self.color), self, "색 고르기")
        if c.isValid():
            self._pick_color(c.name())

    def new_id(self):
        return os.urandom(5).hex()

    def new_stroke(self, pt):
        return {"b": self.tool, "c": self.color, "w": self.sizes[self.tool], "a": self.alpha_s.value(), "l": self.layer,
                "p": [pt], "t": 0, "i": self.new_id(), "tx": "", "f": self.font_box.currentFont().family()[:60],
                "o": int(self.outline.isChecked()), "bd": int(self.bold.isChecked())}

    def all_strokes(self):
        """지워진 것을 뺀, 그려진 순서대로의 목록"""
        items = {}
        hidden = set(self.hidden)
        for src in (self.mine, self.theirs):
            for k, st in src.items():
                if st["b"] == "del":
                    hidden.update(st["ids"])
                else:
                    items[st["i"] or k] = dict(st, i=st["i"] or k)
        return sorted((s for i, s in items.items() if i not in hidden), key=lambda s: s["t"] or 0)

    def add(self, st):
        """내 항목 추가 + 서버에 올리기"""
        net = self.o.net
        st["t"] = net._now_server_ms() if net else time.time() * 1000
        self._n += 1
        self.mine[f"~{self._n}"] = st
        if net and self.uid:
            if st["b"] == "del":
                data = {"b": "del", "ids": ",".join(st["ids"])}
            else:
                data = {k: st[k] for k in ("b", "c", "w", "a", "l", "i")}
                data["p"] = " ".join(f"{x},{y},{pr}" for x, y, pr in st["p"])
                if st["b"] == "text":
                    data.update({k: st[k] for k in ("tx", "f", "o", "bd")})
            net.doodle_add(self.uid, data)
        self.canvas.refresh()

    def delete_ids(self, ids):
        ids = list(ids)
        for k in range(0, len(ids), 200):
            self.add({"b": "del", "ids": ids[k:k + 200], "i": ""})

    def finish_stroke(self):
        st, self.cur = self.cur, None
        if st:
            self.add(st)

    def load_mine(self, d):
        for k, v in d.items():
            st = parse_stroke(v)
            if st:
                self.mine[k] = st
        self.canvas.refresh()

    def on_remote(self, event, path, data):
        """친구 그림이 바뀜 (실시간)"""
        parts = [x for x in path.split("/") if x]
        if not parts:
            if event == "put":
                self.theirs = {}
            items = data.items() if isinstance(data, dict) else ()
        elif len(parts) == 1:
            items = ((parts[0], data),)
        else:
            return
        for k, v in items:
            st = parse_stroke(v)
            if st:
                self.theirs[k] = st
            else:
                self.theirs.pop(k, None)
        self.canvas.refresh()

    def clear_mine(self):
        self.mine, self.hidden = {}, set()
        self.canvas.refresh()

    def _ask(self, text):
        return QMessageBox.question(self, APP_NAME, text) == QMessageBox.StandardButton.Yes

    def _clear_layer(self):
        ids = {s["i"] for s in self.all_strokes() if s["l"] == self.layer}
        if ids and self._ask(f"{self.layer + 1}번 레이어를 비울까요? 친구 화면에서도 지워져요."):
            self.delete_ids(ids)

    def _clear_all(self):
        if not self._ask("그림을 모두 지울까요? 친구 쪽 그림도 지워져요."):
            return
        self.theirs = {}
        net = self.o.net
        if net and self.uid:
            net.doodle_clear(self.uid)
            net.send_event(self.uid, "doodle_clear")
        self.clear_mine()

    def _save_image(self):
        """보이는 레이어를 흰 배경 PNG 파일로 저장"""
        name = f"낙서_{datetime.datetime.now():%Y%m%d_%H%M%S}.png"
        folder = os.path.join(os.path.expanduser("~"), "Pictures")
        if not os.path.isdir(folder):
            folder = os.path.expanduser("~")
        path, _ = QFileDialog.getSaveFileName(self, "이미지 저장", os.path.join(folder, name), "PNG 이미지 (*.png)")
        if not path:
            return
        if not path.lower().endswith(".png"):
            path += ".png"
        side = 1080
        img = QImage(side, side, QImage.Format.Format_ARGB32_Premultiplied)
        img.fill(QColor("#ffffff"))
        p = QPainter(img)
        for n, layer in enumerate(doodle_layers(self.all_strokes(), side)):
            if self.layer_on[n].isChecked():
                p.drawImage(0, 0, layer)
        p.end()
        if img.save(path, "PNG"):
            QMessageBox.information(self, APP_NAME, "이미지를 저장했어요.")
        else:
            QMessageBox.warning(self, APP_NAME, "저장하지 못했어요. 다른 폴더를 골라 주세요.")

    def _save_sticker(self):
        side = 512
        img = QImage(side, side, QImage.Format.Format_ARGB32_Premultiplied)
        img.fill(Qt.GlobalColor.transparent)
        p = QPainter(img)
        for n, layer in enumerate(doodle_layers(self.all_strokes(), side)):
            if self.layer_on[n].isChecked():
                p.drawImage(0, 0, layer)
        p.end()
        used = [(x, y) for x in range(0, side, 3) for y in range(0, side, 3) if img.pixelColor(x, y).alpha() > 8]
        if not used:
            QMessageBox.information(self, APP_NAME, "아직 그린 게 없어요.")
            return
        xs, ys = [x for x, _ in used], [y for _, y in used]
        x0, x1, y0, y1 = min(xs) - 12, max(xs) + 12, min(ys) - 12, max(ys) + 12
        sq = max(x1 - x0, y1 - y0)
        crop = QImage(sq, sq, QImage.Format.Format_ARGB32_Premultiplied)
        crop.fill(Qt.GlobalColor.transparent)
        p = QPainter(crop)
        p.drawImage(QPointF((sq - x0 - x1) / 2, (sq - y0 - y1) / 2), img)
        p.end()
        r = encode_chat_image(crop, STICKER_SIDE)
        if not r:
            QMessageBox.warning(self, APP_NAME, "이모티콘으로 만들지 못했어요.")
        elif self.o.add_sticker_data(r[0]):
            QMessageBox.information(self, APP_NAME, "내 이모티콘에 저장했어요. 대화창에서 보낼 수 있어요.")
        else:
            QMessageBox.information(self, APP_NAME, f"이모티콘은 {STICKER_MAX}개까지예요. 안 쓰는 걸 지워 주세요.")

    def closeEvent(self, e):
        if self.stop is not None:
            self.stop.set()
        self.o.doodles.pop(self.uid, None)
        super().closeEvent(e)


class GiftLogWindow(QDialog):
    """명절 선물 기록 (보낸 것·받은 것, 최근 것부터)"""

    def __init__(self, owner):
        super().__init__(None)
        self.setWindowTitle("🎁 선물 기록")
        self.resize(420, 560)
        self.setStyleSheet("QDialog { background: #f4f1ec; } QTextBrowser { background: #ffffff; border: 1px solid #ddd6cc;"
                           " border-radius: 10px; padding: 8px; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', sans-serif; }")
        o = owner
        e = html_escape
        parts = []
        for it in reversed(o.cfg.get("gift_log") or []):
            if not isinstance(it, dict):
                continue
            ev = EVENTS.get(it.get("kind")) or EVENTS["xmas"]
            fs = o.friends.get(it.get("uid"))
            nm = fs.name if fs is not None else str(it.get("name") or "친구")
            try:
                when = datetime.datetime.fromtimestamp(float(it.get("t") or 0)).strftime("%Y-%m-%d %H:%M")
            except (TypeError, ValueError, OverflowError, OSError):
                when = ""
            out = it.get("dir") == "out"
            who = f"→ <b>{e(nm)}</b>에게 보냄" if out else f"← <b>{e(nm)}</b>에게 받음"
            item = e(str(it.get("item") or ev["gift"]))
            msg = str(it.get("msg") or "")
            if it.get("opened"):
                stt = "<span style='color:#4a9a5b;'>열어봤어요 ✅</span>"
            elif out:
                stt = "<span style='color:#b5aa9c;'>아직 안 열었어요</span>"
            else:
                stt = "<span style='color:#d0703a;'>아직 안 열었어요 (내 캐릭터 옆 상자를 눌러요)</span>"
            shown_item = item if (out or it.get("opened")) else "🎁"     # 받은 건 열기 전엔 비밀
            shown_msg = msg if (out or it.get("opened")) else ""
            parts.append(f'<p style="color:#a39888; font-size:9pt; margin-bottom:2px;">{e(when)} · {ev["burst"][0]} {e(ev["name"])}</p>'
                         f'<p style="font-size:11pt; margin:0;">{who} &nbsp;<span style="font-size:15pt;">{shown_item}</span></p>'
                         + (f'<p style="margin:2px 0 0 0;">“{e(shown_msg)}”</p>' if shown_msg else "")
                         + f'<p style="font-size:9pt; margin-top:2px;">{stt}</p><hr>')
        if not parts:
            parts.append('<p style="color:#9a8f82;">아직 주고받은 명절 선물이 없어요.<br>'
                         '명절 이벤트 기간에 친구 우클릭 → 🎮 놀기 → 선물</p>')
        parts.append('<p style="color:#b5aa9c; font-size:8pt;">보낸 선물을 친구가 열었는지는 친구도 1.0.52 이상이어야 보여요.</p>')
        tb = QTextBrowser()
        tb.setHtml("".join(parts))
        lay = QVBoxLayout(self)
        lay.addWidget(tb)
        close = QPushButton("닫기")
        close.clicked.connect(self.accept)
        lay.addWidget(close)


class DexWindow(QDialog):
    """우정 도감: 이 친구와 함께한 기록과 모은 배지"""

    def __init__(self, owner, s):
        super().__init__(None)
        self.setWindowTitle(f"📖 {s.name} 우정 도감")
        self.resize(400, 560)
        self.setStyleSheet("QDialog { background: #f4f1ec; } QTextBrowser { background: #ffffff; border: 1px solid #ddd6cc;"
                           " border-radius: 10px; padding: 8px; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', sans-serif; }")
        o, uid = owner, s.uid
        d = o.friendship(uid)
        st = d.get("stats") or {}
        g = lambda k: int(st.get(k, 0) or 0)
        hist = load_history(uid)
        mine = sum(1 for m in hist if m.get("me"))
        lv = o.level_for(int(d.get("p") or 0))
        days = o.together_days(uid)
        a = o.anniv_date(uid)
        e = html_escape

        def row(icon, label, value):
            return (f'<tr><td style="padding:3px 6px;">{icon}</td><td style="padding:3px 6px; color:#5c4f43;">{e(label)}</td>'
                    f'<td style="padding:3px 6px;" align="right"><b>{e(str(value))}</b></td></tr>')

        rows = [
            row("🏅", "칭호", f"{o.title_for(lv)} Lv.{lv}"),
            row("💗", "우정 점수", int(d.get("p") or 0)),
            row("💞", "함께한 날", (f"{days}일째 ({a.isoformat()}부터)" if a else "-")),
            row("🔥", "연속 접속", f"{int(d.get('st_n') or 0)}일 (최고 {int(d.get('st_best') or 0)}일)"),
            row("💬", "주고받은 메시지", f"{len(hist)}개 (나 {mine} · {s.name} {len(hist) - mine})"),
            row("🎁", "선물 (줌 · 받음)", f"{g('gift_out')} · {g('gift_in')}"),
            row("💋", "뽀뽀 (줌 · 받음)", f"{g('kiss_out')} · {g('kiss_in')}"),
            row("🤚", "토닥토닥 (줌 · 받음)", f"{g('pat_out')} · {g('pat_in')}"),
            row("✋", "쓰다듬기 (줌 · 받음)", f"{g('pet_out')} · {g('pet_in')}"),
            row("📣", "응원 (줌 · 받음)", f"{g('cheer_out')} · {g('cheer_in')}"),
            row("📌", "쪽지 (줌 · 받음)", f"{g('note_out')} · {g('note_in')}"),
        ] + [row(emo, f"{name} (줌 · 받음)", f"{g(key + '_out')} · {g(key + '_in')}")
             for emo, name, key in REACTIONS if key != "kiss"] + [
            row("🚶", "같이 산책", f"{g('walk')}번"),
            row("✊", "가위바위보 (승 · 패 · 무)", f"{g('rps_win')} · {g('rps_lose')} · {g('rps_draw')}"),
        ]
        for name, day in o.ddays(uid):
            rows.append(row("📅", name, o.dday_text(day)))
        badges = o.dex_badges(uid)
        got = sum(1 for b in badges if b[2])
        bl = "".join(
            f'<td align="center" width="25%" style="padding:6px;">'
            f'<span style="font-size:20pt;">{icon if ok else "🔒"}</span><br>'
            f'<span style="font-size:8pt; color:{"#5c4f43" if ok else "#b5aa9c"};">{e(name)}</span></td>'
            + ("</tr><tr>" if i % 4 == 3 else "")
            for i, (icon, name, ok) in enumerate(badges))
        html = (f'<p style="font-size:13pt;"><b>{e(s.name)}</b>와(과)의 기록</p>'
                f'<table width="100%" cellspacing="0">{"".join(rows)}</table>'
                f'<p style="margin-top:14px; font-size:11pt;"><b>배지</b> {got}/{len(badges)}</p>'
                f'<table width="100%" cellspacing="0"><tr>{bl}</tr></table>'
                '<p style="color:#9a8f82; font-size:8pt;">기록은 이 컴퓨터에서 센 것이고, 이번 버전부터 쌓여요.</p>')
        tb = QTextBrowser()
        tb.setHtml(html)
        lay = QVBoxLayout(self)
        lay.addWidget(tb)
        close = QPushButton("닫기")
        close.clicked.connect(self.accept)
        lay.addWidget(close)


class ScheduleDialog(QDialog):
    """예약 메시지: 정한 시각에 이 친구에게 자동으로 보내기 (곰람이가 켜져 있을 때 보내지고, 꺼져 있었으면 켤 때 보냄)"""

    def __init__(self, owner, uid, name, parent=None):
        super().__init__(parent)
        self.o, self.uid = owner, uid
        self.setWindowTitle(f"{name}에게 예약 메시지")
        self.resize(380, 320)
        lay = QVBoxLayout(self)
        self.when = QDateTimeEdit(QDateTime.currentDateTime().addSecs(3600))
        self.when.setCalendarPopup(True)
        self.when.setDisplayFormat("yyyy-MM-dd  HH:mm")
        self.when.setMinimumDateTime(QDateTime.currentDateTime())
        self.text = QLineEdit()
        self.text.setMaxLength(MSG_MAX)
        self.text.setPlaceholderText("보낼 말")
        add = QPushButton("예약하기")
        add.clicked.connect(self._add)
        lay.addWidget(QLabel("보낼 시각"))
        lay.addWidget(self.when)
        lay.addWidget(self.text)
        lay.addWidget(add)
        lay.addWidget(QLabel("예약된 메시지"))
        self.lw = QListWidget()
        lay.addWidget(self.lw, 1)
        rm = QPushButton("선택한 예약 지우기")
        rm.clicked.connect(self._remove)
        lay.addWidget(rm)
        hint = QLabel("곰람이가 켜져 있으면 그 시각에 보내져요. 꺼져 있었다면 다음에 켤 때 보내져요.")
        hint.setWordWrap(True)
        hint.setStyleSheet("color:#8a7f73; font-size:9pt;")
        lay.addWidget(hint)
        self._fill()

    def _mine(self):
        return [it for it in (self.o.cfg.get("scheduled") or []) if isinstance(it, dict) and it.get("uid") == self.uid]

    def _fill(self):
        self.lw.clear()
        for it in sorted(self._mine(), key=lambda x: x.get("at", 0)):
            when = datetime.datetime.fromtimestamp(float(it.get("at") or 0)).strftime("%m/%d %H:%M")
            item = QListWidgetItem(f"{when}  {it.get('text', '')}")
            item.setData(Qt.ItemDataRole.UserRole, it)
            self.lw.addItem(item)

    def _add(self):
        t = self.text.text().strip()[:MSG_MAX]
        if not t:
            return
        at = self.when.dateTime().toSecsSinceEpoch()
        lst = self.o.cfg.setdefault("scheduled", [])
        lst.append({"uid": self.uid, "text": t, "at": int(at)})
        del lst[:-50]
        save_config(self.o.cfg)
        self.text.clear()
        self._fill()

    def _remove(self):
        it = self.lw.currentItem()
        if it is None:
            return
        target = it.data(Qt.ItemDataRole.UserRole)
        lst = self.o.cfg.get("scheduled") or []
        for i, x in enumerate(lst):
            if x == target:
                lst.pop(i)
                break
        save_config(self.o.cfg)
        self._fill()


class GalleryWindow(QWidget):
    """대화창에서 주고받은 사진 모아보기 (최근 것부터). 누르면 크게 보기, 우클릭은 복사·저장"""
    THUMB = 96

    def __init__(self, title, uid, on_open, on_copy, on_save):
        super().__init__(None, Qt.WindowType.Window)
        self.setWindowTitle(f"{title} · 사진 모아보기")
        self.uid, self.on_open, self.on_copy, self.on_save = uid, on_open, on_copy, on_save
        self.resize(460, 520)
        self.setStyleSheet("""
            QWidget { background: #f4f1ec; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', sans-serif; font-size: 10pt; }
            QListWidget { background: #ffffff; border: 1px solid #ddd6cc; border-radius: 10px; padding: 6px; }
            QListWidget::item { border-radius: 6px; }
            QListWidget::item:hover { background: #f0e9df; }
            QListWidget::item:selected { background: #e6dfd4; color: #3a332c; }
            QLabel#count { color: #9a8f82; }
        """)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(10, 10, 10, 10)
        self.info = QLabel("")
        self.info.setObjectName("count")
        lay.addWidget(self.info)
        self.lw = QListWidget()
        self.lw.setViewMode(QListWidget.ViewMode.IconMode)
        self.lw.setIconSize(QSize(self.THUMB, self.THUMB))
        self.lw.setGridSize(QSize(self.THUMB + 14, self.THUMB + 30))
        self.lw.setResizeMode(QListWidget.ResizeMode.Adjust)
        self.lw.setMovement(QListWidget.Movement.Static)
        self.lw.setUniformItemSizes(True)
        self.lw.setWordWrap(True)
        self.lw.itemClicked.connect(lambda it: self.on_open(it.data(Qt.ItemDataRole.UserRole)))
        self.lw.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.lw.customContextMenuRequested.connect(self._menu)
        lay.addWidget(self.lw, 1)
        self.refresh()

    def refresh(self):
        self.lw.clear()
        seen = set()
        n = 0
        for m in reversed(load_history(self.uid)):          # 최근 사진부터
            name = os.path.basename(str(m.get("img") or ""))
            if not name or m.get("stk") or name in seen:      # 이모티콘은 빼고 사진·그림만
                continue
            path = os.path.join(CHAT_IMG_DIR, name)
            rd = QImageReader(path)
            size = rd.size()
            if not size.isValid():
                continue
            seen.add(name)
            k = min(1.0, self.THUMB / max(1, size.width(), size.height()))
            rd.setScaledSize(QSize(max(1, int(size.width() * k)), max(1, int(size.height() * k))))
            img = rd.read()
            if img.isNull():
                continue
            canvas = QPixmap(self.THUMB, self.THUMB)          # 가운데 맞춰 정사각형 칸에
            canvas.fill(Qt.GlobalColor.transparent)
            p = QPainter(canvas)
            p.drawImage((self.THUMB - img.width()) // 2, (self.THUMB - img.height()) // 2, img)
            p.end()
            try:
                when = datetime.datetime.fromtimestamp(float(m.get("t") or 0)).strftime("%m/%d %H:%M")
            except (OverflowError, OSError, ValueError):
                when = ""
            it = QListWidgetItem(QIcon(canvas), ("나 · " if m.get("me") else "") + when)
            it.setData(Qt.ItemDataRole.UserRole, name)
            it.setToolTip("누르면 크게 보기 · 우클릭: 복사·저장")
            self.lw.addItem(it)
            n += 1
        self.info.setText(f"사진 {n}장" if n else "아직 주고받은 사진이 없어요")

    def _menu(self, pos):
        it = self.lw.itemAt(pos)
        if it is None:
            return
        name = it.data(Qt.ItemDataRole.UserRole)
        m = QMenu(self)
        m.addAction("크게 보기").triggered.connect(lambda: self.on_open(name))
        m.addAction("복사").triggered.connect(lambda: self.on_copy(name))
        m.addAction("저장…").triggered.connect(lambda: self.on_save(name))
        m.exec(self.lw.viewport().mapToGlobal(pos))

    def keyPressEvent(self, e):
        if e.key() == Qt.Key.Key_Escape:
            self.close()
        else:
            super().keyPressEvent(e)


class ChatWindow(QWidget):
    """친구와의 대화창: 지난 대화 기록, 이모티콘, 글자 수 표시"""

    def __init__(self, owner, uid):
        super().__init__(None, Qt.WindowType.Window)
        self.owner, self.uid = owner, uid
        self.resize(380, 520)
        self.setStyleSheet("""
            QWidget { background: #f4f1ec; font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', 'Segoe UI Emoji', 'Apple Color Emoji', 'Noto Color Emoji', sans-serif; font-size: 10pt; }
            QTextBrowser { background: #ffffff; border: 1px solid #ddd6cc; border-radius: 10px; padding: 6px; }
            QLineEdit { background: #ffffff; border: 1px solid #cfc6b8; border-radius: 8px; padding: 6px 8px;
                        font-family: 'Segoe UI Emoji', 'Malgun Gothic', 'Apple SD Gothic Neo', 'Apple Color Emoji', 'Noto Color Emoji', sans-serif; }
            QPushButton { background: #7d6a5a; color: white; border: none; border-radius: 8px; padding: 6px 14px; }
            QPushButton:hover { background: #6a594b; }
            QToolButton { border: none; border-radius: 6px; font-size: 14pt; padding: 2px;
                          font-family: 'Segoe UI Emoji', 'Apple Color Emoji', 'Noto Color Emoji'; }
            QToolButton:hover { background: #e6dfd4; }
            QLabel#count { color: #9a8f82; }
            QToolButton#stk { padding: 1px; }
            QToolButton#add { font-size: 10pt; color: #7d6a5a; border: 1px dashed #b9ad9d; }
        """)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(10, 10, 10, 10)
        lay.setSpacing(8)
        self._limit = 300               # 평소엔 최근 300개만, 검색할 땐 전부
        self.search_box = QWidget()     # 🔍 를 누르면 나오는 대화 검색 줄
        srow = QHBoxLayout(self.search_box)
        srow.setContentsMargins(0, 0, 0, 0)
        self.search_edit = QLineEdit()
        self.search_edit.setPlaceholderText("대화 검색 (Enter: 위로 찾기)")
        self.search_edit.returnPressed.connect(lambda: self._find(back=True))
        self.search_edit.textChanged.connect(self._search_changed)
        self.search_lb = QLabel("")
        self.search_lb.setObjectName("count")
        up, down, close = QToolButton(), QToolButton(), QToolButton()
        up.setText("▲")
        up.setToolTip("위로(예전 대화) 찾기")
        down.setText("▼")
        down.setToolTip("아래로(최근 대화) 찾기")
        close.setText("✕")
        close.setToolTip("검색 닫기")
        up.clicked.connect(lambda: self._find(back=True))
        down.clicked.connect(lambda: self._find(back=False))
        close.clicked.connect(self._close_search)
        for w in (self.search_edit, self.search_lb, up, down, close):
            srow.addWidget(w, 1 if w is self.search_edit else 0)
        self.search_box.hide()
        lay.addWidget(self.search_box)
        self.view = QTextBrowser()
        self.view.setOpenLinks(False)
        self.view.anchorClicked.connect(self._anchor_clicked)
        self.view.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.view.customContextMenuRequested.connect(self._view_menu)
        lay.addWidget(self.view, 1)
        self._stick = True              # 맨 아래를 보고 있으면 새 메시지가 와도 맨 아래 유지
        self._refreshing = False
        self._settle_until = 0.0        # 창을 연 직후에는 스크롤 움직임 무시 (맨 아래 고정)
        sb = self.view.verticalScrollBar()
        sb.rangeChanged.connect(lambda *_: sb.setValue(sb.maximum()) if self._stick else None)
        sb.valueChanged.connect(self._on_scroll)
        self.grid = QGridLayout()
        self.grid.setSpacing(2)
        self._fill_emojis()
        lay.addLayout(self.grid)
        self.sgrid = QGridLayout()      # 내가 만든 이모티콘
        self.sgrid.setSpacing(2)
        self.sgrid.setAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignTop)   # 버튼이 양 끝으로 벌어지지 않게
        self._fill_stickers()
        lay.addLayout(self.sgrid)
        row = QHBoxLayout()
        self.input = QLineEdit()
        self.input.setMaxLength(MSG_MAX)
        self.input.setPlaceholderText(f"메시지 입력 (Enter로 보내기, {MSG_MAX}자까지)")
        self.input.returnPressed.connect(self._send)
        self.input.installEventFilter(self)            # Ctrl+V 로 그림 붙여넣으면 바로 보내기
        self.count = QLabel(f"0/{MSG_MAX}")
        self.count.setObjectName("count")
        self.input.textChanged.connect(lambda t: self.count.setText(f"{len(t)}/{MSG_MAX}"))
        btn = QPushButton("보내기")
        btn.clicked.connect(self._send)
        pic = QToolButton()
        pic.setText("🖼️")
        pic.setToolTip("사진·그림 보내기 (한 번에 1장, 투명 배경 그대로)\n복사한 그림은 입력칸에 Ctrl+V 로 붙여넣어도 보내져요")
        pic.clicked.connect(self._send_picture)
        find = QToolButton()
        find.setText("🔍")
        find.setToolTip("대화 검색")
        find.clicked.connect(self._open_search)
        gal = QToolButton()
        gal.setText("🗂️")
        gal.setToolTip("사진 모아보기")
        gal.clicked.connect(self._open_gallery)
        sch = QToolButton()
        sch.setText("⏰")
        sch.setToolTip("예약 메시지 (정한 시각에 자동으로 보내기)")
        sch.clicked.connect(self._open_schedule)
        row.addWidget(find)
        row.addWidget(gal)
        row.addWidget(sch)
        row.addWidget(pic)
        row.addStretch(1)
        row.addWidget(self.count)
        lay.addLayout(row)                     # 버튼 줄
        send_row = QHBoxLayout()               # 입력칸은 한 줄을 넓게 씀
        self.input.setMinimumHeight(38)
        btn.setMinimumHeight(38)
        send_row.addWidget(self.input, 1)
        send_row.addWidget(btn)
        lay.addLayout(send_row)

    def _on_scroll(self, v):
        if not self._refreshing and time.monotonic() >= self._settle_until:   # 다시 그리는 중·연 직후 움직임은 무시
            sb = self.view.verticalScrollBar()
            self._stick = v >= sb.maximum() - 4

    def _to_bottom(self):
        if self._stick:
            sb = self.view.verticalScrollBar()
            sb.setValue(sb.maximum())

    def _fill_emojis(self):
        while self.grid.count():
            item = self.grid.takeAt(0)
            if item.widget():
                item.widget().deleteLater()
        emojis = list(self.owner.cfg.get("emojis") or DEFAULT_CONFIG["emojis"])[:24]
        cols = 9
        for i, e in enumerate(emojis):
            b = QToolButton()
            b.setText(e)
            b.setToolTip("누르면 입력칸에 넣어요")
            b.clicked.connect(lambda _=False, e=e: self._insert(e))
            self.grid.addWidget(b, i // cols, i % cols)
        ed = QToolButton()
        ed.setText("✏️")
        ed.setToolTip("이모지 버튼 바꾸기")
        ed.clicked.connect(self._edit_emojis)
        n = len(emojis)
        self.grid.addWidget(ed, n // cols, n % cols)

    def _edit_emojis(self):
        cur = " ".join(self.owner.cfg.get("emojis") or DEFAULT_CONFIG["emojis"])
        text, ok = QInputDialog.getText(self, APP_NAME, "이모지 버튼에 넣을 이모지를 띄어쓰기로 구분해서 입력하세요 (24개까지)\n"
                                        "Windows는 [윈도우 키 + .] 를 누르면 이모지를 고를 수 있어요.",
                                        QLineEdit.EchoMode.Normal, cur)
        if not ok:
            return
        items = [x for x in text.split() if x][:24]
        self.owner.cfg["emojis"] = items or list(DEFAULT_CONFIG["emojis"])
        save_config(self.owner.cfg)
        for w in self.owner.chats.values():
            w._fill_emojis()

    def _insert(self, e):
        self.input.insert(e)
        self.input.setFocus()

    # ---- 내가 만든 이모티콘
    def _fill_stickers(self):
        while self.sgrid.count():
            item = self.sgrid.takeAt(0)
            if item.widget():
                item.widget().deleteLater()
        names = [n for n in (self.owner.cfg.get("stickers") or [])
                 if os.path.isfile(os.path.join(STICKER_DIR, n))]
        cols = 9
        for i, n in enumerate(names):
            b = QToolButton()
            b.setObjectName("stk")
            b.setIcon(QIcon(os.path.join(STICKER_DIR, n)))
            b.setIconSize(QPixmap(30, 30).size())
            b.setFixedSize(36, 36)
            b.setToolTip("누르면 바로 보내요 · 우클릭하면 삭제")
            b.clicked.connect(lambda _=False, n=n: self._send_sticker(n))
            b.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
            b.customContextMenuRequested.connect(lambda _p, n=n: self._sticker_menu(n))
            self.sgrid.addWidget(b, i // cols, i % cols)
        add = QToolButton()
        add.setObjectName("add")
        add.setText("＋ 이모티콘 만들기" if not names else "＋")
        add.setToolTip("사진이나 그림으로 이모티콘 만들기")
        add.clicked.connect(self._make_sticker)
        n = len(names)
        if names:
            add.setFixedSize(36, 36)
            self.sgrid.addWidget(add, n // cols, n % cols)
        else:
            self.sgrid.addWidget(add, 0, 0, 1, cols)
        fr = self.owner.friends.get(self.uid)
        fst = [p for p in (getattr(fr, "stickers", None) or []) if os.path.isfile(p)]
        if fst:                                   # 친구가 만든 이모티콘 (이 대화에서 같이 쓰기)
            row = n // cols + 1
            lab = QLabel(f"{fr.name}의 이모티콘")
            lab.setObjectName("count")
            self.sgrid.addWidget(lab, row, 0, 1, cols)
            for i, p in enumerate(fst):
                b = QToolButton()
                b.setObjectName("stk")
                b.setIcon(QIcon(p))
                b.setIconSize(QPixmap(30, 30).size())
                b.setFixedSize(36, 36)
                b.setToolTip("누르면 바로 보내요")
                b.clicked.connect(lambda _=False, p=p: self._send_sticker_file(p))
                self.sgrid.addWidget(b, row + 1 + i // cols, i % cols)

    def _make_sticker(self):
        names = list(self.owner.cfg.get("stickers") or [])
        if len(names) >= STICKER_MAX:
            QMessageBox.information(self, APP_NAME, f"이모티콘은 {STICKER_MAX}개까지예요. 안 쓰는 걸 우클릭해서 지워 주세요.")
            return
        path, _ = QFileDialog.getOpenFileName(self, "이모티콘으로 만들 사진·그림", os.path.expanduser("~"),
                                              "이미지 (*.png *.jpg *.jpeg *.gif *.bmp *.webp)")
        if not path:
            return
        r = encode_chat_image(read_image(path), STICKER_SIDE)
        if not r:
            QMessageBox.warning(self, APP_NAME, "이 파일은 그림으로 열 수 없어요.")
            return
        data = r[0]
        name = hashlib.sha1(data).hexdigest()[:20] + (".png" if data[:4] == b"\x89PNG" else ".jpg")
        os.makedirs(STICKER_DIR, exist_ok=True)
        with open(os.path.join(STICKER_DIR, name), "wb") as f:
            f.write(data)
        if name not in names:
            names.append(name)
        self.owner.cfg["stickers"] = names
        save_config(self.owner.cfg)
        for w in self.owner.chats.values():
            w._fill_stickers()
        if self.owner.net:
            self.owner.net.set_stickers(self.owner.my_stickers_payload())

    def _sticker_menu(self, name):
        m = QMenu(self)
        m.addAction("이 이모티콘 삭제").triggered.connect(lambda *_: self._delete_sticker(name))
        m.exec(QCursor.pos())

    def _delete_sticker(self, name):
        self.owner.cfg["stickers"] = [n for n in (self.owner.cfg.get("stickers") or []) if n != name]
        save_config(self.owner.cfg)
        try:
            os.remove(os.path.join(STICKER_DIR, name))
        except OSError:
            pass
        for w in self.owner.chats.values():
            w._fill_stickers()
        if self.owner.net:
            self.owner.net.set_stickers(self.owner.my_stickers_payload())

    def _send_sticker(self, name):
        self._send_sticker_file(os.path.join(STICKER_DIR, name))

    def _send_sticker_file(self, path):
        try:
            with open(path, "rb") as f:
                data = f.read()
        except OSError:
            return
        b64 = base64.b64encode(data).decode("ascii")
        if len(b64) > IMG_B64_MAX:
            return
        self.owner.send_message(self.uid, "", data, b64, sticker=True)
        self.input.setFocus()

    # ---- 사진 보내기 / 받은 그림 복사·저장
    def eventFilter(self, obj, ev):
        if obj is self.input and ev.type() == QEvent.Type.KeyPress and ev.matches(QKeySequence.StandardKey.Paste):
            if self._paste_picture():
                return True
        return super().eventFilter(obj, ev)

    def _paste_picture(self):
        """복사해 둔 그림(또는 탐색기에서 복사한 그림 파일)이면 바로 보내기. 글자면 평소처럼 붙여넣기"""
        cb = QApplication.clipboard()
        md = cb.mimeData()
        if md is None:
            return False
        img = None
        if md.hasUrls():
            for u in md.urls():
                path = u.toLocalFile()
                if path and os.path.splitext(path)[1].lower() in (".png", ".jpg", ".jpeg", ".gif", ".bmp", ".webp"):
                    img = read_image(path)
                    break
        if img is None or img.isNull():
            if md.hasText() and md.text().strip():
                return False                  # 글자를 복사했으면 그림으로 보내지 않음
            if not md.hasImage():
                return False
            img = cb.image()
        r = encode_chat_image(img, CHAT_IMG_SIDE)
        if not r:
            return False
        self.owner.send_message(self.uid, "", r[0], r[1])
        return True

    def _send_picture(self):
        path, _ = QFileDialog.getOpenFileName(self, "보낼 사진·그림 (1장)", os.path.expanduser("~"),
                                              "이미지 (*.png *.jpg *.jpeg *.gif *.bmp *.webp)")
        if not path:
            return
        r = encode_chat_image(read_image(path), CHAT_IMG_SIDE)
        if not r:
            QMessageBox.warning(self, APP_NAME, "이 파일은 그림으로 열 수 없어요.")
            return
        self.owner.send_message(self.uid, "", r[0], r[1])
        self.input.setFocus()

    @staticmethod
    def _img_name(url):
        t = url if isinstance(url, str) else url.toString()
        if t.startswith("gimg:"):
            n = os.path.basename(t[5:])
            if os.path.isfile(os.path.join(CHAT_IMG_DIR, n)):
                return n
        return None

    def _anchor_clicked(self, url):
        if (url if isinstance(url, str) else url.toString()).startswith("gavatar:"):
            s = self.owner.friends.get(self.uid)
            p = getattr(s, "avatar", "") if s else ""
            if p and os.path.isfile(p):        # 친구 프사 크게 보기
                self._show_image(p)
            return
        n = self._img_name(url)
        if n:
            self._show_image(n)              # 누르면 크게 보기 (우클릭은 복사·저장 메뉴)

    def _show_image(self, name):
        self._viewer = ImageViewer(os.path.join(CHAT_IMG_DIR, name),
                                   lambda: self._copy_image(name), lambda: self._save_image(name))
        self._viewer.show()
        self._viewer.raise_()
        self._viewer.activateWindow()

    def _open_schedule(self):
        f = self.owner.friends.get(self.uid)
        ScheduleDialog(self.owner, self.uid, f.name if f else "친구", self).exec()

    def _open_gallery(self):
        f = self.owner.friends.get(self.uid)
        g = getattr(self, "_gallery", None)
        try:
            if g is not None and g.isVisible():
                g.refresh()
                g.raise_()
                g.activateWindow()
                return
        except RuntimeError:            # 이미 닫혀 지워진 창
            pass
        self._gallery = GalleryWindow(f.name if f else "", self.uid, self._show_image,
                                      self._copy_image, self._save_image)
        self._gallery.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose)
        self._gallery.show()

    # ---- 대화 검색
    def _open_search(self):
        if not self.search_box.isVisible():
            self.search_box.show()
            if self._limit is not None:
                self._limit = None           # 예전 대화까지 전부 불러와서 찾기
                self.refresh()
        self.search_edit.setFocus()
        self.search_edit.selectAll()

    def _close_search(self):
        self.search_box.hide()
        self.search_edit.clear()
        self.view.setExtraSelections([])
        self._limit = 300
        self.refresh()
        self.input.setFocus()

    def _search_changed(self, _text):
        self.search_lb.setText("")
        self.view.setExtraSelections([])
        self.view.moveCursor(QTextCursor.MoveOperation.End)   # 새로 찾으면 최근 대화부터 위로

    def _find(self, back=True):
        text = self.search_edit.text().strip()
        if not text:
            return
        self._stick = False
        found = self.view.find(text, QTextDocument.FindFlag.FindBackward) if back else self.view.find(text)
        if not found:
            self.search_lb.setText("더 없어요" if self.view.extraSelections() else "없어요")
            return
        cur = self.view.textCursor()
        sel = QTextEdit.ExtraSelection()
        fmt = QTextCharFormat()
        fmt.setBackground(QColor("#ffd54a"))
        sel.format = fmt
        sel.cursor = cur
        self.view.setExtraSelections([sel])
        self.view.ensureCursorVisible()
        self.search_lb.setText("")

    def _view_menu(self, _pos):
        vp = self.view.viewport().mapFromGlobal(QCursor.pos())
        n = self._img_name(self.view.anchorAt(vp))
        if n:
            self._image_menu(n)
            return
        m = self.view.createStandardContextMenu()
        m.exec(QCursor.pos())

    def _image_menu(self, name):
        m = QMenu(self)
        m.addAction("크게 보기").triggered.connect(lambda *_: self._show_image(name))
        m.addAction("그림 복사").triggered.connect(lambda *_: self._copy_image(name))
        m.addAction("그림 저장…").triggered.connect(lambda *_: self._save_image(name))
        m.exec(QCursor.pos())

    def _copy_image(self, name):
        path = os.path.join(CHAT_IMG_DIR, name)
        img = QImage(path)
        if img.isNull():
            return
        md = QMimeData()
        md.setImageData(img)
        if name.endswith(".png"):                 # 투명 배경을 지원하는 프로그램용
            try:
                with open(path, "rb") as f:
                    data = f.read()
                md.setData("image/png", QByteArray(data))
                md.setData("PNG", QByteArray(data))
            except OSError:
                pass
        QApplication.clipboard().setMimeData(md)
        self.owner.me.set_bubble("그림을 복사했어요!", 2000)

    def _save_image(self, name):
        ext = os.path.splitext(name)[1]
        base = os.path.join(os.path.expanduser("~"), "Pictures")
        if not os.path.isdir(base):
            base = os.path.expanduser("~")
        default = os.path.join(base, datetime.datetime.now().strftime("곰람이_%Y%m%d_%H%M%S") + ext)
        flt = "PNG 그림 (*.png)" if ext == ".png" else "JPG 그림 (*.jpg)"
        path, _ = QFileDialog.getSaveFileName(self, "그림 저장", default, flt)
        if not path:
            return
        if not path.lower().endswith(ext):
            path += ext
        try:
            shutil.copyfile(os.path.join(CHAT_IMG_DIR, name), path)
        except OSError as e:
            QMessageBox.warning(self, APP_NAME, f"저장하지 못했어요.\n{e}")

    def _send(self):
        text = self.input.text().strip()
        if text:
            self.owner.send_message(self.uid, text)
            self.input.clear()
        self.input.setFocus()

    def refresh(self):
        name = self.owner.friend_name(self.uid)
        s = self.owner.friends.get(self.uid)
        state = "접속 중" if (s and s.online) else "오프라인"
        self.setWindowTitle(f"{name} ({state}) - 곰람이 대화")
        apath = getattr(s, "avatar", "") if s else ""
        has_av = bool(apath and os.path.isfile(apath))
        if has_av:
            self.setWindowIcon(QIcon(apath))
        else:
            apath = default_avatar_path()            # 프사가 없으면 카톡처럼 기본 프사
        avatar = QUrl.fromLocalFile(apath).toString() if apath else ""
        rows, last_day = [], None
        hist = load_history(self.uid)
        shown = hist if self._limit is None else hist[-self._limit:]

        def _key(x):                                  # 같은 사람이 같은 분에 보낸 말은 한 묶음 (카톡처럼)
            if not x:
                return None
            tt = datetime.datetime.fromtimestamp(x.get("t", 0))
            return bool(x.get("me")), tt.strftime("%Y%m%d%H%M")

        for idx, m in enumerate(shown):
            t = datetime.datetime.fromtimestamp(m.get("t", 0))
            day = t.strftime("%Y년 %m월 %d일")
            if day != last_day:
                rows.append(f'<p align="center" style="color:#a39888; font-size:9pt;">— {day} —</p>')
                last_day = day
            k = _key(m)
            first = idx == 0 or _key(shown[idx - 1]) != k
            last = idx == len(shown) - 1 or _key(shown[idx + 1]) != k
            text = html_escape(str(m.get("text", ""))).replace("\n", "<br>")
            hm = t.strftime("%H:%M") if last else ""      # 시각은 묶음의 마지막 말에만
            mine = bool(m.get("me"))
            pic = self._img_html(m)
            bubble = ""
            if text:
                bubble = (f'<table cellpadding="7" cellspacing="0" style="background-color:'
                          f'{"#ffe08a" if mine else "#ece6dd"};"><tr><td>{text}</td></tr></table>')
            if mine:
                rows.append(
                    '<table width="100%" cellspacing="0"><tr><td align="right">'
                    + (f'<span style="color:#a39888; font-size:8pt;">{hm}</span>&nbsp;' if hm else "")
                    + f'{pic}{bubble}</td></tr></table>')
            else:
                av = '<td width="44"></td>'
                who = ""
                if first:                      # 친구 프사·이름은 묶음의 첫 말에만 (카톡처럼 왼쪽에)
                    if avatar:
                        img = f'<img src="{html_escape(avatar)}" width="38" height="38">'
                        if has_av:             # 누르면 프사 크게 보기
                            img = f'<a href="gavatar:">{img}</a>'
                        av = f'<td width="44" valign="top">{img}</td>'
                    who = f'<span style="color:#7d6a5a; font-size:8pt;"><b>{html_escape(name)}</b></span><br>'
                tm = f'<span style="color:#a39888; font-size:8pt;">{hm}</span>' if hm else ""
                rows.append(
                    f'<table width="100%" cellspacing="0"><tr>{av}<td align="left">'
                    f'{who}{pic}{bubble}{tm}</td></tr></table>')
        if not rows:
            rows.append('<p align="center" style="color:#a39888;">아직 대화가 없어요. 첫 메시지를 보내 보세요!</p>')
        sb = self.view.verticalScrollBar()
        if self.search_box.isVisible() and self.search_edit.text().strip():   # 검색 중이면 보던 자리 유지
            keep = sb.value()
            self._refreshing = True
            self.view.setHtml("".join(rows))
            sb.setValue(keep)
            self._refreshing = False
            self.view.setExtraSelections([])
            return
        self._stick = True
        self._settle_until = time.monotonic() + 1.0
        self._refreshing = True
        self.view.setHtml("".join(rows))
        sb.setValue(sb.maximum())
        self._refreshing = False
        for ms in (0, 50, 200, 500, 900):        # 글자·그림 배치가 끝난 뒤에도 맨 아래로
            QTimer.singleShot(ms, self._to_bottom)

    def _img_html(self, m):
        n = m.get("img")
        if not n:
            return ""
        path = os.path.join(CHAT_IMG_DIR, os.path.basename(str(n)))
        size = QImageReader(path).size()
        if not size.isValid():
            return '<span style="color:#a39888;">(그림을 찾을 수 없어요)</span><br>'
        side = 110 if m.get("stk") else 220
        w, h = size.width(), size.height()
        k = min(1.0, side / max(w, h))
        url = QUrl.fromLocalFile(path).toString()
        return (f'<a href="gimg:{html_escape(os.path.basename(path))}">'
                f'<img src="{html_escape(url)}" width="{max(1, int(w * k))}" height="{max(1, int(h * k))}"></a><br>')

    def showEvent(self, e):
        super().showEvent(e)
        self._stick = True                     # 창을 열면 항상 제일 최근 대화부터
        self._settle_until = time.monotonic() + 1.0
        for ms in (0, 50, 200, 500, 900):
            QTimer.singleShot(ms, self._to_bottom)

    def closeEvent(self, e):
        self.owner.chats.pop(self.uid, None)
        super().closeEvent(e)


class Bridge(QObject):
    event = Signal(str, object)


# ---------------------------------------------------------------- 메인 위젯

class Gomrami(QWidget):
    BUBBLE_AREA = 120
    MARGIN = 6
    GAP = 8

    def __init__(self, cfg, fb):
        super().__init__(None, Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint
                         | Qt.WindowType.Tool)
        self.setWindowTitle(APP_NAME)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.setAttribute(Qt.WidgetAttribute.WA_ShowWithoutActivating)
        if sys.platform == "darwin":
            self.setAttribute(Qt.WidgetAttribute.WA_MacAlwaysShowToolWindow)
        self.setMouseTracking(True)

        self.cfg = cfg
        self.flipped = False
        self.anchor = None
        self._env_key = None
        self._fs_hidden = False
        self.bfont = QFont()
        self.bfont.setFamilies(["Segoe UI Emoji", "Malgun Gothic", "Apple SD Gothic Neo", "Noto Sans CJK KR",
                                "Apple Color Emoji", "Noto Color Emoji", "sans-serif"])   # 이모지 먼저 (🐈‍⬛ 같은 합친 이모지)
        self.bfont.setPointSize(10)

        self.default_pm = make_default_pixmap()
        self.me = Sprite(self, self.default_pm, cfg["size"])
        self.me.status = str(cfg.get("status") or "")[:STATUS_MAX]
        self.load_my_image()
        self.friends = {}
        self._press = None          # (sprite, 시작 위치, 시작 중심 x)
        self._dragging = False
        self._last_poke = {}
        self._hf_sent = {}          # 친구 uid -> 내가 마지막으로 누른 시각 (하이파이브)
        self._hf_recv = {}          # 친구 uid -> 친구가 마지막으로 나를 누른 시각
        self._hf_last = {}
        self._awake_until = 0.0     # 밤에 눌러서 깨운 시각 + 10분
        self._preview_sleep_until = 0.0   # 설정 창 '미리보기'로 잠깐 조는 중
        self._taps = {}                   # 캐릭터별 누른 시각들 (연타 확인, 내 곰람이는 "me")
        self._gift_sent = {}
        self._hands = {}                  # 손잡기 중인 두 캐릭터
        self._rps_in, self._rps_out = {}, {}   # 가위바위보: 받은 신청 / 보낸 신청 (uid -> (낸 것, 시각))
        self._kb_count = 0                # 친구에게 보낼 키보드 친 횟수
        self._kb_timer = QTimer(self)
        self._kb_timer.setSingleShot(True)
        self._kb_timer.setInterval(2000)
        self._kb_timer.timeout.connect(self._flush_keys)
        self._dizzy_last = {}
        self._pet = None                  # 쓰다듬기 (마우스 좌우 문지르기) 추적
        self._pet_sent = {}
        self._pet_bubble_at = 0.0
        self._cheer_sent = {}
        self._focus_end = 0               # 내 집중 끝나는 서버 시각(ms)
        self._together_tick = 0           # 친구와 같이 켜 둔 시간 세기 (초)
        self._poke_pts = {}               # 콕 우정 점수는 10초에 한 번만
        self._pending_hello = set()
        self._last_chime = None
        self._chime_left = 0
        self._alarm_until = 0.0
        self._chime_bubble = None
        self._error_shown = False
        self.particles = []         # 누르면 튀어나오는 이모지
        self.event = None           # 오늘 하는 명절 이벤트
        self._event_day = None
        self.fall = []              # 명절 이벤트: 캐릭터 위로 내리는 눈·꽃가루·낙엽
        self.ftimer = QTimer(self)
        self.ftimer.setInterval(40)
        self.ftimer.timeout.connect(self._tick_fall)
        self._np_busy, self._np_sent, self._np_sent_t = False, None, 0.0
        self.np_timer = QTimer(self)
        self.np_timer.timeout.connect(self._np_tick)
        self.np_timer.start(10000)
        self.usage = load_usage()
        self._usage_dirty = 0
        self.usage_timer = QTimer(self)
        self.usage_timer.timeout.connect(self._usage_tick)
        self.usage_timer.start(USAGE_STEP * 1000)
        self._hide = None           # 숨바꼭질: 숨은 친구를 찾는 중
        self._my_hide = None        # 숨바꼭질: 내 캐릭터가 숨은 중
        self.doodles = {}           # 친구 uid → 같이 낙서장 창
        self._doodle_sent, self._doodle_inv = {}, {}
        self.ptimer = QTimer(self)
        self.ptimer.setInterval(16)
        self.ptimer.timeout.connect(self._tick_particles)
        self.btimer = QTimer(self)  # 숨쉬기 움직임
        self.btimer.setInterval(40)
        self.btimer.timeout.connect(self._breath_tick)
        self.btimer.start()
        self.efont = QFont()
        self.efont.setFamilies(["Segoe UI Emoji", "Apple Color Emoji", "Noto Color Emoji", "sans-serif"])
        self.chats = {}             # 친구 uid -> 대화창
        self.settings_win = None
        self._declined = set()
        self.updater = Updater()
        self.updater.found.connect(self._on_update_found)
        self.updater.none.connect(lambda msg: self.me.set_bubble(msg, 3500))
        self.updater.failed.connect(self._on_update_failed)
        self._update_path = None
        self._started_at = time.monotonic()
        QTimer.singleShot(1500, self._register_hotkeys)
        self.updater.downloaded.connect(self._on_update_downloaded)
        QTimer.singleShot(15000, self._auto_check_update)
        self.update_timer = QTimer(self)
        self.update_timer.timeout.connect(self._auto_check_update)
        self.update_timer.start(10 * 60 * 1000)          # 켜져 있는 동안 10분마다 새 버전 확인
        self.keyhook = KeyHook(self._on_key)
        self._apply_type_bounce()

        self.chime_timer = QTimer(self)
        self.chime_timer.setInterval(900)
        self.chime_timer.timeout.connect(self._chime_step)
        self.clock_timer = QTimer(self)
        self.clock_timer.timeout.connect(self._check_hour)
        self.clock_timer.start(1000)
        self.raise_timer = QTimer(self)
        self.raise_timer.timeout.connect(self._keep_on_top)
        self.raise_timer.start(3000)
        self.env_timer = QTimer(self)          # 작업 표시줄 이동·자동 숨김·전체 화면 감시
        self.env_timer.timeout.connect(self._check_env)
        self.env_timer.start(500)
        QGuiApplication.instance().screenAdded.connect(lambda *_: self.relayout())
        QGuiApplication.instance().screenRemoved.connect(lambda *_: QTimer.singleShot(200, self.relayout))

        self.net = None
        self.bridge = Bridge()
        self.bridge.event.connect(self._on_net_event)
        self._hovering = None                  # 마우스가 올라가 있는 캐릭터 (날씨·시각 칸)
        self._hover_timer = QTimer(self)
        self._hover_timer.setSingleShot(True)
        self._hover_timer.setInterval(500)
        self._hover_timer.timeout.connect(lambda: self._set_hover(None))
        self.weather_timer = QTimer(self)      # 날씨 (30분마다)
        self.weather_timer.timeout.connect(self.refresh_weather)
        self.weather_timer.start(WEATHER_REFRESH_MS)
        QTimer.singleShot(3000, self.refresh_weather)
        if fb:
            self.net = FirebaseNet(fb["apiKey"], fb["databaseURL"], cfg.get("refresh_token", ""),
                                   lambda n, *a: self.bridge.event.emit(n, a))

        if cfg.get("autostart"):
            set_autostart(True)   # 실행 파일 위치가 바뀌어도 매번 최신 경로로 등록

        self.relayout()
        if self.net:
            QTimer.singleShot(500, self._start_net)

    # ---- 소리 (전체 화면 중에는 조용히)
    def sound(self, path):
        if not self._fs_hidden:
            play_sound(path, float(self.cfg.get("volume", 0.7)))

    # ---- 내 이미지
    def _my_image_file(self):
        p = resolve_path(self.cfg.get("image"))
        return p if p and os.path.exists(p) else ""

    def load_my_image(self):
        p = self._my_image_file()
        if p:
            if p.lower().endswith(".gif"):
                try:
                    with open(p, "rb") as f:
                        if self.me.set_movie(f.read()):
                            return
                except OSError:
                    pass
            pm = QPixmap(p)
            if not pm.isNull():
                self.me.set_pixmap(pm)
                return
        self.me.set_pixmap(self.default_pm)

    def my_sounds_payload(self):
        """친구에게 들려줄 내 콕·메시지 소리 (200KB 이하만)"""
        out = {}
        for kind, key in (("poke", "click_sound"), ("msg", "send_msg_sound")):
            p = resolve_path(self.cfg.get(key))
            ext = os.path.splitext(p)[1].lower() if p else ""
            if p and os.path.exists(p) and ext in SOUND_EXTS and os.path.getsize(p) <= SOUND_SHARE_LIMIT:
                with open(p, "rb") as f:
                    out[kind] = {"b64": base64.b64encode(f.read()).decode("ascii"), "ext": ext}
        ver = hashlib.md5(json.dumps(out, sort_keys=True).encode()).hexdigest()[:10] if out else ""
        return out, ver

    def my_image_payload(self):
        """친구에게 보낼 이미지 (base64, 버전)"""
        p = self._my_image_file()
        if not p:
            return "", ""
        b64 = ""
        if p.lower().endswith(".gif") and os.path.getsize(p) <= GIF_SHARE_LIMIT:
            with open(p, "rb") as f:
                b64 = base64.b64encode(f.read()).decode("ascii")
        else:
            pm = QPixmap(p)
            if not pm.isNull():
                b64 = pixmap_to_b64(pm)
        if not b64:
            return "", ""
        return b64, hashlib.md5(b64.encode()).hexdigest()[:10]

    # ---- 배치
    def fpref(self, uid):
        pref = dict(FRIEND_PREF_DEFAULT)
        saved = self.cfg["friend_prefs"].get(uid)
        if isinstance(saved, dict):
            pref.update(saved)
        return pref

    def set_fpref(self, uid, key, value):
        self.cfg["friend_prefs"].setdefault(uid, {})[key] = value
        save_config(self.cfg)

    def size_of(self, s):
        """내 곰람이는 내 크기, 친구 곰람이는 친구별 설정 (기본: 나와 같게)"""
        if s is self.me or not s.uid:
            return self.cfg["size"]
        v = self.fpref(s.uid).get("size")
        return v if v in [x for _, x in SIZES] else self.cfg["size"]

    def sprites(self):
        return list(self.friends.values()) + [self.me]

    def target_screen(self):
        name = self.cfg.get("screen") or ""
        for sc in QGuiApplication.screens():
            if sc.name() == name:
                return sc
        return QGuiApplication.primaryScreen()

    def compute_anchor(self):
        sc = self.target_screen()
        g, ag = sc.geometry(), sc.availableGeometry()
        primary = sc == QGuiApplication.primaryScreen()
        tb = Win32.taskbar() if primary else None
        dpr = sc.devicePixelRatio()
        mode, line, ref, ltr = compute_placement(
            sys.platform, (g.x(), g.y(), g.width(), g.height()),
            (ag.x(), ag.y(), ag.width(), ag.height()), tb, dpr)
        off = self.cfg["offsets"].get(mode)
        if not isinstance(off, (int, float)):
            off = self.default_offset(mode, g.x() + g.width(), dpr, primary)
        cx = ref + off if ltr else ref - off
        lo, hi = g.x() + self.cfg["size"] / 2, g.x() + g.width() - self.cfg["size"] / 2
        return {"mode": mode, "line": line, "ref": ref, "ltr": ltr, "cx": max(lo, min(hi, cx)),
                "g": (g.x(), g.y(), g.width(), g.height()), "dpr": dpr, "screen": sc.name(),
                "autohide": bool(tb and tb["autohide"])}

    def default_offset(self, mode, g_right, dpr, primary):
        my = self.cfg["size"]
        if mode in ("left", "right"):
            return my / 2 + 8
        if sys.platform == "darwin":
            return 60
        if primary:
            cx = Win32.clock_center_x()            # Windows 10 은 시계 위치를 직접 찾음
            if cx:
                return max(my / 2, g_right - cx / dpr)
        return 75

    def relayout(self):
        """크기까지 다시 계산 (이미지 크기·화면 배율이 바뀔 때)"""
        for s in self.sprites():
            s.set_size(self.size_of(s))
        self.place()

    def seat_sequence(self, ltr=True):
        """왼쪽부터 앉는 순서. 저장된 순서를 따르고, 새 친구는 내 곰람이 반대쪽 끝에"""
        fr = sorted(self.friends.values(), key=lambda s: (s.name, s.uid))
        by = {s.uid: s for s in fr}
        seq = []
        for k in self.cfg.get("seat_order") or []:
            s = self.me if k == "me" else by.get(k)
            if s is not None and s not in seq:
                seq.append(s)
        rest = [s for s in fr if s not in seq]
        if self.me not in seq:
            seq = [self.me] + seq if ltr else seq + [self.me]
        return seq + rest if ltr else rest + seq

    def _swap_seat(self, s, step):
        seq = self.seat_sequence(self.anchor["ltr"] if self.anchor else True)
        if s not in seq:
            return
        i = seq.index(s)
        j = i + step
        if 0 <= j < len(seq):
            seq[i], seq[j] = seq[j], seq[i]
            self.cfg["seat_order"] = ["me" if x is self.me else x.uid for x in seq]
            save_config(self.cfg)
            self.place()

    def seat_dx(self, s):
        d = self.cfg.get("seat_dx")
        try:
            v = int((d or {}).get(s.uid, 0)) if isinstance(d, dict) and s.uid else 0
        except (TypeError, ValueError):
            v = 0
        lim = int(s.size * 3)
        return max(-lim, min(lim, v))

    def _arm_nudge(self, s):
        self._nudge_armed = (s, time.monotonic())
        QToolTip.showText(QCursor.pos(), f"{s.name} 캐릭터를 좌우로 끌어서 옮기세요 (30초 안에)", self)

    def _reset_nudge(self, s):
        d = self.cfg.get("seat_dx")
        if isinstance(d, dict) and s.uid in d:
            del d[s.uid]
            save_config(self.cfg)
            self.place()

    def _add_seat_actions(self, m, s):
        if s is not self.me and s.uid:
            m.addAction("↔ 이 캐릭터만 옮기기").triggered.connect(lambda *_: self._arm_nudge(s))
            if self.seat_dx(s):
                m.addAction("↺ 옮긴 위치 되돌리기").triggered.connect(lambda *_: self._reset_nudge(s))
        seq = self.seat_sequence(self.anchor["ltr"] if self.anchor else True)
        if len(seq) < 2 or s not in seq:
            return
        i = seq.index(s)
        a1 = m.addAction("◀ 왼쪽과 자리 바꾸기")
        a1.setEnabled(i > 0)
        a1.triggered.connect(lambda *_: self._swap_seat(s, -1))
        a2 = m.addAction("오른쪽과 자리 바꾸기 ▶")
        a2.setEnabled(i < len(seq) - 1)
        a2.triggered.connect(lambda *_: self._swap_seat(s, 1))

    def friend_gap(self):
        try:
            return max(FRIEND_GAP_MIN, min(FRIEND_GAP_MAX, int(self.cfg.get("friend_gap", self.GAP))))
        except (TypeError, ValueError):
            return self.GAP

    def place(self):
        a = self.compute_anchor()
        self.anchor = a
        self._env_key = (a["mode"], a["line"], a["ref"], a["cx"], a["g"], a["dpr"], a["screen"])
        self.flipped = a["mode"] == "top"
        my = self.cfg["size"]
        friends = sorted(self.friends.values(), key=lambda s: (s.name, s.uid))
        gap = self.friend_gap()
        seq = self.seat_sequence(a["ltr"])
        i = seq.index(self.me)
        rel, x = {}, -sum(s.size + gap for s in seq[:i])           # 내 곰람이 왼쪽 끝 = 0
        for s in seq:
            rel[id(s)] = x + (0 if s is self.me else self.seat_dx(s))
            x += (my if s is self.me else s.size) + gap
        lo = min([0.0] + [rel[id(s)] for s in seq])
        hi = max([float(my)] + [rel[id(s)] + s.size for s in seq if s is not self.me])
        W = int(max(280, self.MARGIN * 2 + hi - lo))
        fm = QFontMetrics(self.bfont)
        need = max([0] + [fm.boundingRect(QRect(0, 0, BUBBLE_W, 4000), TEXT_FLAGS, b.bubble_text).height() + 34
                          for b in self.sprites() if b.bubble_text])
        H = max(self.BUBBLE_AREA, need) + int(max([my] + [s.size for s in friends]) * 1.3) + 4
        for _attempt in range(3):               # 말풍선·상태 칸이 위로 쌓여 넘치면 창을 키움
            self.setFixedSize(W, H)
            gx, gy, gw, gh = a["g"]
            cx = a["cx"]
            if a["ltr"]:
                win_x = cx - my / 2 + lo - self.MARGIN
            else:
                win_x = cx - my / 2 + hi + self.MARGIN - W
            win_x = int(round(max(gx, min(gx + gw - W, win_x))))
            oy = int(self.cfg.get("offset_y") or 0)
            win_y = int(round(a["line"] + oy)) if self.flipped else int(round(a["line"] - oy - H))

            def slot(x, size):
                if self.flipped:
                    return QRectF(x, 0, size, size * 1.3)
                return QRectF(x, H - size * 1.3, size, size * 1.3)

            base = cx - my / 2 - win_x
            for s in seq:                          # 왼쪽부터 자리 순서대로
                s.slot = slot(base + rel[id(s)], s.size)
            placed = []
            for s in self.sprites():
                if s.bubble_text:
                    self.layout_bubble(s, placed)
                    placed.append(s.bubble_body)
            over = self._text_overflow()
            if over <= 0:
                break
            H += over
        self._placing = True
        self.move(win_x, win_y)
        self.update_mask()
        self._placing = False
        self.update()

    def _avoid(self, rect, placed):
        """먼저 놓인 칸과 겹치면 위로(거꾸로 모드는 아래로) 비켜 놓기"""
        hit = next((o for o in placed if rect.intersects(o)), None)
        while hit is not None:
            if self.flipped:
                rect.moveTop(hit.bottom() + 2)
            else:
                rect.moveBottom(hit.top() - 2)
            hit = next((o for o in placed if rect.intersects(o)), None)
        return rect

    def _bubble_bodies(self):
        return [s.bubble_body for s in self.sprites() if s.bubble_path is not None]

    def _text_overflow(self):
        rects = self._bubble_bodies() + [r for r, _t in self.status_rects().values()]
        hr, _t = self.hover_rect()
        if hr is not None:
            rects.append(hr)
        for s in self.sprites():                          # 위로 옮긴 모자·장식도 잘리지 않게
            if isinstance(self.cfg.get("deco_pos"), dict) and self._deco_key(s) in self.cfg["deco_pos"]:
                rects += [r for _k, r in self.deco_rects(s)]
        if not rects:
            return 0
        if self.flipped:
            return max(0, math.ceil(max(r.bottom() for r in rects) - self.height() + 1))
        return max(0, math.ceil(1 - min(r.top() for r in rects)))

    def layout_bubble(self, s, placed=()):
        fm = QFontMetrics(self.bfont)
        tr = fm.boundingRect(QRect(0, 0, BUBBLE_W, 4000), TEXT_FLAGS, s.bubble_text)
        pad, tail = 8, 8
        bw, bh = tr.width() + pad * 2, tr.height() + pad * 2
        ir = s.image_rect()
        ax = ir.center().x()
        bx = min(max(2.0, ax - bw / 2), self.width() - bw - 2)
        if self.flipped:      # 캐릭터 아래에 말풍선
            by = ir.bottom() + 2 + tail
        else:                 # 캐릭터 위에 말풍선
            by = ir.top() - 2 - tail - bh
        rect = self._avoid(QRectF(bx, by, bw, bh), placed)
        s.bubble_body = QRectF(rect)
        path = QPainterPath()
        path.addRoundedRect(rect, 10, 10)
        tx = min(max(rect.left() + 12, ax), rect.right() - 12)
        t = QPainterPath()
        if self.flipped:
            t.moveTo(tx - 6, rect.top() + 1)
            tip = ir.bottom() + 2                  # 밀려나도 꼬리는 말한 캐릭터까지
            t.lineTo(ax, tip)
            t.lineTo(tx + 6, rect.top() + 1)
            s.bubble_rect = rect.adjusted(-3, tip - rect.top() - 3, 3, 3)
        else:
            t.moveTo(tx - 6, rect.bottom() - 1)
            tip = ir.top() - 2
            t.lineTo(ax, tip)
            t.lineTo(tx + 6, rect.bottom() - 1)
            s.bubble_rect = rect.adjusted(-3, -3, 3, tip - rect.bottom() + 3)
        t.closeSubpath()
        s.bubble_path = path.united(t)
        s.bubble_text_rect = QRectF(rect.left() + pad, rect.top() + pad, tr.width(), tr.height())

    def unread_total(self):
        return sum(int(v) for v in self.cfg.get("unread", {}).values() if isinstance(v, int))

    def badge_rect(self):
        """내 곰람이 옆 안 읽은 메시지 수 동그라미"""
        if not self.unread_total() or self.me.slot.isNull():
            return None
        ir = self.me.image_rect()
        d = 20.0
        x = min(ir.right() - d * 0.4, self.width() - d - 1)
        y = (ir.bottom() - d * 0.6) if self.flipped else (ir.top() - d * 0.4)
        return QRectF(x, max(1.0, y), d, d)

    # ---- 가만히 있을 때 숨쉬기
    BREATH_PERIOD = 3.2         # 한 번 숨쉬는 데 걸리는 초
    BREATH_AMOUNT = 0.03        # 얼마나 납작해졌다 늘어나는지

    def breath(self, s):
        if not self.cfg.get("breathe", True):
            return 0.0
        key = s.uid or "me"
        phase = (int(hashlib.md5(key.encode("utf-8")).hexdigest()[:4], 16) % 1000) / 1000 * 2 * math.pi
        t = time.monotonic() * 2 * math.pi / self.BREATH_PERIOD + phase
        return self.BREATH_AMOUNT * (0.5 + 0.5 * math.sin(t))

    def _breath_tick(self):
        if self.isVisible() and (self.cfg.get("breathe", True)
                                 or any(s.motion or s.sleeping for s in self.sprites())):
            self.update()

    def motion_started(self, dur):
        """움직이는 동안은 클릭 영역을 넓혀 그림이 잘리지 않게"""
        self.update_mask()
        QTimer.singleShot(int(dur * 1000) + 80, self.update_mask)

    # ---- 상태 메시지 · 졸음 zzz
    def status_font(self):
        f = QFont(self.bfont)
        f.setPointSize(8)
        return f

    def status_rects(self):
        """보이는 상태·음악 칸 전부를 서로, 그리고 말풍선과 안 겹치게 배치"""
        placed, out = self._bubble_bodies(), {}
        hr, _t = self.hover_rect()
        if hr is not None:
            placed.append(hr)
        for s in sorted((x for x in self.sprites() if not x.slot.isNull()), key=lambda x: x.slot.center().x()):
            r, text = self._status_base(s)
            if r is not None:
                placed.append(self._avoid(r, placed))
                out[id(s)] = (r, text)
        return out

    def status_rect(self, s):
        return self.status_rects().get(id(s), (None, ""))

    def _status_base(self, s):
        """캐릭터 머리 위 작은 상태 메시지 칸 (말풍선이 떠 있으면 숨김)"""
        left = self.focus_left(s)
        np_t = self.np_of(s)
        if (not s.status and left <= 0 and not np_t) or s.bubble_text or s.slot.isNull() or s.hiding:
            return None, ""
        if s is getattr(self, "_hovering", None) and self.has_hover_info(s):   # 날씨 칸이 대신 뜸
            return None, ""
        fm = QFontMetrics(self.status_font())
        maxw = max(70, s.size + self.friend_gap() - 4)          # 길면 ... 대신 줄바꿈
        if left > 0:                                             # 집중 중이면 남은 시간
            text = f"🔥 집중 {left // 60}:{left % 60:02d}"
        else:
            text = nl(s.status)
        if np_t:                                                 # 지금 듣는 노래 (제목은 마우스를 올리면)
            text = (text + " " if text else "") + "🎵"
        br = fm.boundingRect(QRect(0, 0, int(maxw - 10), 2000), WRAP_FLAGS, text)
        w, h = br.width() + 10, br.height() + 4
        ir = s.image_rect()
        x = min(max(1.0, ir.center().x() - w / 2), self.width() - w - 1)
        y = (ir.bottom() + 3) if self.flipped else ir.top() - h - 3
        return QRectF(x, y, w, h), text

    def zzz_rect(self, s):
        if not s.sleeping or s.slot.isNull() or s.hiding or (s is not self.me and not s.online):
            return None
        ir = s.image_rect()
        sz = s.size
        x = ir.right() - ir.width() * 0.15
        if self.flipped:
            return QRectF(x - 4, ir.bottom() - ir.height() * 0.2, sz * 0.35 + 22, sz * 0.5 + 22)
        return QRectF(x - 4, ir.top() + ir.height() * 0.2 - sz * 0.5 - 22, sz * 0.35 + 22, sz * 0.5 + 22)

    def _paint_zzz(self, p):
        for s in self.sprites():
            r = self.zzz_rect(s)
            if r is not None:
                self._paint_zzz_one(p, r)

    def _paint_zzz_one(self, p, r):
        now = time.monotonic()
        f = QFont(self.bfont)
        f.setBold(True)
        for i in range(3):
            ph = (now / 2.4 + i / 3) % 1.0
            f.setPixelSize(int(9 + ph * 7))
            x = r.left() + 4 + ph * (r.width() - 22)
            y = (r.top() + 14 + ph * (r.height() - 22)) if self.flipped else (r.bottom() - 4 - ph * (r.height() - 22))
            path = QPainterPath()
            path.addText(QPointF(x, y), f, "z")
            p.save()
            p.setOpacity(max(0.0, 1.0 - ph) * 0.95)
            p.setPen(QPen(QColor("white"), 2.2))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawPath(path)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(70, 70, 90))
            p.drawPath(path)
            p.restore()

    def _paint_status(self, p):
        f = self.status_font()
        for s in self.sprites():
            r, text = self.status_rect(s)
            if r is None:
                continue
            p.save()
            p.setOpacity(1.0 if s.online else 0.6)
            p.setPen(QPen(QColor(60, 60, 60, 160), 1))
            p.setBrush(QColor(255, 255, 255, 225))
            rad = min(r.height() / 2, 9)
            p.drawRoundedRect(r, rad, rad)
            p.setFont(f)
            p.setPen(QColor(40, 40, 40))
            p.drawText(r, WRAP_FLAGS, text)
            p.restore()

    # ---- 같이 자기: 옆자리 친구도 자고 있으면 서로 기대기
    def _update_lean(self):
        row = sorted((x for x in self.sprites() if not x.slot.isNull()), key=lambda x: x.slot.center().x())
        for x in row:
            x.lean = 0
        def asleep(x):
            return x.sleeping and (x is self.me or x.online)
        i = 0
        while i < len(row) - 1:
            a, b = row[i], row[i + 1]
            if asleep(a) and asleep(b):
                a.lean, b.lean = 1, -1
                i += 2
            else:
                i += 1

    # ---- 지금 듣는 노래 🎵
    def _np_tick(self):
        if not self.cfg.get("share_np", True) or sys.platform != "win32":
            if self.me.np or self._np_sent:
                self._on_np("")
            return
        if self._np_busy:
            return
        self._np_busy = True

        def work():
            try:
                t = read_now_playing()
            except Exception as e:
                log(f"지금 듣는 노래 찾기 실패: {e}")
                t = ""
            self.bridge.event.emit("np_local", (t,))
        threading.Thread(target=work, daemon=True).start()

    def _on_np(self, text):
        self._np_busy = False
        if not self.cfg.get("share_np", True):
            text = ""
        text = " ".join(str(text or "").split())[:NP_MAX]
        if text != self.me.np:
            self.me.np = text
            self.update_mask()
            self.update()
        if self.net and (text != self._np_sent or (text and time.time() - self._np_sent_t > 240)):
            self._np_sent, self._np_sent_t = text, time.time()
            self.net.set_np(text)

    def np_of(self, s):
        if s is self.me:
            return s.np
        return s.np if s.online else ""

    def np_line(self, s):
        """마우스를 올렸을 때 보일 지금 듣는 노래 전체 제목"""
        t = self.np_of(s)
        return ("🎵 " + t) if t else ""

    # ---- 프로그램 사용 시간 ⏱️
    def _usage_tick(self):
        if not self.cfg.get("track_usage", True) or not Win32.proc_ok:
            return
        try:
            if Win32.idle_seconds() > USAGE_IDLE_S and not Win32.is_fullscreen(int(self.winId())):
                return
            path = Win32.foreground_exe()
        except Exception:
            return
        if not path:
            return
        key = os.path.basename(path).lower()
        if key in ("lockapp.exe",):
            return
        day = self.usage["days"].setdefault(datetime.date.today().isoformat(), {})
        day[key] = day.get(key, 0) + USAGE_STEP
        if key not in self.usage["names"]:
            self.usage["names"][key] = Win32.file_description(path) or os.path.splitext(os.path.basename(path))[0]
        self._usage_dirty += 1
        if self._usage_dirty >= 12:                       # 1분마다 저장
            self._usage_dirty = 0
            save_usage(self.usage)

    def show_usage(self):
        save_usage(self.usage)
        UsageWindow(self).exec()

    # ---- 숨바꼭질 🙈 (내 캐릭터가 숨고, 친구가 자기 화면에서 찾음)
    def hide_from(self, s):
        if self._my_hide or self.me.slot.isNull() or not (self.net and self.net.visible and s.uid and s.online):
            return
        self.net.send_event(s.uid, "hide")
        self.me.set_bubble(self.line_of(self.me, "hide"), 1200)
        me = self.me

        mh = self._my_hide = {"s": s}          # 내 화면에는 그대로, 친구 화면에서만 숨음
        QTimer.singleShot(200000, lambda: self._my_hide_end("win") if self._my_hide is mh else None)

    def _my_hide_end(self, result, secs=""):
        """내 캐릭터가 숨바꼭질을 끝내고 나옴. result: caught(들킴) / win(못 찾음) / None(그만둠)"""
        mh = self._my_hide
        if not mh:
            return
        self._my_hide = None
        me, s = self.me, mh["s"]
        if result == "caught":
            me.set_bubble(self.line_of(me, "caught"), 3000)
            if s.uid in self.friends and not s.slot.isNull():
                self.show_emote(s, "🙈", 2.5)
                s.set_bubble(self.line_of(s, "seek") + (f"\n⏱️ {secs}초" if secs.isdigit() else ""), 4000, queue=True)
        elif result == "win":
            me.set_bubble(self.line_of(me, "hidewin"), 3500)

    def start_hide(self, s):
        """친구가 숨음 → 내 화면 가장자리에 숨은 친구 캐릭터를 찾기"""
        if self._hide or s.slot.isNull() or s is self.me:
            return
        self.show_emote(s, "🙈", 1.5)
        s.set_bubble(self.line_of(s, "hide"), 1500)

        def go():
            if self._hide or s.slot.isNull():
                return
            self.burst(s, ("💨", "💨"), 5)
            s.clear_bubble()
            s.hiding = True
            self.update_mask()
            self.update()
            w = PeekWindow(self, s)
            w.setToolTip("찾았으면 누르기 · 우클릭하면 포기")
            w.show()
            self._hide = {"s": s, "w": w, "t0": time.monotonic()}
            QTimer.singleShot(180000, lambda w=w: self._seek_end(w, False))   # 3분 지나면 스스로 나옴
        QTimer.singleShot(1500, go)

    def _seek_cancel(self, s):
        """숨은 친구가 그만둠"""
        h = self._hide
        if not h or h["s"] is not s:
            return
        self._hide = None
        h["w"].timer.stop()
        h["w"].close()
        h["w"].deleteLater()
        s.hiding = False
        self.update_mask()
        self.update()

    def _seek_end(self, w, found):
        h = self._hide
        if not h or h["w"] is not w:
            return
        self._hide = None
        w.timer.stop()
        w.close()
        w.deleteLater()
        s = h["s"]
        s.hiding = False
        self.update_mask()
        self.update()
        self.burst(s, ("✨", "💫"), 5)
        s.start_motion("happy", 1.0)
        if not found:
            s.set_bubble(self.line_of(s, "hidewin"), 3500)
            if self.net and s.uid:
                self.net.send_event(s.uid, "hide_end")
            return
        secs = max(1, round(time.monotonic() - h["t0"]))
        best = None
        if s.uid:
            fr = self.friendship(s.uid)
            best = fr.get("seek_best") if isinstance(fr.get("seek_best"), (int, float)) else None
            if best is None or secs < best:
                fr["seek_best"] = secs
            self.stat(s.uid, "seek")
            self.add_friendship(s.uid, 1)
        s.set_bubble(self.line_of(s, "caught"), 3000)
        rec = " 🏆" if best is not None and secs < best else ""
        self.me.set_bubble(self.line_of(self.me, "seek") + f"\n⏱️ {secs}초{rec}", 4000)
        if self.net and s.uid:
            self.net.send_event(s.uid, "seek", str(secs))

    # ---- 같이 낙서장 ✏️
    def open_doodle(self, s):
        if not (self.net and s.uid):
            return
        if not self.net.ready:
            self.me.set_bubble("아직 서버에 연결 중이에요", 2500)
            return
        w = self.doodles.get(s.uid)
        if w is None:
            w = DoodleWindow(self, s)
            self.doodles[s.uid] = w
        w.show()
        w.raise_()
        w.activateWindow()
        if time.time() - self._doodle_sent.get(s.uid, 0) > 60:      # 친구 화면에 '같이 그리자' (1분에 한 번)
            self._doodle_sent[s.uid] = time.time()
            self.net.send_event(s.uid, "doodle")

    def add_sticker_data(self, data):
        names = list(self.cfg.get("stickers") or [])
        name = hashlib.sha1(data).hexdigest()[:20] + (".png" if data[:4] == b"\x89PNG" else ".jpg")
        if name not in names and len(names) >= STICKER_MAX:
            return False
        os.makedirs(STICKER_DIR, exist_ok=True)
        with open(os.path.join(STICKER_DIR, name), "wb") as f:
            f.write(data)
        if name not in names:
            names.append(name)
        self.cfg["stickers"] = names
        save_config(self.cfg)
        for w in self.chats.values():
            w._fill_stickers()
        if self.net:
            self.net.set_stickers(self.my_stickers_payload())
        return True

    # ---- 명절 이벤트 🎄
    def event_hat(self):
        return EVENTS[self.event]["hat"] if self.event else ""

    def event_line(self):
        if not self.event:
            return ""
        key = "ev_" + self.event
        if self.event == "newyear" and datetime.date.today().month == 12:
            key = "ev_yearend"
        return self.my_line(key)

    def _event_tick(self):
        """1초마다: 날짜가 바뀌면 이벤트 다시 정하기, 그날 처음이면 인사"""
        today = datetime.date.today()
        if today != self._event_day:
            self._event_day = today
            self.event = current_event(today) if self.cfg.get("events", True) else None
            self.update_mask()
            self.update()
        if self.event and EVENTS[self.event]["fall"] and not self.ftimer.isActive() and self.isVisible():
            self._fall_last = time.monotonic()
            self.ftimer.start()
        if self.event and not self.me.slot.isNull() and time.monotonic() - self._started_at > 4 \
                and self.cfg.get("event_shown") != today.isoformat():
            self.cfg["event_shown"] = today.isoformat()
            save_config(self.cfg)
            self.me.set_bubble(nl(self.event_line()), 6000, queue=True)
            self.burst(self.me, EVENTS[self.event]["burst"], 6)

    def _new_flake(self, s, kind, k):
        dur = {"snow": (3.5, 6.0), "confetti": (3.0, 5.0), "leaf": (5.0, 8.0)}[kind]
        sc = max(0.7, min(1.6, s.size / 80))
        return {"sid": id(s), "k": k, "v": 1 / random.uniform(*dur), "fx": random.uniform(0.02, 0.98),
                "ph": random.uniform(0, 6.3), "sz": sc * (random.uniform(2.5, 4.5) if kind == "snow" else
                                                          random.uniform(3.0, 4.5) if kind == "confetti" else
                                                          random.uniform(11, 15)),
                "col": random.choice(CONFETTI_COLORS), "rot": random.uniform(0, 360), "vr": random.uniform(-200, 200)}

    def _fall_kind(self):
        return EVENTS[self.event]["fall"] if self.event and self.cfg.get("events", True) else ""

    def _tick_fall(self):
        kind = self._fall_kind()
        if not kind or not self.isVisible():
            self.fall = []
            self.ftimer.stop()
            self.update()
            return
        now = time.monotonic()
        dt = min(0.1, now - getattr(self, "_fall_last", now))
        self._fall_last = now
        sps = {id(s): s for s in self.sprites() if not s.slot.isNull() and not s.hiding}
        had = {q["sid"] for q in self.fall}
        alive, counts = [], {}
        for q in self.fall:
            if q["sid"] not in sps:
                continue
            q["k"] += q["v"] * dt
            q["rot"] += q["vr"] * dt
            if q["k"] < 1:
                alive.append(q)
                counts[q["sid"]] = counts.get(q["sid"], 0) + 1
        for sid, s in sps.items():
            n = max(2, int(s.size / 30)) if kind == "leaf" else max(4, int(s.size / 13))
            for _ in range(n - counts.get(sid, 0)):     # 처음엔 여기저기, 그 뒤로는 위에서 새로
                alive.append(self._new_flake(s, kind, 0.0 if sid in had else random.uniform(0, 1)))
        self.fall = alive
        area = QRectF()
        for s in sps.values():
            area = area.united(s.slot)
        if not area.isNull():
            self.update(area.toAlignedRect().adjusted(-4, -4, 4, 4))

    def _paint_fall(self, p):
        kind = self._fall_kind()
        if not kind or not self.fall:
            return
        sps = {id(s): s for s in self.sprites()}
        now = time.monotonic()
        leaf = emoji_pixmap("🍂") if kind == "leaf" else None
        p.save()
        for q in self.fall:
            s = sps.get(q["sid"])
            if s is None or s.slot.isNull():
                continue
            r = s.slot
            k = q["k"]
            sway = math.sin(now * 1.4 + q["ph"]) * min(6.0, r.width() * 0.06)
            x = r.left() + q["fx"] * r.width() + sway
            y = r.top() + k * r.height()
            p.setOpacity(min(1.0, k / 0.15, (1 - k) / 0.15))
            z = q["sz"]
            if kind == "snow":
                p.setPen(QPen(QColor(150, 170, 200, 170), 0.8))
                p.setBrush(QColor(255, 255, 255))
                p.drawEllipse(QRectF(x - z / 2, y - z / 2, z, z))
            elif kind == "confetti":
                p.save()
                p.translate(x, y)
                p.rotate(q["rot"])
                p.setPen(Qt.PenStyle.NoPen)
                p.setBrush(QColor(q["col"]))
                p.drawRect(QRectF(-z / 2, -z, z, z * 2))
                p.restore()
            elif leaf is not None:
                p.save()
                p.translate(x, y)
                p.rotate(q["rot"] * 0.3)
                p.drawPixmap(fit_rect(leaf, QRectF(-z / 2, -z / 2, z, z)), leaf, QRectF(leaf.rect()))
                p.restore()
        p.restore()

    def event_badge_rect(self, s):
        """설날·추석: 머리 오른쪽 위 장식"""
        if not self.event or not EVENTS[self.event]["badge"] or s.slot.isNull() or s.hiding:
            return None
        ir = s.image_rect()
        sz = max(14.0, ir.width() * 0.34)
        y = (ir.bottom() - sz) if self.flipped else ir.top()
        return self._deco_shift(QRectF(ir.right() - sz * 0.85, y - (sz * -0.1 if self.flipped else sz * 0.1), sz, sz), s, "badge")

    def hat_rect(self, s):
        """모자가 그려지는 곳 (클릭 영역용, 넉넉하게)"""
        if not self.event_hat() or s.slot.isNull():
            return None
        ir = s.image_rect()
        w = ir.width()
        if self.flipped:
            r = QRectF(ir.left() - w * 0.1, ir.bottom() - ir.height() * 0.4, w * 1.3, ir.height() * 0.4 + w * 0.65)
        else:
            r = QRectF(ir.left() - w * 0.1, ir.top() - w * 0.65, w * 1.3, ir.height() * 0.4 + w * 0.65)
        return self._deco_shift(r, s, "hat")

    # ---- 모자·장식 위치 직접 옮기기 🎩
    def _deco_key(self, s):
        return "me" if s is self.me else (s.uid or "")

    def deco_off(self, s, kind):
        """직접 옮긴 장식 위치 (화면 px, +는 오른쪽·아래)"""
        d = self.cfg.get("deco_pos")
        try:
            fx, fy = ((d.get(self._deco_key(s)) or {}).get(kind) or (0, 0)) if isinstance(d, dict) else (0, 0)
            fx = max(-DECO_LIM, min(DECO_LIM, float(fx)))
            fy = max(-DECO_LIM, min(DECO_LIM, float(fy)))
        except (TypeError, ValueError, AttributeError):
            return 0.0, 0.0
        return fx * s.size, fy * s.size

    def _deco_shift(self, r, s, kind):
        ox, oy = self.deco_off(s, kind)
        return r.translated(ox, oy) if (ox or oy) else r

    def deco_rects(self, s):
        """지금 보이는 장식들 (작은 것부터, 끌어 옮길 때 고르는 순서)"""
        out = []
        for kind, fn in (("badge", self.event_badge_rect), ("cake", self.cake_rect), ("hat", self.hat_rect)):
            r = fn(s)
            if r is not None:
                out.append((kind, r))
        return out

    def _set_deco_off(self, s, kind, ox, oy):
        d = self.cfg.get("deco_pos")
        if not isinstance(d, dict):
            d = self.cfg["deco_pos"] = {}
        key = self._deco_key(s)
        fx = round(max(-DECO_LIM, min(DECO_LIM, ox / max(1, s.size))), 3)
        fy = round(max(-DECO_LIM, min(DECO_LIM, oy / max(1, s.size))), 3)
        e = d.get(key) if isinstance(d.get(key), dict) else {}
        if fx or fy:
            e[kind] = [fx, fy]
        else:
            e.pop(kind, None)
        if e:
            d[key] = e
        else:
            d.pop(key, None)

    def _arm_deco(self, s):
        self._deco_armed = (s, time.monotonic())
        QToolTip.showText(QCursor.pos(), "모자·장식을 끌어서 옮기세요 (30초 안에)", self)

    def _reset_deco(self, s):
        d = self.cfg.get("deco_pos")
        if isinstance(d, dict) and self._deco_key(s) in d:
            del d[self._deco_key(s)]
            save_config(self.cfg)
            self.place()

    def _add_deco_actions(self, m, s):
        d = self.cfg.get("deco_pos")
        moved = isinstance(d, dict) and self._deco_key(s) in d
        if self.deco_rects(s):
            m.addAction("🎩 모자·장식 위치 옮기기").triggered.connect(lambda *_: self._arm_deco(s))
        if moved:
            m.addAction("↺ 모자·장식 위치 되돌리기").triggered.connect(lambda *_: self._reset_deco(s))

    def _paint_event_badges(self, p):
        if not self.event or not EVENTS[self.event]["badge"]:
            return
        pm = emoji_pixmap(EVENTS[self.event]["badge"])
        if pm is None:
            return
        for s in self.sprites():
            r = self.event_badge_rect(s)
            if r is not None:
                p.drawPixmap(fit_rect(pm, r), pm, QRectF(pm.rect()))

    def box_rect(self):
        """받은 선물 상자 (내 캐릭터 왼쪽 아래)"""
        boxes = self.cfg.get("gift_boxes") or []
        if not boxes or self.me.slot.isNull():
            return None
        ir = self.me.image_rect()
        sz = max(18.0, ir.width() * 0.36)
        y = ir.top() if self.flipped else ir.bottom() - sz
        return QRectF(ir.left() - sz * 0.35, y, sz, sz)

    def _paint_boxes(self, p):
        r = self.box_rect()
        if r is None:
            return
        boxes = self.cfg["gift_boxes"]
        kind = boxes[0].get("kind") if boxes[0].get("kind") in EVENTS else "xmas"
        pm = emoji_pixmap(EVENTS[kind]["gift"])
        if pm is not None:
            p.drawPixmap(fit_rect(pm, r), pm, QRectF(pm.rect()))
        if len(boxes) > 1:
            d = max(12.0, r.width() * 0.45)
            cr = QRectF(r.right() - d * 0.6, r.top() - d * 0.3, d, d)
            p.setPen(QPen(QColor("white"), 1.2))
            p.setBrush(QColor("#e5483b"))
            p.drawEllipse(cr)
            f = QFont(self.bfont)
            f.setPointSize(7)
            f.setBold(True)
            p.setFont(f)
            p.setPen(QColor("white"))
            p.drawText(cr, Qt.AlignmentFlag.AlignCenter.value, "9+" if len(boxes) > 9 else str(len(boxes)))

    def send_event_gift(self, s):
        """명절 선물: 물건 고르기 → 쪽지 쓰기"""
        ev = self.event
        if not (ev and self.net and s.uid):
            return
        items = [(i, "", (lambda i=i, s=s: self._send_event_gift_item(s, i)), True) for i in GIFT_ITEMS[ev]]
        self._sub_ring(s, items, "선물 고르기")

    def _send_event_gift_item(self, s, item):
        ev = self.event
        if not (ev and self.net and s.uid) or time.time() - self._gift_sent.get("ev:" + s.uid, 0) < 5:
            return
        text, ok = QInputDialog.getText(self, APP_NAME, f"{item} 와 같이 보낼 쪽지 (40자까지, 비워도 돼요)",
                                        QLineEdit.EchoMode.Normal, self.event_line())
        if not ok or self.event != ev:
            return
        self._gift_sent["ev:" + s.uid] = time.time()
        msg = " ".join(text.replace("|", "/").split())[:40]
        gid = "".join(random.choice("abcdefghijklmnopqrstuvwxyz0123456789") for _ in range(6))
        self.net.send_event(s.uid, "evgift", f"{ev}|{item}|{gid}|{msg}")
        self.log_gift({"dir": "out", "uid": s.uid, "name": s.name, "kind": ev, "item": item, "msg": msg,
                       "gid": gid, "t": time.time(), "opened": False})
        self.stat(s.uid, "evgift_out")
        self.add_friendship(s.uid, 3)
        self._fly(self.me, s, EVENTS[ev]["gift"], lambda: self.burst(s, ("✨", "💕"), 3))

    def log_gift(self, entry):
        log = self.cfg.setdefault("gift_log", [])
        if not isinstance(log, list):
            log = self.cfg["gift_log"] = []
        log.append(entry)
        del log[:-GIFT_LOG_MAX]
        save_config(self.cfg)

    def _find_gift_log(self, direction, uid, gid="", ts=None):
        for it in reversed(self.cfg.get("gift_log") or []):
            if isinstance(it, dict) and it.get("dir") == direction and it.get("uid") == uid \
                    and ((gid and it.get("gid") == gid) or (not gid and ts is not None and it.get("ts") == ts)):
                return it
        return None

    def show_gift_log(self):
        GiftLogWindow(self).exec()

    def _receive_box(self, uid, s, kind, item, gid, msg, ts):
        boxes = self.cfg.setdefault("gift_boxes", [])
        if any(b.get("from") == uid and b.get("ts") == ts for b in boxes) or len(boxes) >= 30:
            return
        boxes.append({"from": uid, "kind": kind, "item": item, "gid": gid, "msg": msg, "ts": ts})
        self.log_gift({"dir": "in", "uid": uid, "name": s.name, "kind": kind, "item": item, "msg": msg,
                       "gid": gid, "ts": ts, "t": ts / 1000, "opened": False})
        self.stat(uid, "evgift_in")
        self.add_friendship(uid, 3)

        def arrived():
            self.update_mask()
            self.update()
        if not s.slot.isNull() and not self.me.slot.isNull():
            self._fly(s, self.me, EVENTS[kind]["gift"], arrived)
        else:
            arrived()

    def _gift_opened(self, uid, gid, s=None, line=""):
        """내가 보낸 선물을 친구가 열었음 → 친구 캐릭터가 친구가 정한 '선물 상자 열 때' 대사"""
        it = self._find_gift_log("out", uid, gid)
        if it is not None and not it.get("opened"):
            it["opened"] = True
            save_config(self.cfg)
        if line and s is not None and not s.slot.isNull():
            s.start_motion("happy", 1.0)
            item = (it or {}).get("item")
            if item:
                self.show_emote(s, item, 3.0)
            self.burst(s, ("✨", "💕"), 4)
            s.set_bubble(nl(line), 6000, queue=True)

    def open_box(self):
        boxes = self.cfg.get("gift_boxes") or []
        if not boxes:
            return
        b = boxes.pop(0)
        kind = b.get("kind") if b.get("kind") in EVENTS else "xmas"
        item = b.get("item") if b.get("item") in GIFT_ITEM_SET else ""
        uid, gid = b.get("from"), str(b.get("gid") or "")
        s = self.friends.get(uid)
        it = self._find_gift_log("in", uid, gid, b.get("ts"))
        if it is None:                            # 기록이 생기기 전에 받은 상자
            self.log_gift({"dir": "in", "uid": uid, "name": s.name if s is not None else "친구", "kind": kind,
                           "item": item, "msg": str(b.get("msg") or ""), "gid": gid, "ts": b.get("ts"),
                           "t": (b.get("ts") or 0) / 1000, "opened": True})
        else:
            it["opened"] = True
        save_config(self.cfg)
        if gid and self.net and uid:              # 보낸 친구 화면: 기록에 '열어봄' + 내 캐릭터가 '선물 상자 열 때' 대사
            line = self.my_line("ev_open").replace("{선물}", item or EVENTS[kind]["gift"])
            line = line.replace("{이름}", s.name if s is not None else "")
            self.net.send_event(uid, "evgift_open", f"{gid}|{line}"[:60])
        self.me.start_motion("happy", 1.0)
        self.burst(self.me, EVENTS[kind]["burst"], 6)
        if item:
            self.show_emote(self.me, item, 3.0)
        msg = str(b.get("msg") or "").strip()
        if msg:                                   # 받은 쪽지는 바로 보여 줌 (보낸 친구 캐릭터가 말함, 안 보이면 내 캐릭터 위에)
            t = s if s is not None and not s.slot.isNull() else self.me
            t.set_bubble(nl(msg), 10000)
        self.update_mask()
        self.update()

    # ---- 생일 🎂
    def today_mmdd(self):
        return datetime.date.today().strftime("%m-%d")

    def is_bday(self, s):
        b = (self.cfg.get("birthday") or "") if s is self.me else (s.bday or "")
        return bool(b) and b == self.today_mmdd()

    def cake_rect(self, s):
        if s.slot.isNull() or s.hiding or not self.is_bday(s):
            return None
        ir = s.image_rect()
        sz = max(14.0, ir.width() * 0.38)
        y = (ir.bottom() - sz) if self.flipped else ir.top()
        return self._deco_shift(QRectF(ir.left() - sz * 0.15, y - (sz * -0.1 if self.flipped else sz * 0.1), sz, sz), s, "cake")

    def _paint_cakes(self, p):
        for s in self.sprites():
            r = self.cake_rect(s)
            pm = emoji_pixmap("🎂") if r is not None else None
            if pm is not None:
                p.drawPixmap(fit_rect(pm, r), pm, QRectF(pm.rect()))

    # ---- 감정표현 · 선물 · 가위바위보 · 산책 · 쪽지
    def _start_ptimer(self):
        if not self.ptimer.isActive():
            self._last_tick = time.monotonic()
            self.ptimer.start()

    def show_emote(self, s, emo, life=2.6):
        """캐릭터 머리 위에 큰 이모지"""
        if s.slot.isNull():
            return
        ir = s.image_rect()
        px = int(max(26, min(52, s.size * 0.55)))
        y = (ir.bottom() + px * 0.7) if self.flipped else (ir.top() - px * 0.7)
        self.particles = [q for q in self.particles if not (q.get("kind") == "emote" and q.get("who") is s)]
        self.particles.append({"kind": "emote", "who": s, "text": emo, "px": px, "x": ir.center().x(), "y": y,
                               "vx": 0.0, "vy": 6.0 if self.flipped else -6.0, "t0": time.monotonic(),
                               "life": life, "rot": 0.0})
        self._start_ptimer()

    def _emote_menu(self, center_s):
        items = [(e, "", (lambda e=e: self.send_emote(e)), True) for e in EMOTES]
        self._sub_ring(center_s, items, "감정표현")

    def send_emote(self, emo):
        self.show_emote(self.me, emo)
        self.me.boing()
        if self.net and self.net.visible:
            for uid, fs in self.friends.items():
                if fs.online:
                    self.net.send_event(uid, "emote", emo)

    def _sub_ring(self, s, items, title):
        """동그란 메뉴 안의 동그란 메뉴 (같은 자리에)"""
        ir = s.image_rect()
        foot = QPointF(ir.center().x(), ir.top() if self.flipped else ir.bottom())
        self._ring = RingMenu(self.mapToGlobal(foot.toPoint()), items, title, self.flipped, ir.height(), s.size)
        self._ring.show()
        self._ring.raise_()
        self._ring.activateWindow()

    def _play_menu(self, s):
        on = bool(self.net and self.net.visible and s.online)
        items = [
            ("🎁", "선물하기", lambda s=s: self._sub_ring(s, [(g, "", (lambda g=g, s=s: self.send_gift(s, g)), True)
                                                         for g in GIFTS], "선물 고르기"), on),
            ("✊", "가위바위보", lambda s=s: self._rps_menu(s), on),
            ("🚶", "같이 산책", lambda s=s: self.start_walk(s, send=True), on),
            ("📌", "쪽지 붙이기", lambda s=s: self.send_note(s), on),
            ("👉", "콕 찌르기", lambda s=s: self._poke_from_menu(s), on),
            ("💞", "반응", lambda s=s: self._react_menu(s), on),
            ("🙈", "숨바꼭질", lambda s=s: self.hide_from(s), on and not self._my_hide),
            ("✏️", "같이 그리기", lambda s=s: self.open_doodle(s), bool(self.net and s.uid)),
        ]
        if self.event:                       # 명절 선물 상자 (친구가 꺼져 있어도 다음에 켜면 받음)
            ev = EVENTS[self.event]
            items.insert(0, (ev["gift"], f"{ev['name']} 선물", lambda s=s: self.send_event_gift(s),
                             bool(self.net and self.net.visible)))
        self._sub_ring(s, items, f"{s.name}랑 놀기")

    def _react_menu(self, s):
        items = [(emo, name, (lambda k=key, s=s: self.kiss(s) if k == "kiss" else self.react(s, k)), True)
                 for emo, name, key in REACTIONS]
        self._sub_ring(s, items, "반응")

    # ---- 반응 (안아주기·놀래키기·눈뭉치·볼 꼬집기·손잡기·하품·박수): 친구 화면에도 같이
    def react(self, s, kind):
        if not (self.net and s.uid) or time.time() - self._gift_sent.get(kind + ":" + s.uid, 0) < 3:
            return
        self._gift_sent[kind + ":" + s.uid] = time.time()
        self.net.send_event(s.uid, kind)
        self.stat(s.uid, kind + "_out")
        self.add_friendship(s.uid, 1)
        self._react_anim(kind, self.me, s)

    def _react_anim(self, kind, a, b):
        """a가 b에게 반응. 대사는 말하는 캐릭터 주인이 정한 것"""
        if a.slot.isNull() or b.slot.isNull():
            return
        d = 1 if b.image_rect().center().x() >= a.image_rect().center().x() else -1
        if kind == "hug":
            a.start_motion("hug", 1.3, d)
            b.start_motion("hug", 1.3, -d)
            self.show_emote(a, "🫂", 2.0)
            self.burst(a, ("💞", "💗"), 3)
            self.burst(b, ("💞", "💗"), 3)
            b.set_bubble(self.line_of(b, "hug"), 2500, queue=True)
        elif kind == "scare":
            a.start_motion("hifive", 0.5, d)
            a.set_bubble(self.line_of(a, "scare"), 1500, queue=True)

            def jump():
                b.start_motion("jump", 0.7)
                self.show_emote(b, "😱", 2.0)
                self.burst(b, ("💦", "💦", "❗"), 4)
                b.set_bubble(self.line_of(b, "scared"), 2500, queue=True)
            QTimer.singleShot(350, jump)
        elif kind == "snow":
            def hit():
                b.snow_until = time.monotonic() + 1.4
                b.start_motion("cold", 1.4)
                self.burst(b, ("❄️",), 5)

                def shake():
                    b.start_motion("shiver", 0.8)
                    self.burst(b, ("❄️", "💨"), 4)
                    b.set_bubble(self.line_of(b, "snow"), 2500, queue=True)
                QTimer.singleShot(1300, shake)
            self._fly(a, b, "❄️", hit)
        elif kind == "pinch":
            self.show_emote(a, "🤏", 1.5)
            QTimer.singleShot(250, lambda: b.start_motion("stretch", 0.9))
            b.set_bubble(self.line_of(b, "pinch"), 2500, queue=True)
        elif kind == "hands":
            a.start_motion("sway", HANDS_S, d)
            b.start_motion("sway", HANDS_S, -d)
            self.show_emote(a, "🤝", 2.0)
            b.set_bubble(self.line_of(b, "hands"), 2500, queue=True)
            key = (id(a), id(b))
            self._hands[key] = (a, b, time.monotonic() + HANDS_S)
            self.update_mask()

            def end(key=key):
                self._hands.pop(key, None)
                self.update_mask()
                self.update()
            QTimer.singleShot(int(HANDS_S * 1000) + 50, end)
        elif kind == "yawn":
            def yawn(x):
                x.start_motion("yawn", 1.6)
                self.show_emote(x, "🥱", 2.0)
                x.set_bubble(self.line_of(x, "yawn"), 2500, queue=True)
            yawn(a)
            QTimer.singleShot(2200, lambda: yawn(b))
        elif kind == "clap":
            a.start_motion("happy", 1.2)
            self.show_emote(a, "👏", 2.0)
            self.burst(a, ("👏", "✨"), 4)
            a.set_bubble(self.line_of(a, "clap"), 2500, queue=True)
            b.start_motion("happy", 0.9)
            self.burst(b, ("✨",), 3)

    def _hands_band(self, a, b):
        ra, rb = a.image_rect(), b.image_rect()
        y = (ra.center().y() + rb.center().y()) / 2
        x0, x1 = sorted((ra.center().x(), rb.center().x()))
        sz = max(12.0, min(22.0, (a.size + b.size) * 0.1))
        return QRectF(x0, y - sz, x1 - x0, sz * 2), sz

    def _paint_hands(self, p):
        if not self._hands:
            return
        pm = emoji_pixmap("💗")
        if pm is None:
            return
        now = time.monotonic()
        for a, b, until in list(self._hands.values()):
            if now > until:
                continue
            band, sz = self._hands_band(a, b)
            n = max(2, int(band.width() // (sz * 1.4)))
            for i in range(1, n):
                x = band.left() + band.width() * i / n
                y = band.center().y() + math.sin(now * 4 + i) * sz * 0.25
                p.drawPixmap(fit_rect(pm, QRectF(x - sz / 2, y - sz / 2, sz, sz)), pm, QRectF(pm.rect()))

    def _fly(self, a, b, emo, on_done=None):
        """a 캐릭터에서 b 캐릭터로 이모지가 포물선을 그리며 날아감"""
        if a.slot.isNull() or b.slot.isNull():
            if on_done:
                on_done()
            return
        ra, rb = a.image_rect(), b.image_rect()
        px = int(max(20, min(40, a.size * 0.4)))
        life = 0.85
        self.particles.append({"kind": "fly", "text": emo, "px": px, "x": ra.center().x(), "y": ra.center().y(),
                               "x0": ra.center().x(), "y0": ra.top() + ra.height() * 0.3,
                               "x1": rb.center().x(), "y1": rb.top() + rb.height() * 0.3,
                               "arc": max(30.0, abs(rb.center().x() - ra.center().x()) * 0.35) * (-1 if self.flipped else 1),
                               "vx": 0.0, "vy": 0.0, "t0": time.monotonic(), "life": life, "rot": 0.0})
        self._start_ptimer()
        if on_done:
            QTimer.singleShot(int(life * 1000), on_done)

    def _eat(self, s, emo, text):
        s.start_motion("happy", 1.0)
        self.burst(s, ("💕", emo), 3)
        s.set_bubble(text, 3500, queue=True)

    def send_gift(self, s, emo):
        if not (self.net and s.uid) or time.time() - self._gift_sent.get(s.uid, 0) < 3:
            return
        self._gift_sent[s.uid] = time.time()
        self.net.send_event(s.uid, "gift", emo)
        self.stat(s.uid, "gift_out")
        self._fly(self.me, s, emo, lambda: self._eat(s, emo, self.line_of(s, "gift", 선물=emo)))
        self.add_friendship(s.uid, 3)

    def _rps_menu(self, s):
        items = [(h, n, (lambda h=h, s=s: self.play_rps(s, h)), True) for h, n in zip(RPS, ("가위", "바위", "보"))]
        self._sub_ring(s, items, "가위바위보!")

    def play_rps(self, s, mine):
        """신청받은 게 있으면 결과 내기, 없으면 신청하기"""
        if not (self.net and s.uid):
            return
        got = self._rps_in.pop(s.uid, None)
        if got and time.time() - got[1] < 120:
            their = got[0]
            self.net.send_event(s.uid, "rps_r", f"{their}|{mine}")
            if s.bubble_text == RPS_PROMPT:
                s.bubble_timer.stop()
                s.clear_bubble()
            self._rps_result(s, mine, their)
            return
        self._rps_out[s.uid] = (mine, time.time())
        self.net.send_event(s.uid, "rps", mine)
        self.show_emote(self.me, "❔", 3.0)
        self.me.set_bubble("가위바위보!", 3000, queue=True)

    def _rps_result(self, s, mine, their):
        """mine = 내가 낸 것, their = 친구(s)가 낸 것"""
        self.show_emote(self.me, mine, 3.2)
        self.show_emote(s, their, 3.2)

        def done():
            if mine == their:
                for x in (self.me, s):
                    x.start_motion("wave", 1.0)
                    x.set_bubble(self.line_of(x, "draw"), 2500, queue=True)
                self.stat(s.uid, "rps_draw")
                return
            win, lose = (self.me, s) if RPS_BEATS.get(mine) == their else (s, self.me)
            self.stat(s.uid, "rps_win" if win is self.me else "rps_lose")
            win.start_motion("happy", 1.2)
            self.burst(win, ("🎉", "✨"), 4)
            win.set_bubble(self.line_of(win, "win"), 2500, queue=True)
            lose.start_motion("sad", 1.4)
            lose.set_bubble(self.line_of(lose, "lose"), 2500, queue=True)
            if win is self.me:
                self.add_friendship(s.uid, 2)
        QTimer.singleShot(700, done)

    def start_walk(self, s, send=False):
        """나와 친구가 나란히 산책"""
        if s.slot.isNull() or self.me.slot.isNull():
            return
        for x in (self.me, s):
            x.start_motion("walk", 6.0, 1)
        if s.uid:
            self.stat(s.uid, "walk")
        self.burst(self.me, ("👣",), 2)
        self.burst(s, ("👣",), 2)
        if send and self.net and s.uid:
            self.net.send_event(s.uid, "walk")
            self.add_friendship(s.uid, 2)
        self.update_mask()

    def send_note(self, s):
        if not (self.net and s.uid):
            return
        text, ok = QInputDialog.getText(None, APP_NAME, f"{s.name}의 캐릭터에 붙일 쪽지 ({NOTE_MAX}자까지)\n"
                                        "친구가 자기 캐릭터를 누를 때까지 붙어 있어요.")
        text = (text or "").strip()[:NOTE_MAX]
        if ok and text:
            self.net.send_event(s.uid, "note", text)
            self.stat(s.uid, "note_out")
            s.set_bubble("📌 쪽지 붙였어요!", 2000, queue=True)
            self.add_friendship(s.uid, 1)

    def note_rect(self):
        """내 곰람이에 붙은 쪽지 (왼쪽 아래)"""
        notes = self.cfg.get("notes") or []
        if not notes or self.me.slot.isNull():
            return None
        ir = self.me.image_rect()
        d = max(16.0, min(24.0, self.me.size * 0.28))
        y = (ir.top() + 2) if self.flipped else (ir.bottom() - d - 2)
        return QRectF(max(1.0, ir.left() - d * 0.3), y, d, d)

    def _paint_note(self, p):
        r = self.note_rect()
        if r is None:
            return
        n = len(self.cfg.get("notes") or [])
        p.save()
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.translate(r.center())
        p.rotate(-8)
        rr = QRectF(-r.width() / 2, -r.height() / 2, r.width(), r.height())
        p.setPen(QPen(QColor(150, 120, 40), 1.0))
        p.setBrush(QColor("#ffe98a"))
        p.drawRect(rr)
        p.setPen(QPen(QColor(150, 120, 40), 1.0))
        for i in range(3):                               # 줄 몇 개
            yy = rr.top() + rr.height() * (0.35 + 0.2 * i)
            p.drawLine(QPointF(rr.left() + 3, yy), QPointF(rr.right() - 3, yy))
        if n > 1:
            f = QFont(self.bfont)
            f.setPointSize(7)
            f.setBold(True)
            p.setFont(f)
            p.setPen(QColor(120, 70, 0))
            p.drawText(rr, Qt.AlignmentFlag.AlignCenter.value, str(n))
        p.restore()

    def read_notes(self):
        notes = self.cfg.get("notes") or []
        if not notes:
            return False
        for nt in notes[:5]:
            self.me.set_bubble(f"📌 {nt.get('name', '')}: {nt.get('text', '')}", 5000, queue=True)
        self.cfg["notes"] = []
        save_config(self.cfg)
        self.update_mask()
        self.update()
        return True

    # ---- 기념일 · 디데이 · 연속 접속
    def anniv_date(self, uid):
        """친구와의 기념일 (직접 정한 날, 없으면 친구가 된 날)"""
        v = self.fpref(uid).get("anniv") or self.friendship(uid).get("since") or ""
        try:
            return datetime.date.fromisoformat(str(v))
        except ValueError:
            return None

    def ddays(self, uid):
        out = []
        for d in self.fpref(uid).get("ddays") or []:
            try:
                out.append((str(d.get("name") or "디데이")[:20], datetime.date.fromisoformat(str(d.get("date")))))
            except (ValueError, AttributeError):
                continue
        return out

    @staticmethod
    def dday_text(day, today=None):
        n = (day - (today or datetime.date.today())).days
        return "D-DAY" if n == 0 else (f"D-{n}" if n > 0 else f"D+{-n}")

    def together_days(self, uid, today=None):
        a = self.anniv_date(uid)
        return ((today or datetime.date.today()) - a).days + 1 if a else 0     # 만난 날이 1일

    def friend_info_lines(self, uid):
        lines = []
        n = self.together_days(uid)
        if n > 0:
            lines.append(f"💞 함께한 지 {n}일째")
        for name, day in self.ddays(uid):
            lines.append(f"📅 {name} {self.dday_text(day)}")
        st = int(self.friendship(uid).get("st_n") or 0)
        if st >= 2:
            lines.append(f"🔥 {st}일 연속 같이 접속")
        return lines

    def _show_friend_days(self, s):
        lines = self.friend_info_lines(s.uid)
        s.set_bubble("\n".join(lines) if lines else "기념일은 설정 → 친구별 설정에서 정할 수 있어요", 5000)

    @staticmethod
    def is_milestone(n, start, today):
        if n <= 1:
            return ""
        if n % 100 == 0:
            return f"{n}일"
        years = today.year - start.year
        if years >= 1 and (today.month, today.day) == (start.month, start.day):
            return f"{years}주년"
        return ""

    def _check_anniversaries(self):
        today = datetime.date.today()
        ts = today.isoformat()
        shown = self.cfg.setdefault("anniv_shown", {})
        for uid, s in list(self.friends.items()):
            if s.slot.isNull():
                continue
            a = self.anniv_date(uid)
            msgs = []
            if a:
                m = self.is_milestone(self.together_days(uid, today), a, today)
                if m:
                    msgs.append(f"{s.name}이랑 함께한 지 {m}! 🎉")
            for name, day in self.ddays(uid):
                if day == today:
                    msgs.append(f"오늘은 {name} D-DAY! 📅")
            for i, text in enumerate(msgs):
                key = f"{uid}:{i}:{text}"
                if shown.get(key) == ts:
                    continue
                shown[key] = ts
                for x in (self.me, s):
                    x.start_motion("wave", 1.0)
                self.burst(self.me, ("🎉", "💞", "🎊"), 5)
                self.burst(s, ("🎉", "💞", "🎊"), 5)
                self.me.set_bubble(text, 7000, queue=True)
                save_config(self.cfg)
        for k in [k for k, v in shown.items() if v != ts]:      # 지난 기록 정리
            shown.pop(k, None)

    def _mark_together(self, uid):
        """오늘 같이 켜 둔 친구 연속 기록"""
        d = self.friendship(uid)
        today = datetime.date.today()
        ts = today.isoformat()
        if d.get("st_last") == ts:
            return
        n = int(d.get("st_n") or 0) + 1 if d.get("st_last") == (today - datetime.timedelta(days=1)).isoformat() else 1
        d["st_last"], d["st_n"] = ts, n
        d["st_best"] = max(int(d.get("st_best") or 0), n)
        s = self.friends.get(uid)
        if n >= 2 and s is not None:
            s.set_bubble(f"🔥 {n}일 연속 같이 접속!", 4000, queue=True)
            self.burst(s, ("🔥",), 3)
            self.add_friendship(uid, min(10, n), save=False)
        save_config(self.cfg)

    def _maybe_walk(self):
        """둘 다 켜져 있으면 가끔 같이 산책 (uid가 작은 쪽이 신청해서 한 번만)"""
        if not (self.net and self.net.visible and self.net.uid) or self.me.sleeping:
            return
        for uid, fs in self.friends.items():
            if fs.online and not fs.sleeping and self.net.uid < uid and random.random() < 1 / 40 \
                    and self.me.motion is None and fs.motion is None:
                self.start_walk(fs, send=True)
                return

    # ---- 오늘의 질문
    @staticmethod
    def question_of(day=None):
        day = day or datetime.date.today()
        return QUESTIONS[random.Random(day.toordinal() * 7919).randrange(len(QUESTIONS))]

    def my_answer_today(self):
        qa = self.cfg.get("q_ans") or {}
        return qa.get("a") if isinstance(qa, dict) and qa.get("d") == datetime.date.today().isoformat() else ""

    def _ask_question(self):
        """하루에 한 번 오늘의 질문 말풍선 (친구가 있을 때)"""
        today = datetime.date.today().isoformat()
        if not self.friends or not self.net or self.cfg.get("q_day") == today or self.my_answer_today():
            return
        self.cfg["q_day"] = today
        save_config(self.cfg)
        self.me.set_bubble(f"❓ 오늘의 질문\n{self.question_of()}\n(눌러서 대답하기)", 60000, queue=True)

    def answer_question(self):
        if not self.net:
            return
        q = self.question_of()
        cur = self.my_answer_today()
        text, ok = QInputDialog.getText(None, APP_NAME, f"❓ 오늘의 질문\n{q}\n\n대답하면 친구들의 대답도 볼 수 있어요. ({QA_MAX}자까지)",
                                        QLineEdit.EchoMode.Normal, cur)
        text = (text or "").strip()[:QA_MAX]
        if not ok or not text:
            return
        today = datetime.date.today().isoformat()
        self.cfg["q_ans"] = {"d": today, "a": text}
        save_config(self.cfg)
        self.net.set_prof("qa", {"d": today, "a": text})
        self.record_qa(today, q, "me", text)
        self.me.set_bubble(f"❓ {text}", 4000)
        for f in self.friends.values():                   # 먼저 대답한 친구들 대답 보여주기
            f._qa_shown = ""
            self._show_friend_answer(f)

    def _show_friend_answer(self, s):
        qa = getattr(s, "qa", None)
        today = datetime.date.today().isoformat()
        if not qa or qa.get("d") != today or not qa.get("a"):
            return
        self.record_qa(today, self.question_of(), s.uid, qa["a"])   # 모아보기용으로 적어 둠
        if not self.my_answer_today():                     # 내가 대답해야 친구 대답이 보임
            return
        if getattr(s, "_qa_shown", "") == qa["a"]:
            return
        s._qa_shown = qa["a"]
        s.set_bubble(f"❓ {qa['a']}", 8000, queue=True)

    def _qa_menu(self):
        items = [("✏️", "대답하기", self.answer_question, bool(self.net)),
                 ("📚", "모아보기", self.show_qa_log, True)]
        self._sub_ring(self.me, items, "오늘의 질문")

    def record_qa(self, day, q, who, ans):
        """질문 모아보기 기록: 날짜별 질문, 내 대답, 친구들 대답"""
        if not who or not ans:
            return
        log = self.cfg.setdefault("qa_log", {})
        e = log.setdefault(day, {"q": q, "me": "", "f": {}})
        if who == "me":
            if e.get("me") == ans:
                return
            e["me"] = ans
        else:
            f = e.setdefault("f", {})
            if f.get(who) == ans:
                return
            f[who] = ans
            if self.friends.get(who) is not None:
                e.setdefault("n", {})[who] = self.friends[who].name     # 나중에 친구가 없어도 이름 보이게
        for k in sorted(log)[:-365]:                       # 1년치만
            log.pop(k, None)
        save_config(self.cfg)

    def show_qa_log(self):
        QaLogWindow(self).exec()

    # ---- 토닥토닥
    def pat(self, s):
        if not (self.net and s.uid):
            return
        self.net.send_event(s.uid, "pat", PAT_TEXT)
        self.stat(s.uid, "pat_out")
        self.show_emote(s, "💤", 3.0)
        self.burst(s, ("💤", "🤚"), 3)
        s.set_bubble(self.line_of(s, "pat"), 2500, queue=True)
        self.add_friendship(s.uid, 1)

    # ---- 내가 정한 대사
    def my_line(self, key):
        return (self.cfg.get("lines") or {}).get(key) or LINE_DEFAULTS[key]

    @staticmethod
    def friend_line(s, key):
        return (getattr(s, "lines", None) or {}).get(key) or LINE_DEFAULTS[key]

    def line_of(self, s, key, **kw):
        """s 캐릭터의 대사 (나면 내 설정, 친구면 친구가 정한 것). {이름} {일} {선물} 바꿔 넣기"""
        t = self.my_line(key) if s is self.me else self.friend_line(s, key)
        for k, v in kw.items():
            t = t.replace("{" + k + "}", str(v))
        return nl(t)

    def share_lines(self):
        if self.net:
            self.net.set_prof("lines", {k: self.my_line(k) for k in SHARED_LINES})

    # ---- 우정 도감
    def stat(self, uid, key, n=1):
        if not uid:
            return
        st = self.friendship(uid).setdefault("stats", {})
        st[key] = int(st.get(key, 0) or 0) + n
        save_config(self.cfg)

    def dex_badges(self, uid):
        d = self.friendship(uid)
        st = d.get("stats") or {}
        g = lambda k: int(st.get(k, 0) or 0)
        msgs = len(load_history(uid))
        lv = self.level_for(int(d.get("p") or 0))
        best = int(d.get("st_best") or 0)
        days = self.together_days(uid)
        return [
            ("🎁", "첫 선물", g("gift_out") + g("gift_in") >= 1),
            ("🍪", "선물 부자 (20개 줌)", g("gift_out") >= 20),
            ("💋", "첫 뽀뽀", g("kiss_out") + g("kiss_in") >= 1),
            ("💞", "뽀뽀 100번", g("kiss_out") + g("kiss_in") >= 100),
            ("✊", "가위바위보 10승", g("rps_win") >= 10),
            ("🚶", "산책 10번", g("walk") >= 10),
            ("📌", "쪽지 10장", g("note_out") + g("note_in") >= 10),
            ("🥹", "오랜만의 재회", g("welcome") >= 1),
            ("🔥", "7일 연속 접속", best >= 7),
            ("🌟", "30일 연속 접속", best >= 30),
            ("💯", "함께한 100일", days >= 100),
            ("💬", "메시지 1000개", msgs >= 1000),
            ("👑", "영혼의 단짝 (Lv.7)", lv >= 7),
        ]

    def show_dex(self, s):
        if not s.uid:
            return
        DexWindow(self, s).exec()

    # ---- 뽀뽀
    def _kiss_anim(self, a, b, emo=None):
        """a가 b 쪽으로 폴짝 → 뽀뽀 이모지 날아감 → b가 정한 표정·대사"""
        if a.slot.isNull() or b.slot.isNull():
            return
        emo = emo or self.my_line("kiss_emoji")
        d = 1 if b.image_rect().center().x() >= a.image_rect().center().x() else -1
        a.start_motion("hifive", 0.7, d)
        self.show_emote(a, "😚", 1.8)

        def land():
            b.start_motion("happy", 1.0)
            self.show_emote(b, self.line_of(b, "kiss_face"), 2.2)
            self.burst(b, ("💗", "💕", emo), 4)
            b.set_bubble(self.line_of(b, "kiss"), 2500, queue=True)
        self._fly(a, b, emo, land)

    def kiss(self, s):
        if not (self.net and s.uid) or time.time() - self._gift_sent.get("kiss:" + s.uid, 0) < 3:
            return
        self._gift_sent["kiss:" + s.uid] = time.time()
        self.net.send_event(s.uid, "kiss", self.my_line("kiss_emoji"))
        self.stat(s.uid, "kiss_out")
        self._kiss_anim(self.me, s)
        self.add_friendship(s.uid, 2)

    def patted(self, s):
        self.show_emote(self.me, "💤", 3.5)
        self.burst(self.me, ("💤", "💤", "🌙"), 4)
        self.me.set_bubble(self.line_of(self.me, "pat", 이름=s.name), 4000, queue=True)    # 친구 화면에도 같은 대사

    # ---- 방해금지
    def dnd_on(self):
        u = float(self.cfg.get("dnd_until") or 0)
        return u < 0 or u > time.time()

    def _dnd_menu(self):
        if self.dnd_on():
            self.set_dnd(0)
            return
        mid = datetime.datetime.combine(datetime.date.today() + datetime.timedelta(days=1), datetime.time())
        items = [("🕐", "1시간", lambda: self.set_dnd(time.time() + 3600), True),
                 ("🌙", "오늘 밤 12시까지", lambda: self.set_dnd(mid.timestamp()), True),
                 ("🔕", "직접 끌 때까지", lambda: self.set_dnd(-1), True)]
        self._sub_ring(self.me, items, "방해금지")

    def set_dnd(self, until):
        was = self.dnd_on()
        self.cfg["dnd_until"] = until
        save_config(self.cfg)
        if self.dnd_on():
            self.me.set_bubble("🔕 방해금지 켰어요\n(알림음·친구 말풍선 조용)", 2500)
        elif was:
            self._dnd_ended()
        self.update()

    def _dnd_ended(self):
        n = int(self.cfg.pop("dnd_missed", 0) or 0)
        save_config(self.cfg)
        self.me.set_bubble("🔔 방해금지 끝!" + (f"\n그동안 메시지 {n}개 왔어요" if n else ""), 4000, queue=True)
        self.update()

    def _check_dnd(self):
        u = float(self.cfg.get("dnd_until") or 0)
        if u > 0 and u <= time.time():
            self.cfg["dnd_until"] = 0
            self._dnd_ended()

    def _paint_dnd(self, p):
        if not self.dnd_on() or self.me.slot.isNull():
            return
        pm = emoji_pixmap("🔕")
        if pm is None:
            return
        ir = self.me.image_rect()
        d = max(14.0, min(22.0, self.me.size * 0.24))
        y = (ir.bottom() - d) if self.flipped else ir.top()
        p.drawPixmap(fit_rect(pm, QRectF(ir.left(), y, d, d)), pm, QRectF(pm.rect()))

    # ---- 숨기기 · 단축키
    def toggle_hidden(self):
        self._user_hidden = not getattr(self, "_user_hidden", False)
        if self._user_hidden:
            self.hide()
        elif not self._fs_hidden:
            self.show()
            self.raise_()

    def open_recent_chat(self):
        if not self.friends:
            return
        uid = self.cfg.get("last_unread") if self.cfg["unread"].get(self.cfg.get("last_unread")) else None
        if uid not in self.friends:
            best = -1.0
            for f in self.friends:
                h = load_history(f)
                t = float(h[-1].get("t", 0)) if h else 0.0
                if t > best:
                    best, uid = t, f
        self.open_chat(self.friends[uid])

    def _register_hotkeys(self):
        if sys.platform != "win32" or not self.cfg.get("hotkeys", True):
            return
        hwnd = int(self.winId())
        self._hotkey_hwnd = hwnd
        for hid, (vk, name, _) in HOTKEYS.items():
            if not Win32.register_hotkey(hwnd, hid, vk):
                log(f"단축키 {name} 등록 실패 (다른 프로그램이 쓰는 중일 수 있어요)")

    def _unregister_hotkeys(self):
        hwnd = getattr(self, "_hotkey_hwnd", None)
        if hwnd:
            for hid in HOTKEYS:
                Win32.unregister_hotkey(hwnd, hid)
            self._hotkey_hwnd = None

    def nativeEvent(self, etype, message):
        if sys.platform == "win32" and Win32.ok:
            try:
                if bytes(etype) == b"windows_generic_MSG":
                    msg = Win32.wt.MSG.from_address(int(message))
                    if msg.message == 0x0312:                       # WM_HOTKEY
                        hid = int(msg.wParam)
                        QTimer.singleShot(0, lambda: self._on_hotkey(hid))
                        return True, 0
            except Exception:
                pass
        return super().nativeEvent(etype, message)

    def _on_hotkey(self, hid):
        if hid == 1:
            self.toggle_hidden()
        elif hid == 2:
            self.open_recent_chat()

    # ---- 예약 메시지
    def _send_scheduled(self):
        lst = self.cfg.get("scheduled") or []
        if not lst or not (self.net and self.net.ready):
            return
        now = time.time()
        keep = []
        for it in lst:
            if not isinstance(it, dict) or it.get("uid") not in self.friends:
                continue
            if float(it.get("at") or 0) <= now:
                self.send_message(it["uid"], str(it.get("text") or ""))
            else:
                keep.append(it)
        if len(keep) != len(lst):
            self.cfg["scheduled"] = keep
            save_config(self.cfg)

    # ---- 설정 옮기기
    def export_backup(self, parent=None):
        name = f"곰람이_백업_{datetime.date.today().strftime('%Y%m%d')}.zip"
        path, _ = QFileDialog.getSaveFileName(parent, "설정 내보내기", os.path.join(os.path.expanduser("~"), name), "ZIP (*.zip)")
        if not path:
            return
        save_config(self.cfg)
        try:
            with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
                for item in BACKUP_ITEMS:
                    full = os.path.join(DATA_DIR, item)
                    if os.path.isfile(full):
                        z.write(full, item)
                    elif os.path.isdir(full):
                        for root, _dirs, files in os.walk(full):
                            for fn in files:
                                fp = os.path.join(root, fn)
                                z.write(fp, os.path.relpath(fp, DATA_DIR).replace(os.sep, "/"))
            QMessageBox.information(parent, APP_NAME, "내보냈어요!\n\n이 파일에는 로그인 정보도 들어 있어요.\n"
                                    "다른 사람에게 주지 말고, 내 새 컴퓨터에서만 '설정 불러오기'로 쓰세요.")
        except Exception as e:
            log(f"설정 내보내기 실패: {e}")
            QMessageBox.warning(parent, APP_NAME, f"내보내지 못했어요: {e}")

    def import_backup(self, parent=None):
        path, _ = QFileDialog.getOpenFileName(parent, "설정 불러오기", os.path.expanduser("~"), "ZIP (*.zip)")
        if not path:
            return
        try:
            with zipfile.ZipFile(path) as z:
                names = z.namelist()
                ok = "config.json" in names and all(
                    not n.startswith(("/", "\\")) and ".." not in n.replace("\\", "/").split("/") and ":" not in n
                    and n.replace("\\", "/").split("/")[0] in BACKUP_ITEMS for n in names)
                if not ok:
                    QMessageBox.warning(parent, APP_NAME, "곰람이 백업 파일이 아니에요.")
                    return
                if QMessageBox.question(parent, APP_NAME, "지금 설정·대화 기록·친구가 이 백업으로 바뀌어요.\n"
                                        "곰람이가 다시 켜지면서 적용돼요. 계속할까요?") != QMessageBox.StandardButton.Yes:
                    return
                shutil.rmtree(IMPORT_DIR, ignore_errors=True)
                os.makedirs(IMPORT_DIR, exist_ok=True)
                z.extractall(IMPORT_DIR)
        except Exception as e:
            log(f"설정 불러오기 실패: {e}")
            QMessageBox.warning(parent, APP_NAME, f"불러오지 못했어요: {e}")
            return
        self._restart()

    def _restart(self):
        self._no_save = True
        args = ["--restarted"] if getattr(sys, "frozen", False) else [os.path.abspath(__file__), "--restarted"]
        QProcess.startDetached(sys.executable, args)
        self._quit()

    def _check_birthdays(self):
        """생일인 날 처음 한 번: 축하 말풍선 + 🎉"""
        today = self.today_mmdd() + datetime.date.today().strftime("-%Y")
        shown = self.cfg.setdefault("bday_shown", {})
        for s in self.sprites():
            if not self.is_bday(s):
                continue
            key = "me" if s is self.me else s.uid
            if shown.get(key) == today or s.slot.isNull():
                continue
            shown[key] = today
            save_config(self.cfg)
            text = "생일 축하해요! 🎂" if s is self.me else f"오늘 {s.name} 생일이에요! 🎉"
            s.set_bubble(text, 6000, queue=True)
            self.burst(s, ("🎉", "🎊", "🎈"), 6)

    def burst(self, s, items, n=5):
        """캐릭터 머리 위로 이모지 몇 개 퐁퐁"""
        ir = s.image_rect()
        now_m = time.monotonic()
        px = int(max(16, min(32, s.size * 0.34)))
        up = 1 if self.flipped else -1
        y0 = ir.bottom() if self.flipped else ir.top()
        for i in range(n):
            self.particles.append({
                "text": items[i % len(items)], "px": px, "x": ir.left() + ir.width() * random.uniform(0.1, 0.9), "y": y0,
                "vx": random.uniform(-40, 40), "vy": up * random.uniform(50, 90),
                "t0": now_m + i * 0.08, "life": 1.4, "rot": random.uniform(-25, 25)})
        if not self.ptimer.isActive():
            self._last_tick = now_m
            self.ptimer.start()

    # ---- 집중 타이머
    def server_ms(self):
        return self.net._now_server_ms() if self.net else time.time() * 1000

    def focus_left(self, s):
        """남은 집중 시간(초), 안 하면 0"""
        end = self._focus_end if s is self.me else (s.focus_end if (s.online and s.focus_end) else 0)
        if not end:
            return 0
        return max(0, int((end - self.server_ms()) / 1000))

    def start_focus(self):
        try:
            mins = max(1, min(180, int(self.cfg.get("focus_minutes", 25))))
        except (TypeError, ValueError):
            mins = 25
        self._focus_end = self.server_ms() + mins * 60000
        if self.net:
            self.net.set_focus(self._focus_end)
        self.me.set_bubble(f"{mins}분 집중 시작! 🔥", 2500)
        self.place()

    def stop_focus(self, done=False):
        self._focus_end = 0
        if self.net:
            self.net.set_focus(None)
        if done:
            self.sound(self.cfg.get("chime_sound"))
            self.me.set_bubble("집중 끝! 수고했어요 🎉", 5000)
            self.burst(self.me, ("🎉", "✨"), 5)
        self.place()

    def _tick_focus(self):
        if self._focus_end and self.focus_left(self.me) <= 0:
            self.stop_focus(done=True)
        elif any(self.focus_left(x) > 0 for x in self.sprites()):
            self.place()                      # 남은 시간 칸 새로 그림

    # ---- 쓰다듬기 · 응원
    def _track_pet(self, s, pos):
        """캐릭터 위에서 마우스를 좌우로 문지르면 쓰다듬기"""
        now = time.time()
        st = self._pet
        if s is None:
            self._pet = None
            return
        if st is None or st["s"] is not s:
            self._pet = {"s": s, "x": pos.x(), "dir": 0, "rev": []}
            return
        dx = pos.x() - st["x"]
        if abs(dx) < 5:
            return
        d = 1 if dx > 0 else -1
        if st["dir"] and d != st["dir"]:
            st["rev"].append(now)
        st["dir"], st["x"] = d, pos.x()
        st["rev"] = [t for t in st["rev"] if now - t < PET_WINDOW]
        if len(st["rev"]) >= PET_REVERSALS:
            st["rev"] = []
            self.pet(s)

    def _hold_step(self, tok, fire):
        if tok is not getattr(self, "_hold_tok", None) or not self._press or self._dragging:
            return
        s = self._press[0]
        if not fire:
            s.start_motion("charge", HOLD_LAUNCH_MS / 2000)
            return
        self._launched = True
        self._hold_tok = None
        s.motion = None
        s.settle()
        self.launch(s)
        if not (self.net and self.net.visible):
            return
        if s is self.me:                              # 내 캐릭터 → 친구 화면에서도 슝
            for uid, fs in self.friends.items():
                if fs.online:
                    self.net.send_event(uid, "launch")
        elif s.uid and s.online:                      # 친구 캐릭터 → 그 친구 화면에서도 자기 캐릭터가 슝
            self.net.send_event(s.uid, "launch_you")

    def _throw_velocity(self):
        h = getattr(self, "_drag_hist", [])
        if len(h) < 2 or time.monotonic() - h[-1][0] > 0.06:   # 멈췄다가 놓으면 그냥 옮기기
            return None
        (t0, p0), (t1, p1) = h[0], h[-1]
        if t1 - t0 < 0.01:
            return None
        vx, vy = (p1.x() - p0.x()) / (t1 - t0), (p1.y() - p0.y()) / (t1 - t0)
        return (vx, vy) if math.hypot(vx, vy) >= THROW_MIN_SPEED else None

    def throw(self, s, start, vel, send=False):
        """캐릭터를 던지면 화면 벽에 튕기다가 원래 자리로 돌아옴"""
        if s.launching or s.slot.isNull() or self._fs_hidden:
            return
        dw, dh = s.draw_size()
        pm = s.scaled.scaled(max(1, int(dw)), max(1, int(dh)), Qt.AspectRatioMode.IgnoreAspectRatio,
                             Qt.TransformationMode.SmoothTransformation)
        if self.flipped:
            pm = pm.transformed(QTransform().scale(1, -1))
        ir = s.image_rect()
        home = self.mapToGlobal(ir.topLeft().toPoint())
        scr = QGuiApplication.screenAt(self.mapToGlobal(ir.center().toPoint())) or QGuiApplication.primaryScreen()
        sg, fg = scr.geometry(), scr.availableGeometry()

        def done(s=s):
            s.launching = False
            s.boing()
            self.burst(s, ("💫", "✨"), 4)
            self.update()

        s.launching = True
        self.update()
        s._rocket = ThrowWindow(pm, start or home, vel, home, sg, fg, done)
        self.sound(self.cfg.get("click_sound"))
        if send and self.net and self.net.visible:      # 친구 화면에서도 날아감 (화면 크기에 맞춰)
            txt = f"{vel[0] / max(1, sg.width()):.3f},{vel[1] / max(1, sg.height()):.3f}"
            if s is self.me:
                for uid, fs in self.friends.items():
                    if fs.online:
                        self.net.send_event(uid, "throw", txt)
            elif s.uid and s.online:
                self.net.send_event(s.uid, "throw_you", txt)

    def _throw_from_text(self, s, text):
        try:
            fx, fy = (float(x) for x in str(text).split(",")[:2])
        except ValueError:
            return
        scr = QGuiApplication.screenAt(self.mapToGlobal(s.image_rect().center().toPoint())) or QGuiApplication.primaryScreen()
        sg = scr.geometry()
        self.throw(s, None, (max(-3.0, min(3.0, fx)) * sg.width(), max(-3.0, min(3.0, fy)) * sg.height()))

    def launch(self, s):
        """캐릭터가 모니터 끝까지 슝 올라갔다가 내려옴"""
        if s.launching or s.slot.isNull() or self._fs_hidden:
            return
        dw, dh = s.draw_size()
        pm = s.scaled.scaled(max(1, int(dw)), max(1, int(dh)), Qt.AspectRatioMode.IgnoreAspectRatio,
                             Qt.TransformationMode.SmoothTransformation)
        if self.flipped:
            pm = pm.transformed(QTransform().scale(1, -1))
        ir = s.image_rect()
        g = self.mapToGlobal(ir.topLeft().toPoint())
        scr = QGuiApplication.screenAt(self.mapToGlobal(ir.center().toPoint())) or QGuiApplication.primaryScreen()
        sg = scr.geometry()
        edge = sg.top() if not self.flipped else sg.bottom()

        def done(s=s):
            s.launching = False
            s.boing()
            self.burst(s, ("💨", "✨"), 4)
            self.update()

        s.launching = True
        self.update()
        s._rocket = RocketWindow(pm, g.x(), g.y(), edge, self.flipped, done)
        if s is self.me:                         # 발사 소리 = 메시지 도착 소리 (친구 캐릭터는 그 친구 소리)
            self.sound(self.cfg.get("message_sound") or self.cfg.get("click_sound"))
        else:
            self.sound(self.friend_sound(s, "msg"))

    def pet(self, s, remote_name=None):
        """내 캐릭터를 쓰다듬으면 좋아함. 친구 캐릭터는 그 친구가 정한 반응(기본 좋아함, 화냄 가능)
        말풍선은 친구가 내 캐릭터를 쓰다듬었을 때만 (내가 쓰다듬을 땐 동작만)"""
        if s is self.me and not remote_name:
            s.start_motion("happy", 1.0)
            self.burst(s, ("💕", "💗"), 3)
            return
        mood = self.cfg.get("pet_mood") if remote_name else getattr(s, "pet_mood", "love")
        mood = mood if mood in PET_DEFAULT else "love"
        if mood == "angry":
            s.start_motion("angry", 1.0)
            self.burst(s, ("💢", "💢", "😤"), 3)
        else:
            s.start_motion("happy", 1.0)
            self.burst(s, ("💕", "💗"), 3)
        if remote_name and time.time() - self._pet_bubble_at > 5:   # 친구가 내 캐릭터를 쓰다듬음 → 내가 정한 문구
            self._pet_bubble_at = time.time()
            s.set_bubble(nl(self.cfg.get("pet_text") or PET_DEFAULT[mood]), 2500, queue=True)
        if remote_name:
            return
        if s is not self.me and self.net and s.uid and time.time() - self._pet_sent.get(s.uid, 0) > 3:
            self._pet_sent[s.uid] = time.time()
            self.net.send_event(s.uid, "pet")
            self.stat(s.uid, "pet_out")
            self.add_friendship(s.uid, 2)

    def cheer(self, s):
        if not self.net or not s.uid:
            return
        if time.time() - self._cheer_sent.get(s.uid, 0) < 3:
            return
        self._cheer_sent[s.uid] = time.time()
        text = self.cfg.get("cheer_text") or "화이팅!"
        self.net.send_event(s.uid, "cheer", text)
        self.stat(s.uid, "cheer_out")
        self.me.set_bubble(nl("📣 " + text), 3000, queue=True)     # 응원하는 내 캐릭터가 말함
        self.burst(s, ("📣", "✨"), 4)
        self.add_friendship(s.uid, 3)

    # ---- 프사
    def my_avatar_b64(self):
        try:
            with open(MY_AVATAR, "rb") as f:
                return base64.b64encode(f.read()).decode("ascii")
        except OSError:
            return ""

    def set_my_avatar(self, path):
        data = make_avatar(read_image(path))
        if not data:
            QMessageBox.warning(None, APP_NAME, "이 파일은 그림으로 열 수 없어요.")
            return False
        os.makedirs(AVATAR_DIR, exist_ok=True)
        with open(MY_AVATAR, "wb") as f:
            f.write(data)
        if self.net:
            self.net.set_avatar(base64.b64encode(data).decode("ascii"))
        self.me.set_bubble("프사를 바꿨어요!", 2000)
        return True

    def clear_my_avatar(self):
        try:
            os.remove(MY_AVATAR)
        except OSError:
            pass
        if self.net:
            self.net.set_avatar("")

    # ---- 우정 레벨
    FRIEND_TITLES = ((7, "영혼의 단짝"), (5, "베프"), (4, "단짝"), (3, "친한 친구"), (2, "친구"), (1, "아는 사이"))

    @classmethod
    def title_for(cls, lv):
        for need, t in cls.FRIEND_TITLES:
            if lv >= need:
                return t
        return "아는 사이"

    def celebrate_level(self, uid, lv):
        """우정 레벨이 오르면: 둘이 같이 폴짝 + 하트 폭죽 + 새 칭호"""
        s = self.friends.get(uid)
        if s is None or s.slot.isNull():
            return
        d = 1 if s.slot.center().x() >= self.me.slot.center().x() else -1
        self.me.start_motion("hifive", 0.9, d)
        s.start_motion("hifive", 0.9, -d)
        self.burst(s, ("💞", "💖", "✨"), 8)
        self.burst(self.me, ("💞", "💖", "✨"), 6)
        title = self.title_for(lv)
        s.set_bubble(f"우정 Lv.{lv}!\n이제 '{title}' 💞", 5000, queue=True)
        self.sound(self.cfg.get("click_sound"))

    def _friendship_hearts(self):
        """친한 친구(Lv.3 이상)와 둘 다 켜져 있으면 가끔 둘 사이에 하트가 퐁"""
        if not self.me.online or self.me.slot.isNull():
            return
        a = self.me.image_rect()
        now_m = time.monotonic()
        for uid, s in self.friends.items():
            if not s.online or s.slot.isNull():
                continue
            if self.level_for(int(self.friendship(uid)["p"])) < 3:
                continue
            b = s.image_rect()
            up = 1 if self.flipped else -1
            y = (max(a.bottom(), b.bottom()) - 4) if self.flipped else (min(a.top(), b.top()) + 4)
            self.particles.append({"text": "💕", "px": int(max(16, min(28, self.me.size * 0.3))),
                                   "x": (a.center().x() + b.center().x()) / 2, "y": y, "vx": 0, "vy": up * 35,
                                   "t0": now_m, "life": 1.8, "rot": 0})
        if not self.ptimer.isActive():
            self._last_tick = now_m
            self.ptimer.start()

    @staticmethod
    def level_for(points):
        lv = 1
        while points >= 25 * lv * (lv + 1):           # Lv.2 50점, Lv.3 150점, Lv.4 300점 …
            lv += 1
        return lv

    def friendship(self, uid):
        d = self.cfg.setdefault("friendship", {}).setdefault(uid, {"p": 0, "lv": 1})
        if not isinstance(d.get("p"), (int, float)):
            d["p"] = 0
        if not d.get("since"):                      # 친구가 된 날 (모르면 처음 본 날)
            d["since"] = datetime.date.today().isoformat()
        return d

    def add_friendship(self, uid, n, save=True):
        if uid not in self.friends:
            return
        d = self.friendship(uid)
        d["p"] = int(d["p"]) + int(n)
        lv = self.level_for(d["p"])
        if lv > int(d.get("lv", 1)):
            d["lv"] = lv
            self.celebrate_level(uid, lv)
            save = True
        if save:
            save_config(self.cfg)

    def friendship_text(self, uid):
        d = self.friendship(uid)
        lv = self.level_for(int(d["p"]))
        need = 25 * lv * (lv + 1) - int(d["p"])
        return f"우정 Lv.{lv} '{self.title_for(lv)}' (다음 레벨까지 {need}점)"

    # ---- 하이파이브 · 접속 인사
    def _try_high_five(self, uid):
        now = time.time()
        if abs(self._hf_sent.get(uid, -99) - self._hf_recv.get(uid, -999)) > HIFIVE_WINDOW:
            return
        if now - self._hf_last.get(uid, 0) < 4 or uid not in self.friends:
            return
        self._hf_last[uid] = now
        self._hf_sent.pop(uid, None)
        self._hf_recv.pop(uid, None)
        self._play_high_five(self.friends[uid])
        self.add_friendship(uid, 10)

    def _play_high_five(self, s, my_text=None):
        """하이파이브 움직임 (s=None 이면 미리보기로 내 곰람이만)"""
        a = self.me.image_rect()
        if s is not None:
            d = 1 if s.slot.center().x() >= self.me.slot.center().x() else -1
            s.start_motion("hifive", 0.9, -d)
            b = s.image_rect()
            x = (a.center().x() + b.center().x()) / 2
            y = (min(a.top(), b.top()) + 4) if not self.flipped else (max(a.bottom(), b.bottom()) - 4)
        else:
            d = 1
            x = a.right()
            y = (a.top() + 4) if not self.flipped else (a.bottom() - 4)
        self.me.start_motion("hifive", 0.9, d)
        now_m = time.monotonic()
        px = int(max(22, min(44, self.me.size * 0.45)))
        up = 1 if self.flipped else -1
        for i, t in enumerate(("🙌", "✨", "✨")):
            self.particles.append({
                "text": t, "px": px if i == 0 else px * 0.6,
                "x": x + (0 if i == 0 else (-1) ** i * px * 0.6), "y": y,
                "vx": 0 if i == 0 else (-1) ** i * 30, "vy": up * (55 if i == 0 else 80),
                "t0": now_m + 0.25 + i * 0.05, "life": 1.3, "rot": 0 if i == 0 else random.uniform(-20, 20)})
        if not self.ptimer.isActive():
            self._last_tick = now_m
            self.ptimer.start()
        self.me.set_bubble(nl(my_text or self.cfg.get("hifive_text") or "하이파이브!"), 2200)
        if s is not None:
            s.set_bubble(nl(getattr(s, "hifive_text", "") or "하이파이브!"), 2200)    # 친구가 정한 문구

    # ---- 설정 창의 움직임 미리보기 (내 곰람이로)
    def preview_greet(self, text):
        self.me.start_motion("wave", 1.6)
        self.me.set_bubble(nl(text or "왔다!"), 3000)

    def play_dizzy(self, text=None, s=None):
        """우다다 연타 반응: 비틀비틀 + 💫 + 말풍선 (s 없으면 내 곰람이)"""
        s = s or self.me
        if s.slot.isNull():
            return
        s.start_motion("dizzy", 1.4)
        ir = s.image_rect()
        now_m = time.monotonic()
        px = int(max(16, min(30, s.size * 0.32)))
        up = 1 if self.flipped else -1
        y0 = ir.bottom() if self.flipped else ir.top()
        for i in range(3):
            self.particles.append({
                "text": "💫", "px": px, "x": ir.left() + ir.width() * (0.2 + 0.3 * i), "y": y0,
                "vx": (i - 1) * 25, "vy": up * random.uniform(40, 70),
                "t0": now_m + i * 0.12, "life": 1.4, "rot": random.uniform(-30, 30)})
        if not self.ptimer.isActive():
            self._last_tick = now_m
            self.ptimer.start()
        own = self.cfg.get("dizzy_text") if s is self.me else getattr(s, "dizzy_text", "")
        s.set_bubble(nl(text or own or "어지러워…"), 2500)

    def preview_sleep(self):
        self._preview_sleep_until = time.time() + 6
        self._awake_until = 0.0
        self._update_sleep()

    def greet(self, s):
        """친구가 켜면 친구 곰람이가 손 흔들며 인사. 오랫동안 못 봤으면 내 곰람이가 반겨줌"""
        s.start_motion("wave", 1.6)
        if not self.dnd_on():                    # 방해금지 중엔 손만 흔들고 말풍선은 안 띄움
            s.set_bubble(nl(getattr(s, "greet_text", "") or "왔다!"), 3000, queue=True)   # 친구가 정한 인사
        if not s.uid:
            return
        d = self.friendship(s.uid)
        seen = float(d.get("seen") or 0)
        d["seen"] = time.time()
        if seen and time.time() - seen >= LONG_AWAY_S:
            days = int((time.time() - seen) // 86400)
            self.me.start_motion("happy", 1.2)
            self.burst(self.me, ("🎉", "💞", "✨"), 5)
            self.burst(s, ("💞",), 3)
            if not self.dnd_on():
                self.me.set_bubble(self.line_of(self.me, "welcome", 이름=s.name, 일=days), 5000, queue=True)
            self.stat(s.uid, "welcome")
        save_config(self.cfg)

    # ---- 밤 모드 · 내 접속 표시
    def _update_sleep(self):
        h = datetime.datetime.now().hour
        night = bool(self.cfg.get("night_mode", True)) and self.is_night_hour(h)
        real = night and time.time() >= self._awake_until
        if self.net and self.net.ready and real != getattr(self, "_sleep_sent", None):
            self._sleep_sent = real                 # 미리보기 말고 진짜로 졸 때만 친구에게 알림
            self.net.set_sleep(real)
        sleep = real or time.time() < self._preview_sleep_until
        if sleep != self.me.sleeping:
            self.me.sleeping = sleep
            self.update_mask()
            self.update()

    def wake_minutes(self):
        try:
            return max(1, min(180, int(self.cfg.get("wake_minutes", 10))))
        except (TypeError, ValueError):
            return 10

    def night_range(self):
        def hour(key):
            try:
                return max(0, min(23, int(self.cfg.get(key, DEFAULT_CONFIG[key]))))
            except (TypeError, ValueError):
                return DEFAULT_CONFIG[key]
        return hour("night_start"), hour("night_end")

    def is_night_hour(self, h):
        """시작~끝 시각 사이면 밤 (예: 23시~7시처럼 자정을 넘겨도 됨, 시작과 끝이 같으면 안 졸음)"""
        a, b = self.night_range()
        if a == b:
            return False
        return a <= h < b if a < b else (h >= a or h < b)

    def _refresh_my_online(self):
        """친구에게 오프라인으로 보이면(숨김·연결 끊김) 내 화면에서도 흐리게"""
        on = True if not self.net else bool(self.net.visible and self.net.ready and self.net.alive)
        if on != self.me.online:
            self.me.online = on
            self.update()

    # ---- 날씨 알림 (Open-Meteo, 무료·키 없음)
    def refresh_weather(self):
        place = str(self.cfg.get("weather_place") or "").strip()
        if not self.cfg.get("weather") or not place:
            return
        geo = self.cfg.get("weather_geo") or {}
        if geo.get("q") != place:
            geo = {}
        threading.Thread(target=self._weather_work, args=(place, dict(geo)), daemon=True).start()

    def _weather_work(self, place, geo):
        try:
            if not geo:
                geo = find_weather_place(place)
                if not geo:
                    self.bridge.event.emit("weather", (None, None, f"'{place}' 지역을 찾지 못했어요"))
                    return
            cur = fetch_current_weather(geo["lat"], geo["lon"])
            self.bridge.event.emit("weather", (geo, cur, ""))
        except Exception as e:
            log(f"날씨 받기 실패: {describe_error(e)}")
            self.bridge.event.emit("weather", (geo or None, None, ""))

    def _on_weather(self, geo, cur, err):
        if err:
            self.me.set_bubble(err, 4000)
            return
        if geo and self.cfg.get("weather_geo") != geo:
            self.cfg["weather_geo"] = geo
            save_config(self.cfg)
        if cur is None:
            return
        self.weather_now = cur
        self._weather_at = time.time()
        self.share_wx()
        if self._hovering is not None:
            self.place()

    def share_wx(self):
        """날씨 알림을 켜 두면 친구 화면에서도 내 캐릭터에 마우스를 올려 볼 수 있게 올림"""
        if not self.net:
            return
        cur = getattr(self, "weather_now", None)
        if not self.cfg.get("weather") or not cur:
            wx = None
        else:
            off = datetime.datetime.now().astimezone().utcoffset()
            wx = {"place": str(self.cfg.get("weather_place") or "")[:40], "temp": cur.get("temp"),
                  "code": cur.get("code"), "day": bool(cur.get("day", True)),
                  "hover": str(self.cfg.get("weather_hover") or WEATHER_HOVER_DEFAULT)[:60],
                  "tz": int(off.total_seconds() // 60) if off is not None else None}
            wx = {k: v for k, v in wx.items() if v is not None}
        if wx != getattr(self, "_wx_sent", "unset"):
            self._wx_sent = wx
            self.net.set_wx(wx)

    # 캐릭터에 마우스를 올리면 날씨·시각 칸 (친구 캐릭터는 친구가 올린 정보로)
    def has_hover_info(self, s):
        if s is None:
            return False
        return bool(self.cfg.get("weather")) if s is self.me else bool(getattr(s, "wx", None))

    def weather_line(self, s, key, default):
        if s is self.me:
            cur = getattr(self, "weather_now", None)
            place = str(self.cfg.get("weather_place") or "").strip()
            if not cur:
                return "날씨를 받아오는 중이에요…" if place else "설정 → 캐릭터에서 날씨 지역을 넣어 주세요"
            return nl(fill_weather_text(self.cfg.get(key) or default, place, cur, datetime.datetime.now()))
        wx = getattr(s, "wx", None) or {}
        if wx.get("tz") is not None:          # 친구 쪽 시각
            dt = datetime.datetime.now(datetime.timezone.utc).replace(tzinfo=None) + datetime.timedelta(minutes=wx["tz"])
        else:
            dt = datetime.datetime.now()
        tmpl = wx.get("hover") or default
        return nl(fill_weather_text(tmpl, wx.get("place", ""), wx, dt))

    def hover_rect(self):
        s = getattr(self, "_hovering", None)
        if s is None or not self.has_hover_info(s) or s.bubble_text or s.slot.isNull():
            return None, ""
        f = self.hover_font()
        fm = QFontMetrics(f)
        text = self.weather_line(s, "weather_hover", WEATHER_HOVER_DEFAULT)
        if self.np_line(s):
            text += "\n" + self.np_line(s)
        br = fm.boundingRect(QRect(0, 0, int(min(220, max(80, self.width() - 24))), 2000), WRAP_FLAGS, text)
        w, h = br.width() + 16, br.height() + 8
        ir = s.image_rect()
        x = min(max(1.0, ir.center().x() - w / 2), self.width() - w - 1)
        y = (ir.bottom() + 3) if self.flipped else ir.top() - h - 3
        return self._avoid(QRectF(x, y, w, h), self._bubble_bodies()), text

    def hover_font(self):
        f = QFont(self.bfont)
        f.setPointSize(9)
        return f

    def _paint_hover(self, p):
        r, text = self.hover_rect()
        if r is None:
            return
        p.save()
        p.setPen(QPen(QColor(60, 60, 60, 190), 1.2))
        p.setBrush(QColor(255, 255, 255, 240))
        rad = min(r.height() / 2, 11)
        p.drawRoundedRect(r, rad, rad)
        p.setFont(self.hover_font())
        p.setPen(QColor(30, 30, 30))
        p.drawText(r, WRAP_FLAGS, text)
        p.restore()

    def _set_hover(self, s):
        if s is not None:
            self._hover_timer.stop()
        if s is not self._hovering:
            self._hovering = s
            self.place()

    # ---- 누르면 튀어나오는 이모지
    def my_stickers_payload(self):
        out = {}
        for n in self.cfg.get("stickers") or []:
            key = os.path.splitext(n)[0]
            try:
                with open(os.path.join(STICKER_DIR, n), "rb") as f:
                    b64 = base64.b64encode(f.read()).decode("ascii")
            except OSError:
                continue
            if re.fullmatch(r"[A-Za-z0-9_-]{1,40}", key) and len(b64) <= IMG_B64_MAX:
                out[key] = b64
        return out

    def my_fur(self):
        """내 털 색 (털 날리기를 끄면 빈 값)"""
        return (self.cfg.get("fur_color") or DEFAULT_CONFIG["fur_color"]) if self.cfg.get("fur", True) else ""

    def spawn_fur(self, s):
        own = getattr(s, "fur", None)                  # 친구 곰람이는 친구가 정한 털 색
        color = own if (s is not self.me and own is not None) else self.my_fur()
        base = QColor(color) if color else QColor()
        if not base.isValid():
            return
        ir = s.image_rect()
        now = time.monotonic()
        for _ in range(random.randint(7, 11)):
            ang = random.uniform(0, 2 * math.pi)
            sp = random.uniform(60, 150)
            c = QColor(base)
            c = c.lighter(random.randint(100, 135)) if random.random() < 0.5 else c.darker(random.randint(100, 130))
            self.particles.append({
                "kind": "fur", "color": c, "px": random.uniform(7, 13),
                "x": ir.center().x() + random.uniform(-ir.width() * 0.3, ir.width() * 0.3),
                "y": ir.center().y() + random.uniform(-ir.height() * 0.25, ir.height() * 0.1),
                "vx": math.cos(ang) * sp, "vy": math.sin(ang) * sp * 0.7 - 40,
                "t0": now + random.uniform(0, 0.08), "life": random.uniform(1.1, 1.7),
                "rot": random.uniform(0, 360), "vr": random.uniform(-220, 220),
                "bend": random.uniform(-0.6, 0.6), "w": random.uniform(1.3, 2.2),
                "sway": random.uniform(0, 2 * math.pi)})
        del self.particles[:-60]
        if not self.ptimer.isActive():
            self._last_tick = now
            self.ptimer.start()

    def spawn_emoji(self, s):
        self.spawn_fur(s)
        own = getattr(s, "click_emoji", None)          # 친구 곰람이는 친구가 정한 이모지
        src = own if (s is not self.me and own is not None) else self.cfg.get("click_emoji", "")
        items = str(src or "").split()
        if not items:
            return
        ir = s.image_rect()
        px = int(max(14, min(34, s.size * 0.3)))
        up = -1 if not self.flipped else 1
        y0 = ir.top() + ir.height() * 0.25 if not self.flipped else ir.bottom() - ir.height() * 0.25
        now = time.monotonic()
        for _ in range(random.randint(2, 4)):
            self.particles.append({
                "text": random.choice(items), "px": px,
                "x": ir.center().x() + random.uniform(-ir.width() * 0.25, ir.width() * 0.25),
                "y": y0, "vx": random.uniform(-25, 25), "vy": up * random.uniform(70, 120),
                "t0": now + random.uniform(0, 0.15), "life": random.uniform(0.9, 1.3),
                "rot": random.uniform(-15, 15)})
        del self.particles[:-40]
        if not self.ptimer.isActive():
            self._last_tick = now
            self.ptimer.start()

    def _tick_particles(self):
        now = time.monotonic()
        dt = min(0.05, now - getattr(self, "_last_tick", now))
        self._last_tick = now
        alive = []
        for q in self.particles:
            age = now - q["t0"]
            if age >= q["life"]:
                continue
            if age > 0:
                if q.get("kind") == "fly":             # 선물: 친구 쪽으로 포물선을 그리며 날아감
                    e = min(1.0, age / q["life"])
                    q["x"] = q["x0"] + (q["x1"] - q["x0"]) * e
                    q["y"] = q["y0"] + (q["y1"] - q["y0"]) * e - q["arc"] * math.sin(math.pi * e)
                    q["rot"] += 360 * dt
                    alive.append(q)
                    continue
                if q.get("kind") == "fur":             # 털: 퍼졌다가 살랑살랑 떨어짐
                    q["vx"] *= 0.94
                    q["vy"] = q["vy"] * 0.94 + 90 * dt
                    q["x"] += (q["vx"] + math.sin(age * 6 + q["sway"]) * 14) * dt
                    q["rot"] += q["vr"] * dt
                    q["vr"] *= 0.97
                q["x"] += q["vx"] * dt
                q["y"] += q["vy"] * dt
            alive.append(q)
        self.particles = alive
        if not alive:
            self.ptimer.stop()
        self.update_mask()
        self.update()

    def _particle_rect(self, q):
        h = q["px"] * 1.4
        return QRectF(q["x"] - h / 2, q["y"] - h / 2, h, h)

    def _paint_particles(self, p):
        now = time.monotonic()
        for q in self.particles:
            age = now - q["t0"]
            if age < 0:
                continue
            k = age / q["life"]
            if q.get("kind") == "fur":
                p.save()
                p.setRenderHint(QPainter.RenderHint.Antialiasing)
                p.setOpacity(max(0.0, 1.0 - k ** 3))
                p.translate(q["x"], q["y"])
                p.rotate(q["rot"])
                L = q["px"]
                path = QPainterPath(QPointF(-L / 2, 0))
                path.quadTo(QPointF(0, L * q["bend"]), QPointF(L / 2, 0))
                pen = QPen(q["color"], q["w"], Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap)
                p.setPen(pen)
                p.setBrush(Qt.BrushStyle.NoBrush)
                p.drawPath(path)
                p.restore()
                continue
            p.save()
            kind = q.get("kind")
            if kind == "fly":
                p.setOpacity(1.0)
                size = float(q["px"])
            elif kind == "emote":                   # 감정표현: 한동안 또렷하게 떠 있다가 사라짐
                p.setOpacity(1.0 if k < 0.75 else max(0.0, (1 - k) / 0.25))
                size = q["px"] * (0.6 + 0.4 * min(1.0, k * 8))
            else:
                p.setOpacity(max(0.0, 1.0 - k * k))
                size = max(6.0, q["px"] * (0.7 + 0.5 * min(1.0, k * 4)))
            r = self._particle_rect(q)
            p.translate(r.center())
            p.rotate(q["rot"])
            pm = emoji_pixmap(q["text"])
            if pm is not None:                  # 컬러 이모지 그림
                sc = size / max(1, pm.height())
                w, h = pm.width() * sc, pm.height() * sc
                p.drawPixmap(QRectF(-w / 2, -h / 2, w, h), pm, QRectF(pm.rect()))
            else:
                f = QFont(self.efont)
                f.setPixelSize(int(size))
                p.setFont(f)
                p.drawText(QRectF(-r.width() / 2, -r.height() / 2, r.width(), r.height()),
                           Qt.AlignmentFlag.AlignCenter.value, q["text"])
            p.restore()

    def update_mask(self):
        """투명한 부분은 클릭이 바탕화면으로 통과하도록 마스크 설정"""
        if not getattr(self, "_placing", False) and self.anchor and self._text_overflow() > 0:
            self.place()                        # 칸이 늘어 창이 모자라면 다시 배치 (place 가 마스크도 설정)
            return
        reg = QRegion()
        for q in getattr(self, "particles", []):
            reg = reg.united(QRegion(self._particle_rect(q).toAlignedRect()))
        br = self.badge_rect()
        if br is not None:
            reg = reg.united(QRegion(br.toAlignedRect().adjusted(-2, -2, 2, 2)))
        nr = self.note_rect()
        if nr is not None:
            reg = reg.united(QRegion(nr.toAlignedRect().adjusted(-4, -4, 4, 4)))
        for a, b, _u in list(getattr(self, "_hands", {}).values()):    # 손잡기 하트 줄
            band, _sz = self._hands_band(a, b)
            reg = reg.united(QRegion(band.toAlignedRect().adjusted(-4, -6, 4, 6)))
        for s in self.sprites():
            pad = int(s.size * 0.12)
            reg = reg.united(QRegion(s.slot.toAlignedRect().adjusted(-pad, 0, pad, 0)))
            if s.bubble_path is not None:
                reg = reg.united(QRegion(s.bubble_rect.toAlignedRect()))
            if s.motion is not None or s.lean:           # 인사·하이파이브·기대어 자기 중엔 넓게
                m = int(s.size * 0.4)
                reg = reg.united(QRegion(s.image_rect().toAlignedRect().adjusted(-m, -m, m, m)))
            cr = self.cake_rect(s)
            if cr is not None:
                reg = reg.united(QRegion(cr.toAlignedRect().adjusted(-2, -2, 2, 2)))
            for er in (self.event_badge_rect(s), self.hat_rect(s)):
                if er is not None:
                    reg = reg.united(QRegion(er.toAlignedRect().adjusted(-2, -2, 2, 2)))
        xr = self.box_rect()
        if xr is not None:
            reg = reg.united(QRegion(xr.toAlignedRect().adjusted(-4, -6, 4, 2)))
        for s in self.sprites():
            sr, _ = self.status_rect(s)
            if sr is not None:
                reg = reg.united(QRegion(sr.toAlignedRect().adjusted(-1, -1, 1, 1)))
        hr, _ = self.hover_rect()
        if hr is not None:
            reg = reg.united(QRegion(hr.toAlignedRect().adjusted(-2, -2, 2, 2)))
        for s in self.sprites():
            zr = self.zzz_rect(s)
            if zr is not None:
                reg = reg.united(QRegion(zr.toAlignedRect()))
        self.setMask(reg)

    # ---- 환경 감시 (작업 표시줄 / 전체 화면)
    def _check_env(self):
        if sys.platform == "win32":
            fs = Win32.is_fullscreen(int(self.winId()))
            if fs and not self._fs_hidden:
                self._fs_hidden = True
                self.hide()
            elif not fs and self._fs_hidden:
                self._fs_hidden = False
                if not getattr(self, "_user_hidden", False):
                    self.show()
                    self.raise_()
        if self._dragging:
            return
        a = self.compute_anchor()
        key = (a["mode"], a["line"], a["ref"], a["cx"], a["g"], a["dpr"], a["screen"])
        if key != self._env_key:
            if self.anchor is None or a["dpr"] != self.anchor["dpr"]:
                self.relayout()
            else:
                self.place()
        # 자동 숨김 작업 표시줄이면 올라오고 내려갈 때 같이 움직이도록 자주 확인
        self.env_timer.setInterval(100 if a["autohide"] else 500)

    def _keep_on_top(self):
        if not self._fs_hidden and not self._dragging:
            self.raise_()
            ring = getattr(self, "_ring", None)        # 동그란 메뉴가 열려 있으면 메뉴가 항상 캐릭터보다 위에
            try:
                if ring is not None and ring.isVisible():
                    ring.raise_()
            except RuntimeError:                        # 이미 닫혀 지워짐
                self._ring = None

    # ---- 그리기
    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform
                         | QPainter.RenderHint.TextAntialiasing)
        self._update_lean()
        for s in self.sprites():
            s.paint(p)
        self._paint_cakes(p)
        self._paint_event_badges(p)
        self._paint_boxes(p)
        self._paint_fall(p)
        self._paint_status(p)
        self._paint_hover(p)
        self._paint_zzz(p)
        p.setFont(self.bfont)
        for s in sorted((x for x in self.sprites() if x.bubble_path is not None),
                        key=lambda x: -x.bubble_body.bottom() if self.flipped else x.bubble_body.top()):
            p.setPen(QPen(QColor(40, 40, 40), 1.6))
            p.setBrush(QColor(255, 255, 255, 245))
            p.drawPath(s.bubble_path)
            p.setPen(QColor(20, 20, 20))
            p.drawText(s.bubble_text_rect, TEXT_FLAGS, s.bubble_text)
        self._paint_particles(p)
        self._paint_note(p)
        self._paint_dnd(p)
        self._paint_hands(p)
        br = self.badge_rect()
        if br is not None:              # 안 읽은 메시지 수
            n = self.unread_total()
            p.setPen(QPen(QColor("white"), 1.5))
            p.setBrush(QColor("#e5483b"))
            p.drawEllipse(br)
            f = QFont(self.bfont)
            f.setPointSize(8)
            f.setBold(True)
            p.setFont(f)
            p.setPen(QColor("white"))
            p.drawText(br, Qt.AlignmentFlag.AlignCenter.value, "9+" if n > 9 else str(n))
        p.end()

    # ---- 마우스 (클릭 = 뵤잉/콕, 끌기 = 위치 이동)
    def _sprite_at(self, pos):
        for s in reversed(self.sprites()):
            if s.slot.contains(pos) and not s.hiding:
                return s
        return None

    def mousePressEvent(self, e):
        da = getattr(self, "_deco_armed", None)
        if da and e.button() == Qt.MouseButton.LeftButton and time.monotonic() - da[1] < 30:
            for kind, r in self.deco_rects(da[0]):         # 모자·장식 끌어 옮기기
                if r.contains(e.position()):
                    self._deco_drag = (da[0], kind, e.globalPosition(), self.deco_off(da[0], kind))
                    self.setCursor(Qt.CursorShape.SizeAllCursor)
                    return
        xr = self.box_rect()
        if xr is not None and e.button() == Qt.MouseButton.LeftButton and xr.adjusted(-2, -2, 2, 2).contains(e.position()):
            self.open_box()                               # 받은 명절 선물 상자 열기
            return
        br = self.badge_rect()
        if br is not None and e.button() == Qt.MouseButton.LeftButton and br.adjusted(-2, -2, 2, 2).contains(e.position()):
            uid = self.cfg.get("last_unread")            # 안 읽은 메시지 동그라미 → 그 친구 대화창
            if uid not in self.friends:
                uid = next((u for u, n in self.cfg["unread"].items() if n and u in self.friends), None)
            if uid:
                self.open_chat(self.friends[uid])
            else:
                self.cfg["unread"] = {}
                save_config(self.cfg)
                self.place()
            return
        if e.button() == Qt.MouseButton.LeftButton:
            for b in self.sprites():          # 말풍선을 누르면 닫히고, 대화 말풍선이면 그 친구 대화창이 열림
                if b.bubble_path is not None and b.bubble_path.contains(e.position()):
                    if b is self.me and self.alarm_active():
                        self.stop_alarm()
                        return
                    if b is not self.me and b.uid and time.time() - self._doodle_inv.get(b.uid, 0) < 600 \
                            and (b.bubble_text or "").endswith("(누르면 같이 그리기)"):          # 같이 그리자 → 낙서장 열기
                        self._doodle_inv.pop(b.uid, None)
                        b.bubble_timer.stop()
                        b.clear_bubble()
                        self.open_doodle(b)
                        return
                    if b is self.me and (b.bubble_text or "").startswith(UPDATE_FAIL):      # 업데이트 실패 → 다운로드 페이지
                        b.bubble_timer.stop()
                        b.clear_bubble()
                        QDesktopServices.openUrl(QUrl(f"https://github.com/{UPDATE_REPO}/releases/latest"))
                        return
                    if b is self.me and (b.bubble_text == UPDATE_BUBBLE or (b.bubble_text or "").startswith(UPDATE_READY)):
                        b.bubble_timer.stop()
                        b.clear_bubble()
                        self._update_now = True
                        if self._update_path:
                            self._apply_update_when_idle()
                        else:
                            self.me.set_bubble("업데이트 받는 중… 곧 다시 켜져요", 0)
                        return
                    if e.button() == Qt.MouseButton.RightButton and b is not self.me and b.uid in self.friends and self.net:
                        self.quick_reply(b)                                  # 친구 말풍선 우클릭 → 바로 답장
                        return
                    if b is self.me and (b.bubble_text or "").startswith("❓ 오늘의 질문"):
                        b.bubble_timer.stop()
                        b.clear_bubble()
                        self.answer_question()
                        return
                    if b is not self.me and b.bubble_text == RPS_PROMPT:     # 가위바위보 신청 → 바로 내기
                        self._rps_menu(b)
                        return
                    if b is not self.me:
                        uid = b.uid
                    elif b.bubble_text and b.bubble_text == getattr(self, "_my_bubble_text", None):
                        uid = getattr(self, "_my_bubble_uid", None)     # 내가 보낸 말 → 받은 친구 대화창
                    else:
                        uid = None
                    b.bubble_timer.stop()
                    b.clear_bubble()
                    if uid in self.friends and self.net:
                        self.open_chat(self.friends[uid])
                    return
        s = self._sprite_at(e.position())
        if not s:
            return
        armed = getattr(self, "_nudge_armed", None)
        if e.button() == Qt.MouseButton.LeftButton and s is not self.me and s.uid and (
                (e.modifiers() & Qt.KeyboardModifier.ShiftModifier)
                or (armed and armed[0] is s and time.monotonic() - armed[1] < 30)):
            self._nudge_armed = None                       # 이 캐릭터만 좌우로 옮기기
            self._nudge = (s, e.globalPosition().x(), self.seat_dx(s))
            self.setCursor(Qt.CursorShape.SizeHorCursor)
            return
        if e.button() == Qt.MouseButton.LeftButton:
            self._press = (s, e.globalPosition(), self.anchor["cx"])
            self._press_off = self.cfg["offsets"].get(self.anchor["mode"])     # 던지면 원래 자리로 돌려놓기
            self._drag_hist = []
            self._dragging = False
            self._launched = False
            s.press()
            tok = object()                    # 꾹 누르고 있으면: 2.5초 뒤 부르르, 5초 뒤 발사 (친구 캐릭터도)
            self._hold_tok = tok
            QTimer.singleShot(HOLD_LAUNCH_MS // 2, lambda: self._hold_step(tok, False))
            QTimer.singleShot(HOLD_LAUNCH_MS, lambda: self._hold_step(tok, True))
        elif e.button() == Qt.MouseButton.RightButton:
            self._show_menu(s)

    def mouseMoveEvent(self, e):
        dd = getattr(self, "_deco_drag", None)
        if dd and (e.buttons() & Qt.MouseButton.LeftButton):
            s, kind, p0, (ox, oy) = dd
            dv = e.globalPosition() - p0
            self._set_deco_off(s, kind, ox + dv.x(), oy + dv.y())
            self.place()
            return
        nd = getattr(self, "_nudge", None)
        if nd and (e.buttons() & Qt.MouseButton.LeftButton):
            s, x0, dx0 = nd
            lim = int(s.size * 3)
            v = max(-lim, min(lim, round(dx0 + e.globalPosition().x() - x0)))
            d = self.cfg.get("seat_dx")
            if not isinstance(d, dict):
                d = self.cfg["seat_dx"] = {}
            if v:
                d[s.uid] = v
            else:
                d.pop(s.uid, None)
            self.place()
            return
        if self._press and (e.buttons() & Qt.MouseButton.LeftButton):
            s, start, start_cx = self._press
            d = e.globalPosition() - start
            if not self._dragging and (abs(d.x()) > 6 or abs(d.y()) > 6):
                self._dragging = True
                s.settle()
                QToolTip.hideText()
                self.setCursor(Qt.CursorShape.ClosedHandCursor)
            if self._dragging:
                now = time.monotonic()                  # 던지기 속도 재기 (최근 0.12초)
                self._drag_hist = [h for h in getattr(self, "_drag_hist", []) if now - h[0] < 0.12] + [(now, e.globalPosition())]
                a = self.anchor
                gx, _, gw, _ = a["g"]
                half = self.cfg["size"] / 2
                cx = max(gx + half, min(gx + gw - half, start_cx + d.x()))
                self.cfg["offsets"][a["mode"]] = round(cx - a["ref"] if a["ltr"] else a["ref"] - cx)
                self.place()
            return
        s = self._sprite_at(e.position())
        self._track_pet(s, e.position())
        if s and s is not self.me and not self.has_hover_info(s):     # 날씨 정보가 없는 친구는 이름만
            QToolTip.showText(e.globalPosition().toPoint(),
                              f"{s.name} · {'접속 중' if s.online else '오프라인'} · {self.title_for(self.level_for(int(self.friendship(s.uid)['p'])))} Lv.{self.level_for(int(self.friendship(s.uid)['p']))}"
                              + "".join("\n" + x for x in self.friend_info_lines(s.uid))
                              + ("\n" + self.np_line(s) if self.np_line(s) else ""), self)
        elif s is self.me and not self.has_hover_info(s) and self.np_line(s):   # 내 캐릭터: 노래 제목만
            QToolTip.showText(e.globalPosition().toPoint(), self.np_line(s), self)
        else:
            QToolTip.hideText()
        hr, _ = self.hover_rect()
        if hr is not None and hr.adjusted(-4, -4, 4, 4).contains(e.position()):
            self._set_hover(self._hovering)
        elif s is not None and self.has_hover_info(s):
            self._set_hover(s)
        elif self._hovering is not None and not self._hover_timer.isActive():
            self._hover_timer.start()

    def leaveEvent(self, e):
        if self._hovering is not None:
            self._hover_timer.start()
        super().leaveEvent(e)

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and getattr(self, "_deco_drag", None):
            self._deco_armed = (self._deco_drag[0], time.monotonic())   # 30초 동안 더 옮길 수 있게
            self._deco_drag = None
            self.unsetCursor()
            save_config(self.cfg)
            return
        if e.button() == Qt.MouseButton.LeftButton and getattr(self, "_nudge", None):
            self._nudge = None
            self.unsetCursor()
            save_config(self.cfg)
            return
        if e.button() != Qt.MouseButton.LeftButton or not self._press:
            return
        s = self._press[0]
        self._press = None
        self._hold_tok = None
        if s.motion and s.motion[0] == "charge":
            s.motion = None
        if getattr(self, "_launched", False):        # 발사했으면 평소 누르기 반응은 안 함
            self._launched = False
            return
        if self._dragging:
            self._dragging = False
            self.unsetCursor()
            v = self._throw_velocity()
            if v is not None:                          # 휙 던졌으면: 자리는 그대로 두고 캐릭터만 날아감
                start = self.mapToGlobal(s.image_rect().topLeft().toPoint())
                mode = self.anchor["mode"]
                if self._press_off is None:
                    self.cfg["offsets"].pop(mode, None)
                else:
                    self.cfg["offsets"][mode] = self._press_off
                self.place()
                self.throw(s, start, v, send=True)
            save_config(self.cfg)
            return
        s.release()
        self.spawn_emoji(s)
        if s is self.me:                               # 붙어 있던 쪽지 읽기
            self.read_notes()
        if s is self.me and s.sleeping:               # 밤에 졸고 있으면 깨우기 (10분 동안)
            self._awake_until = time.time() + self.wake_minutes() * 60
            self._preview_sleep_until = 0.0
            self._update_sleep()
        if s is self.me and self.alarm_active():      # 알람이 울리는 중이면 누르면 꺼짐
            self.stop_alarm()
            return
        key = "me" if s is self.me else s.uid        # 우다다 연타하면 어지러워함 (친구 캐릭터도)
        if key:
            now = time.time()
            taps = [t for t in self._taps.get(key, []) if now - t < TAP_WINDOW] + [now]
            if len(taps) >= TAP_COUNT and now - self._dizzy_last.get(key, 0) > 3:
                taps = []
                self._dizzy_last[key] = now
                self.play_dizzy(s=s)
                if self.net and self.net.visible:      # 친구 화면에서도 어지러워함
                    if s is self.me:
                        for uid, fs in self.friends.items():
                            if fs.online:
                                self.net.send_event(uid, "dizzy", self.cfg.get("dizzy_text") or "어지러워…")
                    elif s.online:
                        self.net.send_event(s.uid, "dizzy_you")
            self._taps[key] = taps
        if s is self.me:
            self.sound(self.cfg.get("click_sound"))
        else:
            self.sound(self.friend_sound(s, "poke"))      # 친구 곰람이는 친구가 정한 소리로
        if s is not self.me and self.net and s.uid:
            now = time.time()
            if now - self._last_poke.get(s.uid, 0) > 0.7:
                self._last_poke[s.uid] = now
                self.net.poke(s.uid, self.cfg.get("poke_text") or "콕!")
            if now - self._poke_pts.get(s.uid, 0) > 10:
                self._poke_pts[s.uid] = now
                self.add_friendship(s.uid, 1)
            self._hf_sent[s.uid] = now               # 친구도 몇 초 안에 나를 누르면 하이파이브
            self._try_high_five(s.uid)

    # ---- 메뉴
    def _show_menu(self, s):
        """우클릭: 캐릭터 위로 동그란 버튼 메뉴"""
        ir = s.image_rect()
        foot = QPointF(ir.center().x(), ir.top() if self.flipped else ir.bottom())
        center = self.mapToGlobal(foot.toPoint())
        on = bool(self.net and self.net.visible)
        if s is self.me:
            left = self.focus_left(self.me)
            items = [
                ("⚙️", "설정", lambda: self.open_settings(), True),
                ("💬", "대화", self._chat_pick, bool(self.friends)),
                ("😀", "감정표현", lambda: self._emote_menu(self.me), True),
                ("❓", "오늘의 질문", self._qa_menu, bool(self.net)),
                ("🎁", "선물 기록", self.show_gift_log, True),
                ("⏱️", "사용 시간", self.show_usage, Win32.proc_ok),
                ("🔔" if self.dnd_on() else "🔕", "방해금지 끄기" if self.dnd_on() else "방해금지", self._dnd_menu, True),
                ("🔥", "집중 그만" if left > 0 else "집중 시작", (lambda: self.stop_focus()) if left > 0 else self.start_focus, True),
                ("➕", "더보기", lambda: self._show_list_menu(s), True),
            ]
            title = self.cfg.get("name") or APP_NAME
        else:
            lv = self.level_for(int(self.friendship(s.uid)["p"]))
            items = [
                ("💬", "대화", lambda s=s: self.open_chat(s), True),
                ("📣", "응원하기", lambda s=s: self.cheer(s), on),
                ("🎮", "놀기", lambda s=s: self._play_menu(s), True),
                ("🤚", "토닥토닥", lambda s=s: self.pat(s), on and s.sleeping),
                ("📅", "기념일", lambda s=s: self._show_friend_days(s), True),
                ("📖", "우정 도감", lambda s=s: self.show_dex(s), True),
                ("⚙️", "이 친구 설정", lambda s=s: self.open_settings("friend_each", s.uid), True),
                ("➕", "더보기", lambda s=s: self._show_list_menu(s), True),
            ]
            n = self.together_days(s.uid)
            title = f"{s.name} · {self.title_for(lv)} Lv.{lv}" + (f" · {n}일째" if n > 0 else "")
        self._ring = RingMenu(center, items, title, self.flipped, ir.height(), s.size)
        self._ring.show()
        self._ring.raise_()
        self._ring.activateWindow()

    def _chat_pick(self):
        """대화: 친구가 한 명이면 바로, 여러 명이면 고르기 (안 읽은 친구가 맨 위)"""
        fr = sorted(self.friends.values(), key=lambda x: (-int(self.cfg["unread"].get(x.uid, 0) or 0), x.name))
        if len(fr) == 1:
            self.open_chat(fr[0])
            return
        m = QMenu(self)
        for f in fr:
            n = int(self.cfg["unread"].get(f.uid, 0) or 0)
            m.addAction(f"{f.name}" + (f"  ({n})" if n else "")).triggered.connect(lambda *_, f=f: self.open_chat(f))
        m.exec(QCursor.pos())

    def _poke_from_menu(self, s):
        if self.net and s.uid:
            self.net.poke(s.uid, self.cfg.get("poke_text") or "콕!")
            s.boing()

    def _show_list_menu(self, s):
        m = QMenu(self)
        if s is self.me:
            m.addAction("설정…").triggered.connect(lambda *_: self.open_settings())
            if self.net:
                code = self.cfg.get("code") or "(연결 중)"
                m.addAction(f"내 친구 코드 복사: {code}").triggered.connect(lambda *_: self._copy_code())
                m.addAction("상태 메시지…").triggered.connect(lambda *_: self._edit_status())
            left = self.focus_left(self.me)
            if left > 0:
                m.addAction(f"집중 그만 (남은 {left // 60}분)").triggered.connect(lambda *_: self.stop_focus())
            else:
                m.addAction(f"집중 시작 ({int(self.cfg.get('focus_minutes', 25))}분) 🔥").triggered.connect(lambda *_: self.start_focus())
            self._add_deco_actions(m, s)
            if self.friends:
                m.addSeparator()
                self._add_seat_actions(m, s)
            m.addSeparator()
            m.addAction(f"{APP_NAME} 종료").triggered.connect(lambda *_: self._quit())
        else:
            t = m.addAction(f"{s.name} ({'접속 중' if s.online else '오프라인'})")
            t.setEnabled(False)
            t2 = m.addAction(self.friendship_text(s.uid))
            t2.setEnabled(False)
            m.addSeparator()
            m.addAction("대화하기…").triggered.connect(lambda *_, s=s: self.open_chat(s))
            a = m.addAction("응원하기 📣")
            a.triggered.connect(lambda *_, s=s: self.cheer(s))
            a.setEnabled(bool(self.net and self.net.visible))
            m.addAction("이 친구 설정…").triggered.connect(lambda *_, s=s: self.open_settings("friends", s.uid))
            m.addSeparator()
            self._add_deco_actions(m, s)
            self._add_seat_actions(m, s)
        m.exec(QCursor.pos())

    def _edit_status(self):
        text, ok = QInputDialog.getText(self, APP_NAME, f"상태 메시지 (최대 {STATUS_MAX}자, 비우면 지움)\n친구들에게도 보여요",
                                        QLineEdit.EchoMode.Normal, self.cfg.get("status") or "")
        if ok:
            self.set_status(text)

    def set_status(self, text):
        text = " ".join(str(text or "").split())[:STATUS_MAX]
        if text == (self.cfg.get("status") or ""):
            return
        self.cfg["status"] = text
        save_config(self.cfg)
        self.me.status = text
        if self.net:
            self.net.set_status(text)
        self.place()

    def _copy_code(self):
        code = self.cfg.get("code")
        if code:
            QApplication.clipboard().setText(code)
            self.me.set_bubble("친구 코드 복사했어요!", 2000)

    def _add_friend_dialog(self):
        code, ok = QInputDialog.getText(self, APP_NAME, "친구 코드를 입력하세요", QLineEdit.EchoMode.Normal, "")
        if ok and code.strip():
            self.net.add_friend(code)

    def _rename(self):
        name, ok = QInputDialog.getText(self, APP_NAME, "친구들에게 보일 이름", QLineEdit.EchoMode.Normal,
                                        self.cfg.get("name", ""))
        name = name.strip()[:20]
        if ok and name:
            self.cfg["name"] = name
            save_config(self.cfg)
            self.net.set_name(name)

    # ---- 업데이트
    def _auto_check_update(self):
        if self.cfg.get("auto_update", True):
            self.updater.check()

    def _on_update_found(self, ver, url, notes, page):
        """새 버전이 있으면 말없이 받아 둠. 켠 직후면 바로 바꾸고, 쓰는 중이면 다음에 켤 때 바뀜
        ('지금 확인'을 눌렀을 때만 말풍선으로 알려주고 바로 바꿈)"""
        manual = getattr(self.updater, "last_manual", False)
        if not Updater.can_replace_self():
            if manual:
                self.me.set_bubble(f"새 버전 {ver}이(가) 있어요", 3500)
            return
        if not Updater.folder_writable():            # 덮어쓸 수 없는 폴더면 이유를 알려주고 받지 않음
            if manual or not getattr(self, "_told_folder", False):
                self._told_folder = True
                self.me.set_bubble(f"{UPDATE_FAIL} 곰람이 폴더에 파일을 쓸 수 없어요.\n"
                                   "곰람이를 바탕화면·문서 같은 폴더로 옮겨 주세요\n(누르면 다운로드 페이지 열기)", 20000)
            return
        if manual:
            self._update_now = True
            self.me.set_bubble(f"새 버전 {ver} 받는 중… 곧 다시 켜져요", 0)
        self._found_ver = ver
        if ver in self._declined:                   # 이미 받는 중이거나 받아 둠
            if manual and self._update_path:
                self._apply_update_when_idle()
            return
        self._declined.add(ver)                     # 같은 버전을 두 번 받지 않게
        self.updater.download(url)

    def _on_update_failed(self, msg):
        self._declined.clear()                      # 다음 확인 때 다시 받기
        self._update_fails = getattr(self, "_update_fails", 0) + 1
        QTimer.singleShot(3 * 60 * 1000, self._auto_check_update)   # 3분 뒤 한 번 더
        why = ("곰람이 폴더에 파일을 쓸 수 없어요.\n곰람이를 바탕화면·문서 같은 폴더로 옮겨 주세요"
               if "쓸 수 없음" in msg else "인터넷이 불안정하거나 백신 프로그램이 막았을 수 있어요")
        if getattr(self, "_update_now", False) or self._update_fails == 3:   # 직접 확인했거나 세 번째 실패면 알려줌
            self._update_now = False
            self.me.set_bubble(f"{UPDATE_FAIL} {why}\n(누르면 다운로드 페이지 열기)", 15000)

    def _on_update_downloaded(self, path):
        self._update_path = path
        ver = getattr(self, "_found_ver", "")
        if ver:                                      # 다음에 켤 때 바로 바꾸도록 적어 둠
            self.cfg["pending_update"] = ver
            save_config(self.cfg)
        if getattr(self, "_update_now", False) or time.monotonic() - self._started_at < 300:
            self.me.set_bubble(f"새 버전 {ver}(으)로 바꾸는 중… 곧 다시 켜져요", 0)
            self._apply_update_when_idle()           # '지금 확인'을 눌렀거나 막 켠 참이면 바로 바꿈
        else:                                        # 쓰는 중이면 알려만 주고 다음에 켤 때 바뀜
            self.me.set_bubble(f"{UPDATE_READY} {ver} 준비됐어요!\n다시 켜면 바뀌어요 (누르면 지금 바로)", 20000, queue=True)

    def _apply_update_when_idle(self):
        """대화창·설정 창을 쓰는 중이면 닫을 때까지 기다렸다가 바꿈"""
        if not self._update_path:
            return
        # 알람이 울리는 중이거나 대화창에 쓰던 글이 있을 때만 기다림 (창이 열려 있어도 바꿈)
        busy = self.alarm_active() or self._dragging or \
            any(w.isVisible() and w.input.text().strip() for w in self.chats.values())
        if getattr(self, "_update_now", False):     # '지금 확인'을 눌렀으면 바로 바꿈
            busy = False
        if not busy and self.settings_win is not None and self.settings_win.isVisible():
            self.settings_win.apply()                # 설정 창이 열려 있으면 저장하고 바꿈
        if busy:
            QTimer.singleShot(60000, self._apply_update_when_idle)
            return
        path, self._update_path = self._update_path, None
        ver = self.cfg.pop("pending_update", None)
        save_config(self.cfg)
        lk = APP_LOCK.get("lk")
        try:
            if lk is not None:
                lk.unlock()                          # 새 곰람이가 기다리지 않고 바로 시작하게
            Updater.replace_and_restart(path)
        except Exception as e:
            if lk is not None:
                lk.tryLock(0)
            log(f"업데이트 적용 실패: {e}")
            if ver:                                  # 다음에 켤 때 한 번 더 해 봄
                self.cfg["pending_update"] = ver
                save_config(self.cfg)
            self.me.set_bubble(f"{UPDATE_FAIL} 프로그램을 바꾸지 못했어요.\n"
                               "백신 프로그램이 막았을 수 있어요. 다음에 켤 때 다시 해 볼게요\n(누르면 다운로드 페이지 열기)", 15000)
            return
        self.hide()
        self._wait_new_instance(time.monotonic())

    def _wait_new_instance(self, t0):
        """새 곰람이가 켜진 걸 확인한 뒤에 꺼짐. 40초 안에 안 켜지면 지금 곰람이가 그대로 남음 (캐릭터가 사라지지 않게)"""
        probe = QLockFile(LOCK_PATH)
        probe.setStaleLockTime(0)
        if not probe.tryLock(0):                     # 새 곰람이가 잠금을 잡았음 = 켜졌음
            self._quit()
            return
        if time.monotonic() - t0 < 40:
            probe.unlock()
            QTimer.singleShot(1000, lambda: self._wait_new_instance(t0))
            return
        APP_LOCK["lk"] = probe                       # 계속 실행
        log("업데이트 후 새 곰람이가 켜지지 않아서 지금 곰람이를 계속 씀")
        self.show()
        self.relayout()
        self.me.set_bubble(f"{UPDATE_FAIL} 새 버전이 켜지지 않았어요.\n다음에 곰람이를 켤 때 새 버전으로 켜져요", 12000)

    # ---- 설정 창
    def open_settings(self, tab=None, uid=None):
        if self.settings_win is None:
            self.settings_win = SettingsWindow(self)
        w = self.settings_win
        w.reload()
        if tab:
            w.select(tab, uid)
        w.show()
        w.raise_()
        w.activateWindow()

    # ---- 대화
    def open_chat(self, s):
        if self.cfg["unread"].pop(s.uid, None):          # 읽음 처리
            save_config(self.cfg)
            self.place()
        w = self.chats.get(s.uid)
        if w is None:
            w = ChatWindow(self, s.uid)
            self.chats[s.uid] = w
        w.refresh()
        w.show()
        w.raise_()
        w.activateWindow()

    def send_message(self, uid, text, img_data=None, img_b64=None, sticker=False):
        text = (text or "").strip()[:MSG_MAX]
        if (not text and not img_b64) or not self.net:
            return
        name = None
        if img_b64:
            try:
                name = save_chat_image(img_data)
            except OSError as e:
                log(f"그림 저장 실패: {e}")
                self.me.set_bubble("그림을 보내지 못했어요", 2500)
                return
        self.net.message(uid, text, img_b64, sticker)
        self.add_friendship(uid, 1)
        append_history(uid, True, text, name, sticker)
        secs = int(self.fpref(uid)["msg_time"])
        shown = text or ("(이모티콘)" if sticker else "(사진)")
        self.me.set_bubble(shown, secs * 1000)   # 내가 보낸 말도 내 곰람이 위에
        self._my_bubble_text, self._my_bubble_uid = shown, uid
        if uid in self.chats:
            self.chats[uid].refresh()

    def quick_reply(self, s):
        text, ok = QInputDialog.getText(None, APP_NAME, f"{s.name}에게 답장 ({MSG_MAX}자까지)")
        text = (text or "").strip()[:MSG_MAX]
        if ok and text:
            self.send_message(s.uid, text)

    def friend_name(self, uid):
        s = self.friends.get(uid)
        return s.name if s else "친구"

    def _edit_msg_time(self, s):
        cur = int(self.fpref(s.uid)["msg_time"])
        v, ok = QInputDialog.getInt(self, APP_NAME, f"{s.name}님 메시지를 몇 초 동안 띄울까요?\n(0을 넣으면 누를 때까지)",
                                    cur, 0, 3600, 1)
        if ok:
            self.set_fpref(s.uid, "msg_time", int(v))

    def _set_show_online(self, checked):
        self.cfg["show_online"] = bool(checked)
        save_config(self.cfg)
        if self.net:
            self.net.set_visible(bool(checked))
        self.me.set_bubble("친구에게 접속 중으로 보여요" if checked else "친구에게 오프라인으로 보여요", 2500)

    def _remove_friend(self, s):
        r = QMessageBox.question(self, APP_NAME, f"{s.name}님을 친구에서 삭제할까요?")
        if r == QMessageBox.StandardButton.Yes and self.net:
            self.net.remove_friend(s.uid)
            self.friends.pop(s.uid, None)
            s.deleteLater()
            self.place()

    def _change_image(self):
        path, _ = QFileDialog.getOpenFileName(self, "캐릭터 이미지 선택", os.path.expanduser("~"),
                                              "이미지 (*.png *.jpg *.jpeg *.gif *.bmp *.webp)")
        if not path:
            return
        try:
            with open(path, "rb") as f:
                data = f.read()
        except OSError:
            data = b""
        os.makedirs(ASSET_DIR, exist_ok=True)
        if is_animated_gif(data):                 # 움직이는 GIF는 그대로 복사
            dest = os.path.join(ASSET_DIR, "my_character.gif")
            with open(dest, "wb") as f:
                f.write(data)
            self.cfg["image"] = "assets/my_character.gif"
            if len(data) > GIF_SHARE_LIMIT and self.net:
                self.me.set_bubble("GIF가 커서 친구에게는 멈춘 그림으로 보여요", 3500)
        else:
            pm = QPixmap(path)
            if pm.isNull():
                QMessageBox.warning(self, APP_NAME, "이미지를 열 수 없어요.")
                return
            if max(pm.width(), pm.height()) > 512:
                pm = pm.scaled(512, 512, Qt.AspectRatioMode.KeepAspectRatio,
                               Qt.TransformationMode.SmoothTransformation)
            pm.save(os.path.join(ASSET_DIR, "my_character.png"), "PNG")
            self.cfg["image"] = "assets/my_character.png"
        save_config(self.cfg)
        self.load_my_image()
        self.relayout()
        if self.net:
            self.net.set_image(*self.my_image_payload())

    def _reset_image(self):
        self.cfg["image"] = ""
        save_config(self.cfg)
        self.load_my_image()
        self.relayout()
        if self.net:
            self.net.set_image("", "")

    def _set_size(self, v):
        self.cfg["size"] = v
        save_config(self.cfg)
        self.relayout()

    def _set_screen(self, name):
        self.cfg["screen"] = "" if name == QGuiApplication.primaryScreen().name() else name
        save_config(self.cfg)
        self.relayout()

    def _reset_position(self):
        if self.anchor:
            self.cfg["offsets"].pop(self.anchor["mode"], None)
            save_config(self.cfg)
            self.place()

    def _toggle_autostart(self, checked):
        self.cfg["autostart"] = bool(checked)
        save_config(self.cfg)
        if not set_autostart(bool(checked)):
            QMessageBox.warning(self, APP_NAME, "자동 실행 설정에 실패했어요. gomrami.log를 확인하세요.")

    def _choose_sound(self, key, base):
        path, _ = QFileDialog.getOpenFileName(self, "소리 파일 선택", os.path.expanduser("~"),
                                              "소리 파일 (" + " ".join("*" + e for e in SOUND_EXTS) + ")")
        if not path:
            return
        ext = os.path.splitext(path)[1].lower()
        if ext not in SOUND_EXTS:
            QMessageBox.warning(self, APP_NAME, "wav, mp3, ogg, m4a, flac 파일만 쓸 수 있어요.")
            return
        os.makedirs(ASSET_DIR, exist_ok=True)
        name = f"{base}_{int(time.time())}{ext}"      # 재생 중인 파일과 겹치지 않게 새 이름으로
        try:
            shutil.copyfile(path, os.path.join(ASSET_DIR, name))
        except OSError as e:
            QMessageBox.warning(self, APP_NAME, f"소리 파일을 복사하지 못했어요.\n{e}")
            return
        old = resolve_path(self.cfg.get(key))
        self.cfg[key] = f"assets/{name}"
        save_config(self.cfg)
        if old and os.path.basename(old).startswith(base + "_"):
            try:
                os.remove(old)
            except OSError:
                pass
        preload_sound(self.cfg[key])
        QTimer.singleShot(300, lambda: self.sound(self.cfg[key]))      # 미리 듣기
        msg = {"chime_sound": "알람음을 바꿨어요!", "click_sound": "내 곰람이 소리를 바꿨어요!",
               "friend_click_sound": "내 콕 소리를 바꿨어요!", "send_msg_sound": "내 메시지 소리를 바꿨어요!",
               "message_sound": "받은 메시지 기본 소리를 바꿨어요!"}[key]
        if key in ("click_sound", "send_msg_sound"):
            if os.path.getsize(resolve_path(self.cfg[key])) > SOUND_SHARE_LIMIT:
                msg += "\n(200KB가 넘어서 친구에게는 전달되지 않아요)"
            if self.net:
                self.net.set_sounds(*self.my_sounds_payload())
        self.me.set_bubble(msg, 3500)

    def _set_friend_sound_mode(self, s, mode):
        self.set_fpref(s.uid, "sound_mode", mode)
        p = self.friend_sound(s, "poke")
        if p:
            self.sound(p)          # 미리 듣기

    def _choose_friend_sound(self, s):
        path, _ = QFileDialog.getOpenFileName(self, f"{s.name} 알림음 선택", os.path.expanduser("~"),
                                              "소리 파일 (" + " ".join("*" + e for e in SOUND_EXTS) + ")")
        if not path:
            return
        ext = os.path.splitext(path)[1].lower()
        if ext not in SOUND_EXTS:
            QMessageBox.warning(self, APP_NAME, "wav, mp3, ogg, m4a, flac 파일만 쓸 수 있어요.")
            return
        os.makedirs(ASSET_DIR, exist_ok=True)
        name = f"custom_f_{s.uid[:12]}_{int(time.time())}{ext}"
        try:
            shutil.copyfile(path, os.path.join(ASSET_DIR, name))
        except OSError as e:
            QMessageBox.warning(self, APP_NAME, f"소리 파일을 복사하지 못했어요.\n{e}")
            return
        old = resolve_path(self.fpref(s.uid).get("custom_sound"))
        self.set_fpref(s.uid, "custom_sound", f"assets/{name}")
        self.set_fpref(s.uid, "sound_mode", "custom")
        if old and os.path.basename(old).startswith("custom_f_"):
            try:
                os.remove(old)
            except OSError:
                pass
        preload_sound(f"assets/{name}")
        QTimer.singleShot(300, lambda: self.sound(f"assets/{name}"))
        s.set_bubble("알림음을 바꿨어요!", 2500)

    def friend_sound(self, s, kind):
        """이 친구에게서 콕(poke)·메시지(msg)가 왔을 때 낼 소리"""
        pref = self.fpref(s.uid)
        if pref["sound_mode"] == "custom":
            p = resolve_path(pref.get("custom_sound"))
            if p and os.path.exists(p):
                return p
        if pref["sound_mode"] in ("friend", "custom"):
            p = (getattr(s, "sounds", None) or {}).get(kind)
            if p and os.path.exists(p):
                return p
        if kind == "msg":
            return self.cfg.get("message_sound") or self.cfg.get("click_sound")
        return self.cfg.get("click_sound")

    def _reset_sounds(self):
        self.stop_alarm()
        for key, name in (("chime_sound", "cuckoo.wav"), ("click_sound", "boing.wav")):
            old = resolve_path(self.cfg.get(key))
            self.cfg[key] = DEFAULT_CONFIG[key]
            src, dest = bundled_path(name), os.path.join(ASSET_DIR, name)
            try:
                if src:
                    shutil.copyfile(src, dest)
            except OSError as e:
                log(f"기본 소리 되돌리기 실패({name}): {e}")
            if old and os.path.basename(old).startswith(("custom_chime_", "custom_click_")):
                try:
                    os.remove(old)
                except OSError:
                    pass
        for key, prefix in (("message_sound", "custom_msg_"), ("friend_click_sound", "custom_fclick_"),
                            ("send_msg_sound", "custom_smsg_")):
            old = resolve_path(self.cfg.get(key))
            self.cfg[key] = ""
            if old and os.path.basename(old).startswith(prefix):
                try:
                    os.remove(old)
                except OSError:
                    pass
        ensure_default_sounds()
        save_config(self.cfg)
        if self.net:
            self.net.set_sounds(*self.my_sounds_payload())
        self.me.set_bubble("기본 소리로 되돌렸어요!", 2500)

    def _set_friend_size(self, s, v):
        self.set_fpref(s.uid, "size", v)
        self.relayout()

    def _set_chime_count(self, v):
        self.cfg["chime_count"] = v
        save_config(self.cfg)

    def _set_volume(self, v):
        self.cfg["volume"] = v
        save_config(self.cfg)
        self.sound(self.cfg.get("click_sound"))       # 바뀐 음량 미리 듣기

    # ---- 키보드 칠 때 도잉도잉
    def _on_key(self):
        v = float(self.cfg.get("type_bounce", 0.0))
        if v > 0 and not self._fs_hidden and not self._dragging and not self._press:
            self.me.bop(v)
        if v > 0 and self.cfg.get("share_typing", True) and self.net and self.net.visible and self.me.online:
            self._kb_count += 1                       # 2초마다 친 횟수만 묶어서 친구에게
            if not self._kb_timer.isActive():
                self._kb_timer.start()

    def _flush_keys(self):
        n, self._kb_count = self._kb_count, 0
        v = float(self.cfg.get("type_bounce", 0.0))
        if n <= 0 or v <= 0 or not self.cfg.get("share_typing", True) or not self.net \
                or not self.net.visible or not self.me.online:          # 오프라인이면 무조건 안 보냄
            return
        fuids = [u for u, fs in self.friends.items() if fs.online]
        if fuids:
            self.net.send_keys(fuids, n, v)

    def _friend_typing(self, uid, n, kv):
        """친구가 키보드 친 만큼 친구 곰람이가 뵤잉뵤잉"""
        s = self.friends.get(uid)
        if s is None or self._fs_hidden:
            return
        v = float(kv) if isinstance(kv, (int, float)) and not isinstance(kv, bool) else 0.14
        v = max(0.03, min(0.35, v))
        n = max(1, min(n, 14))
        for i in range(n):
            QTimer.singleShot(int(i * 1900 / n), lambda u=uid, s=s: s.bop(v) if self.friends.get(u) is s else None)

    def _apply_type_bounce(self):
        if float(self.cfg.get("type_bounce", 0.0)) > 0:
            self.keyhook.start()
        else:
            self.keyhook.stop()

    def _set_type_bounce(self, v):
        self.cfg["type_bounce"] = v
        save_config(self.cfg)
        self._apply_type_bounce()
        if v > 0:
            self.me.bop(v)          # 미리보기

    def _quit(self):
        self._unregister_hotkeys()
        save_usage(self.usage)
        for w in list(self.doodles.values()):
            w.close()
        if self._hide:
            self._seek_end(self._hide["w"], False)
        if self._my_hide:
            if self.net and self._my_hide["s"].uid:
                self.net.send_event(self._my_hide["s"].uid, "hide_cancel")
            self._my_hide_end(None)
        if self.settings_win is not None and self.settings_win.isVisible():
            self.settings_win.close()          # 닫으면서 저장
        for w in list(self.chats.values()):
            w.close()
        self.keyhook.stop()
        self.clock_timer.stop()
        self.chime_timer.stop()
        self.hide()
        if self.net:
            self.net.go_offline()
        QApplication.quit()

    # ---- 정각 알림
    def _check_hour(self):
        self._event_tick()
        self._update_sleep()
        self._refresh_my_online()
        self._tick_focus()
        self._together_tick += 1
        if self._together_tick >= 60:                 # 1분마다: 생일 확인, 같이 켜 둔 친구 우정 +1
            self._together_tick = 0
            self._check_birthdays()
            self._check_anniversaries()
            self._maybe_walk()
            self._check_dnd()
            self._send_scheduled()
            if time.monotonic() - self._started_at > 90:
                self._ask_question()
            if self.me.online and self.net:
                for uid, fs in list(self.friends.items()):
                    if fs.online:
                        self._mark_together(uid)
                        self.friendship(uid)["seen"] = time.time()     # 마지막으로 본 때 (오랜만 인사용)
            self._heart_min = getattr(self, "_heart_min", 0) + 1
            if self._heart_min >= 10:                    # 10분마다 친한 친구와 하트
                self._heart_min = 0
                save_config(self.cfg)
                self._friendship_hearts()
            if self.me.online and self.net:
                for uid, fs in list(self.friends.items()):
                    if fs.online:
                        self.add_friendship(uid, 1, save=False)
                save_config(self.cfg)
        now = datetime.datetime.now()
        key = (now.date(), now.hour)
        if now.minute == 0 and key != self._last_chime:
            self._last_chime = key
            self.chime(now.hour)

    def chime(self, hour):
        cnt = int(self.cfg.get("chime_count", 0))
        n = (hour % 12 or 12) if cnt == 0 else max(0, cnt)
        # 긴 알람음은 끝까지 울린 뒤 다음 번이 울리도록 간격을 늘림
        interval = max(900, sound_duration_ms(self.cfg.get("chime_sound")) + 200)
        self.chime_timer.setInterval(interval)
        text = self.chime_text(hour)
        self._chime_bubble = text
        self.me.set_bubble(text, max(5000, n * interval + 1500))
        self._chime_left = n
        self._alarm_until = time.time() + n * interval / 1000
        if n:
            self._chime_step()
            self.chime_timer.start()

    def alarm_active(self):
        return self.chime_timer.isActive() or time.time() < self._alarm_until

    def stop_alarm(self):
        """정각 알람을 끔 (울리는 소리, 남은 횟수, 시간 말풍선)"""
        self.chime_timer.stop()
        self._chime_left = 0
        self._alarm_until = 0.0
        stop_sound(self.cfg.get("chime_sound"))
        if self.me.bubble_text and self.me.bubble_text == self._chime_bubble:
            self.me.bubble_timer.stop()
            self.me.clear_bubble()

    def chime_text(self, hour):
        fmt = str(self.cfg.get("chime_text") or DEFAULT_CONFIG["chime_text"])
        return nl(fmt.replace("{오전오후}", "오전" if hour < 12 else "오후")
                  .replace("{24시}", str(hour))
                  .replace("{시}", str(hour % 12 or 12)))

    def _edit_chime_text(self):
        text, ok = QInputDialog.getText(
            self, APP_NAME,
            "정각 알림 말투를 입력하세요\n"
            "{오전오후} → 오전·오후,  {시} → 1~12,  {24시} → 0~23,  / → 줄바꿈\n"
            "예) {오전오후} {시}시다곰!  또는  벌써 {24시}시야~",
            QLineEdit.EchoMode.Normal, self.cfg.get("chime_text", DEFAULT_CONFIG["chime_text"]))
        text = text.strip()[:60]
        if ok and text:
            self.cfg["chime_text"] = text
            save_config(self.cfg)
            self.me.set_bubble(self.chime_text(datetime.datetime.now().hour), 3000)   # 미리보기

    def _edit_poke_text(self):
        text, ok = QInputDialog.getText(
            self, APP_NAME, "친구를 콕 찌를 때 친구 화면에 뜰 문구 (20자까지)\n예) 툭!  /  일해라!  /  뭐해?",
            QLineEdit.EchoMode.Normal, self.cfg.get("poke_text") or "콕!")
        text = text.strip()[:20]
        if ok and text:
            self.cfg["poke_text"] = text
            save_config(self.cfg)
            self.me.set_bubble(text, 2500)      # 미리보기

    def _chime_step(self):
        if self._chime_left <= 0:
            self.chime_timer.stop()
            return
        self._chime_left -= 1
        self.sound(self.cfg.get("chime_sound"))

    # ---- 친구 서버
    def _start_net(self):
        if not self.cfg.get("name"):
            name, ok = QInputDialog.getText(self, APP_NAME, "친구들에게 보일 이름을 정해주세요",
                                            QLineEdit.EchoMode.Normal, "")
            self.cfg["name"] = (name.strip() if ok else "")[:20] or "익명"
            save_config(self.cfg)
        b64, ver = self.my_image_payload()
        self.net.visible = bool(self.cfg.get("show_online", True))
        sounds, sver = self.my_sounds_payload()
        self.net.start(self.cfg["name"], self.cfg.get("code", ""), b64, ver, sounds, sver)
        for interval, fn in ((20000, self.net.tick_inbox), (60000, self.net.tick_friends),
                             (60000, self.net.heartbeat)):
            t = QTimer(self)
            t.timeout.connect(fn)
            t.start(interval)

    def _on_net_event(self, name, args):
        if name == "np_local":
            self._on_np(args[0])
            return
        if name == "watch":
            tag, ev, path, data = args
            if tag.startswith("doodle:"):
                w = self.doodles.get(tag[7:])
                if w is not None:
                    w.on_remote(ev, path, data)
            return
        if name == "doodle_mine":
            w = self.doodles.get(args[0])
            if w is not None:
                w.load_mine(args[1])
            return
        if name == "auth":
            uid, rt = args
            self.cfg["uid"], self.cfg["refresh_token"] = uid, rt
            save_config(self.cfg)
        elif name == "ready":
            _, code = args
            if self.cfg.get("code") != code:
                self.cfg["code"] = code
                save_config(self.cfg)
            self.net.set_emoji(self.cfg.get("click_emoji", ""))
            self.net.set_status(self.cfg.get("status") or "")
            self.net.set_bday(self.cfg.get("birthday") or "")
            self.net.set_focus(self._focus_end or None)
            self._wx_sent = "unset"
            self.share_wx()
            self._sleep_sent = None
            self._update_sleep()
            self.net.set_texts(self.cfg.get("greet_text") or "왔다!", self.cfg.get("hifive_text") or "하이파이브!",
                               self.cfg.get("pet_text") or PET_DEFAULT[self.cfg.get("pet_mood", "love")],
                               self.cfg.get("pet_mood", "love"), self.cfg.get("dizzy_text") or "어지러워…")
            self.share_lines()
            self.net.set_fur(self.my_fur())
            self.net.set_stickers(self.my_stickers_payload())
            self.net.set_avatar(self.my_avatar_b64())
        elif name == "friends":
            self._apply_friends(args[0])
        elif name == "weather":
            self._on_weather(*args)
        elif name == "inbox":
            self._handle_inbox(args[0])
        elif name == "add_result":
            ok, msg = args
            self.me.set_bubble("친구 추가 완료!" if ok else msg, 3000)
        elif name == "error":
            where, msg = args
            log(f"서버 오류({where}): {msg}")
            if where == "add_friend":
                self.me.set_bubble("친구 추가 실패 (gomrami.log 확인)", 3500)
            elif where == "start" and not self._error_shown:
                self._error_shown = True
                self.me.set_bubble("친구 서버 연결 실패\n(gomrami.log 확인)", 5000)

    def _apply_friends(self, data):
        sizes_changed = False
        for uid, info in data.items():
            s = self.friends.get(uid)
            if not s:
                s = Sprite(self, self.default_pm, self.cfg["size"], uid=uid)
                self.friends[uid] = s
                sizes_changed = True
            s.name = info["name"]
            if info["online"] and not s.online and uid not in self._pending_hello:
                self.greet(s)                    # 꺼져 있던 친구가 켬 (알림을 놓쳤을 때)
            s.online = info["online"]
            s.status = info.get("status") or ""
            s.np = info.get("np") or ""
            s.wx = info.get("wx")
            s.bday = info.get("bday") or ""
            s.focus_end = info.get("focus") or 0
            if bool(info.get("sleep")) != s.sleeping:       # 친구가 조는 중이면 내 화면에서도 꾸벅꾸벅
                s.sleeping = bool(info.get("sleep"))
                self.update_mask()
            s.greet_text = info.get("greet") or ""
            s.hifive_text = info.get("hifive") or ""
            s.pet_text = info.get("pet") or ""
            s.pet_mood = info.get("petm") or "love"
            s.dizzy_text = info.get("dizzy") or ""
            s.qa = info.get("qa")
            s.lines = info.get("lines") or {}
            self._show_friend_answer(s)
            s.sounds = info.get("sounds") or {}
            s.click_emoji = info.get("emoji")
            s.fur = info.get("fur")
            av = info.get("avatar") or ""
            if av != getattr(s, "avatar", ""):
                s.avatar = av
                w = self.chats.get(uid)
                if w is not None:
                    w.refresh()
            st = list(info.get("stickers") or [])
            if st != getattr(s, "stickers", []):
                s.stickers = st
                w = self.chats.get(uid)
                if w is not None:
                    w._fill_stickers()
            if s.image_ver != info["image_ver"]:
                s.image_ver = info["image_ver"]
                raw = b""
                if info.get("image_b64"):
                    try:
                        raw = base64.b64decode(info["image_b64"])
                    except Exception:
                        raw = b""
                done = False
                if raw.startswith(b"GIF8"):
                    done = s.set_movie(raw)
                if not done:
                    pm = QPixmap()
                    if not raw or not pm.loadFromData(raw):
                        pm = self.default_pm
                    s.set_pixmap(pm)
        for uid in list(self.friends):
            if uid not in data:
                if self._hovering is self.friends[uid]:
                    self._hovering = None
                self.friends.pop(uid).deleteLater()
                sizes_changed = True
        if sizes_changed:
            self.relayout()
        else:
            self.place()
        for uid in list(self._pending_hello):
            if uid in self.friends:
                self._pending_hello.discard(uid)
                self.friends[uid].set_bubble("친구가 되었어요!", 4000, queue=True)

    def _fresh(self, m, limit_ms):
        """서버 시각 기준으로 방금 보낸 메시지인지 (꺼져 있는 동안 쌓인 건 제외)"""
        ts = m.get("ts")
        if not isinstance(ts, (int, float)) or not self.net:
            return False
        return self.net._now_server_ms() - ts < limit_ms

    def _handle_inbox(self, msgs):
        hf = []
        pokes = {}
        unread_changed = False
        poke_texts = {}
        ring = None                  # 울릴 알림음 (소리를 켜 둔 친구가 하나라도 있으면)
        for m in msgs:
            t, f = m.get("type"), m.get("from")
            if t == "friend":
                self._pending_hello.add(f)
                self.net.accept_friend(f)
            elif t == "unfriend":
                self.net.remove_friend(f, notify=False)
            elif f in self.friends:
                s = self.friends[f]
                pref = self.fpref(f)
                if t == "poke":
                    if self._fresh(m, HIFIVE_WINDOW * 1000 + 3000):
                        self._hf_recv[f] = time.time()
                        hf.append(f)
                    pokes[f] = pokes.get(f, 0) + 1
                    if time.time() - self._poke_pts.get("r" + f, 0) > 10:      # 받은 콕도 우정 +1 (10초에 한 번)
                        self._poke_pts["r" + f] = time.time()
                        self.add_friendship(f, 1)
                    poke_texts[f] = str(m.get("text") or "콕!")[:20]
                    if pref["sound"] and ring is None:
                        ring = self.friend_sound(s, "poke")
                elif t == "msg":
                    self.add_friendship(f, 1)
                    text = str(m.get("text") or "")[:MSG_MAX]
                    stk = bool(m.get("stk"))
                    img_name = None
                    b64 = m.get("img")
                    if isinstance(b64, str) and 0 < len(b64) <= IMG_B64_MAX + 4000:
                        try:
                            data = base64.b64decode(b64, validate=True)
                            if not QImage.fromData(data).isNull():
                                img_name = save_chat_image(data)
                        except Exception as e:
                            log(f"받은 그림 처리 실패: {e}")
                    if not text and not img_name:
                        continue
                    append_history(f, False, text, img_name, stk)
                    if f in self.chats and self.chats[f].isVisible():
                        self.chats[f].refresh()
                    else:                                # 대화창이 닫혀 있으면 안 읽은 메시지로
                        self.cfg["unread"][f] = int(self.cfg["unread"].get(f, 0)) + 1
                        self.cfg["last_unread"] = f
                        save_config(self.cfg)
                        unread_changed = True
                    if self.dnd_on():                      # 방해금지: 말풍선·소리 없이 쌓아 둠
                        self.cfg["dnd_missed"] = int(self.cfg.get("dnd_missed", 0) or 0) + 1
                        save_config(self.cfg)
                        continue
                    s.boing()
                    s.set_bubble(text or ("(이모티콘)" if stk else "(사진)"), int(pref["msg_time"]) * 1000, queue=True)
                    if pref["sound"]:
                        ring = self.friend_sound(s, "msg")
                elif t == "hello":
                    if not s.online and self._fresh(m, GREET_FRESH_MS):
                        self.greet(s)
                    s.online = True
                    self.update()
                    kb = m.get("kb")
                    ev = m.get("ev")
                    if isinstance(kb, (int, float)) and not isinstance(kb, bool):   # 친구가 키보드 치는 중
                        if self._fresh(m, 6000):
                            self._friend_typing(f, int(kb), m.get("kv"))
                    elif ev == "pet":                                  # 친구가 내 곰람이를 쓰다듬음
                        if self._fresh(m, 15000):
                            self.pet(self.me, remote_name=s.name)
                            self.stat(f, "pet_in")
                            self.add_friendship(f, 2)
                    elif ev == "launch":                               # 친구 캐릭터가 슝 발사
                        if self._fresh(m, 15000):
                            self.launch(s)
                    elif ev == "throw":                                # 친구가 자기 캐릭터를 던짐
                        if self._fresh(m, 15000):
                            self._throw_from_text(s, m.get("text"))
                    elif ev == "throw_you":                            # 친구가 내 캐릭터를 던짐
                        if self._fresh(m, 15000):
                            self._throw_from_text(self.me, m.get("text"))
                    elif ev == "launch_you":                           # 친구가 내 캐릭터를 꾹 눌러 발사
                        if self._fresh(m, 15000):
                            self.launch(self.me)
                    elif ev == "dizzy":                                # 친구가 자기 캐릭터를 우다다 연타
                        if self._fresh(m, 15000):
                            self.play_dizzy(str(m.get("text") or "")[:30] or None, s)
                    elif ev == "dizzy_you":                            # 친구가 내 캐릭터를 우다다 연타
                        if self._fresh(m, 15000):
                            self.play_dizzy(s=self.me)
                    elif ev == "emote":                                # 친구의 감정표현
                        emo = str(m.get("text") or "")[:12]
                        if self._fresh(m, 15000) and emo in EMOTES:
                            self.show_emote(s, emo)
                    elif ev == "gift":                                 # 친구가 보낸 선물
                        emo = str(m.get("text") or "")[:12]
                        if self._fresh(m, 15000) and emo in GIFTS:
                            self._fly(s, self.me, emo, lambda s=s, emo=emo: self._eat(self.me, emo, self.line_of(self.me, "gift", 선물=emo, 이름=s.name)))
                            self.stat(f, "gift_in")
                            self.add_friendship(f, 3)
                    elif ev == "rps":                                  # 가위바위보 신청 받음
                        h = str(m.get("text") or "")
                        if self._fresh(m, 60000) and h in RPS:
                            self._rps_in[f] = (h, time.time())
                            self.show_emote(s, "❔", 3.0)
                            s.set_bubble(RPS_PROMPT, 60000)
                    elif ev == "rps_r":                                # 내가 신청한 가위바위보 결과
                        parts = str(m.get("text") or "").split("|")
                        mine = (self._rps_out.pop(f, None) or ("", 0))[0]
                        if self._fresh(m, 60000) and len(parts) == 2 and parts[1] in RPS:
                            self._rps_result(s, mine if mine in RPS else parts[0], parts[1])
                    elif ev == "evgift":                               # 명절 선물 상자 (꺼져 있을 때 온 것도 받음)
                        raw = str(m.get("text") or "")
                        parts = raw.split("|", 3)
                        if len(parts) == 4 and parts[1] in GIFT_ITEM_SET and re.fullmatch(r"[a-z0-9]{6}", parts[2]):
                            kind, gitem, gid, gmsg = parts
                        else:                                          # 1.0.51 (물건 없이 쪽지만)
                            kind, _sep, gmsg = raw.partition("|")
                            gitem, gid = "", ""
                        ts = m.get("ts")
                        if kind in EVENTS and isinstance(ts, (int, float)) and self.net \
                                and self.net._now_server_ms() - ts < 14 * 86400000:
                            self._receive_box(f, s, kind, gitem, gid, gmsg.strip()[:40], ts)
                    elif ev == "evgift_open":                          # 내가 보낸 명절 선물을 친구가 열었음
                        gid, _sep, oline = str(m.get("text") or "").partition("|")
                        if re.fullmatch(r"[a-z0-9]{6}", gid):
                            self._gift_opened(f, gid, s, oline.strip()[:53] if self._fresh(m, 60000) else "")
                    elif ev == "hide":                                 # 친구가 숨음 → 내 화면에서 찾기
                        if self._fresh(m, 60000):
                            self.start_hide(s)
                    elif ev == "hide_cancel":                          # 숨은 친구가 그만둠
                        self._seek_cancel(s)
                    elif ev == "hide_end":                             # 친구가 못 찾음 → 내 캐릭터 나오기
                        if self._my_hide and self._my_hide["s"].uid == f:
                            self._my_hide_end("win")
                    elif ev == "seek" and self._my_hide and self._my_hide["s"].uid == f:   # 친구가 숨은 나를 찾음
                        self._my_hide_end("caught", str(m.get("text") or "")[:6])
                    elif ev == "seek":                                 # 친구가 숨바꼭질로 내 캐릭터를 찾음
                        if self._fresh(m, 60000):
                            secs = str(m.get("text") or "")[:6]
                            self.show_emote(s, "🙈", 2.5)
                            s.set_bubble(self.line_of(s, "seek") + (f"\n⏱️ {secs}초" if secs.isdigit() else ""), 4000, queue=True)
                            self.me.set_bubble(self.line_of(self.me, "caught"), 3000, queue=True)
                    elif ev == "doodle":                               # 친구가 같이 그리자고 함
                        if self._fresh(m, 120000) and s.uid not in self.doodles:
                            self._doodle_inv[f] = time.time()
                            self.show_emote(s, "✏️", 2.5)
                            s.set_bubble(self.line_of(s, "doodle") + "\n(누르면 같이 그리기)", 15000, queue=True)
                    elif ev == "doodle_clear":                         # 친구가 낙서장을 모두 지움 → 내 그림도
                        if self.net:
                            self.net.doodle_clear(f)
                        w = self.doodles.get(f)
                        if w is not None:
                            w.clear_mine()
                    elif ev in ("hug", "scare", "snow", "pinch", "hands", "yawn", "clap"):   # 친구의 반응
                        if self._fresh(m, 15000):
                            self._react_anim(ev, s, self.me)
                            self.stat(f, ev + "_in")
                    elif ev == "kiss":                                 # 친구가 뽀뽀
                        if self._fresh(m, 15000):
                            self._kiss_anim(s, self.me, str(m.get("text") or "")[:12] or None)
                            self.stat(f, "kiss_in")
                            self.add_friendship(f, 2)
                    elif ev == "pat":                                  # 친구가 조는 나를 토닥토닥
                        if self._fresh(m, 15000):
                            self.patted(s)
                            self.stat(f, "pat_in")
                            self.add_friendship(f, 1)
                    elif ev == "walk":                                 # 같이 산책
                        if self._fresh(m, 15000):
                            self.start_walk(s)
                    elif ev == "note":                                 # 친구가 붙인 쪽지
                        text = str(m.get("text") or "").strip()[:NOTE_MAX]
                        if text:
                            notes = self.cfg.setdefault("notes", [])
                            notes.append({"from": f, "name": s.name, "text": text, "t": time.time()})
                            self.stat(f, "note_in")
                            del notes[:-20]
                            save_config(self.cfg)
                            self.me.boing()
                            self.update_mask()
                            self.update()
                            if pref["sound"] and ring is None:
                                ring = self.friend_sound(s, "poke")
                    elif ev == "cheer":                                # 친구의 응원
                        if self._fresh(m, GREET_FRESH_MS):
                            self.me.boing()
                            s.set_bubble(nl("📣 " + str(m.get("text") or "화이팅!")[:60]), 4500, queue=True)   # 응원한 친구 캐릭터가 말함
                            self.stat(f, "cheer_in")
                            self.burst(self.me, ("📣", "✨"), 4)
                            if pref["sound"] and ring is None:
                                ring = self.friend_sound(s, "poke")
                            self.add_friendship(f, 3)
                    else:
                        self.net.tick_friends()
                elif t == "bye":
                    if s.uid:
                        self.friendship(s.uid)["seen"] = time.time()
                    s.online = False
                    s.sleeping = False
                    self.update()
        if self.dnd_on():                                    # 방해금지: 콕 말풍선·알림음 조용
            pokes, ring = {}, None
        # 꺼져 있는 동안 쌓인 콕은 친구별로 한 번에 묶어서
        for f, n in pokes.items():
            t = nl(poke_texts.get(f) or "콕!")
            self.friends[f].set_bubble(t if n == 1 else f"{t} ×{n}", 2500, queue=True)
        if pokes:
            self.me.boing()
        for f in hf:
            self._try_high_five(f)
        if ring:
            self.sound(ring)
        if unread_changed:
            self.place()


def main():
    if hasattr(Qt, "HighDpiScaleFactorRoundingPolicy"):
        QGuiApplication.setHighDpiScaleFactorRoundingPolicy(Qt.HighDpiScaleFactorRoundingPolicy.PassThrough)
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    app.setQuitOnLastWindowClosed(False)
    if bundled_path("icon.png"):
        app.setWindowIcon(QIcon(bundled_path("icon.png")))      # 창·대화 상자 아이콘

    if adopt_existing_install():          # 새로 받은 파일이면 쓰던 곰람이 자리로 옮겨서 실행
        return 0
    os.makedirs(DATA_DIR, exist_ok=True)
    ensure_default_sounds()

    # 중복 실행 방지
    lock = QLockFile(LOCK_PATH)
    lock.setStaleLockTime(0)      # 살아 있는 곰람이의 잠금은 오래돼도 유지 (꺼진 곰람이 잠금은 자동 해제)
    again = "--updated" in sys.argv or "--restarted" in sys.argv
    wait_ms = 20000 if again else 200   # 업데이트·다시 켜기 직후엔 예전 곰람이가 꺼질 때까지 기다림
    if not lock.tryLock(wait_ms):
        if not again:
            QMessageBox.information(None, APP_NAME, "곰람이가 이미 실행 중이에요.")
        else:
            log("예전 곰람이가 아직 켜져 있어서 새로 시작하지 않음")
        return 0
    APP_LOCK["lk"] = lock
    if again:
        log(f"다시 시작 ({APP_VERSION}{', 업데이트 후' if '--updated' in sys.argv else ''})")
    if getattr(sys, "frozen", False):
        Updater.cleanup_old()
        QTimer.singleShot(5000, Updater.cleanup_old)
    remember_home()

    if sys.platform == "darwin":
        mac_hide_dock_icon()
    Win32.init()
    if os.path.isfile(os.path.join(IMPORT_DIR, "config.json")):     # 불러온 설정 백업 적용
        try:
            for item in BACKUP_ITEMS:
                src, dst = os.path.join(IMPORT_DIR, item), os.path.join(DATA_DIR, item)
                if os.path.exists(src):
                    if os.path.isdir(dst):
                        shutil.rmtree(dst)
                    elif os.path.isfile(dst):
                        os.remove(dst)
                    shutil.move(src, dst)
        except Exception as e:
            log(f"설정 백업 적용 실패: {e}")
        shutil.rmtree(IMPORT_DIR, ignore_errors=True)
    cfg = load_config()
    pend = cfg.pop("pending_update", None)
    save_config(cfg)
    if pend and "--updated" not in sys.argv and cfg.get("auto_update", True) and Updater.can_replace_self() \
            and _ver_tuple(str(pend)) > _ver_tuple(APP_VERSION):     # 지난번에 받아 둔 새 버전이 있으면 켜자마자 조용히 바꿈
        path = os.path.join(APP_DIR, f".{APP_ID}_update.exe")
        try:
            if os.path.getsize(path) >= 1_000_000:
                Updater.replace_and_restart(path)
                lock.unlock()
                return 0
        except Exception as e:
            log(f"받아 둔 업데이트 적용 실패: {e}")
            if os.path.exists(path):                      # 이번엔 지금 버전으로 켜고, 다음에 다시 해 봄
                cfg["pending_update"] = pend
                save_config(cfg)
    preload_sound(cfg.get("chime_sound"))
    preload_sound(cfg.get("click_sound"))
    preload_sound(cfg.get("friend_click_sound"))
    preload_sound(cfg.get("message_sound"))
    w = Gomrami(cfg, load_firebase_config())
    w.show()
    w.relayout()
    if "--updated" in sys.argv:              # 업데이트로 다시 켜졌으면 알려주기
        QTimer.singleShot(2000, lambda: w.me.set_bubble(f"업데이트 완료! 🎉 ({APP_VERSION})", 5000, queue=True))
    code = app.exec()
    lock.unlock()
    return code


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as e:
        log(f"치명적 오류: {describe_error(e)}")
        raise
