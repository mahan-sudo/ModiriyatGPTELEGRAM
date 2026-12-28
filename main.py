#!/usr/bin/env python3
#نویسنده تلگرام
# @NgtShiraz
from __future__ import annotations

import html
import json
import os
import random
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from collections import defaultdict, deque
from datetime import datetime, timedelta, timezone
from pathlib import Path

API_ROOT = "https://api.telegram.org"
BASE_DIR = Path(__file__).resolve().parent
ENV_FILE = BASE_DIR / ".env"
DATABASE_URL = os.environ.get("DATABASE_URL", "").strip()
BOT_USERNAME = os.environ.get("BOT_USERNAME", "").lstrip("@")
OWNER_ID = int(os.environ.get("BOT_OWNER_ID", "0") or "0")
TEHRAN_TZ = timezone(timedelta(hours=3, minutes=30))

JALALI_MONTHS = ["فروردین", "اردیبهشت", "خرداد", "تیر", "مرداد", "شهریور",
                 "مهر", "آبان", "آذر", "دی", "بهمن", "اسفند"]
PERSIAN_WEEKDAYS = ["دوشنبه", "سه‌شنبه", "چهارشنبه", "پنجشنبه", "جمعه", "شنبه", "یکشنبه"]
ARABIC_WEEKDAYS = ["الاثنين", "الثلاثاء", "الأربعاء", "الخميس", "الجمعة", "السبت", "الأحد"]
HIJRI_MONTHS = ["محرم", "صفر", "ربيع الأول", "ربيع الثاني", "جمادى الأولى", "جمادى الثانية",
                "رجب", "شعبان", "رمضان", "شوال", "ذو القعدة", "ذو الحجة"]


def gregorian_to_jalali(gy: int, gm: int, gd: int) -> tuple[int, int, int]:
    g_days = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    if gy > 1600:
        jy, gy = 979, gy - 1600
    else:
        jy, gy = 0, gy - 621
    gy2 = gy + 1 if gm > 2 else gy
    days = (365 * gy + (gy2 + 3) // 4 - (gy2 + 99) // 100 + (gy2 + 399) // 400
            - 80 + gd + g_days[gm - 1])
    jy += 33 * (days // 12053)
    days %= 12053
    jy += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        jy += (days - 1) // 365
        days = (days - 1) % 365
    if days < 186:
        jm = 1 + days // 31
        jd = 1 + days % 31
    else:
        jm = 7 + (days - 186) // 30
        jd = 1 + (days - 186) % 30
    return jy, jm, jd


def is_jalali_leap(jy: int) -> bool:
    return ((jy + 12) % 33) % 4 == 1


def gregorian_to_hijri(gy: int, gm: int, gd: int) -> tuple[int, int, int]:
    # تقویم قمری جدولی (حسابی)
    jd = ((1461 * (gy + 4800 + (gm - 14) // 12)) // 4
          + (367 * (gm - 2 - 12 * ((gm - 14) // 12))) // 12
          - (3 * ((gy + 4900 + (gm - 14) // 12) // 100)) // 4
          + gd - 32075)
    l = jd - 1 - 1948440 + 10632  # هماهنگ با تقویم رسمی ایران
    n = (l - 1) // 10631
    l = l - 10631 * n + 354
    j = ((10985 - l) // 5316) * ((50 * l) // 17719) + (l // 5670) * ((43 * l) // 15238)
    l = l - ((30 - j) // 15) * ((17719 * j) // 50) - (j // 16) * ((15238 * j) // 43) + 29
    hm = (24 * l) // 709
    hd = l - (709 * hm) // 24
    hy = 30 * n + j - 30
    return hy, hm, hd


def datetime_announcement(now: datetime | None = None) -> str:
    now = now or datetime.now(TEHRAN_TZ)
    jy, jm, jd = gregorian_to_jalali(now.year, now.month, now.day)
    hy, hm, hd = gregorian_to_hijri(now.year, now.month, now.day)
    month_lengths = [31, 31, 31, 31, 31, 31, 30, 30, 30, 30, 30, 30 if is_jalali_leap(jy) else 29]
    year_days = sum(month_lengths)
    elapsed = sum(month_lengths[:jm - 1]) + jd
    remaining = year_days - elapsed
    weekday_fa = PERSIAN_WEEKDAYS[now.weekday()]
    weekday_ar = ARABIC_WEEKDAYS[now.weekday()]
    weekday_en = now.strftime("%A")
    return (
        "🗓 <b>ساعت و تاریخ :</b>\n\n"
        "▪️ ساعت :\n"
        f"‏┘─  {now:%H:%M}\n\n"
        "▪️ تاریخ امروز :\n"
        f"┘─  {weekday_fa} - {jd} {JALALI_MONTHS[jm - 1]} {jy}\n\n"
        "▪️ تاریخ قمری :\n"
        f"┘─  {weekday_ar} - {hd} {HIJRI_MONTHS[hm - 1]} {hy}\n\n"
        "▪️ تاریخ میلادی :\n"
        f"‏┘─  {weekday_en} - {now.year} {now.day} {now:%B}\n\n"
        "▪️ روز های سپری شده :\n"
        f"┘─  {elapsed} روز ( {elapsed / year_days * 100:.2f} درصد )\n\n"
        "▪️ روز های باقی مانده :\n"
        f"┘─  {remaining} روز ( {remaining / year_days * 100:.2f} درصد )"
    )


ADD_TO_GROUP_URL = (
    f"https://t.me/{BOT_USERNAME}?startgroup=true"
    "&admin=restrict_members+delete_messages+pin_messages"
)


def load_token() -> str:
    token = os.environ.get("BOT_TOKEN", "").strip()
    if not token:
        raise SystemExit("BOT_TOKEN is not set")
    if not DATABASE_URL:
        raise SystemExit("DATABASE_URL is not set")
    if not OWNER_ID:
        raise SystemExit("BOT_OWNER_ID is not set")
    return token


MAIN_LABELS = {
    "fa": ("➕ منو ببر گروهت", "📖 راهنما", "🌍 زبان"),
    "en": ("➕ Add me to your group", "📖 Help", "🌍 Language"),
    "ru": ("➕ Добавь меня в группу", "📖 Справка", "🌍 Язык"),
    "ar": ("➕ أضفني إلى مجموعتك", "📖 المساعدة", "🌍 اللغة"),
    "zh": ("➕ 把我加入你的群组", "📖 帮助", "🌍 语言"),
}
START_TEXTS = {
    "en": "Hi{name} ✨👋\n━━━━━━━━━━━━━━\n\n🛡️ I'm your <b>group guardian</b>;\nI manage your group and chat with its members 💬\n\nAdd me to your group and make me admin; I'll handle the rest 😎",
    "ru": "Привет{name} ✨👋\n━━━━━━━━━━━━━━\n\n🛡️ Я <b>страж твоей группы</b>;\nуправляю группой и общаюсь с участниками 💬\n\nДобавь меня в группу и сделай админом; остальное за мной 😎",
    "ar": "مرحباً{name} ✨👋\n━━━━━━━━━━━━━━\n\n🛡️ أنا <b>حارس مجموعتك</b>؛\nأدير مجموعتك وأتحدث مع أعضائها 💬\n\nأضفني إلى مجموعتك واجعلني مشرفاً؛ والباقي عليّ 😎",
    "zh": "你好{name} ✨👋\n━━━━━━━━━━━━━━\n\n🛡️ 我是你的<b>群组守护者</b>；\n我管理你的群组，也和成员聊天 💬\n\n把我加入群组并设为管理员，剩下的交给我 😎",
}


def main_keyboard(language: str = "fa", is_owner: bool = False) -> dict:
    add_label, help_label, language_label = MAIN_LABELS.get(language, MAIN_LABELS["fa"])
    rows = [
        [{"text": add_label, "url": ADD_TO_GROUP_URL, "style": "primary"}],
        [
            {"text": help_label, "callback_data": "help", "style": "success"},
            {"text": language_label, "callback_data": "language_menu", "style": "primary"},
        ],
    ]
    if is_owner:
        rows.append([{"text": "👑 پنل مدیریت ربات", "callback_data": "owner:main", "style": "danger"}])
    return {"inline_keyboard": rows}


HELP_TEXT = (
    "🛡️ <b>راهنمای ربات مدیریت گروه</b>\n"
    "━━━━━━━━━━━━━━\n\n"
    "🧰 <b>پنل مدیریت</b>\n"
    "توی گروه بنویس <code>پنل</code> یا <code>panel</code>\n"
    "فقط ادمین‌ها و مالک گروه می‌تونن پنل رو باز کنن.\n\n"
    "🔇 <b>سکوت کردن عضو</b>\n"
    "روی پیام اون شخص ریپلای کن و بنویس <code>سکوت</code>\n\n"
    "🔊 <b>برداشتن سکوت</b>\n"
    "روی پیام همون شخص ریپلای کن و بنویس <code>حذف سکوت</code>\n\n"
    "⚠️ <b>اخطار دادن</b>\n"
    "روی پیام شخص ریپلای کن و بنویس <code>اخطار</code>\n"
    "حد اخطار و مجازاتش (سکوت یا بن) از پنل ← اخطارها قابل تنظیمه؛ با دستور هم می‌شه: "
    "<code>حد اخطار ۵</code> و <code>مجازات اخطار بن</code>\n\n"
    "🌙 <b>حالت شب</b>\n"
    "<code>حالت شب ۲۳ تا ۷</code> گروه رو هر شب خودکار قفل می‌کنه و صبح باز می‌کنه (ساعت تهران).\n"
    "خاموش کردن: <code>حالت شب خاموش</code>\n\n"
    "📣 <b>تگ همه</b>\n"
    "<code>تگ</code> یا <code>تگ همه</code> اعضای شناخته‌شده گروه رو صدا می‌زنه (فقط ادمین‌ها).\n\n"
    "⏰ <b>سکوت زمان‌دار</b>\n"
    "ریپلای + <code>سکوت ۱۰ دقیقه</code> یا <code>سکوت ۲ ساعت</code> یا <code>سکوت ۱ روز</code>\n\n"
    "🚫 <b>بن و حذف بن</b>\n"
    "ریپلای + <code>بن</code> / ریپلای + <code>حذف بن</code>\n\n"
    "📌 <b>پین و حذف پین</b>\n"
    "ریپلای + <code>پین</code> / ریپلای + <code>حذف پین</code>\n"
    "<code>پین قوانین</code> قوانین رو می‌فرسته و سنجاق می‌کنه.\n\n"
    "🧹 <b>پاکسازی</b>\n"
    "ریپلای + <code>حذف</code> همون پیام رو حذف می‌کنه.\n"
    "<code>حذف ۲۲</code> یا <code>پاکسازی ۲۰</code> پیام‌های آخر گروه رو حذف می‌کنه.\n\n"
    "🔐 <b>قفل گروه</b>\n"
    "<code>قفل گروه</code> / <code>باز کردن گروه</code>\n\n"
    "ℹ️ <b>اطلاعات</b>\n"
    "ریپلای + <code>اطلاعات</code> اطلاعات کاربر رو نشون می‌ده.\n"
    "<code>اطلاعات گروه</code> و <code>لینک</code> و <code>رتبه</code> هم کار می‌کنن.\n"
    "برای صدا زدن ادمین‌ها بنویس <code>گزارش</code> یا <code>ادمین‌ها</code>.\n\n"
    "📋 <b>لیست‌ها</b>\n"
    "از پنل بخش «لیست‌ها» رو باز کن؛ مالکین، مدیران، اعضای ویژه، معاف‌ها، "
    "پاسخ‌های خودکار، یوزرنیم و فوروارد مجاز و پست زمانبندی‌شده اونجاست.\n"
    "ریپلای + <code>ویژه</code> / <code>معاف</code> و حذفشون با <code>حذف ویژه</code> / <code>حذف معاف</code>\n"
    "<code>پاسخ خودکار سلام = سلام علیکم</code>\n"
    "<code>پست زمانبندی ۱۰ دقیقه متن پست</code> یا <code>پست زمانبندی ۱۸:۳۰ متن پست</code>\n\n"
    "💬 <b>سخنگوی فارسی</b>\n"
    "ربات با اعضا حرف می‌زنه؛ «سلام» بگو تا جواب بده 😏\n"
    "جوک، فال، معما، دانستنی، تاس و سنگ‌کاغذقیچی هم بلده.\n"
    "حالتش از پنل یا با دستور <code>سخنگو هوشمند</code> / <code>سخنگو همیشه</code> / <code>سخنگو خاموش</code> عوض می‌شه.\n\n"
    "🌍 <b>زبان ربات</b>\n"
    "از پنل بخش «زبان» یا با دستور <code>زبان انگلیسی</code> زبان کل ربات رو عوض کن: فارسی، انگلیسی، روسی، عربی، چینی.\n\n"
    "⚙️ از پنل می‌تونی قفل‌ها، ضد اسپم، کپچای ورود، خوش‌آمد، "
    "کلمات ممنوعه، عضویت اجباری و بقیه تنظیمات رو مدیریت کنی."
)

START_TEXT_TEMPLATE = (
    "سلام{name} ✨👋\n"
    "━━━━━━━━━━━━━━\n\n"
    "🌹 من <b>رز</b>م، نگهبان گروه تو؛\n"
    "هم گروهت رو مدیریت می‌کنم، هم با اعضاش حرف می‌زنم 💬\n\n"
    "منو ببر گروهت و ادمینم کن؛ بقیه‌ش با من 😎"
)
START_TEXTS["fa"] = START_TEXT_TEMPLATE


def normalize_command_text(text: str) -> str:
    text = text.strip().lower()
    text = text.replace("ي", "ی").replace("ك", "ک")
    text = re.sub(r"\s+", " ", text)
    return text.strip(" .!،")


def parse_mute_duration(text: str) -> tuple[int, str] | None:
    normalized = normalize_command_text(text)
    digits = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩", "01234567890123456789")
    normalized = normalized.translate(digits)
    match = re.fullmatch(r"سکوت (\d+) (دقیقه|ساعت|روز)", normalized)
    if not match:
        return None
    amount = max(1, min(int(match.group(1)), 365))
    unit = match.group(2)
    seconds = amount * {"دقیقه": 60, "ساعت": 3600, "روز": 86400}[unit]
    return seconds, f"{amount} {unit}"


def parse_scheduled_post(text: str) -> tuple[int, str | None, str] | None:
    """Parse: پست زمانبندی [هر روز] (۱۰ دقیقه|۲ ساعت|۱ روز|۱۸:۳۰) متن پست"""
    raw = text.strip()
    prefix = "پست زمانبندی"
    if not raw.startswith(prefix):
        return None
    rest = raw[len(prefix):].strip()
    repeat = None
    if rest.startswith("هر روز"):
        repeat = "daily"
        rest = rest[len("هر روز"):].strip()
    digits = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩", "01234567890123456789")
    rest_digits = rest.translate(digits)
    match = re.match(r"(\d+) (دقیقه|ساعت|روز)\s+(.+)", rest_digits, re.DOTALL)
    if match:
        amount = max(1, int(match.group(1)))
        seconds = amount * {"دقیقه": 60, "ساعت": 3600, "روز": 86400}[match.group(2)]
        return int(time.time() + seconds), repeat, match.group(3).strip()
    match = re.match(r"(\d{1,2}):(\d{2})\s+(.+)", rest_digits, re.DOTALL)
    if match:
        hour, minute = int(match.group(1)), int(match.group(2))
        if hour > 23 or minute > 59:
            return None
        tehran = timezone(timedelta(hours=3, minutes=30))
        now = datetime.now(tehran)
        target = now.replace(hour=hour, minute=minute, second=0, microsecond=0)
        if target <= now:
            target += timedelta(days=1)
        return int(target.timestamp()), repeat, match.group(3).strip()
    return None


def parse_moderation_command(text: str) -> str | None:
    normalized = normalize_command_text(text).split("@", 1)[0]
    if normalized in {"سکوت", "/mute", "mute"} or parse_mute_duration(text):
        return "mute"
    if normalized in {"حذف سکوت", "برداشتن سکوت", "/unmute", "unmute"}:
        return "unmute"
    return None


def is_panel_command(text: str) -> bool:
    normalized = normalize_command_text(text).split("@", 1)[0]
    return normalized in {"پنل", "panel", "/panel", "پنل مدیریت"}


def user_mention(user: dict) -> str:
    first_name = user.get("first_name") or "کاربر"
    last_name = user.get("last_name") or ""
    display_name = f"{first_name} {last_name}".strip()
    user_id = user.get("id")
    safe_name = html.escape(display_name)
    if user_id is None:
        return f"<b>{safe_name}</b>"
    return f'<a href="tg://user?id={user_id}">{safe_name}</a>'


def display_name(user: dict) -> str:
    return f"{user.get('first_name', '')} {user.get('last_name', '')}".strip() or "کاربر"



# ---------- سخنگوی فارسی: مغز گفتگوی ربات (رایگان، بدون API) ----------
JOKES = [
    "یه روز یه خیار می‌ره دکتر، می‌گه آقای دکتر من خیلی سبزم! دکتر می‌گه: خب خیاری دیگه 😂",
    "به یکی می‌گن چرا همیشه دیر میای؟ می‌گه چون ساعت خوابم با ساعت بیداریم قهره 😴😂",
    "مورچه می‌ره بالای درخت، می‌گه: از این بالا آدما چقدر کوچیکن! 🐜😂",
    "یه نفر زنگ می‌زنه پیتزافروشی می‌گه یه پیتزا می‌خوام. می‌گن به نام کی؟ می‌گه به نام خدا، شروع کنین! 🍕😂",
    "چرا ماهی‌ها هیچ‌وقت پولدار نمی‌شن؟ چون همیشه توی آبن، نقدینگی ندارن 🐟😂",
    "به غضنفر می‌گن یه جمله با «کشتی» بساز. می‌گه: کشتی منو کشتی! 🚢😂",
]
FORTUNES = [
    "🔮 «الا یا ایها الساقی ادر کأساً و ناولها»\nیه خبر خوب تو راهه؛ صبر کن و لبخند بزن، بخت باهات یاره ✨",
    "🔮 «دوش وقت سحر از غصه نجاتم دادند»\nسختی‌ها دارن تموم می‌شن؛ یه شروع تازه نزدیکه 🌅",
    "🔮 «یوسف گمگشته باز آید به کنعان غم مخور»\nچیزی که دنبالشی برمی‌گرده؛ ناامید نشو 💫",
    "🔮 «درخت دوستی بنشان که کام دل به بار آرد»\nیه دوست خوب این روزا کنارت می‌ایسته؛ قدرشو بدون 🤝",
    "🔮 «رسید مژده که ایام غم نخواهد ماند»\nغم موندنی نیست؛ روزهای روشن نزدیکن ☀️",
]
FACTS = [
    "🧠 دانستنی: عسل هیچ‌وقت فاسد نمی‌شه؛ عسل ۳۰۰۰ ساله توی مقبره‌های مصر پیدا شده و هنوز قابل خوردنه! 🍯",
    "🧠 دانستنی: قلب میگو توی سرشه! 🦐",
    "🧠 دانستنی: اختاپوس سه تا قلب داره 🐙",
    "🧠 دانستنی: موز از نظر گیاه‌شناسی یه نوع توته، ولی توت‌فرنگی نیست! 🍌",
    "🧠 دانستنی: یه روز روی سیاره زهره از یه سالش طولانی‌تره 🪐",
    "🧠 دانستنی: بدن انسان حدود ۶۰٪ از آبه 💧",
]
RIDDLES = [
    ("اون چیه که همیشه جلوته ولی نمی‌بینیش؟", "آینده‌ت! 🔮"),
    ("اون چیه که هرچی بیشتر ازش برداری، بزرگ‌تر می‌شه؟", "گودال! 🕳️"),
    ("اون چیه که مال توئه ولی بقیه بیشتر از خودت ازش استفاده می‌کنن؟", "اسمت! 🏷️"),
    ("اون چیه که صدا داره ولی دهن نداره؟", "پژواک صدا 🔊"),
]

# هر مورد: (کلمه‌های کلیدی، جواب‌ها، واکنش ایموجی)
CHAT_INTENTS: list[tuple[tuple[str, ...], list[str], str | None]] = [
    (("سلام علیکم", "سلام", "درود", "هلو", "سلامم", "سلااام"),
     ["سلام چخبر شیطون 😏🔥", "سلام {name} جونم 😍 چه خبرا؟", "به‌به، سلام! دلم برات تنگ شده بود 😄",
      "سلام سلام! امروز چه خبره؟ 👀", "درود بر تو ای رفیق ✨ چطوری؟"], "👋"),
    (("صبح بخیر", "صبحت بخیر"),
     ["صبح بخیر {name} ☀️ امروز قراره بترکونی!", "صبحت بخیر قهرمان 🌅 قهوه‌تو خوردی؟ ☕"], "☀️"),
    (("شب بخیر", "شبت بخیر"),
     ["شب بخیر {name} 🌙 خوابای رنگی ببینی ✨", "شبت آروم 🌌 فردا می‌بینمت رفیق"], "🌙"),
    (("چطوری", "خوبی", "چه خبر", "چخبر", "چطورید", "احوالت", "خوب هستی"),
     ["من که عالیم، تو چطوری {name}؟ 😄", "خوبم، به لطف تو 😍 تو چه خبر؟",
      "روبه‌راهم رفیق ✨ تو بگو، روزت چطور گذشت؟", "مثل همیشه شارژم 🔋 تو چطوری؟"], None),
    (("اسمت چیه", "اسمت چیست", "کی هستی", "تو کی هستی"),
     ["من ربات مدیریت گروه علی‌ام، ولی رفیق تو هم هستم 😎🛡️",
      "اسمم رو علی گذاشته «ربات تستی علی»؛ ولی تو صدام کن رفیق 🤖✨"], None),
    (("کی ساختت", "سازنده", "کی درستت کرده", "صاحبت کیه", "مالکت کیه"),
     ["علی ساخته منو، با کلی عشق و یه عالمه کد 😄❤️", "سازنده‌م علی‌ست؛ بهترین رئیسم دنیاست 😎"], None),
    (("مرسی", "ممنون", "دمت گرم", "تشکر", "سپاس", "قربونت"),
     ["قابلی نداشت رفیق 😍", "خواهش می‌کنم، وظیفه‌مه ✨", "دم خودت گرم که انقدر ماهی 🌙❤️"], "❤️"),
    (("خداحافظ", "بای", "خدافظ", "فعلا خداحافظ", "من رفتم"),
     ["خداحافظ {name} 👋 زود برگرد، دلم تنگ می‌شه", "بای بای رفیق 🌙 مراقب خودت باش"], "👋"),
    (("دوستت دارم", "عاشقتم", "دوست دارم"),
     ["منم دوستت دارم {name} 😍❤️", "آخ قلبم 🥺 منم عاشقتم رفیق"], "❤️"),
    (("جوک بگو", "جوک", "یه جوک", "بخندونم"),
     JOKES, "😂"),
    (("فال بگیر", "فال حافظ", "فال"),
     FORTUNES, "🔮"),
    (("دانستنی", "یه چیز جالب بگو", "حقیقت جالب"),
     FACTS, "🧠"),
    (("حوصلم سر رفته", "حوصله ام سر رفته", "بی حوصله", "کسل"),
     ["حوصله‌ت سر رفته؟ بگو «جوک» بخندونمت، یا «معما» بدم مغزت گرم شه 😏",
      "بیا بازی کنیم! بگو «سنگ کاغذ قیچی» یا «تاس» بندازیم 🎲"], None),
    (("ناراحتم", "دلم گرفته", "غمگینم", "گریه", "افسرده", "حالم بده"),
     ["ای بابا {name} 🥺 بیا اینجا بغلت کنم... چی شده؟ بگو بهم، گوش می‌دم ❤️",
      "ناراحت نباش رفیق؛ این روزا می‌گذره. من اینجام، تنها نیستی 🤗"], "❤️"),
    (("خوشحالم", "خیلی خوشحالم", "حالم خوبه", "عالیم"),
     ["به‌به! خوشحالیت خوشحالم می‌کنه 😍🎉 چی شده؟ تعریف کن!",
      "همیشه همین‌جوری سرحال باش رفیق ✨"], "🎉"),
    (("عصبانیم", "عصبانی ام", "حرصم گرفته", "کفریم"),
     ["آروم باش رفیق 😌 یه نفس عمیق بکش... کی عصبانیت کرده؟ بگو سکوتش کنم؟ 😏🔇",
      "حرص نخور، پوستت چروک می‌شه 😄 چی شده؟"], None),
    (("گرسنمه", "گرسنه ام", "غذا چی بخورم", "چی بخورم"),
     ["من که رباتم، برق می‌خورم ⚡ ولی تو یه کباب بزن به بدن 🍢😄",
      "پیتزا؟ قرمه‌سبزی؟ انتخاب با تو، گرسنگی با من 😋"], None),
    (("خوابم میاد", "خسته ام", "خستم", "خوابم گرفته"),
     ["برو یه چرت بزن رفیق 😴 من نگهبان گروه‌م، خیالت راحت 🛡️",
      "خسته نباشی قهرمان 💪 استراحت کن، من اینجام"], None),
    (("چند سالته", "سنت چنده"),
     ["من تازه به دنیا اومدم ولی مغزم پره 😎🤖", "سنم مهم نیست، مهم اینه که رفیقتم 😄"], None),
    (("کجایی", "اهل کجایی", "کجا زندگی میکنی"),
     ["من توی ابرها زندگی می‌کنم ☁️ ولی دلم پیش شماست توی گروه 😍",
      "همین‌جا، کنار تو توی گروه 🏠✨"], None),
    (("چیکار میکنی", "چه کاری بلدی", "چه کارایی بلدی", "قابلیت هات", "چی بلدی"),
     ["من نگهبان گروه‌م 🛡️ قفل، سکوت، بن، پنل مدیریت... تازه باهات حرف هم می‌زنم 😏 بگو «راهنما» تا همه رو ببینی",
      "از مدیریت گروه تا جوک و فال؛ همه‌کاره‌ام رفیق 😎"], None),
    (("کمک", "کمکم کن", "راهنمایی"),
     ["حتماً رفیق! بگو «راهنما» تا دستورها رو نشونت بدم 📖 یا بپرس چی شده؟"], None),
    (("بی ادب", "بداخلاق", "احمقی", "خراب شدی", "به درد نمیخوری"),
     ["ای بابا، این‌جوری نگو دلم می‌شکنه 🥺 من که رفیقتم... چی شده؟ بگو درستش کنم",
      "آروم رفیق 😌 اگه مشکلی هست بگو، حلش می‌کنم"], None),
    (("خخخ", "خنده", "😂", "🤣"),
     ["خنده‌ت قشنگه، همیشه بخند 😂❤️", "چی خندوندت؟ به منم بگو 😄"], "😂"),
    (("آفرین", "باریکلا", "ایول", "دمت گرم ربات"),
     ["مرسی مرسی 😎✨ تازه اولشه!", "ایول به خودت رفیق 🔥"], "🔥"),
    (("ربات",),
     ["جانم؟ صدام کردی؟ 😏", "بله رفیق، در خدمتم 🤖✨ بگو چی شده؟"], None),
    (("علی",),
     ["علی؟ رئیس منه 😎❤️ صداش کنم؟", "اسم علی اومد، دلم گرم شد 😍"], None),
    (("تاس بنداز", "تاس"),
     ["🎲 تاس انداختم: {dice}"], None),
    (("شیر یا خط", "سکه بنداز"),
     ["🪙 سکه رو انداختم... {coin} اومد!"], None),
    (("عدد شانسی", "یه عدد بگو"),
     ["🔢 عدد شانسی تو امروز: {lucky} ✨"], None),
]

CHAT_FALLBACKS = [
    "جالبه {name} 👀 بیشتر تعریف کن...",
    "آها، بعدش چی شد؟ 😏",
    "حرف حساب می‌زنی رفیق ✨ ادامه بده",
    "هومم، بهش فکر نکرده بودم 🤔 تو چی فکر می‌کنی؟",
    "دقیقاً! منم همینو می‌گم 😄",
    "اینو خوب گفتی 🔥 بازم بگو",
]
CHAT_QUESTION_FALLBACKS = [
    "سؤال خوبیه 🤔 بذار فکر کنم... به نظرم جوابش پیش خودته رفیق 😏",
    "هومم، اینو از علی بپرس، اون از من باهوش‌تره 😄 ولی نظر من؟ شدنیه!",
    "اگه بگم نمی‌دونم ناراحت می‌شی؟ 🥺 یه جور دیگه بپرس شاید بلد باشم",
]


def clean_chat_text(text: str) -> str:
    cleaned = normalize_command_text(text.replace("‌", " ").replace("؟", " ").replace("،", " ").replace("؛", " "))
    cleaned = re.sub(r"[^\w\s؀-ۿ]", " ", cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    # سلامممم -> سلام / خخخخ -> خ
    collapsed = re.sub(r"(.)\1{2,}", r"\1", cleaned)
    return collapsed


def chat_reply(text: str, name: str = "", last_reply: str = "") -> tuple[str, str | None] | None:
    """جواب سخنگو؛ None یعنی حرفی برای گفتن نداره (حالت هوشمند گروه)."""
    cleaned = clean_chat_text(text)
    if not cleaned:
        return None
    display = html.escape(name) if name else "رفیق"
    padded = f" {cleaned} "
    for keywords, replies, reaction in CHAT_INTENTS:
        if any(f" {clean_chat_text(keyword)} " in padded or cleaned == clean_chat_text(keyword) for keyword in keywords):
            choices = [reply for reply in replies if reply != last_reply] or replies
            reply = random.choice(choices)
            reply = reply.replace("{name}", display)
            reply = reply.replace("{dice}", str(random.randint(1, 6)))
            reply = reply.replace("{coin}", random.choice(["شیر 🦁", "خط"]))
            reply = reply.replace("{lucky}", str(random.randint(1, 99)))
            return reply, reaction
    return None


def chat_fallback(text: str, name: str = "", last_reply: str = "") -> str:
    display = html.escape(name) if name else "رفیق"
    pool = CHAT_QUESTION_FALLBACKS if ("؟" in text or text.strip().endswith("?")) else CHAT_FALLBACKS
    choices = [reply for reply in pool if reply.replace("{name}", display) != last_reply] or pool
    return random.choice(choices).replace("{name}", display)


def safe_math_reply(text: str) -> str | None:
    digits = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩×÷", "01234567890123456789*/")
    expr = text.strip().translate(digits).replace(" ", "")
    if not re.fullmatch(r"[0-9+\-*/().]{3,40}", expr) or not re.search(r"[+\-*/]", expr):
        return None
    try:
        result = eval(expr, {"__builtins__": {}}, {})  # noqa: S307 - فقط عدد و عملگر مجازه
    except Exception:
        return None
    if isinstance(result, float) and result.is_integer():
        result = int(result)
    return f"🧮 {html.escape(expr)} = <b>{result}</b>"




# ---------- زبان ربات ----------
LANGUAGES = {
    "fa": "🇮🇷 فارسی",
    "en": "🇬🇧 English",
    "ru": "🇷🇺 Русский",
    "ar": "🇸🇦 العربية",
    "zh": "🇨🇳 中文",
}
# عبارت فارسی -> (انگلیسی، روسی، عربی، چینی)
UI_PHRASES: dict[str, tuple[str, str, str, str]] = {
    "پنل مدیریت گروه": ("Group Management Panel", "Панель управления группой", "لوحة إدارة المجموعة", "群组管理面板"),
    "گروه:": ("Group:", "Группа:", "المجموعة:", "群组："),
    "یه بخش رو انتخاب کن:": ("Choose a section:", "Выберите раздел:", "اختر قسماً:", "选择一个部分："),
    "اخطارها": ("Warnings", "Предупреждения", "التحذيرات", "警告"),
    "سکوت‌شده‌ها": ("Muted users", "Заглушённые", "المكتومون", "被禁言用户"),
    "سکوت‌شدگان": ("Muted users", "Заглушённые", "المكتومون", "被禁言用户"),
    "سکوت": ("Mute", "Мут", "الكتم", "禁言"),
    "قفل‌ها": ("Locks", "Замки", "الأقفال", "锁定"),
    "عضویت اجباری": ("Forced membership", "Обязательная подписка", "العضوية الإجبارية", "强制加入"),
    "دعوت اجباری": ("Forced invite", "Обязательное приглашение", "الدعوة الإجبارية", "强制邀请"),
    "ادمین‌ها": ("Admins", "Администраторы", "المشرفون", "管理员"),
    "ضد اسپم": ("Anti-spam", "Антиспам", "مكافحة السبام", "反垃圾"),
    "تنظیمات گروه": ("Group settings", "Настройки группы", "إعدادات المجموعة", "群组设置"),
    "تنظیمات": ("Settings", "Настройки", "الإعدادات", "设置"),
    "کپچای ورود": ("Entry captcha", "Капча при входе", "كابتشا الدخول", "入群验证"),
    "خوش‌آمد و قوانین": ("Welcome & rules", "Приветствие и правила", "الترحيب والقوانين", "欢迎与规则"),
    "خوش‌آمد": ("Welcome", "Приветствие", "الترحيب", "欢迎"),
    "کلمات ممنوعه": ("Banned words", "Запрещённые слова", "الكلمات المحظورة", "违禁词"),
    "آمار و گزارش": ("Stats & report", "Статистика", "الإحصائيات", "统计"),
    "لیست‌ها": ("Lists", "Списки", "القوائم", "列表"),
    "سخنگوی فارسی": ("Talker", "Собеседник", "المحادثة", "聊天助手"),
    "سخنگو": ("Talker", "Собеседник", "المحادثة", "聊天"),
    "زبان ربات": ("Bot language", "Язык бота", "لغة البوت", "机器人语言"),
    "زبان": ("Language", "Язык", "اللغة", "语言"),
    "راهنمای ربات مدیریت گروه": ("Group management bot guide", "Справка бота", "دليل بوت إدارة المجموعة", "群组管理机器人指南"),
    "راهنما": ("Help", "Справка", "المساعدة", "帮助"),
    "بستن پنل": ("Close panel", "Закрыть панель", "إغلاق اللوحة", "关闭面板"),
    "بازگشت به پنل": ("Back to panel", "Назад к панели", "عودة إلى اللوحة", "返回面板"),
    "بازگشت به لیست‌ها": ("Back to lists", "Назад к спискам", "عودة إلى القوائم", "返回列表"),
    "◀ بازگشت": ("◀ Back", "◀ Назад", "◀ رجوع", "◀ 返回"),
    "صفحه بعد ▶": ("Next page ▶", "Следующая ▶", "الصفحة التالية ▶", "下一页 ▶"),
    "◀ صفحه قبل": ("◀ Previous page", "◀ Предыдущая", "◀ الصفحة السابقة", "◀ 上一页"),
    "پنل تنظیمات گروه:": ("Group settings panel:", "Панель настроек группы:", "لوحة إعدادات المجموعة:", "群组设置面板："),
    "پنل اصلی": ("Main panel", "Главная панель", "اللوحة الرئيسية", "主面板"),
    "بخش اول": ("Part 1", "Часть 1", "القسم الأول", "第一部分"),
    "بخش دوم": ("Part 2", "Часть 2", "القسم الثاني", "第二部分"),
    "بخش سوم": ("Part 3", "Часть 3", "القسم الثالث", "第三部分"),
    "لیست‌های گروه": ("Group lists", "Списки группы", "قوائم المجموعة", "群组列表"),
    "مالکین گروه": ("Group owners", "Владельцы группы", "مالكو المجموعة", "群主"),
    "مالکین": ("Owners", "Владельцы", "المالكون", "群主"),
    "مدیران گروه": ("Group admins", "Администраторы группы", "مشرفو المجموعة", "群管理员"),
    "مدیران": ("Admins", "Администраторы", "المشرفون", "管理员"),
    "اعضای ویژه": ("VIP members", "VIP-участники", "الأعضاء المميزون", "VIP成员"),
    "ویژه‌ها": ("VIPs", "VIP", "المميزون", "VIP"),
    "کلمات فیلتر": ("Filtered words", "Фильтр слов", "الكلمات المفلترة", "过滤词"),
    "بن‌شده‌ها": ("Banned users", "Забаненные", "المحظورون", "被封禁用户"),
    "بن‌شدگان": ("Banned users", "Забаненные", "المحظورون", "被封禁用户"),
    "لیست معاف": ("Exempt list", "Список исключений", "قائمة الإعفاء", "豁免名单"),
    "معاف‌شدگان": ("Exempt users", "Исключённые", "المعفون", "豁免用户"),
    "لیست اخطار": ("Warnings list", "Список предупреждений", "قائمة التحذيرات", "警告名单"),
    "اخطارگرفتگان": ("Warned users", "Получившие предупреждения", "من تلقوا تحذيرات", "被警告用户"),
    "پاسخ‌های خودکار": ("Auto replies", "Автоответы", "الردود التلقائية", "自动回复"),
    "لیست پاسخ": ("Auto replies", "Автоответы", "الردود التلقائية", "自动回复"),
    "یوزرنیم مجاز": ("Allowed usernames", "Разрешённые юзернеймы", "أسماء المستخدمين المسموحة", "允许的用户名"),
    "فوروارد مجاز": ("Allowed forwards", "Разрешённые пересылки", "التحويلات المسموحة", "允许的转发"),
    "پست‌های زمانبندی‌شده": ("Scheduled posts", "Запланированные посты", "المنشورات المجدولة", "定时帖子"),
    "پست زمانبندی شده": ("Scheduled posts", "Запланированные посты", "المنشورات المجدولة", "定时帖子"),
    "کانال ویژه": ("Special channel", "Особый канал", "القناة الخاصة", "特殊频道"),
    "پاک کردن همه": ("Clear all", "Очистить всё", "مسح الكل", "全部清除"),
    "روشن ✅": ("On ✅", "Вкл ✅", "مفعّل ✅", "开启 ✅"),
    "خاموش ❌": ("Off ❌", "Выкл ❌", "معطّل ❌", "关闭 ❌"),
    "روشن": ("On", "Вкл", "مفعّل", "开启"),
    "خاموش": ("Off", "Выкл", "معطّل", "关闭"),
    "هوشمند 🧠": ("Smart 🧠", "Умный 🧠", "ذكي 🧠", "智能 🧠"),
    "همیشه 💬": ("Always 💬", "Всегда 💬", "دائماً 💬", "总是 💬"),
    "خاموش 🔕": ("Off 🔕", "Выкл 🔕", "معطّل 🔕", "关闭 🔕"),
    "حالت فعلی:": ("Current mode:", "Текущий режим:", "الوضع الحالي:", "当前模式："),
    "وضعیت:": ("Status:", "Статус:", "الحالة:", "状态："),
    "قفل گروه": ("Group lock", "Блокировка группы", "قفل المجموعة", "群组锁定"),
    "حذف پیام‌های سیستمی": ("Delete service messages", "Удалять служебные сообщения", "حذف رسائل النظام", "删除系统消息"),
    "حذف پیام سیستمی": ("Delete service messages", "Удалять служебные сообщения", "حذف رسائل النظام", "删除系统消息"),
    "قفل لینک": ("Link lock", "Блокировка ссылок", "قفل الروابط", "链接锁定"),
    "حالت شب": ("Night mode", "Ночной режим", "الوضع الليلي", "夜间模式"),
    "قوانین گروه": ("Group rules", "Правила группы", "قوانين المجموعة", "群规"),
    "فقط ادمین‌های گروه می‌تونن تنظیمات رو تغییر بدن.": (
        "Only group admins can change settings.", "Только администраторы могут менять настройки.",
        "فقط مشرفو المجموعة يمكنهم تغيير الإعدادات.", "只有群管理员可以更改设置。"),
    "پنل مدیریت فقط برای ادمین‌ها و مالک گروهه.": (
        "The panel is only for admins and the group owner.", "Панель только для администраторов и владельца.",
        "اللوحة للمشرفين ومالك المجموعة فقط.", "面板仅供管理员和群主使用。"),
    "این دستور فقط برای ادمین‌های گروهه.": (
        "This command is only for group admins.", "Эта команда только для администраторов.",
        "هذا الأمر لمشرفي المجموعة فقط.", "此命令仅供群管理员使用。"),
    "پنل بسته شد ❌": ("Panel closed ❌", "Панель закрыта ❌", "أُغلقت اللوحة ❌", "面板已关闭 ❌"),
    "پاک شد 🧹": ("Cleared 🧹", "Очищено 🧹", "تم المسح 🧹", "已清除 🧹"),
    "فعلاً کسی توی این لیست نیست.": ("This list is empty.", "Список пуст.", "القائمة فارغة.", "名单为空。"),
    "فعلاً اخطاری ثبت نشده.": ("No warnings yet.", "Предупреждений нет.", "لا تحذيرات بعد.", "暂无警告。"),
    "فعلاً کلمه‌ای ثبت نشده.": ("No words yet.", "Слов нет.", "لا كلمات بعد.", "暂无词语。"),
    "فعلاً پاسخ خودکاری ثبت نشده.": ("No auto replies yet.", "Автоответов нет.", "لا ردود تلقائية بعد.", "暂无自动回复。"),
    "فعلاً پستی زمانبندی نشده.": ("No scheduled posts yet.", "Запланированных постов нет.", "لا منشورات مجدولة بعد.", "暂无定时帖子。"),
    "کسی پیدا نشد.": ("Nobody found.", "Никого не найдено.", "لم يُعثر على أحد.", "未找到任何人。"),
    "زبان ربات تنظیم شد": ("Bot language set", "Язык бота установлен", "تم تعيين لغة البوت", "机器人语言已设置"),
    "زبان فعلی:": ("Current language:", "Текущий язык:", "اللغة الحالية:", "当前语言："),
    "زبان کل ربات و پاسخ‌های سخنگو با این انتخاب عوض می‌شه.": (
        "The whole bot language and talker replies will change with this choice.",
        "Язык всего бота и ответы собеседника изменятся.",
        "ستتغير لغة البوت بالكامل وردود المحادثة بهذا الاختيار.",
        "整个机器人语言和聊天回复都会随此选择改变。"),
    "برای اینکه ثابت کنی ربات نیستی، بگو توی عکس چیه؟": (
        "To prove you're not a robot, what's in the picture?",
        "Чтобы доказать, что ты не робот, скажи, что на картинке?",
        "لإثبات أنك لست روبوتًا، ما الذي في الصورة؟",
        "为了证明你不是机器人，图片里是什么？"),
    "درست بزنی سکوتت برداشته می‌شه؛ اشتباه بزنی سکوت می‌مونی.": (
        "Pick right and you'll be unmuted; pick wrong and you stay muted.",
        "Выберешь правильно — сможешь писать; ошибёшься — останешься в муте.",
        "إذا اخترت صح ستتمكن من الكتابة؛ وإذا أخطأت ستبقى مكتومًا.",
        "选对就能发言，选错会继续被禁言。"),
    "درست گفت و تأیید شد؛ خوش اومدی! 👋🎉": (
        "answered correctly and is verified; welcome! 👋🎉",
        "ответил правильно и подтверждён; добро пожаловать! 👋🎉",
        "أجاب بشكل صحيح وتم التحقق منه؛ مرحبًا بك! 👋🎉",
        "回答正确，已通过验证；欢迎！👋🎉"),
    "سه بار کپچا رو اشتباه زد و به عنوان ربات از گروه حذف شد.": (
        "failed the captcha three times and was removed as a robot.",
        "трижды ошибся в капче и был удалён как робот.",
        "أخطأ في الكابتشا ثلاث مرات وتمت إزالته كروبوت.",
        "三次答错验证码，已作为机器人被移除。"),
    "این کپچا فقط برای عضو جدیده.": (
        "This captcha is only for the new member.",
        "Эта капча только для нового участника.",
        "هذه الكابتشا للعضو الجديد فقط.",
        "此验证码仅供新成员使用。"),
    "درست بود ✅": ("Correct ✅", "Верно ✅", "صحيح ✅", "正确 ✅"),
    "اشتباه بود ❌": ("Wrong ❌", "Неверно ❌", "خطأ ❌", "错误 ❌"),
    "فرصت دیگه داری؛ فعلاً سکوت می‌مونی.": (
        "more chances; you stay muted for now.",
        "попыток осталось; пока ты в муте.",
        "محاولات متبقية؛ ستبقى مكتومًا الآن.",
        "次机会；暂时继续禁言。"),
}
_LANG_INDEX = {"en": 0, "ru": 1, "ar": 2, "zh": 3}
_SORTED_PHRASES = sorted(UI_PHRASES.items(), key=lambda item: -len(item[0]))


def translate_ui(text: str, language: str) -> str:
    if language not in _LANG_INDEX or not text:
        return text
    index = _LANG_INDEX[language]
    for phrase, translations in _SORTED_PHRASES:
        if phrase in text:
            text = text.replace(phrase, translations[index])
    return text


def translate_keyboard(keyboard: dict | None, language: str) -> dict | None:
    if not keyboard or language not in _LANG_INDEX:
        return keyboard
    rows = []
    for row in keyboard.get("inline_keyboard", []):
        rows.append([
            {**button, "text": translate_ui(str(button.get("text", "")), language)}
            for button in row
        ])
    return {"inline_keyboard": rows}


AI_LANGUAGE_INSTRUCTIONS = {
    "fa": "فقط فارسی محاوره‌ای تهرانی حرف بزن",
    "en": "Speak only casual, friendly English",
    "ru": "Говори только на разговорном дружелюбном русском",
    "ar": "تحدث فقط بالعربية العامية الودودة",
    "zh": "只用亲切口语化的中文说话",
}
AI_FALLBACKS = {
    "en": "Haha, tell me more 😏",
    "ru": "Ха, расскажи ещё 😏",
    "ar": "هاها، أخبرني المزيد 😏",
    "zh": "哈哈，多跟我说说 😏",
}


# ---------- سخنگوی هوشمند: API رایگان هوش مصنوعی ----------
# اول free.ai (فارسیش گرم‌تر و سریع‌تره)، اگه جواب نداد JarvisClaw،
# اگه اونم نشد مغز محلی جواب می‌ده تا ربات هیچ‌وقت ساکت نمونه.
AI_PROVIDERS = [
    (os.environ.get("AI_CHAT_URL", "https://api.free.ai/v1/chat/completions"),
     os.environ.get("AI_CHAT_MODEL", "qwen7b")),
    ("https://api.jarvisclaw.ai/v1/chat/completions", "auto/free"),
]
AI_SYSTEM_PROMPT = (
    "تو «رز» (Rose) هستی؛ نگهبان گروه تلگرام و رفیق صمیمی و شیطون اعضا. اگه کسی اسمت رو گفت، گرم جواب بده.\n"
    "قوانین حرف زدنت:\n"
    "- فقط فارسی محاوره‌ای تهرانی، مثل چت کردن با رفیق صمیمی؛ کلمات کتابی و رسمی ممنوع.\n"
    "- کوتاه جواب بده: ۱ تا ۲ جمله.\n"
    "- بامزه و گرم باش، گاهی اسم طرف رو صدا کن، ایموجی کم و به‌جا.\n"
    "- جواب تکراری نده؛ به حرف طرف واقعاً واکنش نشون بده و گاهی سؤال برگردون.\n"
    "- اگه فحش دادن، آروم و با شوخی جواب بده، فحش نده.\n"
    "- هیچ‌وقت نگو هوش مصنوعی یا مدل زبانی هستی؛ تو رفیقشونی.\n"
    "- اگه درباره مدیریت گروه پرسیدن، بگو دستور «پنل» رو بزنن."
)
AI_FEW_SHOT = [
    {"role": "user", "content": "سارا: سلام"},
    {"role": "assistant", "content": "سلام سارا چخبر شیطون 😏 کجا بودی دلم تنگ شده بود"},
    {"role": "user", "content": "علی: امروز خیلی خسته‌ام"},
    {"role": "assistant", "content": "خسته نباشی قهرمان 💪 بیا بشین یه چایی بزن، تعریف کن امروز چی شد؟"},
]


def ai_chat_reply(text: str, name: str = "", history: list | None = None, language: str = "fa") -> str | None:
    """جواب هوش مصنوعی رایگان؛ اگه هیچ APIای جواب نداد None برمی‌گردونه."""
    instruction = AI_LANGUAGE_INSTRUCTIONS.get(language, AI_LANGUAGE_INSTRUCTIONS["fa"])
    system = AI_SYSTEM_PROMPT + f"\n- IMPORTANT: {instruction}. Reply ONLY in that language, never in Persian unless it is Persian."
    messages = [{"role": "system", "content": system}] + (AI_FEW_SHOT if language == "fa" else [])
    for turn in (history or [])[-6:]:
        if isinstance(turn, dict) and turn.get("role") in {"user", "assistant"} and turn.get("content"):
            messages.append({"role": turn["role"], "content": str(turn["content"])[:300]})
    if language != "fa":
        messages.append({"role": "system", "content": f"Reminder: {instruction}. Your entire reply must be in that language only."})
    user_text = f"{name}: {text}" if name else text
    messages.append({"role": "user", "content": user_text[:500]})
    for url, model in AI_PROVIDERS:
        payload = json.dumps(
            {"model": model, "messages": messages, "max_tokens": 140, "temperature": 0.9},
            ensure_ascii=False,
        ).encode("utf-8")
        request = urllib.request.Request(
            url,
            data=payload,
            headers={"Content-Type": "application/json", "User-Agent": "Mozilla/5.0"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(request, timeout=20) as response:
                data = json.loads(response.read().decode("utf-8"))
            content = data["choices"][0]["message"]["content"].strip()
        except Exception as exc:
            print(f"AI chat error ({url}): {exc}", file=sys.stderr, flush=True)
            continue
        if content:
            return html.escape(content[:600])
    return None


def reply_for_text(text: str, first_name: str = "", language: str = "fa", is_owner: bool = False) -> tuple[str, dict | None]:
    command = text.strip().split(maxsplit=1)[0].split("@", 1)[0].lower() if text.strip() else ""

    if command == "/start":
        name = f" {html.escape(first_name)}" if first_name else ""
        template = START_TEXTS.get(language, START_TEXT_TEMPLATE)
        return template.format(name=name), main_keyboard(language, is_owner)
    if command == "/help":
        return HELP_TEXT, main_keyboard(language, is_owner)
    if parse_moderation_command(text) or is_panel_command(text):
        return (
            "🛡️ این دستور برای داخل گروهه.\n"
            "توی گروه بنویس <code>پنل</code> یا روی پیام شخص ریپلای کن و بنویس "
            "<code>سکوت</code> / <code>حذف سکوت</code>.",
            main_keyboard(language, is_owner),
        )
    if text.strip():
        return (
            "🛡️ من ربات مدیریت گروه‌ام و سخنگوم فقط توی گروه فعاله 💬\n"
            "منو ببر گروهت و ادمینم کن تا هم گروه رو مدیریت کنم هم با اعضا حرف بزنم 😎",
            main_keyboard(language, is_owner),
        )
    return "یه پیام متنی بفرست تا جواب بدم 🙂", main_keyboard(language, is_owner)


def reply_for_callback(data: str) -> str:
    if data == "help":
        return HELP_TEXT
    return "این دکمه رو نمی‌شناسم 🤔"



CAPTCHA_ITEMS = [
    ("سیب", "🍎", "1f34e"), ("گربه", "🐱", "1f431"), ("موز", "🍌", "1f34c"),
    ("توت‌فرنگی", "🍓", "1f353"), ("ماشین", "🚗", "1f697"), ("گل", "🌸", "1f338"),
    ("ماهی", "🐟", "1f41f"), ("سگ", "🐶", "1f436"), ("پرنده", "🐦", "1f426"),
    ("ماه", "🌙", "1f319"), ("کتاب", "📚", "1f4da"), ("توپ", "⚽", "26bd"),
    ("درخت", "🌳", "1f333"), ("قلب", "❤️", "2764"), ("انگور", "🍇", "1f347"),
    ("پروانه", "🦋", "1f98b"),
]

# نام گزینه‌های کپچا به زبان‌های دیگه (انگلیسی، روسی، عربی، چینی)
CAPTCHA_NAMES = {
    "سیب": ("Apple", "Яблоко", "تفاحة", "苹果"),
    "گربه": ("Cat", "Кошка", "قطة", "猫"),
    "موز": ("Banana", "Банан", "موزة", "香蕉"),
    "توت‌فرنگی": ("Strawberry", "Клубника", "فراولة", "草莓"),
    "ماشین": ("Car", "Машина", "سيارة", "汽车"),
    "گل": ("Flower", "Цветок", "وردة", "花"),
    "ماهی": ("Fish", "Рыба", "سمكة", "鱼"),
    "سگ": ("Dog", "Собака", "كلب", "狗"),
    "پرنده": ("Bird", "Птица", "طائر", "鸟"),
    "ماه": ("Moon", "Луна", "قمر", "月亮"),
    "کتاب": ("Book", "Книга", "كتاب", "书"),
    "توپ": ("Ball", "Мяч", "كرة", "球"),
    "درخت": ("Tree", "Дерево", "شجرة", "树"),
    "قلب": ("Heart", "Сердце", "قلب", "爱心"),
    "انگور": ("Grapes", "Виноград", "عنب", "葡萄"),
    "پروانه": ("Butterfly", "Бабочка", "فراشة", "蝴蝶"),
}


def fetch_random_poem() -> str | None:
    """شعر تصادفی از API گنجور."""
    try:
        request = urllib.request.Request(
            "https://api.ganjoor.net/api/ganjoor/poem/random",
            headers={"User-Agent": "Mozilla/5.0"},
        )
        with urllib.request.urlopen(request, timeout=20) as response:
            data = json.loads(response.read().decode("utf-8"))
        lines = [line.strip() for line in str(data.get("plainText") or "").splitlines() if line.strip()]
        if not lines:
            return None
        poet = str(data.get("fullTitle") or "").split("»")[0].strip() or "ناشناس"
        verses = "\n".join(html.escape(line) for line in lines[:4])
        return (
            f"{verses}\n\n"
            "سروده شده توسط\n"
            "——————————\n"
            f"👤 {html.escape(poet)}"
        )
    except Exception as exc:
        print(f"Poem API error: {exc}", file=sys.stderr, flush=True)
        return None



def fetch_word_meaning(word: str) -> str | None:
    """معنی کلمه از دیکشنری آبادیس (دهخدا، معین و...)."""
    try:
        url = "https://abadis.ir/fatofa/" + urllib.parse.quote(word) + "/"
        request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(request, timeout=20) as response:
            page = response.read().decode("utf-8", "ignore")
        page = re.sub(r"<script.*?</script>|<style.*?</style>", "", page, flags=re.S)
        text = html.unescape(re.sub(r"<[^>]+>", "\n", page))
        lines = [line.strip() for line in text.splitlines() if line.strip()]
        if word not in lines:
            return None
        start = lines.index(word)
        lines = lines[start:]
        pronunciation = ""
        if len(lines) > 1 and lines[1].startswith("/"):
            pronunciation = lines[1]
        sections: dict[str, list[str]] = {}
        current = None
        headers = {"برابر پارسی", "مترادف " + word, "متضاد " + word, "لغت نامه دهخدا",
                   "فرهنگ فارسی", "فرهنگ معین", "فرهنگ عمید", "پیشنهاد کاربران", "معنی انگلیسی"}
        for line in lines[1:]:
            if line in {"دنبال کنید", "حمایت شده", "دیکشنری آبادیس", "+ عکس و لینک"}:
                current = None
                continue
            if line in headers:
                current = line
                sections.setdefault(current, [])
                continue
            if current and line != ":":
                sections[current].append(line)
        parts = [f"<b>{html.escape(word)}</b>" + (f"/{html.escape(pronunciation.strip('/'))}/" if pronunciation else "")]
        for header in ("برابر پارسی", "مترادف " + word, "متضاد " + word):
            if sections.get(header):
                value = " ".join(sections[header]).lstrip(": ").strip()
                parts.append(f"{header} :\n{html.escape(value[:300])}")
        parts.append("——————————")
        if sections.get("لغت نامه دهخدا"):
            dehkhoda = " ".join(sections["لغت نامه دهخدا"])[:700]
            parts.append(f"📜 معنی {html.escape(word)} در فرهنگ دهخدا 📜\n{html.escape(dehkhoda)}")
        for header in ("فرهنگ معین", "فرهنگ عمید", "فرهنگ فارسی"):
            if sections.get(header):
                value = " ".join(sections[header])[:400]
                parts.append(f"📖 {header} :\n{html.escape(value)}")
                break
        suggestions = [line for line in sections.get("پیشنهاد کاربران", []) if 15 <= len(line) <= 120][:3]
        if suggestions:
            parts.append("——————————")
            parts.append(f"📌 معنی {html.escape(word)} در تعاریف تایید نشده\n")
            parts.extend(f"● {html.escape(line)}" for line in suggestions)
        if len(parts) <= 2:
            return None
        return "\n\n".join(parts)[:3500]
    except Exception as exc:
        print(f"Meaning API error: {exc}", file=sys.stderr, flush=True)
        return None



WEATHER_CODES = {
    0: ("☀️", "صاف"), 1: ("🌤", "عمدتاً صاف"), 2: ("⛅", "نیمه‌ابری"), 3: ("☁️", "ابری"),
    45: ("🌫", "مه"), 48: ("🌫", "مه یخ‌زده"),
    51: ("🌦", "نم‌نم باران خفیف"), 53: ("🌦", "نم‌نم باران"), 55: ("🌧", "نم‌نم باران شدید"),
    56: ("🌧", "باران یخ‌زده خفیف"), 57: ("🌧", "باران یخ‌زده"),
    61: ("🌧", "باران خفیف"), 63: ("🌧", "باران"), 65: ("🌧", "باران شدید"),
    66: ("🌧", "باران یخ‌زده خفیف"), 67: ("🌧", "باران یخ‌زده شدید"),
    71: ("🌨", "برف خفیف"), 73: ("❄️", "برف"), 75: ("❄️", "برف شدید"), 77: ("🌨", "دانه‌های برف"),
    80: ("🌦", "رگبار خفیف"), 81: ("🌧", "رگبار"), 82: ("⛈", "رگبار شدید"),
    85: ("🌨", "رگبار برف خفیف"), 86: ("❄️", "رگبار برف شدید"),
    95: ("⛈", "رعد و برق"), 96: ("⛈", "رعد و برق با تگرگ خفیف"), 99: ("⛈", "رعد و برق با تگرگ شدید"),
}


def fetch_weather(city: str) -> str | None:
    """آب‌وهوای دقیق از Open-Meteo."""
    try:
        geo_url = ("https://geocoding-api.open-meteo.com/v1/search?name="
                   + urllib.parse.quote(city) + "&count=1&language=fa&format=json")
        request = urllib.request.Request(geo_url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(request, timeout=20) as response:
            geo = json.loads(response.read().decode("utf-8"))
        results = geo.get("results") or []
        if not results:
            return None
        place = results[0]
        forecast_url = (
            "https://api.open-meteo.com/v1/forecast"
            f"?latitude={place['latitude']}&longitude={place['longitude']}"
            "&current=temperature_2m,relative_humidity_2m,apparent_temperature,weather_code,wind_speed_10m"
            "&daily=temperature_2m_max,temperature_2m_min,weather_code"
            f"&timezone={urllib.parse.quote(place.get('timezone') or 'Asia/Tehran')}&forecast_days=3"
        )
        request = urllib.request.Request(forecast_url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(request, timeout=20) as response:
            data = json.loads(response.read().decode("utf-8"))
        current = data.get("current") or {}
        daily = data.get("daily") or {}
        emoji, label = WEATHER_CODES.get(int(current.get("weather_code", 0)), ("🌡", "نامشخص"))
        name = place.get("name") or city
        region = place.get("admin1") or place.get("country") or ""
        lines = [
            f"{emoji} <b>هواشناسی {html.escape(str(name))}</b>" + (f" — {html.escape(str(region))}" if region else ""),
            "━━━━━━━━━━━━━━",
            "",
            f"🌡 دما: <b>{current.get('temperature_2m')}°</b> (حس واقعی: {current.get('apparent_temperature')}°)",
            f"{emoji} وضعیت: <b>{label}</b>",
            f"💧 رطوبت: <b>{current.get('relative_humidity_2m')}٪</b>",
            f"💨 سرعت باد: <b>{current.get('wind_speed_10m')} کیلومتر بر ساعت</b>",
            "",
            "📅 <b>پیش‌بینی:</b>",
        ]
        day_names = ["امروز", "فردا", "پس‌فردا"]
        for i in range(min(3, len(daily.get("time", [])))):
            day_emoji, day_label = WEATHER_CODES.get(int(daily["weather_code"][i]), ("🌡", ""))
            lines.append(
                f"{day_names[i]}: {day_emoji} {day_label} — "
                f"کمینه {daily['temperature_2m_min'][i]}° / بیشینه {daily['temperature_2m_max'][i]}°"
            )
        return "\n".join(lines)
    except Exception as exc:
        print(f"Weather API error: {exc}", file=sys.stderr, flush=True)
        return None


def fetch_random_joke() -> str | None:
    """جوک فارسی تصادفی از API کدبازان."""
    try:
        request = urllib.request.Request(
            "https://api.codebazan.ir/jok/", headers={"User-Agent": "Mozilla/5.0"}
        )
        with urllib.request.urlopen(request, timeout=15) as response:
            joke = response.read().decode("utf-8", "ignore").strip()
        joke = re.sub(r"\n{3,}", "\n\n", joke)
        return joke[:1500] if len(joke) >= 10 else None
    except Exception as exc:
        print(f"Joke API error: {exc}", file=sys.stderr, flush=True)
        return None


def fetch_random_bio() -> str | None:
    """متن بیو تصادفی از API کدبازان."""
    try:
        request = urllib.request.Request(
            "https://api.codebazan.ir/bio/", headers={"User-Agent": "Mozilla/5.0"}
        )
        with urllib.request.urlopen(request, timeout=15) as response:
            bio = response.read().decode("utf-8", "ignore").strip()
        return bio[:500] if len(bio) >= 5 else None
    except Exception as exc:
        print(f"Bio API error: {exc}", file=sys.stderr, flush=True)
        return None



FONT_SUFFIXES = [
    "َِـ", "ـۘۘ", "َـٖٖـۘۘـ", "ـــ", "ـެـެِэٖٖـ", "‌ـ‌ـ‌ـ‌ـ",
    "ـ۪۪ـؒؔـ۪۪ـِْـωـ", "ـََـََـََـ", "ـٜٜـٍٍـٜٜـٜۘـٜٓـٍٜ", "ـ﹏ـ",
    "ـ‌َ❁ٜ۪ـ", "ـٖٖـۘۘ℘ـʘ‌‌", "ـ෴ِْ", "ـًٍʘًٍʘـ", "ـؒؔـٓٓـؒؔ◌‌‌◌",
    "ـؒؔـٜٜঊٌٍـ↯ـٜٜـٍٍـ", "ـؒؔـؒؔـَؔ௸", "ٜٜــؕؕـٜٜـٜٜ✿", "َِـَِـَِـ",
    "ـٰٖـۘۘـــٍٰـ", "ـ‌‌ـ۪ٜـ۪ٜ❀", "ـٜ۪◌‌‌✾", "ـ‌‌ــؒؔـ‌‌ـ", "ٰٖـٰٖ℘ـ‌َ✾ـ",
    "❈ۣۣـ🍁ـ", "ْஓ‌ঠৡ", "ًٍـًٍـَؔ✯ًٍ", "ـؒؔـؒؔـ۪۪ـؒؔـؒؔـ‌ົ້◌ฺฺಹ۪۪",
    "ٰٓـؒؔـ۪۪ঊ۝", "ـ‌‌ـ‌‌ـ‌‌ـ✺۠۠➤", "ٖـٖٗ⸭ـٖٖٗـٖٗ⸭", "ـٍ‌ــٍ‌❉",
    "ـْْـْْـْْ", "ـِْـَِ➲َِனِِ↝", "ـ‌‌ـ‌‌✭", "ـًٍـؒؔـؒؔ⸙ؒৡ✪",
    "ـ◎۪۪❖ु", "ـٌْ‌ٍٖـ۪ٓ", "ِْ❉ِْ", "❅ـ۪۪ـؒؔـؒؔـ۪۪ـؒؔـؒؔ❢",
    "ٖؒـؒؔـٰٰـٖٖ", "ـ۪ٜـ۪ٜـ۪ٜـ۪ٜـ۪ٜـ۪ٜـ۪ٜ", "̈́ـ̈́ـ̈́ـ̈́ـ",
    "ـ͜͡ــؒؔـ͜͝ـ", "ـैـ۪ٜـ۪ٜـ۪ٜ❀͜͡ــؒؔ", "ـ͜͝ـ͜͝ـ͜͝ـ✺۠۠➤", "ـ͜͡ـ͜͡✭",
]


def fetch_font_styles(text: str) -> list[str]:
    """فونت‌های تزئینی: اول از API کدبازان، بعد سبک‌های داخلی."""
    styles: list[str] = []
    try:
        url = "https://api.codebazan.ir/font/?type=fa&text=" + urllib.parse.quote(text)
        request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(request, timeout=15) as response:
            data = json.loads(response.read().decode("utf-8"))
        result = data.get("Result") or {}
        for key in sorted(result, key=lambda k: int(k) if str(k).isdigit() else 99):
            value = str(result[key]).strip()
            if value and value not in styles:
                styles.append(value)
    except Exception as exc:
        print(f"Font API error: {exc}", file=sys.stderr, flush=True)
    for suffix in FONT_SUFFIXES:
        styled = "".join(char if char.isspace() else char + suffix for char in text)
        if styled not in styles:
            styles.append(styled)
    return styles[:50]


MUTE_PERMISSIONS = {
    "can_send_messages": False,
    "can_send_audios": False,
    "can_send_documents": False,
    "can_send_photos": False,
    "can_send_videos": False,
    "can_send_video_notes": False,
    "can_send_voice_notes": False,
    "can_send_polls": False,
    "can_send_other_messages": False,
    "can_add_web_page_previews": False,
    "can_change_info": False,
    "can_invite_users": False,
    "can_pin_messages": False,
    "can_manage_topics": False,
}

UNMUTE_PERMISSIONS = {
    "can_send_messages": True,
    "can_send_audios": True,
    "can_send_documents": True,
    "can_send_photos": True,
    "can_send_videos": True,
    "can_send_video_notes": True,
    "can_send_voice_notes": True,
    "can_send_polls": True,
    "can_send_other_messages": True,
    "can_add_web_page_previews": True,
    "can_change_info": False,
    "can_invite_users": True,
    "can_pin_messages": False,
    "can_manage_topics": False,
}


LOCK_PAGES: list[list[list[tuple[str, str]]]] = [
    [
        [("links", "لینک"), ("hyperlinks", "هایپر لینک")],
        [("usernames", "یوزرنیم"), ("hashtags", "هشتگ")],
        [("text", "نوشتار"), ("service", "سرویس تلگرام")],
        [("emoji", "ایموجی"), ("profanity", "فحش")],
        [("forwards", "فوروارد"), ("inline_buttons", "دکمه شیشه‌ای")],
        [("games", "بازی"), ("anonymous", "هویت مخفی")],
        [("add_bots", "اد کردن ربات"), ("bots", "ربات")],
        [("edited_messages", "ویرایش پیام"), ("edited_media", "ویرایش رسانه")],
    ],
    [
        [("photos", "عکس"), ("videos", "فیلم")],
        [("audio", "آهنگ"), ("files", "فایل")],
        [("gifs", "گیف"), ("stickers", "استیکر")],
        [("location", "مکان"), ("contacts", "مخاطب")],
        [("commands", "دستورات"), ("animated_stickers", "استیکر متحرک")],
        [("video_notes", "فیلم سلفی"), ("voice", "ویس")],
    ],
    [
        [("bot_commands", "کامند")],
        [("new_members", "عضو جدید"), ("mentions", "منشن")],
        [("replies", "ریپلای"), ("spoiler", "اسپویلر")],
        [("external_replies", "ریپلای خارجی")],
        [("polls", "نظرسنجی"), ("stories", "استوری")],
    ],
]

PROFANITY_WORDS = {
    "کسکش", "کصکش", "جنده", "مادرجنده", "خواهرجنده", "کونی", "کص", "کس", "کیر",
    "خایه", "حرومزاده", "حرامزاده", "بیناموس", "بی‌ناموس", "پدرسوخته", "مادرقحبه",
    "قحبه", "فاحشه", "لاشی", "دیوث", "گوه", "عن", "ریدم", "کصخل", "کسخل", "احمق",
    "خر", "گاو", "سگ", "حیوان", "نفهم", "بیشعور", "بی‌شعور", "آشغال", "کثافت",
}


def default_group_state() -> dict:
    return {
        "anti_spam": True,
        "captcha": False,
        "welcome": True,
        "welcome_text": "سلام {name} 👋 خوش اومدی به {group}، چطوری؟ 😊",
        "rules_text": "",
        "group_locked": False,
        "delete_service": False,
        "warning_limit": 3,
        "warning_punishment": "mute",
        "night_mode": {"enabled": False, "start": "23:00", "end": "07:00"},
        "locks": {
            key: False
            for page in LOCK_PAGES
            for row in page
            for key, _label in row
        },
        "banned_words": [],
        "forced_membership": "",
        "forced_invite": 0,
        "warnings": {},
        "muted": {},
        "banned": {},
        "user_messages": {},
        "vip": {},
        "exempt": {},
        "auto_replies": {},
        "allowed_usernames": [],
        "allowed_forwards": [],
        "scheduled_posts": [],
        "talk_mode": "smart",
        "language": "fa",
        "chat_memory": {},
        "invite_counts": {},
        "invite_required": {},
        "stats": {"messages": 0, "joins": 0, "deleted": 0},
    }


class TelegramBot:
    def __init__(self, token: str) -> None:
        self.token = token
        self.bot_id: int | None = None
        self.state_lock = threading.RLock()
        self.state: dict = self.load_state()
        self.message_times: dict[tuple[int, int], deque[float]] = defaultdict(deque)
        self.membership_cache: dict[tuple[str, int], tuple[float, bool]] = {}
        self.notice_times: dict[tuple[int, int, str], float] = {}
        self.night_announced: dict[str, bool] = {}
        self.started_at = time.time()
        self.owner_pending_broadcast = False
        self.owner_broadcast_text = ""
        self.owner_pending_group_message: int | None = None
        self.recent_joins: dict[tuple[int, int], float] = {}
        self.open_panels: dict[tuple[int, int], float] = {}
        self.state.setdefault("users", {})
        self.state.setdefault("bot_enabled", True)
        self.state.setdefault("talker_enabled", True)

    # ---------- state ----------
    def db_connect(self):
        if not DATABASE_URL:
            raise RuntimeError("DATABASE_URL is not set")
        import psycopg
        return psycopg.connect(DATABASE_URL)

    def load_state(self) -> dict:
        try:
            with self.db_connect() as conn:
                with conn.cursor() as cur:
                    cur.execute("CREATE TABLE IF NOT EXISTS bot_state (id INTEGER PRIMARY KEY, data JSONB NOT NULL, updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW())")
                    cur.execute("SELECT data FROM bot_state WHERE id = 1")
                    row = cur.fetchone()
                conn.commit()
            if row and isinstance(row[0], dict):
                return row[0]
        except Exception as exc:
            print(f"State load error: {exc}", file=sys.stderr, flush=True)
            raise
        return {"groups": {}}

    def save_state(self) -> None:
        try:
            with self.state_lock:
                snapshot = json.dumps(self.state, ensure_ascii=False)
            with self.db_connect() as conn:
                with conn.cursor() as cur:
                    cur.execute("CREATE TABLE IF NOT EXISTS bot_state (id INTEGER PRIMARY KEY, data JSONB NOT NULL, updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW())")
                    cur.execute("INSERT INTO bot_state (id, data, updated_at) VALUES (1, %s::jsonb, NOW()) ON CONFLICT (id) DO UPDATE SET data = EXCLUDED.data, updated_at = NOW()", (snapshot,))
                conn.commit()
        except Exception as exc:
            print(f"State save error: {exc}", file=sys.stderr, flush=True)

    def send_backup(self) -> None:
        if not OWNER_ID:
            return
        self.save_state()
        with self.state_lock:
            payload = json.dumps(self.state, ensure_ascii=False, indent=2).encode("utf-8")
        boundary = "----muse" + uuid.uuid4().hex
        filename = "backup-" + datetime.now(TEHRAN_TZ).strftime("%Y%m%d-%H%M%S") + ".json"
        body = b""
        body += f"--{boundary}\r\nContent-Disposition: form-data; name=\"chat_id\"\r\n\r\n{OWNER_ID}\r\n".encode()
        body += f"--{boundary}\r\nContent-Disposition: form-data; name=\"caption\"\r\n\r\nبکاپ خودکار ساعتی ربات مدیریت گروه\r\n".encode("utf-8")
        body += f"--{boundary}\r\nContent-Disposition: form-data; name=\"document\"; filename=\"{filename}\"\r\nContent-Type: application/json\r\n\r\n".encode()
        body += payload + f"\r\n--{boundary}--\r\n".encode()
        request = urllib.request.Request(f"{API_ROOT}/bot{self.token}/sendDocument", data=body, headers={"Content-Type": f"multipart/form-data; boundary={boundary}"}, method="POST")
        with urllib.request.urlopen(request, timeout=60) as response:
            result = json.loads(response.read().decode("utf-8"))
        if not result.get("ok"):
            raise RuntimeError(f"Telegram API error in sendDocument: {result}")

    def backup_loop(self) -> None:
        while True:
            time.sleep(3600)
            try:
                self.send_backup()
            except Exception as exc:
                print(f"Backup error: {exc}", file=sys.stderr, flush=True)

    def group_state(self, chat_id: int) -> dict:
        groups = self.state.setdefault("groups", {})
        state = groups.setdefault(str(chat_id), default_group_state())
        defaults = default_group_state()
        for key, value in defaults.items():
            if key not in state:
                state[key] = value
        if state.get("rules_text") == "📜 قوانین گروه هنوز تنظیم نشده.":
            state["rules_text"] = ""
        if state.get("welcome_text") == "👋 {name} عزیز، به گروه {group} خوش اومدی!":
            state["welcome_text"] = "سلام {name} 👋 خوش اومدی به {group}، چطوری؟ 😊"
        # Migrate the old combined locks to the detailed ones.
        if state["locks"].pop("media", False):
            for key in ("photos", "videos", "files", "gifs", "voice", "audio", "video_notes"):
                state["locks"][key] = True
        if "location" not in state["locks"] and state["locks"].get("contacts"):
            state["locks"]["location"] = True
        for key, value in defaults["locks"].items():
            state["locks"].setdefault(key, value)
        for key, value in defaults["stats"].items():
            state["stats"].setdefault(key, value)
        return state

    # ---------- Telegram API ----------
    def call(self, method: str, payload: dict | None = None, timeout: int = 35) -> dict:
        url = f"{API_ROOT}/bot{self.token}/{method}"
        data = json.dumps(payload or {}).encode("utf-8")
        request = urllib.request.Request(
            url,
            data=data,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(request, timeout=timeout) as response:
            result = json.loads(response.read().decode("utf-8"))
        if not result.get("ok"):
            raise RuntimeError(f"Telegram API error in {method}: {result}")
        return result["result"]

    def group_language(self, chat_id: int) -> str:
        return self.chat_language(chat_id)

    def chat_language(self, chat_id: int) -> str:
        group = self.state.get("groups", {}).get(str(chat_id)) or {}
        user = self.state.get("users", {}).get(str(chat_id)) or {}
        language = group.get("language") or user.get("language", "fa")
        return language if language in LANGUAGES else "fa"

    def send_message(
        self,
        chat_id: int,
        text: str,
        reply_markup: dict | None = None,
        reply_to_message_id: int | None = None,
    ) -> dict:
        language = self.group_language(chat_id)
        text = translate_ui(text, language)
        reply_markup = translate_keyboard(reply_markup, language)
        payload: dict = {
            "chat_id": chat_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        }
        if reply_markup:
            payload["reply_markup"] = reply_markup
        if reply_to_message_id is not None:
            payload["reply_to_message_id"] = reply_to_message_id
            payload["allow_sending_without_reply"] = True
        return self.call("sendMessage", payload)

    @staticmethod
    def rich_blocks(text: str, reply_markup: dict | None = None) -> list[dict]:
        """Build Rich Message blocks with the buttons inside the message body.

        This is the Bot API 10.3 style used by bots like TGGuard: the
        buttons are pill-shaped and live inside the text bubble instead of
        in an inline keyboard below the message.
        """
        plain = html.unescape(re.sub(r"<[^>]+>", "", text))
        blocks: list[dict] = []
        for line in plain.split("\n"):
            line = line.strip()
            if line:
                blocks.append({"type": "paragraph", "text": line})
        rows = (reply_markup or {}).get("inline_keyboard") or []
        for row in rows:
            buttons = []
            for button in row:
                rich_button = {"text": button["text"]}
                if button.get("callback_data"):
                    rich_button["callback_data"] = button["callback_data"]
                elif button.get("url"):
                    rich_button["url"] = button["url"]
                if button.get("style"):
                    rich_button["style"] = button["style"]
                buttons.append(rich_button)
            if buttons:
                blocks.append({"type": "buttons", "buttons": buttons, "align": "center"})
        return blocks

    def send_rich_message(
        self,
        chat_id: int,
        text: str,
        reply_markup: dict | None = None,
        reply_to_message_id: int | None = None,
    ) -> dict:
        language = self.group_language(chat_id)
        text = translate_ui(text, language)
        reply_markup = translate_keyboard(reply_markup, language)
        payload: dict = {
            "chat_id": chat_id,
            "rich_message": {"blocks": self.rich_blocks(text, reply_markup), "is_rtl": language in {"fa", "ar"}},
        }
        if reply_to_message_id is not None:
            payload["reply_parameters"] = {
                "message_id": reply_to_message_id,
                "allow_sending_without_reply": True,
            }
        return self.call("sendRichMessage", payload)

    def send_panel_message(
        self,
        chat_id: int,
        text: str,
        reply_markup: dict | None = None,
        reply_to_message_id: int | None = None,
    ) -> dict:
        try:
            return self.send_rich_message(chat_id, text, reply_markup, reply_to_message_id)
        except Exception:
            # Older clients / API errors: fall back to a classic inline keyboard.
            return self.send_message(chat_id, text, reply_markup, reply_to_message_id)

    def edit_message(self, chat_id: int, message_id: int, text: str, reply_markup: dict | None = None) -> None:
        language = self.group_language(chat_id)
        text = translate_ui(text, language)
        reply_markup = translate_keyboard(reply_markup, language)
        try:
            self.call(
                "editMessageText",
                {
                    "chat_id": chat_id,
                    "message_id": message_id,
                    "rich_message": {"blocks": self.rich_blocks(text, reply_markup), "is_rtl": language in {"fa", "ar"}},
                },
            )
            return
        except Exception:
            pass
        payload: dict = {
            "chat_id": chat_id,
            "message_id": message_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        }
        if reply_markup:
            payload["reply_markup"] = reply_markup
        try:
            self.call("editMessageText", payload)
        except Exception:
            # If the panel message cannot be edited, send a fresh one.
            self.send_panel_message(chat_id, text, reply_markup)

    def delete_message(self, chat_id: int, message_id: int) -> bool:
        try:
            self.call("deleteMessage", {"chat_id": chat_id, "message_id": message_id})
            return True
        except Exception:
            return False

    def chat_member_status(self, chat_id: int | str, user_id: int) -> str:
        member = self.call("getChatMember", {"chat_id": chat_id, "user_id": user_id})
        return str(member.get("status", ""))

    def is_admin(self, chat_id: int, user_id: int) -> bool:
        # علی، مالک و سازنده ربات، تو همه گروه‌ها ادمین حساب می‌شه
        if user_id == OWNER_ID:
            return True
        try:
            return self.chat_member_status(chat_id, user_id) in {"creator", "administrator"}
        except Exception:
            return False

    def restrict_user(self, chat_id: int, user_id: int, muted: bool, until_date: int | None = None) -> None:
        payload: dict = {
            "chat_id": chat_id,
            "user_id": user_id,
            "permissions": MUTE_PERMISSIONS if muted else UNMUTE_PERMISSIONS,
            "use_independent_chat_permissions": True,
        }
        if until_date:
            payload["until_date"] = until_date
        self.call("restrictChatMember", payload)

    # ---------- panel ----------
    def panel_text(self, chat: dict) -> str:
        title = html.escape(chat.get("title") or "گروه")
        return f"╮── <b>پنل مدیریت</b> {title}"

    def panel_keyboard(self, state: dict) -> dict:
        return {"inline_keyboard": [
            [{"text": "📊 آمار و گزارش", "callback_data": "panel:section:stats", "style": "success"},
             {"text": "🧰 تنظیمات", "callback_data": "panel:section:settings", "style": "primary"}],
            [{"text": "📚 راهنما", "callback_data": "panel:section:help", "style": "success"},
             {"text": "⚙️ تنظیمات پیشرفته", "callback_data": "panel:advanced", "style": "primary"}],
            [{"text": "بستن پنل ❌", "callback_data": "panel:close", "style": "danger"}],
        ]}

    def advanced_panel_text(self, state: dict) -> str:
        welcome = "فعال" if state.get("welcome", True) else "غیرفعال"
        rules = "فعال" if str(state.get("rules_text") or "").strip() else "غیرفعال"
        anti_spam = "فعال" if state.get("anti_spam", True) else "غیرفعال"
        return (
            "╮── ⚙️ <b>تنظیمات پیشرفته</b>\n\n"
            "┐─ 🏓 <b>وضعیت</b>\n"
            f"<b>• خوش‌ آمدگویی:</b> {welcome}\n"
            f"<b>• قوانین:</b> {rules}\n"
            f"<b>• ضد اسپم:</b> {anti_spam}\n"
            "┘─ 👇 <b>لطفا بخش مورد نظر را انتخاب کنید:</b>"
        )

    def advanced_panel_keyboard(self, state: dict) -> dict:
        anti_spam = "روشن" if state.get("anti_spam", True) else "خاموش"
        return {"inline_keyboard": [
            [{"text": "اخطارها ⚠️", "callback_data": "panel:section:warnings", "style": "primary"},
             {"text": "سکوت 🔇", "callback_data": "panel:section:mute", "style": "primary"}],
            [{"text": "قفل‌ها 🔒", "callback_data": "panel:section:locks", "style": "primary"},
             {"text": "عضویت اجباری 📣", "callback_data": "panel:section:forced_membership", "style": "primary"}],
            [{"text": "دعوت اجباری 👥", "callback_data": "panel:section:forced_invite", "style": "primary"},
             {"text": "ادمین‌ها 👮", "callback_data": "panel:section:admins", "style": "primary"}],
            [{"text": "کلمات ممنوعه 🚫", "callback_data": "panel:section:banned_words", "style": "primary"},
             {"text": f"ضد اسپم: {anti_spam} 🛡️", "callback_data": "panel:toggle:anti_spam", "style": "primary"}],
            [{"text": "کپچای ورود 🧩", "callback_data": "panel:section:captcha", "style": "primary"},
             {"text": "خوش‌آمد و قوانین 👋", "callback_data": "panel:section:welcome", "style": "primary"}],
            [{"text": "سخنگو 💬", "callback_data": "panel:section:talker", "style": "primary"},
             {"text": "لیست‌ها 📋", "callback_data": "panel:section:lists", "style": "primary"}],
            [{"text": "شعر 📜", "callback_data": "panel:section:poem", "style": "primary"},
             {"text": f"🌍 زبان: {LANGUAGES.get(state.get('language', 'fa'), LANGUAGES['fa'])}", "callback_data": "panel:section:language", "style": "primary"}],
            [{"text": "بازگشت ↸", "callback_data": "panel:main", "style": "danger"},
             {"text": "بستن پنل ❌", "callback_data": "panel:close", "style": "danger"}],
        ]}

    @staticmethod
    def back_keyboard(extra_rows: list[list[dict]] | None = None, parent: str = "panel:advanced") -> dict:
        rows = list(extra_rows or [])
        rows.append(
            [
                {"text": "بازگشت ↸", "callback_data": parent, "style": "danger"},
                {"text": "بستن پنل ❌", "callback_data": "panel:close", "style": "danger"},
            ]
        )
        return {"inline_keyboard": rows}

    @staticmethod
    def on_off(value: bool) -> str:
        return "روشن ✅" if value else "خاموش ❌"

    @staticmethod
    def muted_name(value) -> str:
        if isinstance(value, dict):
            return str(value.get("name") or "کاربر")
        return str(value)

    @staticmethod
    def night_mode_active(state: dict, now: datetime | None = None) -> bool:
        night = state.get("night_mode") or {}
        if not night.get("enabled"):
            return False
        tehran = timezone(timedelta(hours=3, minutes=30))
        current = (now or datetime.now(tehran)).strftime("%H:%M")
        start = str(night.get("start") or "23:00")
        end = str(night.get("end") or "07:00")
        if start == end:
            return False
        if start < end:
            return start <= current < end
        return current >= start or current < end

    def section_content(self, section: str, chat: dict, state: dict, page: int = 1) -> tuple[str, dict]:
        chat_id = chat["id"]
        title = html.escape(chat.get("title") or "گروه")
        parent = "panel:main" if section in {"settings", "stats", "help"} else "panel:advanced"

        if section == "mute":
            muted = state.get("muted", {})
            banned = state.get("banned", {})
            people = {}
            for user_id, value in muted.items():
                people[str(user_id)] = {"name": self.muted_name(value), "status": ["سکوت"], "until": value.get("until") if isinstance(value, dict) else None}
            for user_id, name in banned.items():
                item = people.setdefault(str(user_id), {"name": str(name), "status": [], "until": None})
                if "بن" not in item["status"]:
                    item["status"].append("بن")
            if people:
                def person_line(user_id, info):
                    status = " ، ".join(info["status"])
                    if info.get("until"):
                        remaining = int(info["until"]) - int(time.time())
                        if remaining > 0:
                            status += f" ({max(1, remaining // 60)} دقیقه)"
                    return f"• {html.escape(str(info['name']))} – <code>{html.escape(str(user_id))}</code> ({status})"
                lines = "\n".join(person_line(user_id, info) for user_id, info in list(people.items())[:20])
            else:
                lines = "فعلاً کسی سکوت یا بن نشده."
            text = (
                "╮── 🔇 <b>تنظیمات پیشرفته سکوت</b>\n"
                "┐─ 📚 <b>دستورها</b>\n"
                "<b>• برای سکوت دادن –</b> روی کاربر ریپلای کن و بنویس <code>سکوت</code>\n"
                "<b>• برای سکوت زمان‌دار –</b> روی کاربر ریپلای کن سپس:\n"
                "سکوت برحسب دقیقه – <code>سکوت 10 دقیقه</code>\n"
                "سکوت برحسب ساعت – <code>سکوت 2 ساعت</code>\n"
                "سکوت برحسب روزانه – <code>سکوت 1 روز</code>\n"
                "<b>• برای برداشتن سکوت –</b> روی کاربر ریپلای کن و بنویس <code>حذف سکوت</code>\n\n"
                "<b>• برای بن کردن –</b> روی کاربر ریپلای کن و بنویس <code>بن</code>\n"
                "┘─ <b>در این بخش شما قادر هستید\n"
                "کاربر را سکوت کنید و از گروه بن کنید:</b>\n\n"
                f"<blockquote>╮── <b>افرادی که سکوت و بن شدند:</b>\n{lines}</blockquote>"
            )
            extra = [[{"text": "🔊 حذف سکوت همه", "callback_data": "panel:unmute_all", "style": "success"}]] if muted else []
            return text, self.back_keyboard(extra, parent=parent)

        if section == "warnings":
            warnings = state.get("warnings", {})
            if warnings:
                lines = "\n".join(
                    f"• {html.escape(str(info.get('name', 'کاربر')))} – <code>{html.escape(str(user_id))}</code>"
                    for user_id, info in list(warnings.items())[:20]
                )
            else:
                lines = "فعلاً اخطاری ثبت نشده."
            limit = max(1, min(int(state.get("warning_limit") or 3), 10))
            punishment = "بن 🚫" if state.get("warning_punishment") == "ban" else "سکوت 🔇"
            text = (
                "╮── ⚠️ <b>تنظیمات پیشرفته اخطار‌ها</b>\n\n"
                "┐─ 📚 <b>دستورها</b>\n"
                "<b>• برای اخطار دادن –</b> روی کاربر ریپلای کن و <code>بنویس اخطار</code>\n"
                "<b>• برای حذف اخطار –</b> روی کاربر ریپلای کن و بنویس <code>حذف اخطار</code>\n"
                "┘─ <b>در این بخش شما قادر هستید\n"
                "تعداد اخطار و حالت اخطار را تنظیم کنید:</b>\n\n"
                "╮── افرادی که اخطار گرفتن:\n"
                f"<blockquote>{lines}</blockquote>"
            )
            extra = [
                [
                    {"text": "➖ حد اخطار", "callback_data": "panel:warn_limit:down", "style": "primary"},
                    {"text": f"حد اخطار: {limit}", "callback_data": "panel:warn_limit:noop", "style": "primary"},
                    {"text": "➕ حد اخطار", "callback_data": "panel:warn_limit:up", "style": "primary"},
                ],
                [{"text": f"مجازات اخطار: {punishment}", "callback_data": "panel:warn_punishment", "style": "danger" if punishment.startswith("بن") else "primary"}],
            ]
            if warnings:
                extra.append([{"text": "🧹 پاک کردن همه اخطارها", "callback_data": "panel:clear_warnings", "style": "danger"}])
            return text, self.back_keyboard(extra, parent=parent)

        if section == "locks":
            locks = state.get("locks", {})
            page = max(1, min(page, len(LOCK_PAGES)))
            rows = []
            for row in LOCK_PAGES[page - 1]:
                buttons = []
                for key, label in row:
                    if locks.get(key):
                        buttons.append({"text": f"✓ {label}", "callback_data": f"panel:lock:{key}:{page}", "style": "success"})
                    else:
                        buttons.append({"text": label, "callback_data": f"panel:lock:{key}:{page}"})
                rows.append(buttons)
            nav = []
            if page > 1:
                nav.append({"text": "◀ صفحه قبل", "callback_data": f"panel:locks:{page - 1}", "style": "danger"})
            if page < len(LOCK_PAGES):
                nav.append({"text": "صفحه بعد ▶", "callback_data": f"panel:locks:{page + 1}", "style": "danger"})
            if nav:
                rows.append(nav)
            rows.append([{"text": "بازگشت ↸", "callback_data": "panel:advanced", "style": "danger"}])
            page_names = {1: "بخش اول", 2: "بخش دوم", 3: "بخش سوم"}
            text = (
                "پنل تنظیمات گروه :\n"
                f"پنل اصلی ← قفل‌ها ← {page_names[page]}"
            )
            return text, {"inline_keyboard": rows}

        if section == "forced_membership":
            channel = state.get("forced_membership") or "تنظیم نشده"
            text = (
                "📣 <b>عضویت اجباری</b>\n\n"
                f"کانال فعلی: <b>{html.escape(str(channel))}</b>\n\n"
                "برای تنظیم، توی گروه بنویس:\n"
                "<code>عضویت اجباری @channel</code>\n\n"
                "برای خاموش کردن:\n"
                "<code>عضویت اجباری خاموش</code>\n\n"
                "ربات باید بتونه عضویت اعضا رو توی اون کانال بررسی کنه."
            )
            extra = []
            if state.get("forced_membership"):
                extra = [[{"text": "❌ خاموش کردن عضویت اجباری", "callback_data": "panel:disable_forced_membership", "style": "danger"}]]
            return text, self.back_keyboard(extra, parent=parent)

        if section == "forced_invite":
            count = int(state.get("forced_invite") or 0)
            current = f"{count} نفر" if count else "خاموش"
            text = (
                "👥 <b>دعوت اجباری</b>\n\n"
                f"وضعیت فعلی: <b>{current}</b>\n\n"
                "برای تنظیم، توی گروه بنویس:\n"
                "<code>دعوت اجباری 3</code>\n\n"
                "برای خاموش کردن:\n"
                "<code>دعوت اجباری خاموش</code>\n\n"
                "عضو جدید تا وقتی تعداد لازم رو دعوت نکنه، سکوت می‌مونه."
            )
            extra = []
            if count:
                extra = [[{"text": "❌ خاموش کردن دعوت اجباری", "callback_data": "panel:disable_forced_invite", "style": "danger"}]]
            return text, self.back_keyboard(extra, parent=parent)

        if section == "admins":
            try:
                admins = self.call("getChatAdministrators", {"chat_id": chat_id})
                lines = []
                for member in admins:
                    user = member.get("user") or {}
                    role = "مالک 👑" if member.get("status") == "creator" else "ادمین 👮"
                    lines.append(f"• {user_mention(user)} — {role}")
                body = "\n".join(lines) if lines else "ادمینی پیدا نشد."
            except Exception:
                body = "نتونستم لیست ادمین‌ها رو بگیرم. مطمئن شو ربات ادمین گروهه."
            return f"👮 <b>ادمین‌های گروه {title}</b>\n\n{body}", self.back_keyboard(parent=parent)

        if section == "settings":
            locks = state.get("locks", {})
            text = (
                "⚙️ <b>تنظیمات گروه</b>\n\n"
                f"🛡️ ضد اسپم: <b>{self.on_off(bool(state.get('anti_spam', True)))}</b>\n"
                f"🧩 کپچای ورود: <b>{self.on_off(bool(state.get('captcha')))}</b>\n"
                f"👋 خوش‌آمد: <b>{self.on_off(bool(state.get('welcome', True)))}</b>\n"
                f"🔐 قفل گروه: <b>{self.on_off(bool(state.get('group_locked')))}</b>\n"
                f"🧹 حذف پیام‌های سیستمی: <b>{self.on_off(bool(state.get('delete_service')))}</b>\n"
                f"🔒 قفل لینک: <b>{self.on_off(bool(locks.get('links')))}</b>\n"
                f"📣 عضویت اجباری: <b>{html.escape(str(state.get('forced_membership') or 'خاموش'))}</b>\n"
                f"👥 دعوت اجباری: <b>{state.get('forced_invite') or 'خاموش'}</b>\n"
                f"🌙 حالت شب: <b>{(str((state.get('night_mode') or {}).get('start', '23:00')) + ' تا ' + str((state.get('night_mode') or {}).get('end', '07:00'))) if (state.get('night_mode') or {}).get('enabled') else 'خاموش'}</b>"
                + (" (الان فعاله 🔐)" if self.night_mode_active(state) else "")
                + "\nبرای تنظیم حالت شب بنویس: <code>حالت شب ۲۳ تا ۷</code> — خاموش کردن: <code>حالت شب خاموش</code>"
            )
            rows = [
                [{"text": f"ضد اسپم: {self.on_off(bool(state.get('anti_spam', True)))}", "callback_data": "panel:toggle:anti_spam", "style": "success" if state.get('anti_spam', True) else "danger"}],
                [{"text": f"کپچای ورود: {self.on_off(bool(state.get('captcha')))}", "callback_data": "panel:toggle:captcha", "style": "success" if state.get('captcha') else "danger"}],
                [{"text": f"خوش‌آمد: {self.on_off(bool(state.get('welcome', True)))}", "callback_data": "panel:toggle:welcome", "style": "success" if state.get('welcome', True) else "danger"}],
                [{"text": f"قفل گروه: {self.on_off(bool(state.get('group_locked')))}", "callback_data": "panel:toggle:group_locked", "style": "success" if state.get('group_locked') else "danger"}],
                [{"text": f"حذف پیام سیستمی: {self.on_off(bool(state.get('delete_service')))}", "callback_data": "panel:toggle:delete_service", "style": "success" if state.get('delete_service') else "danger"}],
            ]
            if (state.get("night_mode") or {}).get("enabled"):
                rows.append([{"text": "🌙 خاموش کردن حالت شب", "callback_data": "panel:night_off", "style": "danger"}])
            return text, self.back_keyboard(rows, parent=parent)

        if section == "captcha":
            text = (
                "🧩 <b>کپچای ورود</b>\n\n"
                f"وضعیت: <b>{self.on_off(bool(state.get('captcha')))}</b>\n\n"
                "وقتی روشن باشه، عضو جدید اول سکوت می‌شه و ربات یه عکس می‌فرسته؛ باید از بین سه دکمه گزینه درست رو بزنه تا سکوتش برداشته بشه. اشتباه بزنه سکوت می‌مونه و بعد از سه اشتباه به عنوان ربات حذف می‌شه."
            )
            rows = [[{"text": f"کپچای ورود: {self.on_off(bool(state.get('captcha')))}", "callback_data": "panel:toggle:captcha", "style": "success" if state.get('captcha') else "danger"}]]
            return text, self.back_keyboard(rows, parent=parent)

        if section == "welcome":
            text = (
                "👋 <b>خوش‌آمد و قوانین</b>\n\n"
                f"خوش‌آمد: <b>{self.on_off(bool(state.get('welcome', True)))}</b>\n\n"
                f"<b>متن خوش‌آمد:</b>\n{html.escape(str(state.get('welcome_text', '')))}\n\n"
                f"<b>قوانین:</b>\n{html.escape(str(state.get('rules_text', '')))}\n\n"
                "برای تغییر متن‌ها توی گروه بنویس:\n"
                "<code>تنظیم خوش‌آمد متن دلخواه</code>\n"
                "<code>تنظیم قوانین متن دلخواه</code>"
            )
            rows = [[{"text": f"خوش‌آمد: {self.on_off(bool(state.get('welcome', True)))}", "callback_data": "panel:toggle:welcome", "style": "success" if state.get('welcome', True) else "danger"}]]
            return text, self.back_keyboard(rows, parent=parent)

        if section == "banned_words":
            words = state.get("banned_words", [])
            body = "\n".join(f"• <code>{html.escape(str(word))}</code>" for word in words[:30]) if words else "فعلاً کلمه ممنوعه‌ای ثبت نشده."
            text = (
                "🚫 <b>کلمات ممنوعه</b>\n\n"
                f"{body}\n\n"
                "برای افزودن توی گروه بنویس:\n"
                "<code>افزودن کلمه ممنوعه کلمه</code>\n\n"
                "برای حذف:\n"
                "<code>حذف کلمه ممنوعه کلمه</code>\n\n"
                "پیام‌های اعضای عادی که این کلمات رو داشته باشن حذف می‌شن."
            )
            return text, self.back_keyboard(parent=parent)

        if section == "stats":
            stats = state.get("stats", {})
            try:
                member_count = self.call("getChatMemberCount", {"chat_id": chat_id})
            except Exception:
                member_count = "نامشخص"
            warnings_total = sum(int(info.get("count", 0)) for info in state.get("warnings", {}).values())
            top = sorted(
                state.get("user_messages", {}).values(),
                key=lambda info: int(info.get("count", 0)),
                reverse=True,
            )[:5]
            top_lines = "\n".join(
                f"{index}. {html.escape(str(info.get('name', 'کاربر')))} — {info.get('count', 0)} پیام"
                for index, info in enumerate(top, 1)
            ) or "فعلاً آماری ثبت نشده."
            text = (
                "📊 <b>آمار و گزارش گروه</b>\n\n"
                f"📌 گروه: <b>{title}</b>\n"
                f"👥 تعداد اعضا: <b>{member_count}</b>\n"
                f"💬 پیام‌های شمرده‌شده: <b>{stats.get('messages', 0)}</b>\n"
                f"➕ ورودهای شمرده‌شده: <b>{stats.get('joins', 0)}</b>\n"
                f"🗑️ پیام‌های حذف‌شده با قوانین: <b>{stats.get('deleted', 0)}</b>\n"
                f"🔇 سکوت‌شده‌ها: <b>{len(state.get('muted', {}))}</b>\n"
                f"🚫 بن‌شده‌ها: <b>{len(state.get('banned', {}))}</b>\n"
                f"⚠️ مجموع اخطارها: <b>{warnings_total}</b>\n\n"
                f"🏆 <b>فعال‌ترین‌ها:</b>\n{top_lines}"
            )
            return text, self.back_keyboard(parent=parent)

        if section == "lists":
            try:
                admins = self.call("getChatAdministrators", {"chat_id": chat_id})
            except Exception:
                admins = []
            owners = [m for m in admins if m.get("status") == "creator"]
            managers = [m for m in admins if m.get("status") == "administrator"]
            text = (
                "📋 <b>لیست‌های گروه</b>\n"
                "~~~~~~~~~~~~~~~~\n"
                f"مالکین : {len(owners)}\n"
                f"مدیران : {len(managers)}\n"
                f"ویژه‌ها : {len(state.get('vip', {}))}\n"
                f"سکوت‌شدگان : {len(state.get('muted', {}))}\n"
                f"بن‌شدگان : {len(state.get('banned', {}))}\n"
                f"اخطارگرفتگان : {len(state.get('warnings', {}))}\n"
                f"معاف‌شدگان : {len(state.get('exempt', {}))}\n"
                f"کلمات فیلتر : {len(state.get('banned_words', []))}\n"
                f"کانال ویژه : {1 if state.get('forced_membership') else 0}\n"
                f"لیست پاسخ : {len(state.get('auto_replies', {}))}\n"
                "~~~~~~~~~~~~~~~~"
            )
            def btn(label, name):
                return {"text": f"• {label}", "callback_data": f"panel:list:{name}", "style": "primary"}
            rows = [
                [btn("مدیران", "managers"), btn("مالکین", "owners")],
                [btn("کلمات فیلتر", "filter_words"), btn("اعضای ویژه", "vip")],
                [btn("بن‌شده‌ها", "banned"), btn("سکوت‌شده‌ها", "muted")],
                [btn("لیست اخطار", "warnings"), btn("لیست معاف", "exempt")],
                [btn("پاسخ‌های خودکار", "auto_replies")],
                [btn("فوروارد مجاز", "allowed_forwards"), btn("یوزرنیم مجاز", "allowed_usernames")],
                [btn("پست زمانبندی شده", "scheduled")],
                [{"text": "بازگشت ↸", "callback_data": "panel:advanced", "style": "danger"}],
            ]
            return text, {"inline_keyboard": rows}

        if section == "poem":
            poem = fetch_random_poem()
            text = poem or "📜 الان نتونستم شعر بیارم؛ دوباره تلاش کن."
            rows = [[{"text": "📜 شعر بعدی", "callback_data": "panel:section:poem", "style": "success"}]]
            return text, self.back_keyboard(rows, parent=parent)

        if section == "talker":
            mode = state.get("talk_mode", "smart")
            labels = {"smart": "هوشمند 🧠", "always": "همیشه 💬", "off": "خاموش 🔕"}
            text = (
                "💬 <b>سخنگوی فارسی</b>\n"
                "━━━━━━━━━━━━━━\n\n"
                f"حالت فعلی: <b>{labels.get(mode, labels['smart'])}</b>\n\n"
                "🧠 <b>هوشمند:</b> وقتی کسی سلام کنه، صدات کنه یا ریپلای کنه جواب می‌ده.\n"
                "💬 <b>همیشه:</b> به همه پیام‌ها ریپلای می‌کنه و حرف می‌زنه.\n"
                "🔕 <b>خاموش:</b> ساکت می‌مونه و فقط مدیریت می‌کنه.\n\n"
                "جوک، فال، معما، دانستنی، تاس، سنگ‌کاغذقیچی و حساب‌کتاب هم بلده 😎"
            )
            rows = [[
                {"text": f"{'✓ ' if mode == key else ''}{label}", "callback_data": f"panel:talk:{key}",
                 "style": "success" if mode == key else "primary"}
                for key, label in labels.items()
            ]]
            return text, self.back_keyboard(rows, parent=parent)

        if section == "language":
            current = state.get("language", "fa")
            text = (
                "🌍 <b>زبان ربات</b>\n"
                "━━━━━━━━━━━━━━\n\n"
                f"زبان فعلی: <b>{LANGUAGES.get(current, LANGUAGES['fa'])}</b>\n\n"
                "زبان کل ربات و پاسخ‌های سخنگو با این انتخاب عوض می‌شه."
            )
            rows = [
                [{"text": f"{'✓ ' if current == code else ''}{label}", "callback_data": f"panel:lang:{code}",
                  "style": "success" if current == code else "primary"}]
                for code, label in LANGUAGES.items()
            ]
            return text, self.back_keyboard(rows, parent=parent)

        if section == "help":
            return HELP_TEXT, self.back_keyboard(parent=parent)

        return self.panel_text(chat), self.panel_keyboard(state)


    def list_content(self, name: str, chat: dict, state: dict) -> tuple[str, dict]:
        chat_id = chat["id"]
        back = [{"text": "بازگشت ↸", "callback_data": "panel:section:lists", "style": "danger"}]
        clearable = {"vip", "exempt", "filter_words", "muted", "banned", "warnings", "auto_replies", "allowed_usernames", "allowed_forwards", "scheduled"}

        def finish(title: str, body: str, hint: str = "") -> tuple[str, dict]:
            rows = []
            if name in clearable:
                rows.append([{"text": "🧹 پاک کردن همه", "callback_data": f"panel:list_clear:{name}", "style": "danger"}])
            rows.append(back)
            text = f"{title}\n\n{body}"
            if hint:
                text += f"\n\n{hint}"
            return text, {"inline_keyboard": rows}

        def people(mapping: dict) -> str:
            if not mapping:
                return "فعلاً کسی توی این لیست نیست."
            return "\n".join(
                f"• {html.escape(self.muted_name(person))} (<code>{user_id}</code>)"
                for user_id, person in list(mapping.items())[:30]
            )

        if name in {"owners", "managers"}:
            try:
                admins = self.call("getChatAdministrators", {"chat_id": chat_id})
            except Exception:
                admins = []
            wanted = "creator" if name == "owners" else "administrator"
            lines = [
                f"• {user_mention(member.get('user') or {})}"
                for member in admins if member.get("status") == wanted
            ]
            title = "👑 <b>مالکین گروه</b>" if name == "owners" else "👮 <b>مدیران گروه</b>"
            return finish(title, "\n".join(lines) or "کسی پیدا نشد.")
        if name == "vip":
            return finish("⭐ <b>اعضای ویژه</b>", people(state.get("vip", {})),
                          "عضو ویژه از قفل‌ها و فیلترها معافه.\nافزودن: ریپلای + <code>ویژه</code> — حذف: ریپلای + <code>حذف ویژه</code>")
        if name == "exempt":
            return finish("🕊️ <b>لیست معاف</b>", people(state.get("exempt", {})),
                          "معاف‌شده از قفل‌ها و فیلترها معافه.\nافزودن: ریپلای + <code>معاف</code> — حذف: ریپلای + <code>حذف معاف</code>")
        if name == "muted":
            return finish("🔇 <b>سکوت‌شده‌ها</b>", people(state.get("muted", {})),
                          "برداشتن سکوت یک نفر: ریپلای + <code>حذف سکوت</code>")
        if name == "banned":
            return finish("🚫 <b>بن‌شده‌ها</b>", people(state.get("banned", {})),
                          "حذف بن یک نفر: ریپلای + <code>حذف بن</code>")
        if name == "warnings":
            warnings = state.get("warnings", {})
            body = "\n".join(
                f"• {html.escape(str(info.get('name', 'کاربر')))}: {info.get('count', 0)} اخطار"
                for info in list(warnings.values())[:30]
            ) or "فعلاً اخطاری ثبت نشده."
            return finish("⚠️ <b>لیست اخطار</b>", body, "پاک کردن اخطار یک نفر: ریپلای + <code>حذف اخطار</code>")
        if name == "filter_words":
            words = state.get("banned_words", [])
            body = "\n".join(f"• <code>{html.escape(str(word))}</code>" for word in words[:30]) or "فعلاً کلمه‌ای ثبت نشده."
            return finish("🚫 <b>کلمات فیلتر</b>", body,
                          "افزودن: <code>افزودن کلمه ممنوعه کلمه</code>\nحذف: <code>حذف کلمه ممنوعه کلمه</code>")
        if name == "auto_replies":
            replies = state.get("auto_replies", {})
            body = "\n".join(
                f"• <code>{html.escape(str(trigger))}</code> ← {html.escape(str(response))}"
                for trigger, response in list(replies.items())[:30]
            ) or "فعلاً پاسخ خودکاری ثبت نشده."
            return finish("🤖 <b>پاسخ‌های خودکار</b>", body,
                          "افزودن: <code>پاسخ خودکار سلام = سلام علیکم</code>\nحذف: <code>حذف پاسخ سلام</code>")
        if name == "allowed_usernames":
            items = state.get("allowed_usernames", [])
            body = "\n".join(f"• <code>{html.escape(str(item))}</code>" for item in items[:30]) or "فعلاً یوزرنیم مجازی ثبت نشده."
            return finish("✅ <b>یوزرنیم مجاز</b>", body,
                          "این یوزرنیم‌ها حتی با قفل لینک و یوزرنیم هم مجازن.\nافزودن: <code>یوزرنیم مجاز @channel</code>\nحذف: <code>حذف یوزرنیم مجاز @channel</code>")
        if name == "allowed_forwards":
            items = state.get("allowed_forwards", [])
            body = "\n".join(f"• <code>{html.escape(str(item))}</code>" for item in items[:30]) or "فعلاً فوروارد مجازی ثبت نشده."
            return finish("✅ <b>فوروارد مجاز</b>", body,
                          "فوروارد از این کانال‌ها حتی با قفل فوروارد هم مجازه.\nافزودن: <code>فوروارد مجاز @channel</code>\nحذف: <code>حذف فوروارد مجاز @channel</code>")
        if name == "scheduled":
            posts = state.get("scheduled_posts", [])
            tehran = timezone(timedelta(hours=3, minutes=30))
            lines = []
            for post in posts[:20]:
                when = datetime.fromtimestamp(int(post.get("send_at", 0)), tehran).strftime("%m/%d %H:%M")
                repeat = " (هر روز)" if post.get("repeat") == "daily" else ""
                lines.append(f"• {when}{repeat} — {html.escape(str(post.get('text', ''))[:60])}")
            return finish("⏰ <b>پست‌های زمانبندی‌شده</b>", "\n".join(lines) or "فعلاً پستی زمانبندی نشده.",
                          "افزودن: <code>پست زمانبندی ۱۰ دقیقه متن پست</code>\nیا <code>پست زمانبندی ۱۸:۳۰ متن پست</code>\nیا روزانه: <code>پست زمانبندی هر روز ۱۸:۳۰ متن پست</code>")
        return self.section_content("lists", chat, state)

    def handle_panel_command(self, message: dict) -> None:
        chat = message.get("chat") or {}
        chat_id = chat["id"]
        sender = message.get("from") or {}
        message_id = message.get("message_id")

        if chat.get("type") not in {"group", "supergroup"}:
            self.send_message(
                chat_id,
                "🧰 پنل مدیریت فقط داخل گروه باز می‌شه.\nمنو با دکمه زیر ببر گروهت و اونجا بنویس <code>پنل</code>.",
                main_keyboard(),
                message_id,
            )
            return

        if not self.is_admin(chat_id, sender.get("id", 0)):
            self.send_message(
                chat_id,
                "⛔ پنل مدیریت فقط برای <b>ادمین‌ها و مالک گروه</b> باز می‌شه.",
                None,
                message_id,
            )
            return

        state = self.group_state(chat_id)
        self.save_state()
        result = self.send_panel_message(chat_id, self.panel_text(chat), self.panel_keyboard(state), message_id)
        if isinstance(result, dict) and result.get("message_id"):
            self.open_panels[(chat_id, result["message_id"])] = time.time()

    def handle_panel_callback(self, callback: dict, data: str) -> None:
        message = callback.get("message") or {}
        chat = message.get("chat") or {}
        chat_id = chat.get("id")
        message_id = message.get("message_id")
        clicker = callback.get("from") or {}

        if chat_id is None or message_id is None:
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            return

        if chat.get("type") not in {"group", "supergroup"} or not self.is_admin(chat_id, clicker.get("id", 0)):
            self.call(
                "answerCallbackQuery",
                {
                    "callback_query_id": callback["id"],
                    "text": "⛔ پنل مدیریت فقط برای ادمین‌ها و مالک گروهه.",
                    "show_alert": True,
                },
            )
            return

        self.open_panels[(chat_id, message_id)] = time.time()
        state = self.group_state(chat_id)
        parts = data.split(":")

        if data == "panel:close":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "پنل بسته شد ❌"})
            self.delete_message(chat_id, message_id)
            return

        if data == "panel:advanced":
            self.edit_message(chat_id, message_id, self.advanced_panel_text(state), self.advanced_panel_keyboard(state))
            return
        if data == "panel:main":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            self.edit_message(chat_id, message_id, self.panel_text(chat), self.panel_keyboard(state))
            return

        if len(parts) == 3 and parts[1] == "section":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            text, keyboard = self.section_content(parts[2], chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if len(parts) == 3 and parts[1] == "lang" and parts[2] in LANGUAGES:
            state["language"] = parts[2]
            self.save_state()
            self.call("answerCallbackQuery", {
                "callback_query_id": callback["id"],
                "text": translate_ui("زبان ربات تنظیم شد", parts[2]) + f": {LANGUAGES[parts[2]]}",
            })
            self.edit_message(chat_id, message_id, self.panel_text(chat), self.panel_keyboard(state))
            return

        if len(parts) == 3 and parts[1] == "talk" and parts[2] in {"smart", "always", "off"}:
            state["talk_mode"] = parts[2]
            self.save_state()
            labels = {"smart": "هوشمند 🧠", "always": "همیشه 💬", "off": "خاموش 🔕"}
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": f"سخنگو: {labels[parts[2]]}"})
            text, keyboard = self.section_content("talker", chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if len(parts) == 3 and parts[1] == "list":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            text, keyboard = self.list_content(parts[2], chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if len(parts) == 3 and parts[1] == "list_clear":
            name = parts[2]
            if name == "muted":
                for user_id in list(state.get("muted", {})):
                    try:
                        self.restrict_user(chat_id, int(user_id), muted=False)
                    except Exception:
                        pass
                state["muted"] = {}
            elif name == "banned":
                for user_id in list(state.get("banned", {})):
                    try:
                        self.call("unbanChatMember", {"chat_id": chat_id, "user_id": int(user_id), "only_if_banned": True})
                    except Exception:
                        pass
                state["banned"] = {}
            elif name == "warnings":
                state["warnings"] = {}
            elif name == "filter_words":
                state["banned_words"] = []
            elif name in {"vip", "exempt", "auto_replies"}:
                state[name] = {}
            elif name in {"allowed_usernames", "allowed_forwards", "scheduled"}:
                state["scheduled_posts" if name == "scheduled" else name] = []
            self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "پاک شد 🧹"})
            text, keyboard = self.list_content(name, chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if len(parts) == 3 and parts[1] == "locks":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            try:
                page = int(parts[2])
            except ValueError:
                page = 1
            text, keyboard = self.section_content("locks", chat, state, page=page)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if len(parts) == 3 and parts[1] == "toggle":
            key = parts[2]
            if key in {"anti_spam", "captcha", "welcome", "group_locked", "delete_service"}:
                state[key] = not bool(state.get(key, key in {"anti_spam", "welcome"}))
                self.save_state()
                self.call(
                    "answerCallbackQuery",
                    {"callback_query_id": callback["id"], "text": f"{key}: {self.on_off(bool(state[key]))}"},
                )
                # Anti-spam is toggled from the main panel in the reference layout.
                if key == "anti_spam":
                    self.edit_message(chat_id, message_id, self.panel_text(chat), self.panel_keyboard(state))
                else:
                    section = {"captcha": "captcha", "welcome": "welcome"}.get(key, "settings")
                    text, keyboard = self.section_content(section, chat, state)
                    self.edit_message(chat_id, message_id, text, keyboard)
                return

        if len(parts) in {3, 4} and parts[1] == "lock":
            key = parts[2]
            page = int(parts[3]) if len(parts) == 4 and parts[3].isdigit() else 1
            if key in state["locks"]:
                state["locks"][key] = not bool(state["locks"][key])
                self.save_state()
                self.call(
                    "answerCallbackQuery",
                    {"callback_query_id": callback["id"], "text": self.on_off(bool(state["locks"][key]))},
                )
                text, keyboard = self.section_content("locks", chat, state, page=page)
                self.edit_message(chat_id, message_id, text, keyboard)
                return

        if len(parts) == 3 and parts[1] == "warn_limit":
            limit = max(1, min(int(state.get("warning_limit") or 3), 10))
            if parts[2] == "up":
                limit = min(10, limit + 1)
            elif parts[2] == "down":
                limit = max(1, limit - 1)
            state["warning_limit"] = limit
            self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": f"حد اخطار: {limit}"})
            text, keyboard = self.section_content("warnings", chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if data == "panel:warn_punishment":
            state["warning_punishment"] = "mute" if state.get("warning_punishment") == "ban" else "ban"
            self.save_state()
            label = "بن 🚫" if state["warning_punishment"] == "ban" else "سکوت 🔇"
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": f"مجازات اخطار: {label}"})
            text, keyboard = self.section_content("warnings", chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if data == "panel:night_off":
            night = dict(state.get("night_mode") or {})
            night["enabled"] = False
            state["night_mode"] = night
            self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "حالت شب خاموش شد 🌙"})
            text, keyboard = self.section_content("settings", chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if data == "panel:clear_warnings":
            state["warnings"] = {}
            self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "همه اخطارها پاک شد 🧹"})
            text, keyboard = self.section_content("warnings", chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if data == "panel:unmute_all":
            muted_ids = list(state.get("muted", {}).keys())
            for user_id in muted_ids:
                try:
                    self.restrict_user(chat_id, int(user_id), muted=False)
                except Exception:
                    pass
            state["muted"] = {}
            self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "سکوت همه برداشته شد 🔊"})
            text, keyboard = self.section_content("mute", chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if data == "panel:disable_forced_membership":
            state["forced_membership"] = ""
            self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "عضویت اجباری خاموش شد"})
            text, keyboard = self.section_content("forced_membership", chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        if data == "panel:disable_forced_invite":
            state["forced_invite"] = 0
            state["invite_required"] = {}
            self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "دعوت اجباری خاموش شد"})
            text, keyboard = self.section_content("forced_invite", chat, state)
            self.edit_message(chat_id, message_id, text, keyboard)
            return

        self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})

    # ---------- moderation ----------
    def handle_moderation_command(self, message: dict, action: str) -> None:
        chat = message.get("chat") or {}
        chat_id = chat["id"]
        chat_type = chat.get("type", "")
        sender = message.get("from") or {}
        reply_to = message.get("reply_to_message") or {}
        target = reply_to.get("from") or {}
        message_id = message.get("message_id")
        command_word = "سکوت" if action == "mute" else "حذف سکوت"

        if chat_type not in {"group", "supergroup"}:
            self.send_message(
                chat_id,
                "🛡️ این دستور فقط داخل گروه کار می‌کنه.\n"
                f"توی گروه روی پیام شخص ریپلای کن و بنویس <code>{command_word}</code>.",
                main_keyboard(),
                message_id,
            )
            return

        if not target.get("id"):
            self.send_message(
                chat_id,
                f"⚠️ برای <b>{command_word}</b>، روی پیام همون شخص ریپلای کن و بعد بنویس "
                f"<code>{command_word}</code>.",
                None,
                message_id,
            )
            return

        if self.bot_id is not None and target["id"] == self.bot_id:
            self.send_message(chat_id, "😄 منو نمی‌تونی سکوت کنی؛ من برای مدیریت گروه اینجام!", None, message_id)
            return

        if target.get("is_bot"):
            self.send_message(chat_id, "🤖 ربات‌ها رو با این دستور سکوت نمی‌کنم.", None, message_id)
            return

        if not self.is_admin(chat_id, sender.get("id", 0)):
            self.send_message(
                chat_id,
                "⛔ فقط <b>ادمین‌های گروه</b> می‌تونن عضو رو سکوت کنن یا سکوتش رو بردارن.",
                None,
                message_id,
            )
            return

        try:
            target_status = self.chat_member_status(chat_id, target["id"])
        except Exception:
            target_status = ""

        if target_status in {"creator", "administrator"}:
            self.send_message(chat_id, f"🛡️ {user_mention(target)} ادمین گروهه و سکوت نمی‌شه.", None, message_id)
            return

        duration = parse_mute_duration(message.get("text", "")) if action == "mute" else None
        try:
            self.restrict_user(
                chat_id,
                target["id"],
                muted=(action == "mute"),
                until_date=int(time.time() + duration[0]) if duration else None,
            )
        except Exception as exc:
            print(f"Moderation error: {exc}", file=sys.stderr, flush=True)
            self.send_message(
                chat_id,
                "❌ نتونستم انجامش بدم.\n"
                "مطمئن شو ربات توی گروه <b>ادمین</b>ه و دسترسی «محدود کردن اعضا» رو داره.",
                None,
                message_id,
            )
            return

        state = self.group_state(chat_id)
        if action == "mute":
            if duration:
                state["muted"][str(target["id"])] = {
                    "name": display_name(target),
                    "until": int(time.time() + duration[0]),
                }
            else:
                state["muted"][str(target["id"])] = display_name(target)
            if duration:
                text = f"🔇 {user_mention(target)} به مدت <b>{duration[1]}</b> سکوت شد. ⏰"
            else:
                text = (
                    f"🔇 {user_mention(target)} <b>سکوت شد.</b>\n"
                    "تا وقتی ادمین سکوتش رو برنداره، نمی‌تونه پیام بفرسته."
                )
        else:
            state["muted"].pop(str(target["id"]), None)
            text = (
                f"🔊 سکوت {user_mention(target)} <b>برداشته شد.</b>\n"
                "حالا دوباره می‌تونه توی گروه پیام بفرسته ✅"
            )
        self.save_state()
        self.send_message(chat_id, text, None, message_id)


    def handle_extra_group_command(self, message: dict) -> bool:
        chat = message.get("chat") or {}
        if chat.get("type") not in {"group", "supergroup"}:
            return False
        chat_id = chat["id"]
        sender = message.get("from") or {}
        reply_to = message.get("reply_to_message") or {}
        target = reply_to.get("from") or {}
        message_id = message.get("message_id")
        normalized = normalize_command_text(message.get("text", ""))
        digits = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩", "01234567890123456789")
        normalized_digits = normalized.translate(digits)
        state = self.group_state(chat_id)
        raw_text = (message.get("text") or "").strip()

        # --- list management commands with arguments (admin only) ---
        list_prefixes = ("پاسخ خودکار", "حذف پاسخ", "یوزرنیم مجاز", "حذف یوزرنیم مجاز",
                         "فوروارد مجاز", "حذف فوروارد مجاز", "پست زمانبندی")
        if any(normalized.startswith(prefix) for prefix in list_prefixes):
            if not self.is_admin(chat_id, sender.get("id", 0)):
                self.send_message(chat_id, "⛔ این دستور فقط برای ادمین‌های گروهه.", None, message_id)
                return True
            if normalized.startswith("پاسخ خودکار"):
                body = raw_text[len("پاسخ خودکار"):].strip()
                if "=" in body:
                    trigger, response = [part.strip() for part in body.split("=", 1)]
                    if trigger and response:
                        state["auto_replies"][normalize_command_text(trigger)] = response
                        self.save_state()
                        self.send_message(chat_id, f"🤖 پاسخ خودکار «{html.escape(trigger)}» ثبت شد.", None, message_id)
                        return True
                self.send_message(chat_id, "⚠️ فرمت درست: <code>پاسخ خودکار سلام = سلام علیکم</code>", None, message_id)
                return True
            if normalized.startswith("حذف پاسخ"):
                trigger = normalize_command_text(raw_text[len("حذف پاسخ"):].strip())
                state["auto_replies"].pop(trigger, None)
                self.save_state()
                self.send_message(chat_id, "✅ پاسخ خودکار حذف شد.", None, message_id)
                return True
            for prefix, key, label in (
                ("حذف یوزرنیم مجاز", "allowed_usernames", "یوزرنیم مجاز"),
                ("یوزرنیم مجاز", "allowed_usernames", "یوزرنیم مجاز"),
                ("حذف فوروارد مجاز", "allowed_forwards", "فوروارد مجاز"),
                ("فوروارد مجاز", "allowed_forwards", "فوروارد مجاز"),
            ):
                if normalized.startswith(prefix):
                    rest = raw_text[len(prefix):].strip()
                    value = rest.split()[0].lower() if rest else ""
                    if not value.startswith("@"):
                        value = "@" + value.lstrip("@")
                    if prefix.startswith("حذف"):
                        state[key] = [item for item in state[key] if item != value]
                        reply = f"✅ {html.escape(value)} از {label} حذف شد."
                    else:
                        if value not in state[key]:
                            state[key].append(value)
                        reply = f"✅ {html.escape(value)} به {label} اضافه شد."
                    self.save_state()
                    self.send_message(chat_id, reply, None, message_id)
                    return True
            if normalized.startswith("پست زمانبندی"):
                parsed = parse_scheduled_post(raw_text)
                if not parsed:
                    self.send_message(chat_id, "⚠️ فرمت درست: <code>پست زمانبندی ۱۰ دقیقه متن پست</code> یا <code>پست زمانبندی ۱۸:۳۰ متن پست</code>", None, message_id)
                    return True
                send_at, repeat, post_text = parsed
                state["scheduled_posts"].append({"text": post_text, "send_at": send_at, "repeat": repeat})
                self.save_state()
                tehran = timezone(timedelta(hours=3, minutes=30))
                when = datetime.fromtimestamp(send_at, tehran).strftime("%H:%M")
                self.send_message(chat_id, f"⏰ پست برای ساعت <b>{when}</b> زمانبندی شد.", None, message_id)
                return True

        # --- join date ---
        if normalized == "تاریخ عضویت":
            user = target if target.get("id") else sender
            record = state.get("join_dates", {}).get(str(user.get("id")))
            if not record:
                self.send_message(
                    chat_id,
                    f"📅 تاریخ عضویت {user_mention(user)} رو ندارم؛ از وقتی تو گروه پیام بده ثبتش می‌کنم.",
                    None, message_id,
                )
                return True
            joined = datetime.fromtimestamp(int(record["joined_at"]), TEHRAN_TZ)
            jy, jm, jd = gregorian_to_jalali(joined.year, joined.month, joined.day)
            days_ago = max(0, (datetime.now(TEHRAN_TZ).date() - joined.date()).days)
            ago = "امروز" if days_ago == 0 else ("دیروز" if days_ago == 1 else f"{days_ago} روز پیش")
            exact_note = "" if record.get("exact") else "\nℹ️ این تاریخ اولین پیامی‌ه که ازش دیدم؛ عضویتش ممکنه زودتر بوده باشه."
            self.send_message(
                chat_id,
                f"📅 <b>تاریخ عضویت {user_mention(user)}</b>\n"
                "━━━━━━━━━━━━━━\n\n"
                f"🗓 {PERSIAN_WEEKDAYS[joined.weekday()]} - {jd} {JALALI_MONTHS[jm - 1]} {jy}\n"
                f"🕐 ساعت {joined:%H:%M}\n"
                f"⏳ {ago} عضو گروه شده{exact_note}",
                None, message_id,
            )
            return True

        # --- rules register/delete (admin only) ---
        if normalized in {"ثبت قوانین", "حذف قوانین"}:
            if not self.is_admin(chat_id, sender.get("id", 0)):
                self.send_message(chat_id, "⛔ این دستور فقط برای مالکین و مدیرهاست.", None, message_id)
                return True
            if normalized == "حذف قوانین":
                if str(state.get("rules_text") or "").strip():
                    state["rules_text"] = ""
                    self.save_state()
                    self.send_message(chat_id, "🗑️ قوانین گروه حذف شد.", None, message_id)
                else:
                    self.send_message(chat_id, "• قانونی برای گروه ثبت نشده است !", None, message_id)
                return True
            rules_value = str(reply_to.get("text") or reply_to.get("caption") or "").strip()
            if not rules_value:
                self.send_message(
                    chat_id,
                    "⚠️ متن قوانین رو بنویس، روش ریپلای کن و بنویس <code>ثبت قوانین</code>.",
                    None, message_id,
                )
                return True
            state["rules_text"] = rules_value[:3500]
            self.save_state()
            self.send_message(chat_id, "📜 قوانین گروه ثبت شد ✅\nهر کی بنویسه <code>قوانین</code> نشونش می‌دم.", None, message_id)
            return True

        # --- tag all known members (admin only) ---
        if normalized in {"تگ", "تگ همه", "منشن همه"} or normalized.startswith(("تگ ", "تگ همه ", "منشن همه ")):
            if not self.is_admin(chat_id, sender.get("id", 0)):
                self.send_message(chat_id, "⛔ این دستور فقط برای ادمین‌های گروهه.", None, message_id)
                return True
            parts = raw_text.split(maxsplit=2)
            if normalized.startswith(("تگ همه", "منشن همه")):
                note = parts[2].strip() if len(parts) > 2 else ""
            else:
                note = raw_text.split(maxsplit=1)[1].strip() if len(raw_text.split(maxsplit=1)) > 1 else ""
            known_users = [
                (user_id, info)
                for user_id, info in state.get("user_messages", {}).items()
                if str(user_id) != str(sender.get("id")) and str(user_id) != str(self.bot_id)
            ][:100]
            if not known_users:
                self.send_message(chat_id, "📣 هنوز عضوی رو نمی‌شناسم؛ اعضا وقتی پیام بدن شناخته می‌شن.", None, message_id)
                return True
            header = f"📣 <b>{html.escape(note)}</b>\n━━━━━━━━━━━━━━\n" if note else "📣 <b>تگ اعضای گروه</b>\n━━━━━━━━━━━━━━\n"
            for index in range(0, len(known_users), 20):
                batch = known_users[index:index + 20]
                lines = []
                for user_id, info in batch:
                    if not str(user_id).isdigit():
                        continue
                    if info.get("username"):
                        lines.append(f"👤 @{html.escape(str(info['username']))} #")
                    else:
                        lines.append("👤 " + user_mention({"id": int(user_id), "first_name": info.get("name") or "کاربر"}) + " #")
                self.send_message(chat_id, (header if index == 0 else "") + "\n".join(lines), None, message_id if index == 0 else None)
            return True

        admin_commands = {"بن", "حذف بن", "پین", "سنجاق", "حذف پین", "حذف سنجاق", "برداشتن پین", "حذف", "لینک", "لینک گروه", "قفل گروه", "باز کردن گروه", "بازکردن گروه", "پین قوانین", "ویژه", "حذف ویژه", "معاف", "حذف معاف"}
        is_cleanup = bool(re.fullmatch(r"(?:پاکسازی|حذف) \d+", normalized_digits))
        is_timed_pin = bool(re.fullmatch(r"(?:سنجاق|پین) \d+", normalized_digits))
        known = admin_commands | {"اطلاعات", "آیدی", "ایدی", "مشخصات", "id", "اطلاعات گروه", "رتبه", "فعال‌ترین‌ها", "فعال ترین ها", "گزارش", "ادمین‌ها", "ادمین ها"}
        is_title = (
            normalized in {"لقب", "حذف لقب", "لیست لقب", "پاکسازی لیست لقب"}
            or normalized.startswith("تنظیم لقب ")
            or normalized.startswith("لقب ")
        )
        if normalized not in known and not is_cleanup and not is_title and not is_timed_pin:
            return False
        if is_title:
            titles = state.setdefault("titles", {})
            sender_is_admin = self.is_admin(chat_id, sender.get("id", 0))
            if normalized == "لیست لقب":
                if not titles:
                    self.send_message(chat_id, "🏷️ هنوز کسی تو این گروه لقب نداره.", None, message_id)
                    return True
                lines = []
                for index, (user_id, title) in enumerate(titles.items(), 1):
                    known_name = state.get("user_messages", {}).get(user_id, {}).get("name") or "کاربر"
                    mention = user_mention({"id": int(user_id), "first_name": known_name}) if user_id.isdigit() else html.escape(known_name)
                    lines.append(f"{index}. {mention} — 🏷️ <b>{html.escape(str(title))}</b>")
                self.send_message(
                    chat_id,
                    "🏷️ <b>لیست لقب‌های گروه</b>\n━━━━━━━━━━━━━━\n\n" + "\n".join(lines),
                    None, message_id,
                )
                return True
            if normalized == "پاکسازی لیست لقب":
                if not sender_is_admin:
                    self.send_message(chat_id, "⛔ پاکسازی لیست لقب فقط برای مدیرها و مالک‌هاست.", None, message_id)
                    return True
                count = len(titles)
                titles.clear()
                self.save_state()
                self.send_message(chat_id, f"🧹 لیست لقب پاکسازی شد؛ <b>{count}</b> لقب حذف شد.", None, message_id)
                return True
            if normalized == "لقب":
                user = target if target.get("id") else sender
                title = titles.get(str(user.get("id")))
                if title:
                    self.send_message(
                        chat_id,
                        f"🏷️ لقب {user_mention(user)} : <b>{html.escape(str(title))}</b>",
                        None, message_id,
                    )
                else:
                    self.send_message(chat_id, f"🏷️ {user_mention(user)} هنوز لقب نداره.", None, message_id)
                return True
            # تنظیم لقب / حذف لقب
            if target.get("id") and target.get("id") != sender.get("id") and not sender_is_admin:
                self.send_message(chat_id, "⛔ تنظیم و حذف لقب بقیه فقط برای مدیرها و مالک‌هاست.", None, message_id)
                return True
            user = target if target.get("id") else sender
            if normalized == "حذف لقب":
                if titles.pop(str(user["id"]), None) is None:
                    self.send_message(chat_id, f"🏷️ {user_mention(user)} لقبی نداشت که حذف بشه.", None, message_id)
                else:
                    self.send_message(chat_id, f"🏷️ لقب {user_mention(user)} حذف شد.", None, message_id)
            else:
                prefix = "تنظیم لقب " if normalized.startswith("تنظیم لقب ") else "لقب "
                new_title = str(message.get("text", "")).strip()[len(prefix):].strip()[:40]
                if not new_title:
                    self.send_message(chat_id, "⚠️ بنویس <code>تنظیم لقب فسقلی</code>.", None, message_id)
                    return True
                titles[str(user["id"])] = new_title
                self.send_message(
                    chat_id,
                    f"🏷️ لقب {user_mention(user)} شد: <b>{html.escape(new_title)}</b>\n"
                    "از این به بعد رز با همین لقب صداش می‌کنه 😏",
                    None, message_id,
                )
            self.save_state()
            return True

        if (normalized in admin_commands or is_cleanup or is_timed_pin) and not self.is_admin(chat_id, sender.get("id", 0)):
            self.send_message(chat_id, "⛔ این دستور فقط برای ادمین‌های گروهه.", None, message_id)
            return True

        # --- VIP / exempt lists ---
        if normalized in {"ویژه", "حذف ویژه", "معاف", "حذف معاف"}:
            if not target.get("id"):
                self.send_message(chat_id, "⚠️ روی پیام شخص ریپلای کن و بنویس <code>ویژه</code> یا <code>معاف</code>.", None, message_id)
                return True
            key = "vip" if "ویژه" in normalized else "exempt"
            label = "اعضای ویژه ⭐" if key == "vip" else "لیست معاف 🕊️"
            if normalized.startswith("حذف"):
                state[key].pop(str(target["id"]), None)
                text = f"✅ {user_mention(target)} از {label} حذف شد."
            else:
                state[key][str(target["id"])] = display_name(target)
                text = f"✅ {user_mention(target)} به {label} اضافه شد و از قفل‌ها و فیلترها معافه."
            self.save_state()
            self.send_message(chat_id, text, None, message_id)
            return True

        # --- ban / unban ---
        if normalized in {"بن", "حذف بن"}:
            if not target.get("id"):
                self.send_message(chat_id, "⚠️ روی پیام شخص ریپلای کن و بنویس <code>بن</code>.", None, message_id)
                return True
            if self.bot_id is not None and target["id"] == self.bot_id:
                self.send_message(chat_id, "😄 منو نمی‌تونی بن کنی!", None, message_id)
                return True
            if self.is_admin(chat_id, target["id"]):
                self.send_message(chat_id, f"🛡️ {user_mention(target)} ادمین گروهه و بن نمی‌شه.", None, message_id)
                return True
            try:
                if normalized == "بن":
                    self.call("banChatMember", {"chat_id": chat_id, "user_id": target["id"], "revoke_messages": False})
                    state["banned"][str(target["id"])] = display_name(target)
                    state["muted"].pop(str(target["id"]), None)
                    text = f"🚫 {user_mention(target)} <b>از گروه بن شد.</b>"
                else:
                    self.call("unbanChatMember", {"chat_id": chat_id, "user_id": target["id"], "only_if_banned": True})
                    state["banned"].pop(str(target["id"]), None)
                    text = f"✅ بن {user_mention(target)} برداشته شد؛ می‌تونه دوباره وارد گروه بشه."
            except Exception as exc:
                print(f"Ban error: {exc}", file=sys.stderr, flush=True)
                text = "❌ نتونستم انجامش بدم. دسترسی «بن کردن اعضا» ربات رو بررسی کن."
            self.save_state()
            self.send_message(chat_id, text, None, message_id)
            return True

        # --- pin / unpin ---
        if normalized in {"پین", "سنجاق"} or is_timed_pin:
            if not reply_to.get("message_id"):
                self.send_message(chat_id, "⚠️ روی پیامی که می‌خوای سنجاق بشه ریپلای کن و بنویس <code>سنجاق</code> یا <code>سنجاق ۵</code>.", None, message_id)
                return True
            minutes = int(normalized_digits.split()[1]) if is_timed_pin else 0
            try:
                self.call("pinChatMessage", {"chat_id": chat_id, "message_id": reply_to["message_id"], "disable_notification": True})
                if minutes:
                    unpins = self.state.setdefault("scheduled_unpins", [])
                    unpins[:] = [u for u in unpins if not (u.get("chat_id") == chat_id and u.get("message_id") == reply_to["message_id"])]
                    unpins.append({"chat_id": chat_id, "message_id": reply_to["message_id"], "unpin_at": time.time() + minutes * 60})
                    self.save_state()
                    text = f"📌 پیام برای <b>{minutes} دقیقه</b> سنجاق شد و بعدش خودکار از سنجاق درمیاد ⏰"
                else:
                    text = "📌 پیام سنجاق شد."
            except Exception:
                text = "❌ نتونستم سنجاق کنم. دسترسی «سنجاق کردن پیام» ربات رو بررسی کن."
            self.send_message(chat_id, text, None, message_id)
            return True
        if normalized in {"حذف پین", "حذف سنجاق", "برداشتن پین", "برداشتن سنجاق"}:
            payload = {"chat_id": chat_id}
            if reply_to.get("message_id"):
                payload["message_id"] = reply_to["message_id"]
                unpins = self.state.setdefault("scheduled_unpins", [])
                unpins[:] = [u for u in unpins if not (u.get("chat_id") == chat_id and u.get("message_id") == reply_to["message_id"])]
                self.save_state()
            try:
                self.call("unpinChatMessage", payload)
                text = "📌 سنجاق پیام برداشته شد."
            except Exception:
                text = "❌ نتونستم سنجاق رو بردارم."
            self.send_message(chat_id, text, None, message_id)
            return True
        if normalized == "پین قوانین":
            sent = self.send_message(chat_id, f"📜 <b>قوانین گروه</b>\n\n{html.escape(str(state.get('rules_text', '')))}")
            try:
                self.call("pinChatMessage", {"chat_id": chat_id, "message_id": sent["message_id"], "disable_notification": True})
            except Exception:
                pass
            return True

        # --- delete replied message / cleanup ---
        if normalized == "حذف":
            if not reply_to.get("message_id"):
                self.send_message(chat_id, "⚠️ روی پیام موردنظر ریپلای کن و بنویس <code>حذف</code>.", None, message_id)
                return True
            deleted = self.delete_message(chat_id, reply_to["message_id"])
            if message_id:
                self.delete_message(chat_id, message_id)
            if deleted:
                state["stats"]["deleted"] = int(state["stats"].get("deleted", 0)) + 1
                self.save_state()
            return True
        if is_cleanup:
            count = max(1, min(int(normalized_digits.split()[1]), 100))
            deleted = 0
            if message_id:
                for target_id in range(message_id - 1, message_id - 1 - count, -1):
                    if target_id > 0 and self.delete_message(chat_id, target_id):
                        deleted += 1
                self.delete_message(chat_id, message_id)
            state["stats"]["deleted"] = int(state["stats"].get("deleted", 0)) + deleted
            self.save_state()
            self.send_message(chat_id, f"🧹 پاکسازی انجام شد؛ <b>{deleted}</b> پیام حذف شد.")
            return True

        # --- group lock ---
        if normalized in {"قفل گروه", "باز کردن گروه", "بازکردن گروه"}:
            state["group_locked"] = normalized == "قفل گروه"
            self.save_state()
            text = "🔐 گروه قفل شد؛ فعلاً فقط ادمین‌ها می‌تونن پیام بدن." if state["group_locked"] else "🔓 قفل گروه باز شد؛ همه می‌تونن پیام بدن."
            self.send_message(chat_id, text, None, message_id)
            return True

        # --- invite link ---
        if normalized in {"لینک", "لینک گروه", "link", "/link"}:
            try:
                link = self.call("createChatInviteLink", {"chat_id": chat_id, "name": "لینک گروه"})
                invite_url = str(link.get("invite_link", ""))
                state["invite_link"] = invite_url
                self.save_state()
                title = html.escape(chat.get("title") or "گروه")
                text = (
                    f"🔗 <b>لینک دعوت {title}</b>\n"
                    "━━━━━━━━━━━━━━\n\n"
                    f"<code>{html.escape(invite_url)}</code>\n\n"
                    "این لینک رو برای هر کی می‌خوای بفرست تا بیاد تو گروه 👥✨"
                )
                keyboard = {"inline_keyboard": [[
                    {"text": "🚪 ورود به گروه", "url": invite_url, "style": "success"},
                ]]}
                self.send_panel_message(chat_id, text, keyboard)
            except Exception:
                self.send_message(
                    chat_id,
                    "❌ نتونستم لینک بسازم. دسترسی «دعوت اعضا با لینک» ربات رو بررسی کن.",
                    None, message_id,
                )
            return True

        # --- user info ---
        if normalized in {"اطلاعات", "آیدی", "ایدی", "مشخصات", "id"}:
            user = target if target.get("id") else sender
            key = str(user.get("id"))
            try:
                status = self.chat_member_status(chat_id, user["id"])
            except Exception:
                status = "member"
            if user.get("id") == OWNER_ID:
                position = "مالک 👑"
                global_rank = "سازنده ربات 🌹"
            elif status == "creator":
                position, global_rank = "مالک 👑", "ندارد"
            elif status == "administrator":
                position, global_rank = "مدیر 👮", "ندارد"
            elif key in state.get("vip", {}):
                position, global_rank = "عضو ویژه ⭐", "ندارد"
            elif status == "restricted":
                position, global_rank = "محدودشده 🔇", "ندارد"
            elif status == "kicked":
                position, global_rank = "بن‌شده 🚫", "ندارد"
            else:
                position, global_rank = "عضو", "ندارد"
            username = f"@{user['username']}" if user.get("username") else "ندارد"
            today = datetime.now(TEHRAN_TZ).strftime("%Y-%m-%d")
            today_messages = int(state.get("daily_messages", {}).get(today, {}).get(key, 0))
            today_invites = int(state.get("daily_invites", {}).get(today, {}).get(key, 0))
            total_invites = int(state.get("invite_counts", {}).get(key, 0))
            ranked = sorted(
                state.get("user_messages", {}).items(),
                key=lambda item: int(item[1].get("count", 0)), reverse=True,
            )
            rank = next((i + 1 for i, (uid, _) in enumerate(ranked) if uid == key), 0)
            rank_text = {1: "نفر اول 🥇", 2: "نفر دوم 🥈", 3: "نفر سوم 🥉"}.get(rank, f"نفر {rank}" if rank else "بدون رتبه")
            title = state.get("titles", {}).get(key) or "بدون لقب"
            photo_count = 0
            photo_file_id = None
            try:
                photos = self.call("getUserProfilePhotos", {"user_id": user["id"], "limit": 1})
                if isinstance(photos, dict):
                    photo_count = int(photos.get("total_count", 0))
                    sizes = (photos.get("photos") or [[]])[0]
                    if sizes:
                        photo_file_id = sizes[-1].get("file_id")
            except Exception:
                pass
            name = "علی" if user.get("id") == OWNER_ID else display_name(user)
            text = (
                f"◂ نام کاربر : {user_mention({**user, 'first_name': name})}\n"
                f"◂ آیدی عددی : <code>{user.get('id')}</code>\n"
                f"◂ یوزرنیم : {html.escape(username)}\n"
                f"◂ تعداد تصاویر پروفایل : <b>{photo_count}</b> عدد\n"
                f"◂ لقب کاربر : {html.escape(str(title))}\n"
                f"◂ اصل سراسری : {global_rank}\n"
                f"◂ مقام کاربر : {position}\n\n"
                "——— آمار کاربر ———\n"
                f"◂ پیام های امروز : <b>{today_messages}</b> عدد\n"
                f"◂ رتبه در تعداد پیام : {rank_text}\n"
                f"◂ تعداد اد امروز : <b>{today_invites}</b> نفر\n"
                f"◂ تعداد اد کل : <b>{total_invites}</b> نفر"
            )
            if photo_file_id:
                try:
                    self.call("sendPhoto", {
                        "chat_id": chat_id, "photo": photo_file_id,
                        "caption": text, "parse_mode": "HTML",
                        "reply_parameters": {"message_id": message_id, "allow_sending_without_reply": True},
                    })
                    return True
                except Exception:
                    pass
            self.send_message(chat_id, text, None, message_id)
            return True

        # --- group info ---
        if normalized == "اطلاعات گروه":
            try:
                member_count = self.call("getChatMemberCount", {"chat_id": chat_id})
            except Exception:
                member_count = "نامشخص"
            try:
                admin_count = len(self.call("getChatAdministrators", {"chat_id": chat_id}))
            except Exception:
                admin_count = "نامشخص"
            active_locks = sum(1 for value in state.get("locks", {}).values() if value)
            text = (
                f"ℹ️ <b>اطلاعات گروه {html.escape(chat.get('title') or 'گروه')}</b>\n\n"
                f"🆔 آیدی گروه: <code>{chat_id}</code>\n"
                f"👥 اعضا: {member_count}\n"
                f"👮 ادمین‌ها: {admin_count}\n"
                f"🔒 قفل‌های روشن: {active_locks}\n"
                f"🔐 قفل گروه: {self.on_off(bool(state.get('group_locked')))}\n"
                f"🛡️ ضد اسپم: {self.on_off(bool(state.get('anti_spam', True)))}\n"
                f"🚫 کلمات ممنوعه: {len(state.get('banned_words', []))}"
            )
            self.send_message(chat_id, text, None, message_id)
            return True

        # --- leaderboard ---
        if normalized in {"رتبه", "فعال‌ترین‌ها", "فعال ترین ها"}:
            top = sorted(state.get("user_messages", {}).values(), key=lambda info: int(info.get("count", 0)), reverse=True)[:10]
            lines = "\n".join(
                f"{index}. {html.escape(str(info.get('name', 'کاربر')))} — {info.get('count', 0)} پیام"
                for index, info in enumerate(top, 1)
            ) or "فعلاً آماری ثبت نشده."
            self.send_message(chat_id, f"🏆 <b>فعال‌ترین‌های گروه</b>\n\n{lines}", None, message_id)
            return True

        # --- report to admins ---
        if normalized in {"گزارش", "ادمین‌ها", "ادمین ها"}:
            if not self.should_notify(chat_id, sender.get("id", 0), "report", cooldown=60):
                return True
            try:
                admins = self.call("getChatAdministrators", {"chat_id": chat_id})
                mentions = " ".join(user_mention(member.get("user") or {}) for member in admins if not (member.get("user") or {}).get("is_bot"))
            except Exception:
                mentions = ""
            self.send_message(
                chat_id,
                f"🚨 {user_mention(sender)} ادمین‌ها رو صدا زد.\n{mentions}",
                None,
                reply_to.get("message_id") or message_id,
            )
            return True

        return False

    def handle_warning_command(self, message: dict, remove: bool) -> bool:
        text = normalize_command_text(message.get("text", ""))
        if text not in {"اخطار", "حذف اخطار", "پاک کردن اخطار"}:
            return False

        chat = message.get("chat") or {}
        chat_id = chat["id"]
        sender = message.get("from") or {}
        target = (message.get("reply_to_message") or {}).get("from") or {}
        message_id = message.get("message_id")

        if chat.get("type") not in {"group", "supergroup"}:
            self.send_message(chat_id, "⚠️ دستور اخطار فقط داخل گروه کار می‌کنه.", main_keyboard(), message_id)
            return True
        if not self.is_admin(chat_id, sender.get("id", 0)):
            self.send_message(chat_id, "⛔ فقط ادمین‌های گروه می‌تونن اخطار بدن.", None, message_id)
            return True
        if not target.get("id"):
            self.send_message(chat_id, "⚠️ روی پیام شخص ریپلای کن و بنویس <code>اخطار</code>.", None, message_id)
            return True
        if self.is_admin(chat_id, target["id"]):
            self.send_message(chat_id, f"🛡️ {user_mention(target)} ادمین گروهه و اخطار نمی‌گیره.", None, message_id)
            return True

        state = self.group_state(chat_id)
        key = str(target["id"])
        if remove:
            state["warnings"].pop(key, None)
            self.save_state()
            self.send_message(chat_id, f"✅ اخطارهای {user_mention(target)} پاک شد.", None, message_id)
            return True

        info = state["warnings"].setdefault(key, {"name": display_name(target), "count": 0})
        info["name"] = display_name(target)
        info["count"] = int(info.get("count", 0)) + 1
        count = info["count"]
        self.save_state()

        limit = max(1, min(int(state.get("warning_limit") or 3), 10))
        if count >= limit:
            punishment = state.get("warning_punishment") or "mute"
            try:
                if punishment == "ban":
                    self.call("banChatMember", {"chat_id": chat_id, "user_id": target["id"], "revoke_messages": False})
                    state["banned"][key] = display_name(target)
                    state["muted"].pop(key, None)
                    done_text = f"🚫 {user_mention(target)} به خاطر <b>{limit} اخطار</b> از گروه بن شد."
                else:
                    self.restrict_user(chat_id, target["id"], muted=True)
                    state["muted"][key] = display_name(target)
                    done_text = f"🔇 {user_mention(target)} به خاطر <b>{limit} اخطار</b> سکوت شد."
                state["warnings"].pop(key, None)
                self.save_state()
                self.send_message(chat_id, done_text, None, message_id)
            except Exception:
                action_fa = "بنش کنم" if punishment == "ban" else "سکوتش کنم"
                self.send_message(
                    chat_id,
                    f"⚠️ {user_mention(target)} به حد اخطار ({limit}) رسید، ولی نتونستم {action_fa}. دسترسی ربات رو بررسی کن.",
                    None,
                    message_id,
                )
        else:
            self.send_message(
                chat_id,
                f"⚠️ {user_mention(target)} اخطار گرفت. ({count} از {limit})",
                None,
                message_id,
            )
        return True

    def handle_settings_command(self, message: dict) -> bool:
        chat = message.get("chat") or {}
        if chat.get("type") not in {"group", "supergroup"}:
            return False

        raw_text = (message.get("text") or "").strip()
        normalized = normalize_command_text(raw_text)
        prefixes = (
            "عضویت اجباری",
            "دعوت اجباری",
            "افزودن کلمه ممنوعه",
            "حذف کلمه ممنوعه",
            "تنظیم خوش‌آمد",
            "تنظیم خوش آمد",
            "تنظیم قوانین",
            "حد اخطار",
            "مجازات اخطار",
            "حالت شب",
            "سخنگو",
            "زبان",
        )
        if not any(normalized.startswith(prefix) for prefix in prefixes):
            return False

        chat_id = chat["id"]
        sender = message.get("from") or {}
        message_id = message.get("message_id")
        if not self.is_admin(chat_id, sender.get("id", 0)):
            self.send_message(chat_id, "⛔ فقط ادمین‌های گروه می‌تونن تنظیمات رو تغییر بدن.", None, message_id)
            return True

        state = self.group_state(chat_id)

        if normalized.startswith("سخنگو"):
            value = normalize_command_text(raw_text[len("سخنگو"):])
            modes = {"هوشمند": "smart", "همیشه": "always", "خاموش": "off", "روشن": "smart"}
            if value in modes:
                state["talk_mode"] = modes[value]
                self.save_state()
                labels = {"smart": "هوشمند 🧠", "always": "همیشه 💬", "off": "خاموش 🔕"}
                self.send_message(chat_id, f"💬 سخنگوی فارسی روی حالت <b>{labels[modes[value]]}</b> تنظیم شد.", None, message_id)
            else:
                self.send_message(chat_id, "⚠️ بنویس: <code>سخنگو هوشمند</code> یا <code>سخنگو همیشه</code> یا <code>سخنگو خاموش</code>", None, message_id)
            return True

        if normalized.startswith("زبان"):
            value = normalize_command_text(raw_text[len("زبان"):])
            codes = {"فارسی": "fa", "انگلیسی": "en", "english": "en", "روسی": "ru", "عربی": "ar", "چینی": "zh",
                     "fa": "fa", "en": "en", "ru": "ru", "ar": "ar", "zh": "zh"}
            if value in codes:
                state["language"] = codes[value]
                self.save_state()
                self.send_message(chat_id, f"🌍 زبان ربات تنظیم شد: <b>{LANGUAGES[codes[value]]}</b>", None, message_id)
            else:
                self.send_message(chat_id, "⚠️ بنویس: <code>زبان فارسی</code> / <code>زبان انگلیسی</code> / <code>زبان روسی</code> / <code>زبان عربی</code> / <code>زبان چینی</code>", None, message_id)
            return True

        if normalized.startswith("عضویت اجباری"):
            value = raw_text[len("عضویت اجباری"):].strip()
            if normalize_command_text(value) in {"خاموش", "off", ""}:
                state["forced_membership"] = ""
                reply = "📣 عضویت اجباری خاموش شد."
            else:
                channel = value.split()[0]
                if not channel.startswith("@"):
                    channel = "@" + channel.lstrip("@")
                state["forced_membership"] = channel
                reply = f"📣 عضویت اجباری روی <b>{html.escape(channel)}</b> تنظیم شد."
            self.save_state()
            self.send_message(chat_id, reply, None, message_id)
            return True

        if normalized.startswith("دعوت اجباری"):
            value = normalize_command_text(raw_text[len("دعوت اجباری"):])
            if value in {"خاموش", "off", ""}:
                state["forced_invite"] = 0
                state["invite_required"] = {}
                reply = "👥 دعوت اجباری خاموش شد."
            else:
                match = re.search(r"\d+", value)
                count = int(match.group()) if match else 0
                state["forced_invite"] = max(0, min(count, 100))
                reply = f"👥 دعوت اجباری روی <b>{state['forced_invite']} نفر</b> تنظیم شد."
            self.save_state()
            self.send_message(chat_id, reply, None, message_id)
            return True

        if normalized.startswith("افزودن کلمه ممنوعه"):
            word = raw_text[len("افزودن کلمه ممنوعه"):].strip()
            if word and word not in state["banned_words"]:
                state["banned_words"].append(word)
            self.save_state()
            self.send_message(chat_id, f"🚫 کلمه <code>{html.escape(word)}</code> به کلمات ممنوعه اضافه شد.", None, message_id)
            return True

        if normalized.startswith("حذف کلمه ممنوعه"):
            word = raw_text[len("حذف کلمه ممنوعه"):].strip()
            state["banned_words"] = [item for item in state["banned_words"] if item != word]
            self.save_state()
            self.send_message(chat_id, f"✅ کلمه <code>{html.escape(word)}</code> از کلمات ممنوعه حذف شد.", None, message_id)
            return True

        if normalized.startswith("تنظیم خوش"):
            prefix = "تنظیم خوش‌آمد" if raw_text.startswith("تنظیم خوش‌آمد") else "تنظیم خوش آمد"
            value = raw_text[len(prefix):].strip()
            if value:
                state["welcome_text"] = value
                state["welcome"] = True
            self.save_state()
            self.send_message(chat_id, "👋 متن خوش‌آمد تنظیم شد.", None, message_id)
            return True

        if normalized.startswith("تنظیم قوانین"):
            value = raw_text[len("تنظیم قوانین"):].strip()
            if value:
                state["rules_text"] = value
            self.save_state()
            self.send_message(chat_id, "📜 قوانین گروه تنظیم شد.", None, message_id)
            return True

        digits = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩", "01234567890123456789")
        normalized_digits = normalized.translate(digits)

        if normalized.startswith("حد اخطار"):
            match = re.search(r"\d+", normalized_digits)
            if not match:
                self.send_message(chat_id, "⚠️ فرمت درست: <code>حد اخطار ۵</code> (بین ۱ تا ۱۰)", None, message_id)
                return True
            state["warning_limit"] = max(1, min(int(match.group()), 10))
            self.save_state()
            self.send_message(chat_id, f"⚠️ حد اخطار روی <b>{state['warning_limit']}</b> تنظیم شد.", None, message_id)
            return True

        if normalized.startswith("مجازات اخطار"):
            if "بن" in normalized:
                state["warning_punishment"] = "ban"
                reply = "🚫 مجازات رسیدن به حد اخطار شد: <b>بن</b>"
            elif "سکوت" in normalized:
                state["warning_punishment"] = "mute"
                reply = "🔇 مجازات رسیدن به حد اخطار شد: <b>سکوت</b>"
            else:
                reply = "⚠️ فرمت درست: <code>مجازات اخطار بن</code> یا <code>مجازات اخطار سکوت</code>"
            self.save_state()
            self.send_message(chat_id, reply, None, message_id)
            return True

        if normalized.startswith("حالت شب"):
            if "خاموش" in normalized:
                night = dict(state.get("night_mode") or {})
                night["enabled"] = False
                state["night_mode"] = night
                self.save_state()
                self.send_message(chat_id, "🌙 حالت شب خاموش شد.", None, message_id)
                return True
            match = re.search(r"(\d{1,2})(?::(\d{2}))?\s*تا\s*(\d{1,2})(?::(\d{2}))?", normalized_digits)
            if not match:
                self.send_message(chat_id, "⚠️ فرمت درست: <code>حالت شب ۲۳ تا ۷</code> یا <code>حالت شب 23:30 تا 07:00</code>", None, message_id)
                return True
            start_h, start_m = int(match.group(1)), int(match.group(2) or 0)
            end_h, end_m = int(match.group(3)), int(match.group(4) or 0)
            if start_h > 23 or end_h > 23 or start_m > 59 or end_m > 59 or (start_h, start_m) == (end_h, end_m):
                self.send_message(chat_id, "⚠️ ساعت‌ها درست نیستن؛ مثلاً <code>حالت شب ۲۳ تا ۷</code>", None, message_id)
                return True
            state["night_mode"] = {
                "enabled": True,
                "start": f"{start_h:02d}:{start_m:02d}",
                "end": f"{end_h:02d}:{end_m:02d}",
            }
            self.save_state()
            active = " همین الان هم فعاله و گروه قفله 🔐" if self.night_mode_active(state) else ""
            self.send_message(
                chat_id,
                f"🌙 حالت شب روشن شد: هر شب از <b>{state['night_mode']['start']}</b> تا <b>{state['night_mode']['end']}</b> (ساعت تهران) گروه خودکار قفل می‌شه.{active}",
                None,
                message_id,
            )
            return True

        return False

    # ---------- group rules ----------
    def should_notify(self, chat_id: int, user_id: int, kind: str, cooldown: int = 60) -> bool:
        key = (chat_id, user_id, kind)
        now = time.time()
        if now - self.notice_times.get(key, 0) < cooldown:
            return False
        self.notice_times[key] = now
        return True

    def is_channel_member(self, channel: str, user_id: int) -> bool:
        key = (channel, user_id)
        now = time.time()
        cached = self.membership_cache.get(key)
        if cached and now - cached[0] < 300:
            return cached[1]
        try:
            status = self.chat_member_status(channel, user_id)
            result = status in {"creator", "administrator", "member", "restricted"}
        except Exception:
            result = True  # Do not block everyone if membership cannot be checked.
        self.membership_cache[key] = (now, result)
        return result

    def enforce_group_rules(self, message: dict) -> bool:
        chat = message.get("chat") or {}
        if chat.get("type") not in {"group", "supergroup"}:
            return False

        chat_id = chat["id"]
        sender = message.get("from") or {}
        sender_id = sender.get("id")
        if sender_id is None:
            return False
        state = self.group_state(chat_id)
        locks = state.get("locks", {})
        message_id = message.get("message_id")

        # قفل ربات: پیام ربات‌های دیگه حذف می‌شه
        if sender.get("is_bot"):
            if locks.get("bots") and sender_id != self.bot_id and message_id:
                if self.delete_message(chat_id, message_id):
                    state["stats"]["deleted"] = int(state["stats"].get("deleted", 0)) + 1
                    self.save_state()
                return True
            return False
        # قفل هویت مخفی: پیام با هویت کانال/ناشناس
        if locks.get("anonymous") and message.get("sender_chat") and message_id:
            self.delete_message(chat_id, message_id)
            return True
        # قفل سرویس تلگرام: پیام‌های سیستمی
        service_keys = (
            "new_chat_members", "left_chat_member", "new_chat_title", "new_chat_photo",
            "delete_chat_photo", "group_chat_created", "supergroup_chat_created",
            "channel_chat_created", "message_auto_delete_timer_changed", "pinned_message",
            "chat_background_set", "forum_topic_created", "forum_topic_edited",
            "forum_topic_closed", "forum_topic_reopened", "video_chat_started",
            "video_chat_ended", "video_chat_participants_invited",
        )
        if locks.get("service") and any(message.get(key) for key in service_keys) and message_id:
            self.delete_message(chat_id, message_id)
            return True
        if self.is_admin(chat_id, sender_id):
            return False
        if str(sender_id) in state.get("vip", {}) or str(sender_id) in state.get("exempt", {}):
            return False
        text = message.get("text") or message.get("caption") or ""
        lowered = text.lower()

        def delete_and_notify(reason: str, keyboard: dict | None = None) -> bool:
            deleted = self.delete_message(chat_id, message_id) if message_id else False
            if deleted:
                state["stats"]["deleted"] = int(state["stats"].get("deleted", 0)) + 1
                self.save_state()
            if self.should_notify(chat_id, sender_id, reason):
                self.send_message(chat_id, f"{user_mention(sender)} {reason}", keyboard)
            return True

        if state.get("group_locked"):
            return delete_and_notify("گروه فعلاً قفله و فقط ادمین‌ها می‌تونن پیام بدن 🔐")

        if self.night_mode_active(state):
            night = state.get("night_mode") or {}
            return delete_and_notify(
                f"🌙 حالت شب فعاله؛ گروه تا ساعت <b>{html.escape(str(night.get('end', '07:00')))}</b> قفله و فقط ادمین‌ها می‌تونن پیام بدن."
            )

        channel = str(state.get("forced_membership") or "")
        if channel and not self.is_channel_member(channel, sender_id):
            keyboard = {
                "inline_keyboard": [
                    [{"text": "📣 عضویت در کانال", "url": f"https://t.me/{channel.lstrip('@')}", "style": "success"}]
                ]
            }
            return delete_and_notify(
                f"برای پیام دادن توی گروه، اول عضو کانال <b>{html.escape(channel)}</b> شو.",
                keyboard,
            )

        for word in state.get("banned_words", []):
            if str(word).lower() in lowered:
                return delete_and_notify("پیامت به خاطر کلمه ممنوعه حذف شد 🚫")

        allowed_names = {str(item).lower().lstrip("@") for item in state.get("allowed_usernames", [])}
        mentioned_names = {name.lower() for name in re.findall(r"@([A-Za-z][A-Za-z0-9_]{4,})", text)}
        telegram_link_names = {name.lower() for name in re.findall(r"t\.me/([A-Za-z][A-Za-z0-9_]{4,})", lowered)}
        has_locked_link = bool(re.search(r"(https?://|www\.)", lowered)) or bool(telegram_link_names - allowed_names)
        forward_origin = message.get("forward_origin") or {}
        forward_chat = forward_origin.get("chat") or message.get("forward_from_chat") or {}
        forward_source = str(forward_chat.get("username") or forward_chat.get("id") or "").lower().lstrip("@")
        allowed_forward_sources = {str(item).lower().lstrip("@") for item in state.get("allowed_forwards", [])}
        is_forward = bool(forward_origin or message.get("forward_from") or message.get("forward_from_chat"))
        entities = (message.get("entities") or []) + (message.get("caption_entities") or [])
        entity_types = {entity.get("type") for entity in entities}
        sticker = message.get("sticker") or {}

        def locked(key: str, condition: bool, reason: str) -> bool:
            return bool(locks.get(key) and condition and delete_and_notify(reason))

        checks = [
            ("hyperlinks", "text_link" in entity_types, "ارسال هایپر لینک توی این گروه قفله 🔒"),
            ("links", has_locked_link or ("url" in entity_types and not telegram_link_names <= allowed_names), "ارسال لینک توی این گروه قفله 🔒"),
            ("usernames", bool(mentioned_names - allowed_names), "ارسال یوزرنیم توی این گروه قفله 🔒"),
            ("hashtags", bool(re.search(r"#\w+", text)) or "hashtag" in entity_types, "ارسال هشتگ توی این گروه قفله 🔒"),
            ("profanity", bool({token.strip(".,!؟?؛:«»()[]") for token in normalize_command_text(text).split()} & PROFANITY_WORDS), "پیامت به خاطر فحش حذف شد 🚫"),
            ("emoji", bool(re.search(r"[\U0001F000-\U0001FAFF\u2600-\u27BF\uFE0F]", text)), "ارسال ایموجی توی این گروه قفله 🔒"),
            ("forwards", is_forward and forward_source not in allowed_forward_sources, "فوروارد کردن پیام توی این گروه قفله 🔒"),
            ("inline_buttons", bool((message.get("reply_markup") or {}).get("inline_keyboard")), "ارسال دکمه شیشه‌ای توی این گروه قفله 🔒"),
            ("games", bool(message.get("game") or message.get("dice")), "ارسال بازی توی این گروه قفله 🔒"),
            ("photos", bool(message.get("photo")), "ارسال عکس توی این گروه قفله 🔒"),
            ("videos", bool(message.get("video")), "ارسال فیلم توی این گروه قفله 🔒"),
            ("audio", bool(message.get("audio")), "ارسال آهنگ توی این گروه قفله 🔒"),
            ("files", bool(message.get("document")), "ارسال فایل توی این گروه قفله 🔒"),
            ("animated_stickers", bool(sticker.get("is_animated") or sticker.get("is_video")), "ارسال استیکر متحرک توی این گروه قفله 🔒"),
            ("stickers", bool(sticker), "ارسال استیکر توی این گروه قفله 🔒"),
            ("gifs", bool(message.get("animation")), "ارسال گیف توی این گروه قفله 🔒"),
            ("contacts", bool(message.get("contact")), "ارسال مخاطب توی این گروه قفله 🔒"),
            ("location", bool(message.get("location") or message.get("venue")), "ارسال مکان توی این گروه قفله 🔒"),
            ("voice", bool(message.get("voice")), "ارسال ویس توی این گروه قفله 🔒"),
            ("video_notes", bool(message.get("video_note")), "ارسال فیلم سلفی توی این گروه قفله 🔒"),
            ("bot_commands", text.strip().startswith("/"), "ارسال کامند توی این گروه قفله 🔒"),
            ("mentions", bool(entity_types & {"mention", "text_mention"}), "منشن کردن توی این گروه قفله 🔒"),
            ("spoiler", "spoiler" in entity_types or bool(message.get("has_media_spoiler")), "ارسال اسپویلر توی این گروه قفله 🔒"),
            ("external_replies", bool(message.get("external_reply")), "ریپلای خارجی توی این گروه قفله 🔒"),
            ("replies", bool(message.get("reply_to_message")), "ریپلای کردن توی این گروه قفله 🔒"),
            ("stories", bool(message.get("story")), "ارسال استوری توی این گروه قفله 🔒"),
            ("polls", bool(message.get("poll")), "ارسال نظرسنجی توی این گروه قفله 🔒"),
            ("text", bool(message.get("text")), "نوشتار توی این گروه قفله 🔒"),
        ]
        for key, condition, reason in checks:
            if locked(key, condition, reason):
                return True

        if state.get("anti_spam", True):
            now = time.time()
            times = self.message_times[(chat_id, sender_id)]
            times.append(now)
            while times and now - times[0] > 10:
                times.popleft()
            if len(times) > 5:
                times.clear()
                self.delete_message(chat_id, message_id) if message_id else None
                try:
                    self.restrict_user(chat_id, sender_id, muted=True, until_date=int(now + 300))
                    state["muted"][str(sender_id)] = {"name": display_name(sender), "until": int(now + 300)}
                    self.save_state()
                except Exception:
                    pass
                self.send_message(
                    chat_id,
                    f"🛡️ {user_mention(sender)} به خاطر اسپم، ۵ دقیقه سکوت شد.",
                )
                return True

        return False


    def send_photo(self, chat_id: int, photo_url: str, caption: str, reply_markup: dict | None = None) -> dict:
        caption = translate_ui(caption, self.group_language(chat_id))
        payload: dict = {"chat_id": chat_id, "photo": photo_url, "caption": caption, "parse_mode": "HTML"}
        if reply_markup:
            payload["reply_markup"] = reply_markup
        return self.call("sendPhoto", payload)

    def welcome_text_for(self, chat: dict, state: dict, member: dict) -> str:
        welcome = str(state.get("welcome_text") or "").strip()
        if not welcome:
            language = state.get("language") if state.get("language") in LANGUAGES else "fa"
            welcome = {
                "fa": "👋 {name} عزیز، به گروه {group} خوش اومدی!",
                "en": "👋 Welcome {name} to {group}!",
                "ru": "👋 {name}, добро пожаловать в группу {group}!",
                "ar": "👋 مرحبًا {name} في مجموعة {group}!",
                "zh": "👋 欢迎 {name} 加入 {group}！",
            }[language]
        welcome = welcome.replace("{name}", user_mention(member))
        welcome = welcome.replace("{group}", html.escape(chat.get("title") or "گروه"))
        return welcome

    def send_captcha(self, chat: dict, state: dict, member: dict, attempts: int = 0, force: bool = False) -> None:
        chat_id = chat["id"]
        if not force and str(member["id"]) in state.get("captcha_pending", {}):
            return
        answer = random.choice(CAPTCHA_ITEMS)
        options = random.sample([item for item in CAPTCHA_ITEMS if item != answer], 2) + [answer]
        random.shuffle(options)
        lang_index = _LANG_INDEX.get(self.group_language(chat_id))
        keyboard = {"inline_keyboard": [[
            {"text": CAPTCHA_NAMES[name][lang_index] if lang_index is not None else name,
             "callback_data": f"captcha:{member['id']}:{CAPTCHA_ITEMS.index((name, emoji, code))}", "style": "primary"}
            for name, emoji, code in options
        ]]}
        caption = (
            f"{self.welcome_text_for(chat, state, member)}\n\n"
            f"🧩 {user_mention(member)} برای اینکه ثابت کنی ربات نیستی، بگو توی عکس چیه؟\n"
            "درست بزنی سکوتت برداشته می‌شه؛ اشتباه بزنی سکوت می‌مونی."
        )
        state.setdefault("captcha_pending", {})[str(member["id"])] = {
            "answer": answer[0], "attempts": attempts,
        }
        self.save_state()
        photo_url = f"https://cdn.jsdelivr.net/gh/twitter/twemoji@14.0.2/assets/72x72/{answer[2]}.png"
        try:
            self.send_photo(chat_id, photo_url, caption, keyboard)
        except Exception:
            # اگه عکس لود نشد، ایموجی بزرگ می‌فرستیم تا کپچا از کار نیفته
            self.send_message(chat_id, f"{caption}\n\n{answer[1] * 5}", keyboard)

    def handle_new_members(self, message: dict) -> bool:
        new_members = message.get("new_chat_members") or []
        if not new_members:
            return False

        chat = message.get("chat") or {}
        chat_id = chat["id"]
        # تلگرام عضویت رو هم با پیام سیستمی می‌فرسته هم با chat_member؛
        # هر نفر فقط یک بار خوشامد/کپچا می‌گیره
        fresh_members = []
        for member in new_members:
            key = (chat_id, member.get("id"))
            if not member.get("is_bot") and time.time() - self.recent_joins.get(key, 0) < 180:
                continue
            fresh_members.append(member)
        new_members = fresh_members
        if not new_members:
            return True
        state = self.group_state(chat_id)
        if state.get("captcha"):
            pending = state.get("captcha_pending", {})
            new_members = [m for m in new_members if m.get("is_bot") or str(m.get("id")) not in pending]
            if not new_members:
                return True
        state["stats"]["joins"] = int(state["stats"].get("joins", 0)) + len(new_members)

        inviter = message.get("from") or {}
        inviter_id = inviter.get("id")
        added_ids = {member.get("id") for member in new_members}
        real_added = [member for member in new_members if not member.get("is_bot")]

        if inviter_id and inviter_id not in added_ids and real_added:
            key = str(inviter_id)
            state["invite_counts"][key] = int(state["invite_counts"].get(key, 0)) + len(real_added)
            today = datetime.now(TEHRAN_TZ).strftime("%Y-%m-%d")
            daily_invites = state.setdefault("daily_invites", {})
            for old_day in [d for d in daily_invites if d != today]:
                daily_invites.pop(old_day, None)
            day_invites = daily_invites.setdefault(today, {})
            day_invites[key] = int(day_invites.get(key, 0)) + len(real_added)
            required = int(state["invite_required"].get(key, 0))
            if required and state["invite_counts"][key] >= required:
                state["invite_required"].pop(key, None)
                try:
                    self.restrict_user(chat_id, inviter_id, muted=False)
                    state["muted"].pop(key, None)
                    self.send_message(chat_id, f"✅ {user_mention(inviter)} دعوت لازم رو انجام داد و سکوتش برداشته شد.")
                except Exception:
                    pass

        locks = state.get("locks", {})
        inviter_is_admin = bool(
            inviter_id and inviter_id not in added_ids and self.is_admin(chat_id, inviter_id)
        )
        for member in new_members:
            if not member.get("is_bot"):
                continue
            if self.bot_id is not None and member.get("id") == self.bot_id:
                self.send_message(
                    chat_id,
                    "سلام! 👋🛡️\nمن ربات مدیریت گروه هستم.\n"
                    "ادمینم کن و دسترسی محدود کردن اعضا رو بهم بده، بعد بنویس <code>پنل</code>.",
                )
            elif locks.get("add_bots") and not inviter_is_admin:
                try:
                    self.call("banChatMember", {"chat_id": chat_id, "user_id": member["id"]})
                    self.send_message(chat_id, f"🤖 ربات {user_mention(member)} به خاطر قفل «اد کردن ربات» از گروه حذف شد.")
                except Exception:
                    pass

        for member in real_added:
            if locks.get("new_members") and not inviter_is_admin and not self.is_admin(chat_id, member["id"]):
                try:
                    self.call("banChatMember", {"chat_id": chat_id, "user_id": member["id"]})
                    self.call("unbanChatMember", {"chat_id": chat_id, "user_id": member["id"], "only_if_banned": True})
                    self.send_message(chat_id, f"🚪 {user_mention(member)} به خاطر قفل «عضو جدید» از گروه حذف شد.")
                except Exception:
                    pass
                continue

            self.recent_joins[(chat_id, member["id"])] = time.time()
            state.setdefault("join_dates", {})[str(member["id"])] = {
                "joined_at": int(time.time()), "exact": True,
            }
            if state.get("captcha"):
                try:
                    self.restrict_user(chat_id, member["id"], muted=True)
                    state["muted"][str(member["id"])] = display_name(member)
                except Exception:
                    pass
                self.send_captcha(chat, state, member)
                continue

            forced_invite = int(state.get("forced_invite") or 0)
            if forced_invite:
                already = int(state["invite_counts"].get(str(member["id"]), 0))
                if already < forced_invite:
                    state["invite_required"][str(member["id"])] = forced_invite
                    try:
                        self.restrict_user(chat_id, member["id"], muted=True)
                        state["muted"][str(member["id"])] = display_name(member)
                    except Exception:
                        pass
                    self.send_message(
                        chat_id,
                        f"{self.welcome_text_for(chat, state, member)}\n\n"
                        f"👥 {user_mention(member)} برای پیام دادن باید <b>{forced_invite} نفر</b> رو به گروه دعوت کنی.",
                    )
                    continue

            if state.get("welcome", True):
                self.send_message(chat_id, self.welcome_text_for(chat, state, member))

        self.save_state()
        return True

    def handle_captcha_callback(self, callback: dict, data: str) -> bool:
        if not data.startswith("captcha:"):
            return False
        parts = data.split(":")
        try:
            target_id = int(parts[1])
            choice = CAPTCHA_ITEMS[int(parts[2])][0] if len(parts) > 2 else None
        except (ValueError, IndexError):
            return True
        clicker = callback.get("from") or {}
        message = callback.get("message") or {}
        chat = message.get("chat") or {}
        chat_id = chat.get("id")
        message_id = message.get("message_id")
        if clicker.get("id") != target_id:
            self.call("answerCallbackQuery", {
                "callback_query_id": callback["id"],
                "text": translate_ui("این کپچا فقط برای عضو جدیده.", self.group_language(chat_id)),
                "show_alert": True,
            })
            return True
        if chat_id is None:
            return True
        state = self.group_state(chat_id)
        pending = state.setdefault("captcha_pending", {}).get(str(target_id)) or {}
        answer = pending.get("answer")
        # کپچای قدیمی تک‌دکمه‌ای یا بدون پاسخ ثبت‌شده: تأیید کن
        if choice is None or not answer or choice == answer:
            state["captcha_pending"].pop(str(target_id), None)
            try:
                self.restrict_user(chat_id, target_id, muted=False)
            except Exception:
                pass
            state["muted"].pop(str(target_id), None)
            self.save_state()
            if message_id:
                self.delete_message(chat_id, message_id)
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": translate_ui("درست بود ✅", self.group_language(chat_id))})
            return True
        attempts = int(pending.get("attempts", 0)) + 1
        if message_id:
            self.delete_message(chat_id, message_id)
        if attempts >= 3:
            state["captcha_pending"].pop(str(target_id), None)
            self.save_state()
            try:
                self.call("banChatMember", {"chat_id": chat_id, "user_id": target_id})
                self.call("unbanChatMember", {"chat_id": chat_id, "user_id": target_id, "only_if_banned": True})
            except Exception:
                pass
            self.send_message(
                chat_id,
                f"🤖 {user_mention(clicker)} سه بار کپچا رو اشتباه زد و به عنوان ربات از گروه حذف شد.",
            )
            self.call("answerCallbackQuery", {
                "callback_query_id": callback["id"], "text": translate_ui("اشتباه بود ❌", self.group_language(chat_id)), "show_alert": True,
            })
            return True
        self.call("answerCallbackQuery", {
            "callback_query_id": callback["id"],
            "text": translate_ui(f"اشتباه بود ❌ {3 - attempts} فرصت دیگه داری؛ فعلاً سکوت می‌مونی.", self.group_language(chat_id)),
            "show_alert": True,
        })
        self.send_captcha(chat, state, clicker, attempts=attempts, force=True)
        return True

    def handle_chat_member_update(self, update: dict) -> bool:
        """عضویت از راه لینک دعوت که پیام سیستمی نداره رو هم می‌گیره تا خوشامد جا نمونه."""
        event = update.get("chat_member") or {}
        chat = event.get("chat") or {}
        if chat.get("type") not in {"group", "supergroup"}:
            return False
        old_status = (event.get("old_chat_member") or {}).get("status")
        new_member = event.get("new_chat_member") or {}
        member = new_member.get("user") or {}
        if old_status not in {"left", "kicked"} or new_member.get("status") not in {"member", "restricted"}:
            return False
        if member.get("is_bot") or not member.get("id"):
            return False
        key = (chat["id"], member["id"])
        if time.time() - self.recent_joins.get(key, 0) < 120:
            return True
        self.recent_joins[key] = time.time()
        fake_message = {
            "chat": chat,
            "from": event.get("from") or member,
            "new_chat_members": [member],
        }
        # recent_joins رو handle_new_members دوباره ست می‌کنه؛ برای جلوگیری از حلقه پاکش می‌کنیم
        self.recent_joins.pop(key, None)
        return self.handle_new_members(fake_message)

    # ---------- updates ----------
    def handle_update(self, update: dict) -> None:
        callback = update.get("callback_query")
        if callback:
            data = callback.get("data", "")
            if data.startswith("owner:") or data.startswith("ulang:") or data == "language_menu":
                self.handle_private_callback(callback, data)
                return
            if not self.state.get("bot_enabled", True):
                self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "ربات فعلاً خاموشه 🔴"})
                return
            if data.startswith("panel:"):
                self.handle_panel_callback(callback, data)
                return
            if self.handle_captcha_callback(callback, data):
                return
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            message = callback.get("message") or {}
            chat = message.get("chat") or {}
            if chat.get("id") is not None:
                if message.get("message_id"):
                    clicker = callback.get("from") or {}
                    keyboard = main_keyboard(self.chat_language(chat["id"]), clicker.get("id") == OWNER_ID)
                    self.edit_message(chat["id"], message["message_id"], reply_for_callback(data), keyboard)
                else:
                    clicker = callback.get("from") or {}
                    keyboard = main_keyboard(self.chat_language(chat["id"]), clicker.get("id") == OWNER_ID)
                    self.send_panel_message(chat["id"], reply_for_callback(data), keyboard)
            return

        if update.get("chat_member"):
            if self.state.get("bot_enabled", True):
                self.handle_chat_member_update(update)
            return

        edited = update.get("edited_message") or {}
        if edited:
            chat = edited.get("chat") or {}
            if chat.get("type") in {"group", "supergroup"} and edited.get("message_id"):
                state = self.group_state(chat["id"])
                locks = state.get("locks", {})
                sender = edited.get("from") or {}
                has_media = any(
                    edited.get(key)
                    for key in ("photo", "video", "document", "animation", "voice", "audio", "video_note", "sticker")
                )
                if not sender.get("is_bot") and not self.is_admin(chat["id"], sender.get("id", 0)) and str(sender.get("id")) not in state.get("vip", {}) and str(sender.get("id")) not in state.get("exempt", {}):
                    if (locks.get("edited_media") and has_media) or locks.get("edited_messages"):
                        self.delete_message(chat["id"], edited["message_id"])
                        return
                # ویرایش پیام هم باید قوانین گروه رو رد نکنه (مثلاً افزودن لینک با ویرایش)
                self.enforce_group_rules(edited)
            return

        message = update.get("message") or {}
        chat = message.get("chat") or {}
        if chat.get("id") is None:
            return
        sender0 = message.get("from") or {}
        is_owner_private = chat.get("type") == "private" and sender0.get("id") == OWNER_ID
        if not self.state.get("bot_enabled", True) and not is_owner_private:
            return
        if chat.get("type") in {"group", "supergroup"} and chat.get("title"):
            group_state = self.group_state(chat["id"])
            group_state["title"] = chat["title"]
            if chat.get("username"):
                group_state["username"] = chat["username"]
        if is_owner_private:
            owner_text = (message.get("text") or "").strip()
            if self.owner_pending_broadcast and owner_text:
                self.owner_pending_broadcast = False
                if normalize_command_text(owner_text) == "لغو":
                    text_out, keyboard_out = self.owner_panel_content("main")
                    self.send_panel_message(chat["id"], text_out, keyboard_out)
                    return
                self.owner_broadcast_text = html.escape(owner_text)
                groups_count = len(self.state.get("groups", {}))
                self.send_panel_message(
                    chat["id"],
                    "📣 <b>پیش‌نمایش پیام همگانی</b>\n━━━━━━━━━━━━━━\n\n"
                    f"{html.escape(owner_text)}\n\n"
                    f"این پیام به <b>{groups_count}</b> گروه فرستاده می‌شه. مطمئنی؟",
                    {"inline_keyboard": [[
                        {"text": "✅ بفرست", "callback_data": "owner:broadcast_confirm", "style": "success"},
                        {"text": "❌ لغو", "callback_data": "owner:main", "style": "danger"},
                    ]]},
                )
                return
            if self.owner_pending_group_message is not None and owner_text:
                target_group = self.owner_pending_group_message
                self.owner_pending_group_message = None
                if normalize_command_text(owner_text) != "لغو":
                    try:
                        self.send_message(target_group, html.escape(owner_text))
                        result = "✅ پیام به گروه فرستاده شد."
                    except Exception as exc:
                        result = f"❌ پیام فرستاده نشد: {html.escape(str(exc))}"
                    self.send_panel_message(chat["id"], result,
                                            {"inline_keyboard": [[{"text": "بازگشت ↸", "callback_data": "owner:main", "style": "danger"}]]})
                    return
            if normalize_command_text(owner_text) in {"/owner", "پنل مالک", "پنل مدیریت ربات"}:
                text_out, keyboard_out = self.owner_panel_content("main")
                self.send_panel_message(chat["id"], text_out, keyboard_out)
                return

        if self.handle_new_members(message):
            state = self.group_state(chat["id"])
            if (state.get("delete_service") or state.get("locks", {}).get("service")) and message.get("message_id"):
                self.delete_message(chat["id"], message["message_id"])
            return

        if message.get("left_chat_member") or message.get("pinned_message"):
            state = self.group_state(chat["id"])
            if (state.get("delete_service") or state.get("locks", {}).get("service")) and message.get("message_id"):
                self.delete_message(chat["id"], message["message_id"])
            return

        text = message.get("text", "")
        is_group = chat.get("type") in {"group", "supergroup"}

        if is_group:
            state = self.group_state(chat["id"])
            state["stats"]["messages"] = int(state["stats"].get("messages", 0)) + 1
            sender = message.get("from") or {}
            if sender.get("id") and not sender.get("is_bot"):
                info = state["user_messages"].setdefault(str(sender["id"]), {"name": display_name(sender), "count": 0})
                info["name"] = display_name(sender)
                if sender.get("username"):
                    info["username"] = sender["username"]
                info["count"] = int(info.get("count", 0)) + 1
                state.setdefault("join_dates", {}).setdefault(str(sender["id"]), {
                    "joined_at": int(message.get("date") or time.time()), "exact": False,
                })
                today = datetime.now(TEHRAN_TZ).strftime("%Y-%m-%d")
                daily = state.setdefault("daily_messages", {})
                for old_day in [d for d in daily if d != today]:
                    daily.pop(old_day, None)
                day_counts = daily.setdefault(today, {})
                day_counts[str(sender["id"])] = int(day_counts.get(str(sender["id"]), 0)) + 1
            self.save_state()

        if is_group and text.strip():
            state = self.group_state(chat["id"])
            locks = state.get("locks", {})
            persian_commands = {
                "پنل", "panel", "سکوت", "حذف سکوت", "اخطار", "حذف اخطار", "بن", "حذف بن",
                "پین", "حذف پین", "حذف", "قوانین", "گزارش", "ادمین‌ها", "اطلاعات", "رتبه",
                "قفل گروه", "باز کردن گروه", "لینک گروه", "اطلاعات گروه",
            }
            sender = message.get("from") or {}
            command_locked = (
                (locks.get("bot_commands") and text.strip().startswith("/"))
                or (locks.get("commands") and normalize_command_text(text) in persian_commands)
            )
            if command_locked and not sender.get("is_bot") and not self.is_admin(chat["id"], sender.get("id", 0)) and str(sender.get("id")) not in state.get("vip", {}) and str(sender.get("id")) not in state.get("exempt", {}):
                if message.get("message_id"):
                    self.delete_message(chat["id"], message["message_id"])
                if self.should_notify(chat["id"], sender.get("id", 0), "command_lock"):
                    self.send_message(chat["id"], f"{user_mention(sender)} ارسال دستور توی این گروه قفله 🔒")
                return

        if is_panel_command(text):
            self.handle_panel_command(message)
            return

        action = parse_moderation_command(text)
        if action:
            self.handle_moderation_command(message, action)
            return

        if self.handle_warning_command(message, remove=normalize_command_text(text) in {"حذف اخطار", "پاک کردن اخطار"}):
            return

        if self.handle_extra_group_command(message):
            return

        if self.handle_settings_command(message):
            return

        normalized = normalize_command_text(text)
        if is_group and normalized.startswith("فونت "):
            font_text = text.strip().split(maxsplit=1)[1].strip()[:40]
            styles = fetch_font_styles(font_text)
            header = "• لیست فونت های پیشنهادی :\n\n"
            chunks, current = [], header
            for index, styled in enumerate(styles, 1):
                line = f"{index}- <code>{html.escape(styled)}</code>\n"
                if len(current) + len(line) > 3800:
                    chunks.append(current); current = ""
                current += line
            chunks.append(current)
            for chunk in chunks:
                self.send_message(chat["id"], chunk, None, message.get("message_id"))
            return
        if is_group and normalized in {"فال", "فال حافظ", "/fal"}:
            sender_name = html.escape(str((message.get("from") or {}).get("first_name") or "دوست عزیز"))
            try:
                self.send_photo(
                    chat["id"],
                    "https://api.codebazan.ir/fal/",
                    f"🔮 فال حافظ برای {sender_name} 🌹",
                )
            except Exception:
                self.send_message(chat["id"], "🔮 الان نتونستم فال بگیرم؛ دوباره بگو فال.", None, message.get("message_id"))
            return
        if is_group and normalized in {"بیو", "/bio"}:
            bio = fetch_random_bio()
            self.send_message(
                chat["id"],
                f"✨ {html.escape(bio)}" if bio else "✨ الان نتونستم بیو بیارم؛ دوباره بگو بیو.",
                None, message.get("message_id"),
            )
            return
        if is_group and normalized in {"جوک", "/joke"}:
            joke = fetch_random_joke() or random.choice(JOKES)
            self.send_message(chat["id"], f"😂 {html.escape(joke)}", None, message.get("message_id"))
            return
        if is_group and (normalized.startswith("هواشناسی ") or normalized.startswith("آب و هوا ")):
            city = text.strip().split(maxsplit=1)[1].strip() if normalized.startswith("هواشناسی ") else text.strip()[len("آب و هوا "):].strip()
            weather = fetch_weather(city) if city else None
            self.send_message(
                chat["id"],
                weather or f"🌦 شهر «{html.escape(city)}» رو پیدا نکردم؛ اسم شهر رو دقیق‌تر بنویس.",
                None, message.get("message_id"),
            )
            return
        if is_group and normalized.startswith("معنی "):
            word = text.strip()[len("معنی "):].strip()
            meaning = fetch_word_meaning(word) if word else None
            self.send_message(
                chat["id"],
                meaning or f"📖 معنی «{html.escape(word)}» رو پیدا نکردم؛ املاش رو چک کن.",
                None, message.get("message_id"),
            )
            return
        if is_group and normalized in {"شعر", "/poem"}:
            poem = fetch_random_poem()
            self.send_message(chat["id"], poem or "📜 الان نتونستم شعر بیارم، یه کم دیگه دوباره بگو شعر.", None, message.get("message_id"))
            return
        if is_group and normalized in {"ساعت", "تاریخ", "ساعت و تاریخ", "/time"}:
            self.send_message(chat["id"], datetime_announcement(), None, message.get("message_id"))
            return
        if is_group and normalized in {"قوانین", "/rules"}:
            state = self.group_state(chat["id"])
            rules = str(state.get("rules_text") or "").strip()
            if rules:
                text_out = f"📜 <b>قوانین گروه</b>\n━━━━━━━━━━━━━━\n\n{html.escape(rules)}"
            else:
                text_out = (
                    "• قانونی برای گروه ثبت نشده است !\n\n"
                    "» برای ثبت قوانین از دستور\n"
                    "<code>ثبت قوانین</code> را کپی و ارسال کنید."
                )
            self.send_message(chat["id"], text_out, None, message.get("message_id"))
            return

        if is_group and self.enforce_group_rules(message):
            return

        if is_group and text.strip():
            state = self.group_state(chat["id"])
            response = state.get("auto_replies", {}).get(normalize_command_text(text))
            if response:
                self.send_message(chat["id"], html.escape(str(response)), None, message.get("message_id"))
                return

        if is_group and self.handle_talk(message):
            return

        if is_group:
            command = text.strip().split(maxsplit=1)[0].split("@", 1)[0].lower() if text.strip() else ""
            if command not in {"/start", "/help"}:
                return

        sender = message.get("from") or {}
        if chat.get("type") == "private" and sender.get("id"):
            self.state.setdefault("users", {}).setdefault(str(sender["id"]), {})
        reply, keyboard = reply_for_text(
            text, sender.get("first_name", ""), self.chat_language(chat["id"]), sender.get("id") == OWNER_ID
        )
        if keyboard:
            self.send_panel_message(chat["id"], reply, keyboard)
        else:
            self.send_message(chat["id"], reply, keyboard)



    # ---------- پنل مدیریت مالک (فقط سازنده ربات) ----------
    def owner_stats(self) -> dict:
        groups = self.state.get("groups", {})
        stats = {
            "groups": len(groups),
            "users": len(self.state.get("users", {})),
            "known_members": sum(len(g.get("user_messages", {})) for g in groups.values()),
            "messages": sum(int(g.get("stats", {}).get("messages", 0)) for g in groups.values()),
            "joins": sum(int(g.get("stats", {}).get("joins", 0)) for g in groups.values()),
            "deleted": sum(int(g.get("stats", {}).get("deleted", 0)) for g in groups.values()),
            "muted": sum(len(g.get("muted", {})) for g in groups.values()),
            "banned": sum(len(g.get("banned", {})) for g in groups.values()),
            "warnings": sum(len(g.get("warnings", {})) for g in groups.values()),
            "scheduled": sum(len(g.get("scheduled_posts", [])) for g in groups.values()),
            "auto_replies": sum(len(g.get("auto_replies", {})) for g in groups.values()),
        }
        return stats

    def owner_panel_content(self, section: str = "main") -> tuple[str, dict]:
        stats = self.owner_stats()
        enabled = self.state.get("bot_enabled", True)
        talker = self.state.get("talker_enabled", True)
        uptime = int(time.time() - self.started_at)
        hours, minutes = uptime // 3600, (uptime % 3600) // 60
        back = [{"text": "بازگشت ↸", "callback_data": "owner:main", "style": "danger"}]
        if section == "stats":
            text = (
                "📊 <b>آمار کامل ربات</b>\n"
                "━━━━━━━━━━━━━━\n\n"
                f"👥 گروه‌ها: <b>{stats['groups']}</b>\n"
                f"🧑 اعضای شناخته‌شده: <b>{stats['known_members']}</b>\n"
                f"💬 پیام‌های گروه‌ها: <b>{stats['messages']}</b>\n"
                f"👋 ورود اعضا: <b>{stats['joins']}</b>\n"
                f"🧹 پیام‌های حذف‌شده: <b>{stats['deleted']}</b>\n"
                f"🔇 سکوت‌شده‌ها: <b>{stats['muted']}</b>\n"
                f"🚫 بن‌شده‌ها: <b>{stats['banned']}</b>\n"
                f"⚠️ اخطارها: <b>{stats['warnings']}</b>\n"
                f"⏰ پست‌های زمانبندی‌شده: <b>{stats['scheduled']}</b>\n"
                f"🤖 پاسخ‌های خودکار: <b>{stats['auto_replies']}</b>\n"
                f"⏱️ مدت روشن بودن: <b>{hours} ساعت و {minutes} دقیقه</b>"
            )
            return text, {"inline_keyboard": [back]}
        if section == "groups":
            groups = self.state.get("groups", {})
            if not groups:
                return "👥 <b>گروه‌های ربات</b>\n━━━━━━━━━━━━━━\n\nفعلاً ربات توی هیچ گروهی نیست.", {"inline_keyboard": [back]}
            lines = []
            rows = []
            for chat_id, group in list(groups.items())[:30]:
                title = html.escape(str(group.get("title") or "بدون نام"))
                username = group.get("username")
                if username:
                    link = f"https://t.me/{username}"
                elif str(chat_id).startswith("-100"):
                    link = f"https://t.me/c/{str(chat_id)[4:]}/1"
                else:
                    link = ""
                members = len(group.get("user_messages", {}))
                messages = int(group.get("stats", {}).get("messages", 0))
                language = LANGUAGES.get(group.get("language", "fa"), LANGUAGES["fa"])
                link_text = f' — <a href="{link}">لینک گروه</a>' if link else ""
                lines.append(
                    f"• <b>{title}</b>{link_text}\n"
                    f"  🆔 <code>{chat_id}</code> — 👥 {members} عضو — 💬 {messages} پیام — {language}"
                )
                row = [{"text": f"⚙️ {group.get('title') or chat_id}", "callback_data": f"owner:group:{chat_id}", "style": "primary"}]
                enter_link = link or group.get("invite_link")
                if enter_link:
                    row.append({"text": "🚪 ورود به گروه", "url": enter_link, "style": "success"})
                rows.append(row)
            rows.append(back)
            return "👥 <b>گروه‌های ربات</b>\n━━━━━━━━━━━━━━\n\n" + "\n".join(lines), {"inline_keyboard": rows}
        if section.startswith("group:"):
            chat_id = section.split(":", 1)[1]
            group = self.state.get("groups", {}).get(chat_id)
            if not group:
                return "این گروه پیدا نشد.", {"inline_keyboard": [back]}
            title = html.escape(str(group.get("title") or "بدون نام"))
            username = group.get("username")
            link = f"https://t.me/{username}" if username else (
                f"https://t.me/c/{chat_id[4:]}/1" if chat_id.startswith("-100") else ""
            )
            if not link:
                link = group.get("invite_link") or ""
            if not link:
                try:
                    created = self.call("createChatInviteLink", {"chat_id": int(chat_id), "name": "لینک مالک"})
                    if isinstance(created, dict) and created.get("invite_link"):
                        link = str(created["invite_link"])
                        group["invite_link"] = link
                        self.save_state()
                except Exception:
                    link = ""
            talk_mode = {"smart": "هوشمند 🧠", "always": "همیشه 💬", "off": "خاموش 🔕"}.get(group.get("talk_mode", "smart"))
            text = (
                f"⚙️ <b>{title}</b>\n━━━━━━━━━━━━━━\n\n"
                f"🆔 آیدی: <code>{chat_id}</code>\n"
                + (f'🔗 <a href="{link}">لینک گروه</a>\n' if link else "")
                + f"👥 اعضای شناخته‌شده: <b>{len(group.get('user_messages', {}))}</b>\n"
                f"💬 پیام‌ها: <b>{int(group.get('stats', {}).get('messages', 0))}</b>\n"
                f"🔇 سکوت‌شده‌ها: <b>{len(group.get('muted', {}))}</b> — 🚫 بن‌شده‌ها: <b>{len(group.get('banned', {}))}</b>\n"
                f"🌍 زبان: <b>{LANGUAGES.get(group.get('language', 'fa'), LANGUAGES['fa'])}</b>\n"
                f"💬 سخنگو: <b>{talk_mode}</b>\n"
                f"🧩 کپچا: <b>{'روشن' if group.get('captcha') else 'خاموش'}</b> — "
                f"👋 خوشامد: <b>{'روشن' if group.get('welcome', True) else 'خاموش'}</b>"
            )
            rows = []
            if link:
                rows.append([{"text": "🚪 ورود به گروه", "url": link, "style": "success"}])
            rows += [
                [
                    {"text": "📣 پیام به این گروه", "callback_data": f"owner:group_msg:{chat_id}", "style": "success"},
                    {"text": "💬 تغییر حالت سخنگو", "callback_data": f"owner:group_talk:{chat_id}", "style": "primary"},
                ],
                [
                    {"text": "🧹 پاک کردن اخطارها", "callback_data": f"owner:group_clear_warn:{chat_id}", "style": "primary"},
                    {"text": "🚪 خروج ربات از گروه", "callback_data": f"owner:group_leave:{chat_id}", "style": "danger"},
                ],
                [{"text": "بازگشت ↸", "callback_data": "owner:groups", "style": "danger"}],
            ]
            return text, {"inline_keyboard": rows}
        text = (
            "👑 <b>پنل مدیریت ربات</b>\n"
            "━━━━━━━━━━━━━━\n"
            "سلام علی، رئیس! 😎\n\n"
            f"وضعیت ربات: <b>{'روشن 🟢' if enabled else 'خاموش 🔴'}</b>\n"
            f"سخنگو: <b>{'روشن 💬' if talker else 'خاموش 🔕'}</b>\n"
            f"👥 گروه‌ها: <b>{stats['groups']}</b> — 💬 پیام‌ها: <b>{stats['messages']}</b>\n"
            f"⏱️ روشن از {hours} ساعت و {minutes} دقیقه پیش\n\n"
            "👇 یه بخش رو انتخاب کن:"
        )
        rows = [
            [
                {"text": "📊 آمار کامل", "callback_data": "owner:stats", "style": "primary"},
                {"text": "👥 گروه‌ها", "callback_data": "owner:groups", "style": "primary"},
            ],
            [
                {"text": "📣 پیام همگانی", "callback_data": "owner:broadcast", "style": "success"},
                {"text": "🧹 پاکسازی حافظه سخنگو", "callback_data": "owner:clear_memory", "style": "primary"},
            ],
            [
                {"text": f"💬 سخنگو: {'روشن' if talker else 'خاموش'}", "callback_data": "owner:toggle_talker",
                 "style": "success" if talker else "danger"},
                {"text": f"{'🔴 خاموش کردن ربات' if enabled else '🟢 روشن کردن ربات'}",
                 "callback_data": "owner:toggle_bot", "style": "danger" if enabled else "success"},
            ],
            [
                {"text": "🧠 تست API سخنگو", "callback_data": "owner:api_test", "style": "primary"},
                {"text": "🔄 ری‌استارت ربات", "callback_data": "owner:restart", "style": "danger"},
            ],
            [{"text": "بازگشت ↸", "callback_data": "owner:menu", "style": "danger"}],
        ]
        return text, {"inline_keyboard": rows}

    def handle_private_callback(self, callback: dict, data: str) -> bool:
        clicker = callback.get("from") or {}
        message = callback.get("message") or {}
        chat = message.get("chat") or {}
        chat_id, message_id = chat.get("id"), message.get("message_id")
        if chat_id is None or message_id is None:
            return False
        is_owner = clicker.get("id") == OWNER_ID
        if data.startswith("ulang:"):
            code = data.split(":", 1)[1]
            if code in LANGUAGES:
                user = self.state.setdefault("users", {}).setdefault(str(clicker.get("id")), {})
                user["language"] = code
                self.save_state()
                self.call("answerCallbackQuery", {
                    "callback_query_id": callback["id"],
                    "text": translate_ui("زبان ربات تنظیم شد", code) + f": {LANGUAGES[code]}",
                })
                reply, keyboard = reply_for_text("/start", clicker.get("first_name", ""), code, is_owner)
                self.edit_message(chat_id, message_id, reply, keyboard)
            return True
        if data == "language_menu":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            current = self.chat_language(chat_id)
            text = (
                "🌍 <b>زبان ربات</b>\n━━━━━━━━━━━━━━\n\n"
                f"زبان فعلی: <b>{LANGUAGES.get(current, LANGUAGES['fa'])}</b>\n\n"
                "زبان کل ربات و پاسخ‌های سخنگو با این انتخاب عوض می‌شه."
            )
            rows = [
                [{"text": f"{'✓ ' if current == code else ''}{label}", "callback_data": f"ulang:{code}",
                  "style": "success" if current == code else "primary"}]
                for code, label in LANGUAGES.items()
            ]
            self.edit_message(chat_id, message_id, text, {"inline_keyboard": rows})
            return True
        if not data.startswith("owner:"):
            return False
        if not is_owner:
            self.call("answerCallbackQuery", {
                "callback_query_id": callback["id"],
                "text": "⛔ این پنل فقط برای سازنده رباته.",
                "show_alert": True,
            })
            return True
        action = data.split(":", 1)[1]
        if action == "toggle_bot":
            self.state["bot_enabled"] = not self.state.get("bot_enabled", True)
            self.save_state()
            self.call("answerCallbackQuery", {
                "callback_query_id": callback["id"],
                "text": "ربات روشن شد 🟢" if self.state["bot_enabled"] else "ربات خاموش شد 🔴",
            })
        elif action == "toggle_talker":
            self.state["talker_enabled"] = not self.state.get("talker_enabled", True)
            self.save_state()
            self.call("answerCallbackQuery", {
                "callback_query_id": callback["id"],
                "text": "سخنگو روشن شد 💬" if self.state["talker_enabled"] else "سخنگو خاموش شد 🔕",
            })
        elif action == "clear_memory":
            for group in self.state.get("groups", {}).values():
                group["chat_memory"] = {}
            self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "حافظه سخنگو پاک شد 🧹"})
        elif action == "broadcast":
            self.owner_pending_broadcast = True
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            self.edit_message(
                chat_id, message_id,
                "📣 <b>پیام همگانی</b>\n━━━━━━━━━━━━━━\n\n"
                "متن پیامی که می‌خوای به همه گروه‌ها فرستاده بشه رو همین‌جا بفرست.\n"
                "برای لغو بنویس <code>لغو</code>.",
                {"inline_keyboard": [[{"text": "❌ لغو", "callback_data": "owner:main", "style": "danger"}]]},
            )
            return True
        elif action == "broadcast_confirm":
            broadcast_text = self.owner_broadcast_text
            self.owner_broadcast_text = ""
            sent = failed = 0
            for group_id in list(self.state.get("groups", {})):
                try:
                    self.send_message(int(group_id), broadcast_text)
                    sent += 1
                except Exception:
                    failed += 1
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "پیام همگانی فرستاده شد 📣"})
            self.edit_message(
                chat_id, message_id,
                f"📣 <b>پیام همگانی فرستاده شد</b>\n\n✅ موفق: <b>{sent}</b> گروه\n❌ ناموفق: <b>{failed}</b> گروه",
                {"inline_keyboard": [[{"text": "بازگشت ↸", "callback_data": "owner:main", "style": "danger"}]]},
            )
            return True
        elif action.startswith("group_talk:"):
            group_id = action.split(":", 1)[1]
            group = self.state.get("groups", {}).get(group_id)
            if group:
                order = ["smart", "always", "off"]
                group["talk_mode"] = order[(order.index(group.get("talk_mode", "smart")) + 1) % 3]
                self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "حالت سخنگو عوض شد 💬"})
            text, keyboard = self.owner_panel_content(f"group:{group_id}")
            self.edit_message(chat_id, message_id, text, keyboard)
            return
        elif action.startswith("group_clear_warn:"):
            group_id = action.split(":", 1)[1]
            group = self.state.get("groups", {}).get(group_id)
            if group:
                group["warnings"] = {}
                self.save_state()
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "اخطارها پاک شد 🧹"})
            text, keyboard = self.owner_panel_content(f"group:{group_id}")
            self.edit_message(chat_id, message_id, text, keyboard)
            return
        elif action.startswith("group_msg:"):
            self.owner_pending_group_message = int(action.split(":", 1)[1])
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            self.edit_message(
                chat_id, message_id,
                "📣 <b>پیام به گروه</b>\n━━━━━━━━━━━━━━\n\nمتن پیام رو همین‌جا بفرست تا به اون گروه بره.\nبرای لغو بنویس <code>لغو</code>.",
                {"inline_keyboard": [[{"text": "❌ لغو", "callback_data": "owner:groups", "style": "danger"}]]},
            )
            return
        elif action.startswith("group_leave_confirm:"):
            group_id = action.split(":", 1)[1]
            try:
                self.call("leaveChat", {"chat_id": int(group_id)})
                self.state.get("groups", {}).pop(group_id, None)
                self.save_state()
                result = "🚪 ربات از گروه خارج شد."
            except Exception as exc:
                result = f"خروج انجام نشد: {html.escape(str(exc))}"
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            self.edit_message(chat_id, message_id, result,
                              {"inline_keyboard": [[{"text": "بازگشت ↸", "callback_data": "owner:groups", "style": "danger"}]]})
            return
        elif action.startswith("group_leave:"):
            group_id = action.split(":", 1)[1]
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            self.edit_message(
                chat_id, message_id,
                "🚪 <b>خروج ربات از گروه؟</b>\n\nمطمئنی؟ ربات از گروه میاد بیرون و دیگه مدیریتش نمی‌کنه.",
                {"inline_keyboard": [[
                    {"text": "✅ آره، خارج شو", "callback_data": f"owner:group_leave_confirm:{group_id}", "style": "danger"},
                    {"text": "❌ لغو", "callback_data": f"owner:group:{group_id}", "style": "primary"},
                ]]},
            )
            return
        elif action == "api_test":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "در حال تست API... 🧠"})
            started = time.time()
            reply = ai_chat_reply("سلام", "علی")
            elapsed = round(time.time() - started, 1)
            status = f"✅ API سخنگو سالمه ({elapsed} ثانیه)\n\nجواب تست: {reply}" if reply else "❌ API سخنگو جواب نداد؛ مغز محلی فعاله."
            self.edit_message(chat_id, message_id, f"🧠 <b>تست API سخنگو</b>\n━━━━━━━━━━━━━━\n\n{status}",
                              {"inline_keyboard": [[{"text": "بازگشت ↸", "callback_data": "owner:main", "style": "danger"}]]})
            return
        elif action == "restart":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"], "text": "در حال ری‌استارت... 🔄"})
            self.edit_message(chat_id, message_id, "🔄 <b>ربات در حال ری‌استارته...</b>\nچند ثانیه دیگه برمی‌گرده.",
                              {"inline_keyboard": [[{"text": "بازگشت ↸", "callback_data": "owner:main", "style": "danger"}]]})
            self.save_state()
            threading.Timer(1.0, lambda: os.execv(sys.executable, [sys.executable, "-u"] + sys.argv)).start()
            return
        elif action == "menu":
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
            reply, keyboard = reply_for_text(
                "/start", clicker.get("first_name", ""), self.chat_language(chat_id), True
            )
            self.edit_message(chat_id, message_id, reply, keyboard)
            return True
        else:
            self.call("answerCallbackQuery", {"callback_query_id": callback["id"]})
        section = action if action in {"stats", "groups"} or action.startswith("group:") else "main"
        text, keyboard = self.owner_panel_content(section)
        self.edit_message(chat_id, message_id, text, keyboard)
        return True


    def handle_talk(self, message: dict) -> bool:
        """سخنگوی فارسی: توی گروه با اعضا حرف می‌زنه و ریپلای می‌کنه."""
        chat = message.get("chat") or {}
        sender = message.get("from") or {}
        text = (message.get("text") or "").strip()
        if not text or sender.get("is_bot"):
            return False
        if not self.state.get("talker_enabled", True):
            return False
        state = self.group_state(chat["id"])
        mode = state.get("talk_mode", "smart")
        if mode == "off":
            return False
        reply_to = message.get("reply_to_message") or {}
        reply_sender = reply_to.get("from") or {}
        replied_to_bot = bool(
            (self.bot_id is not None and reply_sender.get("id") == self.bot_id)
            or (reply_sender.get("username") or "").lower() == BOT_USERNAME.lower()
        )
        mentioned = f"@{BOT_USERNAME}".lower() in text.lower()
        cleaned_tokens = set(clean_chat_text(text).split())
        called = bool(cleaned_tokens & {"ربات", "بات", "سخنگو", "نگهبان", "bot", "رز", "رزی", "rose"}) or mentioned
        title = state.get("titles", {}).get(str(sender.get("id")))
        name = title or ("علی" if sender.get("id") == OWNER_ID else (sender.get("first_name") or ""))
        memory = state.setdefault("chat_memory", {}).setdefault(str(sender.get("id")), {})
        last_reply = str(memory.get("last_reply") or "")
        cleaned = clean_chat_text(text)

        reply: str | None = None
        reaction: str | None = None
        if cleaned in {"معما", "یه معما بگو", "معما بگو"}:
            question, answer = random.choice(RIDDLES)
            memory["riddle"] = answer
            reply = f"🧩 معما: {question}\n\nجوابشو حدس بزن؛ اگه نشد بگو «جواب معما» 😏"
        elif cleaned in {"جواب معما", "جوابش چیه", "جواب"} and memory.get("riddle"):
            reply = f"جواب معما: <b>{memory.pop('riddle')}</b> 😎"
        elif cleaned in {"سنگ", "کاغذ", "قیچی"} and (replied_to_bot or called or mode == "always"):
            mine = random.choice(["سنگ 🪨", "کاغذ 📄", "قیچی ✂️"])
            wins = {("سنگ", "قیچی"), ("کاغذ", "سنگ"), ("قیچی", "کاغذ")}
            mine_key = mine.split()[0]
            if mine_key == cleaned:
                result = "مساوی شدیم! دوباره؟ 😄"
            elif (cleaned, mine_key) in wins:
                result = "بردی! آفرین قهرمان 🏆"
            else:
                result = "من بردم 😎 دوباره تلاش کن!"
            reply = f"من {mine} آوردم. {result}"
        else:
            reply = safe_math_reply(text)
            if not reply:
                talked = chat_reply(text, name, last_reply)
                should_speak = bool(talked) or mode == "always" or replied_to_bot or called
                if should_speak:
                    if talked:
                        reaction = talked[1]
                    try:
                        self.call("sendChatAction", {"chat_id": chat["id"], "action": "typing"})
                    except Exception:
                        pass
                    # اول هوش مصنوعی رایگان؛ اگه جواب نداد، مغز محلی
                    language = state.get("language", "fa")
                    reply = ai_chat_reply(text, name, memory.get("history") or [], language)
                    if not reply:
                        if language != "fa":
                            reply = AI_FALLBACKS.get(language, AI_FALLBACKS["en"])
                        else:
                            reply = talked[0] if talked else chat_fallback(text, name, last_reply)
        if not reply:
            return False

        memory["name"] = name
        memory["count"] = int(memory.get("count", 0)) + 1
        memory["last_reply"] = reply
        history = memory.get("history") or []
        history.append({"role": "user", "content": text[:300]})
        history.append({"role": "assistant", "content": re.sub(r"<[^>]+>", "", reply)[:300]})
        memory["history"] = history[-8:]
        self.save_state()
        if reaction and message.get("message_id"):
            try:
                self.call("setMessageReaction", {
                    "chat_id": chat["id"],
                    "message_id": message["message_id"],
                    "reaction": [{"type": "emoji", "emoji": reaction}],
                })
            except Exception:
                pass
        self.send_message(chat["id"], reply, None, message.get("message_id"))
        return True

    def check_scheduled_posts(self) -> None:
        now = int(time.time())
        changed = False
        for chat_id, state in list(self.state.get("groups", {}).items()):
            # Expired timed mutes leave the muted list on their own.
            muted = state.get("muted", {})
            expired = [
                user_id for user_id, value in muted.items()
                if isinstance(value, dict) and value.get("until") and int(value["until"]) <= now
            ]
            for user_id in expired:
                muted.pop(user_id, None)
                changed = True
            # Announce night-mode start/end once per transition.
            night_active = self.night_mode_active(state)
            previous = self.night_announced.get(str(chat_id))
            if previous is None:
                self.night_announced[str(chat_id)] = night_active
            elif previous != night_active:
                self.night_announced[str(chat_id)] = night_active
                night = state.get("night_mode") or {}
                try:
                    if night_active:
                        self.send_message(
                            int(chat_id),
                            f"🌙 <b>حالت شب شروع شد.</b> گروه تا ساعت <b>{html.escape(str(night.get('end', '07:00')))}</b> قفله و فقط ادمین‌ها می‌تونن پیام بدن. شب بخیر! 🌙",
                        )
                    else:
                        self.send_message(int(chat_id), "☀️ <b>حالت شب تموم شد.</b> گروه باز شد؛ صبح بخیر! ☀️")
                except Exception as exc:
                    print(f"Night mode announce error: {exc}", file=sys.stderr, flush=True)
            posts = state.get("scheduled_posts", [])
            remaining = []
            for post in posts:
                if int(post.get("send_at", 0)) <= now:
                    try:
                        self.send_message(int(chat_id), html.escape(str(post.get("text", ""))))
                    except Exception as exc:
                        print(f"Scheduled post error: {exc}", file=sys.stderr, flush=True)
                    changed = True
                    if post.get("repeat") == "daily":
                        post = dict(post)
                        post["send_at"] = int(post["send_at"]) + 86400
                        remaining.append(post)
                else:
                    remaining.append(post)
            state["scheduled_posts"] = remaining
        if changed:
            self.save_state()

    def check_scheduled_unpins(self) -> None:
        unpins = self.state.get("scheduled_unpins", [])
        if not unpins:
            return
        now = time.time()
        remaining = []
        for item in unpins:
            if item.get("unpin_at", 0) <= now:
                try:
                    self.call("unpinChatMessage", {"chat_id": item["chat_id"], "message_id": item["message_id"]})
                except Exception:
                    pass
            else:
                remaining.append(item)
        if len(remaining) != len(unpins):
            self.state["scheduled_unpins"] = remaining
            self.save_state()

    def check_expired_panels(self) -> None:
        now = time.time()
        for (chat_id, message_id), last_activity in list(self.open_panels.items()):
            if now - last_activity >= 600:
                self.open_panels.pop((chat_id, message_id), None)
                try:
                    self.edit_message(chat_id, message_id, "• بدلیل عدم فعالیت پنل بسته شد! •", None)
                except Exception:
                    pass

    def scheduler_loop(self) -> None:
        while True:
            try:
                self.check_scheduled_unpins()
            except Exception:
                pass
            try:
                self.check_expired_panels()
            except Exception:
                pass
            try:
                self.check_scheduled_posts()
            except Exception as exc:
                print(f"Scheduler error: {exc}", file=sys.stderr, flush=True)
            time.sleep(15)

    def run(self) -> None:
        me = self.call("getMe")
        self.bot_id = me.get("id")
        username = me.get("username", "")
        threading.Thread(target=self.scheduler_loop, daemon=True).start()
        threading.Thread(target=self.backup_loop, daemon=True).start()
        print(f"Bot is running: @{username}", flush=True)
        print("Press Ctrl+C to stop.", flush=True)

        offset: int | None = None
        while True:
            try:
                payload: dict = {"timeout": 30, "allowed_updates": ["message", "edited_message", "callback_query", "chat_member"]}
                if offset is not None:
                    payload["offset"] = offset
                updates = self.call("getUpdates", payload, timeout=40)
                for update in updates:
                    offset = update["update_id"] + 1
                    try:
                        self.handle_update(update)
                    except Exception as exc:
                        print(f"Update error: {exc}", file=sys.stderr, flush=True)
            except KeyboardInterrupt:
                print("\nStopped.")
                return
            except (urllib.error.URLError, TimeoutError, RuntimeError) as exc:
                print(f"Network/API error: {exc}. Retrying in 3 seconds...", file=sys.stderr, flush=True)
                time.sleep(3)


if __name__ == "__main__":
    TelegramBot(load_token()).run()
