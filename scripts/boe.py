"""Reading the consolidated legislation of the BOE: acts, articles with their dated versions, plain text.
Used by the other scripts. The texts are kept in .cache/texts/IDENTIFIER.xml.gz as the open-data API gives them."""
import datetime
import gzip
import json
import os
import re
import time
import unicodedata
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from functools import lru_cache
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent
TEXTS = ROOT / ".cache" / "texts"
CATALOGUE = ROOT / ".cache" / "catalogue"
os.nice(10)  # the scripts give way to other work on the computer

API = "https://www.boe.es/datosabiertos/api"
# A generic client name on purpose: requests carry no detail of this project.
AGENT = "statute-fetcher/1.0"
TODAY = datetime.date.today().isoformat()
IDENTIFIER = re.compile(r"[A-Z]{3,5}-[A-Za-z]-\d{4}-\d+")


def request(path: str, accept: str, tries: int = 6) -> bytes | None:
    """The answer of the API, None if it says that there is nothing (404); other failures are tried again."""
    for attempt in range(tries):
        try:
            req = urllib.request.Request(f"{API}/{path}", headers={
                "User-Agent": AGENT, "Accept": accept, "Accept-Encoding": "gzip"})
            with urllib.request.urlopen(req, timeout=180) as r:
                body = r.read()
                return gzip.decompress(body) if r.headers.get("Content-Encoding") == "gzip" else body
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return None
            if attempt == tries - 1:
                raise
        except OSError:
            if attempt == tries - 1:
                raise
        time.sleep(5 * 2**attempt)
    raise AssertionError


def text_file(identifier: str) -> Path:
    return TEXTS / f"{identifier}.xml.gz"


def fetch_text(identifier: str) -> bool:
    """Store the consolidated text; False if the API has none."""
    body = request(f"legislacion-consolidada/id/{identifier}", "application/xml")
    if body is None or b"<texto>" not in body:
        return False
    ET.fromstring(body)  # a truncated answer is not well-formed and must not be stored
    TEXTS.mkdir(parents=True, exist_ok=True)
    path = text_file(identifier)
    tmp = path.with_suffix(f".tmp{time.monotonic_ns()}")
    tmp.write_bytes(gzip.compress(body, 6))
    tmp.rename(path)
    return True


class Article(NamedTuple):
    label: str      # "1255", "20-bis", "da-1" (disposición adicional), "dt-", "dd-", "df-", "unico"
    heading: str
    text: str
    notes: str      # the BOE's editorial notes: origin of each change, suspensions, judgments, future changes
    start: str      # first day of this version, YYYY-MM-DD, or "" if not stated
    next: str       # first day of a later version that is already published, or ""
    amended: bool   # there is more than the first version
    gone: bool      # repealed, removed, or void as a whole


def load(identifier: str) -> ET.Element:
    path = text_file(identifier)
    if not path.exists() and not fetch_text(identifier):
        raise SystemExit(f"{identifier}: no consolidated text")
    with gzip.open(path) as f:
        return ET.parse(f).getroot().find("data")


def clean(text: str) -> str:
    return re.sub(r"\s+", " ", text or "").strip()


def plain(node: ET.Element) -> str:
    """Text of a paragraph or table. Emphasised words are put in ⟦…⟧: a note may say that they are void
    («el inciso destacado … inconstitucional»)."""
    if node.tag == "table":
        rows = [" | ".join(clean(plain_children(c)) for c in tr) for tr in node.iter("tr")]
        return " // ".join(rows)
    return plain_children(node)


def plain_children(node: ET.Element) -> str:
    out = [node.text or ""]
    for child in node:
        inner = plain(child)
        if child.tag == "br":
            inner = " "
        elif child.tag in ("strong", "em", "b", "i", "u") and inner.strip():
            inner = f"⟦{inner}⟧"
        elif child.tag in ("p", "td", "th"):
            inner = f" {inner} "
        out += [inner, child.tail or ""]
    return "".join(out)


def slug(text: str) -> str:
    text = unicodedata.normalize("NFD", text)
    text = "".join(c for c in text if not unicodedata.combining(c)).lower()
    return re.sub(r"[^a-z0-9]+", "-", text).strip("-")


PROVISIONS = [("disposicion(?:es)? adicional(?:es)?", "da"), ("disposicion(?:es)? transitorias?", "dt"),
              ("disposicion(?:es)? derogatorias?", "dd"), ("disposicion(?:es)? final(?:es)?", "df")]


def number_words() -> dict[str, int]:
    """Number words of the headings, without accents; ordinals without their last vowel, which marks the gender."""
    out = {w: i for i, w in enumerate(
        "uno dos tres cuatro cinco seis siete ocho nueve diez once doce trece catorce quince dieciseis diecisiete "
        "dieciocho diecinueve veinte veintiuno veintidos veintitres veinticuatro veinticinco veintiseis veintisiete "
        "veintiocho veintinueve".split(), 1)}
    out |= {w: 10 * i for i, w in enumerate("treinta cuarenta cincuenta sesenta setenta ochenta noventa".split(), 3)}
    out |= {"un": 1, "cien": 100, "ciento": 100, "quinientos": 500, "setecientos": 700, "novecientos": 900}
    out |= {w + "cientos": 100 * i for i, w in enumerate("dos tres cuatro _ seis _ ocho".split(), 2) if w != "_"}
    for i, w in enumerate("primer segund tercer cuart quint sext septim octav noven".split(), 1):
        out |= {w + "o": i, w + "a": i}
    out |= {"primer": 1, "tercer": 3, "setimo": 7, "setima": 7}
    for i, w in enumerate("decim vigesim trigesim cuadragesim quincuagesim sexagesim septuagesim octogesim nonagesim centesim".split(), 1):
        out |= {w + "o": 10 * i, w + "a": 10 * i}
    for tens, stem in enumerate("decim vigesim trigesim cuadragesim quincuagesim sexagesim".split(), 1):
        out |= {stem + "octavo": 10 * tens + 8, stem + "octava": 10 * tens + 8}  # with one o: decimoctava
    out |= {"undecimo": 11, "undecima": 11, "duodecimo": 12, "duodecima": 12}
    return out


WORDS = number_words()
LONGEST = sorted(WORDS, key=len, reverse=True)


def numbered(s: str) -> str:
    """«ciento-ochenta-y-dos» -> 182, «vigesimoprimera-bis» -> 21-bis; anything else is left as it is."""
    total, rest = 0, s
    while rest:
        word = next((w for w in LONGEST if rest.startswith(w)), None)
        if word is None:
            break
        after = rest[len(word):]
        if after and after[0] != "-" and not (WORDS[word] % 10 == 0 and word[-1] in "oa"):
            break  # a word may run on only after a tens ordinal: decimotercera
        total, rest = total + WORDS[word], after.lstrip("-")
        rest = rest[2:] if rest.startswith("y-") else rest
    if not total or (rest and not re.fullmatch(r"(bis|ter|quater|quinquies|sexies|septies|octies|nonies|decies|undecies|duodecies)(-\w+)?", rest)):
        return s
    return f"{total}-{rest}" if rest else str(total)


def label(title: str, section: str = "") -> str:
    """«Artículo 20 bis» -> 20-bis; «Disposición adicional primera» -> da-1; «Primera» under the heading
    DISPOSICIONES TRANSITORIAS -> dt-1; «Artículo ciento ochenta y dos» -> 182."""
    t = re.sub(r"(?<=\d)\.(?=\d{3}\b)", "", title.strip())
    s = slug(t)
    s = re.sub(r"^art(iculos?|s)?-(?=.)", "", s)
    for pattern, short in PROVISIONS:
        m = re.match(pattern.replace(" ", "-") + r"(-|$)", s)
        if m:
            return f"{short}-{numbered(s[m.end():]) or 'unica'}"
    if section and not re.match(r"\d", s) and not title.lower().startswith("art"):
        return f"{section}-{numbered(s)}"
    return numbered(s)


GONE = re.compile(r"^[\s⟦(\[]*(derogad|suprimid|sin contenido|anulad|dejad[oa] sin (efecto|contenido)|deja(do)? sin efecto)", re.I)


def pick(versions: list[ET.Element], day: str) -> tuple[ET.Element | None, str]:
    """The version in force on a day, and the first day of the next one that is published.

    Of the versions that have begun, the last *published* one: the BOE writes each version with all earlier amendments in it. The
    one with the latest start can be a dead text, such as a deferred amendment that was undone or annulled before it began.
    """
    def start(v):
        s = v.get("fecha_vigencia") or v.get("fecha_publicacion") or ""
        return f"{s[:4]}-{s[4:6]}-{s[6:8]}" if re.fullmatch(r"\d{8}", s) else ""
    dated = sorted(((start(v), i, v) for i, v in enumerate(versions)), key=lambda x: x[:2])
    now = sorted((x for x in dated if x[0] <= day), key=lambda x: (x[2].get("fecha_publicacion") or "", x[1]))
    later = [x for x in dated if x[0] > day]
    return (now[-1][2] if now else None), (later[0][0] if later else "")


def articles(act: ET.Element, day: str = TODAY, headings: bool = False) -> list[Article]:
    """The articles and other provisions as in force on a day; one that begins later is left out."""
    out, section = [], ""
    for block in act.iterfind("texto/bloque"):
        versions = block.findall("version")
        version, following = pick(versions, day)
        title = clean(block.get("titulo"))
        kind = block.get("tipo")
        if kind == "encabezado":
            s = slug(title)
            section = next((short for p, short in PROVISIONS if re.search(p.replace(" ", "-"), s)), "")
            if not headings:
                continue
        elif not headings and (kind != "precepto" or re.match(r"(SECCI|CAP[IÍ]T|T[IÍ]TUL|LIBRO)", title, re.I)):
            continue
        if version is None:
            continue
        heading, body, notes = "", [], []
        for node in version:
            words = clean(plain(node))
            if node.tag == "blockquote":
                notes += [clean(plain(p)) for p in node]
            elif node.tag == "p" and node.get("class") == "articulo" and not heading and not body:
                heading = words
            elif words:
                body.append(words)
        text = "\n".join(body)
        start = (version.get("fecha_vigencia") or version.get("fecha_publicacion") or "")
        # A block repealed as a whole keeps its last words; only this date, its last day in force, tells.
        last = block.get("fecha_caducidad") or ""
        last = f"{last[:4]}-{last[4:6]}-{last[6:8]}" if len(last) == 8 else ""
        expired = bool(last) and last < day
        if last and not expired and (not following or last < following):
            following = (datetime.date.fromisoformat(last) + datetime.timedelta(days=1)).isoformat()
        out.append(Article(label(title or heading, section), heading, text, " ".join(notes),
                           f"{start[:4]}-{start[4:6]}-{start[6:8]}" if len(start) == 8 else "", following,
                           len(versions) > 1, expired or bool(GONE.match(text)) or (not text and bool(GONE.search(heading.split(". ")[-1])))))
    return out


def metadata(act: ET.Element) -> dict[str, str]:
    meta = act.find("metadatos")
    return {c.tag: clean(c.text) for c in meta}


@lru_cache(None)
def consolidated() -> list[dict]:
    """The list of consolidated acts (scripts/fetch_catalogue.py)."""
    return json.loads((CATALOGUE / "consolidated.json").read_text())
