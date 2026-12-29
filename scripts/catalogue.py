"""The acts published in the BOE as one list, from the two lists of the open-data API (fetch_catalogue.py).

An act comes from section I (Disposiciones generales) of a daily summary since September 1960, or from the database of
consolidated legislation, or from both; then the database decides kind, number and date. The summaries give only titles, from
which kind, number and date are read here. Corrections of errors are publications about an act, not acts, and are left out.
"""
import json
import re
import sys
from pathlib import Path
from typing import Iterator, NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boe import CATALOGUE, consolidated, slug  # noqa: E402

MONTHS = {m: i for i, m in enumerate(
    "enero febrero marzo abril mayo junio julio agosto septiembre octubre noviembre diciembre".split(), 1)} | {"setiembre": 9}
MONTH = "|".join(MONTHS)
# Misspelt months that occur in titles; only read there, never in citations.
TITLE_MONTHS = MONTHS | {"noviembres": 11, "dicembre": 12, "diciembe": 12, "novienbre": 11, "agostó": 8, "ferbrero": 2}
TITLE_MONTH = "|".join(sorted(TITLE_MONTHS, key=len, reverse=True))

# The start of a title without accents and signs, longest first -> kind.
STARTS = [("ley-organica", "Ley Orgánica"), ("ley-foral", "Ley Foral"), ("ley", "Ley"),
          ("real-decreto-legislativo", "Real Decreto Legislativo"), ("real-decreto-ley", "Real Decreto-ley"),
          ("real-decreto", "Real Decreto"), ("reales-decretos", "Real Decreto"),
          ("decreto-foral-legislativo", "Decreto Foral Legislativo"), ("decreto-legislativo", "Decreto Legislativo"),
          ("decreto-ley-foral", "Decreto-ley Foral"), ("decreto-ley", "Decreto-ley"), ("decreto", "Decreto"), ("orden", "Orden"),
          ("resolucion", "Resolución"), ("circular", "Circular"), ("instruccion", "Instrucción"), ("reglamento", "Reglamento"),
          ("constitucion", "Constitución")]
CORRECTION = re.compile(r"(correccion|rectificacion|fe-de-erratas|continuacion|conclusion)(-|$)")
COURT = re.compile(r"(recursos?|cuestion(es)?|conflictos?|sentencia|pleno|sala|impugnacion|providencia|auto)-")
TREATY = re.compile(r"(instrumentos?|convenio|convencion|acuerdos?-(entre|internacional|administrativo|de-cooperacion|marco|multilateral|europeo|relativo)|"
                    r"protocolo|tratado|canje|ratificacion|adhesion|aceptacion|enmiendas?|notificacion|aplicacion-provisional|estatuto|carta|"
                    r"memorando|declaracion|entrada-en-vigor|denuncia|extension|retirada|objecion|modificaciones?|anejos?|anexos?|textos?|codigo)(-|$)")
NUMBER = re.compile(r"(?:n[úu]mero\s+)?(?:[A-ZÑ]{2,4}/)?(?:\d+/)?(\d{1,5})(?:[ -]?bis)?/(\d{4}|\d{2})\b", re.I)
FULL_DATE = re.compile(rf"\b(\d{{1,2}})[ºª°]?\s+(?:de\s+)?({TITLE_MONTH})\s+(?:de|del)\s+(\d{{4}})", re.I)
SHORT_DATE = re.compile(rf"\b(?:de\s+)?(\d{{1,2}})[ºª°]?\s+(?:de\s+)?({TITLE_MONTH})\b", re.I)
# Region of an act by the name of the department that issued it.
REGIONS = [("andalucia", 1), ("aragon", 2), ("asturias", 3), ("balear", 4), ("canarias", 5), ("cantabria", 6), ("castilla-y-leon", 7),
           ("castilla-la-mancha", 8), ("cataluna", 9), ("valencian", 10), ("extremadura", 11), ("galicia", 12), ("madrid", 13),
           ("murcia", 14), ("navarra", 15), ("pais-vasco", 16), ("la-rioja", 17), ("ceuta", 18), ("melilla", 19)]
REGION_NAMES = ["Estado", "Andalucía", "Aragón", "Asturias", "Illes Balears", "Canarias", "Cantabria", "Castilla y León", "Castilla-La Mancha",
                "Cataluña", "Comunitat Valenciana", "Extremadura", "Galicia", "Comunidad de Madrid", "Región de Murcia", "Navarra", "País Vasco",
                "La Rioja", "Ceuta", "Melilla"]


class Act(NamedTuple):
    id: str
    kind: str
    number: int      # 0: the title states none
    date: str        # YYYYMMDD, day of issue; the day of publication if the title states none
    dated: bool      # the title or the database states the day of issue
    region: int      # position in REGION_NAMES
    published: str
    title: str
    section: str     # of the summary; "" if only in the database


def valid(y: int, m: int, d: int) -> bool:
    days = [31, 29 if y % 4 == 0 and (y % 100 or y % 400 == 0) else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    return 1 <= m <= 12 and 1 <= d <= days[m - 1]


def kind_of(title: str) -> str | None:
    """None for a correction and for a further part of an act printed over several days."""
    s = slug(title[:80])
    if CORRECTION.match(s) or re.search(r"\((continuaci[óo]n|conclusi[óo]n)", title, re.I):
        return None
    for start, kind in STARTS:
        if s == start or s.startswith(start + "-"):
            return kind
    return "Tribunal Constitucional" if COURT.match(s) else "Acuerdo Internacional" if TREATY.match(s) else \
        "Acuerdo" if s.startswith("acuerdo") else "Otros"


def number_and_date(title: str, published: str) -> tuple[int, str, bool]:
    head = title[:260]
    m = NUMBER.search(head[:60])
    number, year = (int(m[1]), m[2]) if m else (0, "")
    if len(year) == 2:
        year = ("19" if int(year) > 30 else "20") + year
    if m:
        short = SHORT_DATE.match(head[m.end():].lstrip(" ,;.")) or SHORT_DATE.search(head[m.end():m.end() + 40])
        if short:
            full = FULL_DATE.search(head[m.end():m.end() + 45])
            y = int(full[3]) if full else int(year)
            if valid(y, TITLE_MONTHS[short[2].lower()], int(short[1])):
                return number, f"{y}{TITLE_MONTHS[short[2].lower()]:02}{int(short[1]):02}", True
    full = FULL_DATE.search(head)
    if full and valid(int(full[3]), TITLE_MONTHS[full[2].lower()], int(full[1])):
        return number, f"{int(full[3])}{TITLE_MONTHS[full[2].lower()]:02}{int(full[1]):02}", True
    return number, published, False


def region_of(department: str) -> int:
    s = slug(department)
    if not re.search(r"comunidad|comunitat|region-de|generalitat|principado|ciudad-de|illes|islas-baleares|junta-de|gobierno-de|parlamento", s) or "ministerio" in s:
        return 0
    return next((n for name, n in REGIONS if name in s), 0)


def summary_rows() -> Iterator[dict]:
    for path in sorted((CATALOGUE / "summaries").glob("*.jsonl")):
        for line in path.open(encoding="utf-8"):
            yield json.loads(line)


def acts(all_sections: bool = False) -> list[Act]:
    """Section I and the consolidated acts; with `all_sections` also the acts of sections II and III."""
    out: dict[str, Act] = {}
    for r in summary_rows():
        if r["section"][0] != "1" and not all_sections:
            continue
        kind = kind_of(r["title"])
        if kind is None:
            continue
        number, date, dated = number_and_date(r["title"], r["date"])
        out[r["id"]] = Act(r["id"], kind, number, date, dated, region_of(r["department"]), r["date"], " ".join(r["title"].split()), r["section"])
    for c in consolidated():
        number = re.search(r"(\d+)/\d{4}$", c.get("numero_oficial") or "")
        n = int(number[1]) if number and int(number[1]) < 100000 else 0
        old = out.get(c["identificador"])
        region = region_of(c["departamento"]["texto"]) if c["ambito"]["codigo"] != "1" else 0
        out[c["identificador"]] = Act(c["identificador"], c["rango"]["texto"], n, c["fecha_disposicion"], True, region,
                                      c["fecha_publicacion"], " ".join(c["titulo"].split()), old.section if old else "")
    return list(out.values())
