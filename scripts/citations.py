#!/usr/bin/env python3
"""Read every consolidated text once: status of the act, number of articles in force, and its citations of other acts.

  citations.py            writes .cache/citations.jsonl, one line per act

A full citation is «Ley 35/2006, de 28 de noviembre», likewise for the other numbered kinds. Only provisions in force are
read, and not the editorial notes of the BOE: those are not the legislator's words. generate_findings.py tests the citations
against the catalogue.
"""
import json
import re
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boe import ROOT, TEXTS, articles, load, metadata  # noqa: E402
from catalogue import MONTH, MONTHS, valid  # noqa: E402

OUT = ROOT / ".cache" / "citations.jsonl"
KINDS = [("ley orgánica", "Ley Orgánica"), ("ley foral", "Ley Foral"), ("real decreto legislativo", "Real Decreto Legislativo"),
         (r"real decreto[ –—-]+ley", "Real Decreto-ley"), ("real decreto", "Real Decreto"), (r"decreto[ –—-]+ley foral", "Decreto-ley Foral"),
         ("decreto foral legislativo", "Decreto Foral Legislativo"), ("decreto legislativo", "Decreto Legislativo"),
         (r"decreto[ –—-]+ley", "Decreto-ley"), ("decreto", "Decreto"), ("ley", "Ley")]
CITE = re.compile(r"(?<![\w–—-])(?:" + "|".join(f"(?P<k{i}>{k})" for i, (k, _) in enumerate(KINDS)) +
                  rf")\s+(?P<n>\d{{1,5}})/(?P<y>19\d\d|20\d\d),?\s+de\s+(?P<d>\d{{1,2}})[ºª°]?\s+de\s+(?P<m>{MONTH})\b(?:\s+de(?:l)?\s+(?P<y2>\d{{4}}))?", re.I)


def found(text: str) -> list[dict]:
    out = []
    for m in CITE.finditer(text):
        kind = next(KINDS[i][1] for i in range(len(KINDS)) if m[f"k{i}"])
        before = text[max(0, m.start() - 6):m.start()].lower()
        if kind in ("Ley", "Decreto", "Decreto-ley", "Decreto Legislativo") and re.search(r"(real|foral|norma|decreto|decretos)[ –—-]*$", before):
            continue
        out.append({"kind": kind, "number": int(m["n"]), "year": int(m["y"]), "month": MONTHS[m["m"].lower()], "day": int(m["d"]),
                    "possible": valid(int(m["y"]), MONTHS[m["m"].lower()], int(m["d"])),
                    "context": text[max(0, m.start() - 80):m.end() + 100], "after": text[m.end():m.end() + 100]})
    return out


def main() -> None:
    paths = sorted(TEXTS.glob("*.xml.gz"))
    start = last = time.time()
    cites = 0
    tmp = OUT.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        for i, path in enumerate(paths, 1):
            act = load(path.name.removesuffix(".xml.gz"))
            meta = metadata(act)
            ended = any(meta.get(k) == "S" for k in ("estatus_derogacion", "estatus_anulacion", "vigencia_agotada"))
            authors = {v.get("id_norma") for v in act.iterfind("texto/bloque/version")}
            provisions = [a for a in articles(act) if not a.gone]
            quoted = [] if ended else [c | {"article": a.label} for a in provisions for c in found(f"{a.heading} {a.text}".replace("⟦", "").replace("⟧", ""))]
            cites += len(quoted)
            f.write(json.dumps({"id": meta["identificador"], "title": meta["titulo"], "state": meta["ambito"] == "Estatal",
                                "status": 3 if ended else 2 if len(authors) > 1 else 1,
                                "articles": 0 if ended else len(provisions), "citations": quoted}, ensure_ascii=False) + "\n")
            if time.time() - last > 60 or i == len(paths):
                last = time.time()
                print(f"{i}/{len(paths)} acts, {cites} citations, {last - start:.0f} s, about "
                      f"{(last - start) / i * (len(paths) - i):.0f} s left", flush=True)
    tmp.rename(OUT)


if __name__ == "__main__":
    main()
