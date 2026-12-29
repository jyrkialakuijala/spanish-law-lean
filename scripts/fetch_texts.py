#!/usr/bin/env python3
"""Fetch the consolidated text of every act in .cache/catalogue/consolidated.json into .cache/texts/.

Resumable: a text is fetched only if it is missing or the list states a later update than the stored text.
"""
import re
import sys
import time
import gzip
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from boe import consolidated, fetch_text, text_file  # noqa: E402


def stale(act: dict) -> bool:
    path = text_file(act["identificador"])
    if not path.exists():
        return True
    with gzip.open(path) as f:
        found = re.search(rb"<fecha_actualizacion>([^<]*)<", f.read(4000))
    return not found or found[1].decode() < act["fecha_actualizacion"]


def main() -> None:
    acts = consolidated()
    # The state's own acts first, the longest-lived ranks before orders and resolutions.
    ranks = ["1070", "1290", "1300", "1310", "1320", "1340", "1510"]
    order = {r: i for i, r in enumerate(ranks)}
    todo = sorted((a for a in acts if stale(a)), key=lambda a: (a["ambito"]["codigo"], order.get(a["rango"]["codigo"], 9)))
    start = last = time.time()
    failed = []
    with ThreadPoolExecutor(3) as pool:
        jobs = {pool.submit(fetch_text, a["identificador"]): a["identificador"] for a in todo}
        for i, job in enumerate(as_completed(jobs), 1):
            try:
                if not job.result():
                    failed.append(jobs[job])
            except Exception as e:  # noqa: BLE001 - reported at the end, and the exit code says it
                print(f"{jobs[job]}: {e}", flush=True)
                failed.append(jobs[job])
            if time.time() - last > 60 or i == len(todo):
                last = time.time()
                spent = last - start
                print(f"{i}/{len(todo)} texts, {len(failed)} without one, {spent:.0f} s, about "
                      f"{spent / i * (len(todo) - i):.0f} s left", flush=True)
    print(f"{len(acts)} acts, {len(todo)} fetched, without a text: {failed}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
