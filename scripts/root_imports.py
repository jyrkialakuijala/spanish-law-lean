#!/usr/bin/env python3
"""Rewrite SpanishLaw.lean so that it imports every hand-written module (the catalogue has a root of its own)."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIELDS = ["Core", "Constitution", "Civil", "Family", "Criminal", "Tax", "Business", "Labour", "Public"]
names = [f"import SpanishLaw.{f}.{p.stem}" for f in FIELDS for p in sorted((ROOT / "SpanishLaw" / f).glob("*.lean"))]
(ROOT / "SpanishLaw.lean").write_text("\n".join(names) + "\n")
print(f"{len(names)} modules")
