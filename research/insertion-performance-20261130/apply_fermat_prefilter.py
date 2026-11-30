#!/usr/bin/env python3
"""Add the verified cheap filter without changing the reference predicate.

Usage: apply_fermat_prefilter.py INPUT.lean OUTPUT.lean
The output still requires a complete official check before submission.
"""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
source = Path(sys.argv[1]).read_text()
generic = (here / "FermatPrefilter.lean").read_text()
generic = "namespace FermatPrefilter" + generic.split("namespace FermatPrefilter", 1)[1].split("#print axioms", 1)[0] + "end FermatPrefilter\n\n"
fixture = (here / "FermatPrefilterIntegration.lean").read_text()
extra = fixture[fixture.index("theorem small_true_of_keep"):fixture.index("#print axioms keepF_eq")]
assert source.count("def keepF (") == 1
assert source.count("theorem keepF_eq (") == 1
source = source.replace("namespace FastSharp", generic + "namespace FastSharp", 1)
source = source.replace("def keepF (", "def keepFOriginal (", 1)
marker = "/-- `keepF` behind a match on its argument"
assert source.count(marker) == 1
source = source.replace(marker, "def keepF (r : Nat) : Bool := sel (FermatPrefilter.small r) (keepFOriginal r) false\n\n" + marker, 1)
a = source.index("theorem keepF_eq (")
b = source.index("theorem keepLit_eq", a)
old = source[a:b].replace("theorem keepF_eq (", "theorem keepFOriginal_eq (").replace("keepF r =", "keepFOriginal r =").replace("unfold keepF ", "unfold keepFOriginal ")
source = source[:a] + old + extra + "\n" + source[b:]
Path(sys.argv[2]).write_text(source)
print(f"Wrote {len(source.encode())} bytes; full official verification still required.")
