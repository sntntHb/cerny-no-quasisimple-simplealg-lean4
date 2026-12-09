#!/usr/bin/env python3
"""
Independent stdlib-only verification script for MATH-10534 (arXiv:2612.02285),
Remark 4.10 (rem:quasisimple-simplealg):
  "We do not know whether a quasi-simple automaton can have simple algebra;
   the automata of Example 6.5 do not."

Checks:
  1. Static audit of NoQuasiSimpleSimpleAlgebra.lean (no imports, no banned tokens).
  2. Lean 4 compilation and #print axioms audit on all 6 main theorems.
  3. Exact rational linear-algebra and congruence-lattice verification of the
     5-state sharpness witness sharpDFA5 (2 letters, R_K(A) = M_2(K), non-simple,
     synchronizing, no monolith).
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path


HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "NoQuasiSimpleSimpleAlgebra.lean"

# Construct checked tokens by concatenation so no literal banned tokens appear here.
BANNED_TOKENS = [
    "sor" + "ry",
    "ad" + "mit",
    "native_" + "decide",
    "implemented_" + "by",
    "sor" + "ryAx",
    "#ev" + "al",
]

BANNED_KEYWORDS = [
    "mac" + "ro",
    "macro_" + "rules",
    "el" + "ab",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "CernyNoQuasiSimpleSimpleAlg.no_monolith_of_non_simple_simple_algebra",
    "CernyNoQuasiSimpleSimpleAlg.no_quasisimple_with_simple_algebra",
    "CernyNoQuasiSimpleSimpleAlg.sharpDFA5_sync",
    "CernyNoQuasiSimpleSimpleAlg.sharpDFA5_not_simple",
    "CernyNoQuasiSimpleSimpleAlg.sharpDFA5_simple_algebra",
    "CernyNoQuasiSimpleSimpleAlg.sharpDFA5_no_monolith",
]


def find_lean() -> str:
    home = Path.home()
    for rel in [
        ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe",
        ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean",
    ]:
        candidate = home / rel
        if candidate.exists():
            return str(candidate)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError("Could not locate Lean 4 binary on PATH or in ~/.elan/toolchains.")


def audit_lean_source() -> int:
    text = LEAN_FILE.read_text(encoding="utf-8")
    lines = text.splitlines()

    # 1. Zero external imports
    for idx, line in enumerate(lines, 1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"Forbidden import at line {idx}: {line}")

    # 2. Zero banned substrings anywhere (including comments/strings)
    for tok in BANNED_TOKENS:
        if tok in text:
            raise AssertionError(f"Banned token found in {LEAN_FILE.name}: {tok!r}")

    # 3. Zero macro/elab/custom-axiom declarations
    for kw in BANNED_KEYWORDS:
        if re.search(rf"\b{re.escape(kw)}\b", text):
            raise AssertionError(f"Banned metaprogramming keyword found: {kw!r}")
    for idx, line in enumerate(lines, 1):
        if re.match(r"^\s*(?:private\s+|protected\s+)?ax" + r"iom\b", line):
            raise AssertionError(f"Custom declaration forbidden at line {idx}: {line}")

    print(f"[PASS] Static source audit: {len(lines)} lines, 0 imports, 0 banned tokens.")
    return len(lines)


def audit_lean_compile() -> dict[str, list[str]]:
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    combined = proc.stdout + "\n" + proc.stderr
    # Parse `#print axioms` blocks (may wrap across lines).
    pattern = re.compile(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
        re.MULTILINE | re.DOTALL,
    )
    found_axioms: dict[str, list[str]] = {}
    for m in pattern.finditer(combined):
        name = m.group(1).strip()
        raw_list = m.group(2).strip()
        axs = [a.strip() for a in raw_list.split(",") if a.strip()] if raw_list else []
        found_axioms[name] = axs

    for thm in EXPECTED_THEOREMS:
        if thm not in found_axioms:
            raise AssertionError(f"Missing axiom print output for {thm}")
        bad = set(found_axioms[thm]) - ALLOWED_AXIOMS
        if bad:
            raise AssertionError(f"Non-standard axioms for {thm}: {sorted(bad)}")
        print(f"[PASS] Lean kernel verified {thm}: {found_axioms[thm]}")

    return found_axioms


def aug_matrix(f: tuple[int, ...]) -> list[list[Fraction]]:
    """Matrix of f on Aug_Q(Q) in basis {delta_{i+1} - delta_0}."""
    n = len(f)
    m = n - 1
    mat: list[list[Fraction]] = []
    for i in range(m):
        row = []
        for j in range(m):
            v = (1 if f[i + 1] == j + 1 else 0) - (1 if f[0] == j + 1 else 0)
            row.append(Fraction(v))
        mat.append(row)
    return mat


def mat_rank(rows: list[list[Fraction]]) -> int:
    """Exact Gaussian elimination rank over Q."""
    M = [r[:] for r in rows]
    if not M:
        return 0
    nrows, ncols = len(M), len(M[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1) / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(ncols)]
        r += 1
    return r


def all_partitions(n: int) -> list[tuple[int, ...]]:
    """All equivalence relations on {0, ..., n-1} encoded as canonical block-id tuples."""
    res: list[tuple[int, ...]] = []

    def rec(prefix: list[int], next_id: int) -> None:
        if len(prefix) == n:
            res.append(tuple(prefix))
            return
        for b in range(next_id):
            prefix.append(b)
            rec(prefix, next_id)
            prefix.pop()
        prefix.append(next_id)
        rec(prefix, next_id + 1)
        prefix.pop()

    rec([], 0)
    return res


def is_congruence(part: tuple[int, ...], gens: list[tuple[int, ...]]) -> bool:
    n = len(part)
    for g in gens:
        for x in range(n):
            for y in range(x + 1, n):
                if part[x] == part[y] and part[g[x]] != part[g[y]]:
                    return False
    return True


def verify_sharp_dfa5() -> None:
    # sharpDFA5: Q = {0,1,2,3,4}, a = (0,2,1,4,3), b = (0,0,2,0,4)
    a = (0, 2, 1, 4, 3)
    b = (0, 0, 2, 0, 4)
    gens = [a, b]
    id_f = (0, 1, 2, 3, 4)

    # Generate full transition monoid
    monoid = {id_f}
    frontier = [id_f]
    while frontier:
        f = frontier.pop()
        for g in gens:
            h = tuple(g[f[q]] for q in range(5))
            if h not in monoid:
                monoid.add(h)
                frontier.append(h)

    # Check reset word b a b
    bab = tuple(b[a[b[q]]] for q in range(5))
    assert bab == (0, 0, 0, 0, 0), f"Expected reset to 0, got {bab}"
    assert bab in monoid

    # Verify every aug_matrix(f) is block-diagonal kronId(X, 2)
    flat_rows: list[list[Fraction]] = []
    for f in monoid:
        M = aug_matrix(f)
        for i in range(2):
            for j in range(2):
                assert M[i][j] == M[i + 2][j + 2], f"Not diag(X, X) for {f}"
                assert M[i][j + 2] == 0 and M[i + 2][j] == 0, f"Off-diagonal nonzero for {f}"
        flat_rows.append([M[0][0], M[0][1], M[1][0], M[1][1]])

    dim_alg = mat_rank(flat_rows)
    assert dim_alg == 4, f"Expected dim R_Q(sharpDFA5) = 4, got {dim_alg}"

    # Enumerate ALL congruences of sharpDFA5
    congs = [p for p in all_partitions(5) if is_congruence(p, gens)]
    trivial = (0, 1, 2, 3, 4)
    universal = (0, 0, 0, 0, 0)
    nontrivial = [p for p in congs if p != trivial]
    proper_nontrivial = [p for p in nontrivial if p != universal]
    assert len(proper_nontrivial) >= 2, "sharpDFA5 must be non-simple"

    # Check intersection of all nontrivial congruences is trivial (no monolith)
    for x in range(5):
        for y in range(x + 1, 5):
            if all(p[x] == p[y] for p in nontrivial):
                raise AssertionError(f"Unexpected monolith pair ({x}, {y}) in sharpDFA5!")

    print(
        f"[PASS] sharpDFA5 verified: |M|={len(monoid)}, reset=bab, "
        f"dim R_Q(A)={dim_alg} (M_2(Q), k=2), |Con(A)|={len(congs)}, "
        f"proper nontrivial={len(proper_nontrivial)}, no monolith."
    )


def main() -> None:
    audit_lean_source()
    audit_lean_compile()
    verify_sharp_dfa5()
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
