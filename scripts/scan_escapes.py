#!/usr/bin/env python3
"""Fail if any Lean source (comments and strings stripped) uses an escape hatch."""
import pathlib, re, sys

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|unsafe|axiom|extern|opaque)\b")

def strip(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n": i += 1
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)

bad = 0
root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".")
for p in sorted(list(root.glob("LeanHPC/**/*.lean")) + [root / "Main.lean", root / "LeanHPC.lean"]):
    for ln, line in enumerate(strip(p.read_text()).splitlines(), 1):
        m = FORBIDDEN.search(line)
        if m:
            print(f"{p}:{ln}: forbidden `{m.group(1)}`: {line.strip()}"); bad += 1
sys.exit(1 if bad else 0)
