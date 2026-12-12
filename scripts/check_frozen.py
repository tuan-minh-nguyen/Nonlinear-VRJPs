#!/usr/bin/env python3
"""Check the frozen-anchor discipline of this repository.

Checks:
  1. every manifest entry's file exists and matches its recorded SHA-256;
  2. `sorry` occurs only in DRAFT_SORRY anchors, once, as the registered body `by\\n  sorry`;
  3. no `axiom` or `admit` occurs in any project Lean file;
  4. no Lean file outside NonlinearVRJP/Frozen imports a frozen anchor (quarantine).

Exit status 0 if all checks pass. Usage: python3 scripts/check_frozen.py [repo_root]
"""
import hashlib
import json
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
manifest = json.loads((root / "frozen/manifest.json").read_text(encoding="utf-8"))
errors = []
source = manifest["source"]
if hashlib.sha256((root / source["path"]).read_bytes()).hexdigest() != source["sha256"]:
    errors.append("manuscript hash mismatch")
drafts = {}

for e in manifest["entries"]:
    path = root / e["path"]
    if not path.is_file():
        errors.append(f"missing frozen file {e['path']}")
        continue
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != e["file_sha256"]:
        errors.append(f"hash mismatch for {e['path']} (frozen file edited?)")
    if e["state"] == "DRAFT_SORRY":
        drafts[path] = e

word = lambda w: re.compile(r"(?<![\w.'])" + w + r"(?![\w'])")
strip_comments = lambda s: re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", s, flags=re.S))

lean_files = [p for p in root.rglob("*.lean")
              if not {".lake", "scratch"}.intersection(p.relative_to(root).parts)]
if not lean_files:
    errors.append("no Lean source files found")
registered = {root / e["path"] for e in manifest["entries"]}
for p in (root / "NonlinearVRJP/Frozen").rglob("*.lean"):
    if p not in registered:
        errors.append(f"unregistered frozen file {p.relative_to(root)}")

for p in lean_files:
    rel = p.relative_to(root).as_posix()
    code = strip_comments(p.read_text(encoding="utf-8"))
    n_sorry = len(word("sorry").findall(code))
    if p in drafts:
        if n_sorry != 1 or "by\n  sorry" not in code:
            errors.append(f"{rel}: DRAFT_SORRY anchor must contain exactly the body `by sorry`")
    elif n_sorry:
        errors.append(f"{rel}: unregistered sorry ({n_sorry})")
    if word("admit").search(code) or re.search(r"^\s*(private\s+)?axiom\s", code, re.M):
        errors.append(f"{rel}: forbidden `admit`/`axiom`")
    if not rel.startswith("NonlinearVRJP/Frozen/") and re.search(
            r"^\s*(public\s+)?import\s+NonlinearVRJP\.Frozen", code, re.M):
        errors.append(f"{rel}: imports a frozen anchor (quarantine violation)")

print(f"CHECKED_LEAN_FILES: {len(lean_files)}")
print(f"DRAFT_ANCHORS: {len(drafts)} " + " ".join(sorted(e['path'] for e in drafts.values())))
print(f"UNREGISTERED_SORRIES: {sum('unregistered sorry' in x for x in errors)}")
print(f"DRAFT_IMPORT_VIOLATIONS: {sum('quarantine' in x for x in errors)}")
for x in errors:
    print("ERROR:", x)
sys.exit(1 if errors else 0)
