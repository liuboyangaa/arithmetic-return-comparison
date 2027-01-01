"""Rebuild the project, check the theorem audit, and replay the Lean declarations."""
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault("LEAN_NUM_THREADS", "5")
audit = (root / "Audit.lean").read_text(encoding="utf-8-sig")
mods = re.findall(r"(?m)^import (\w+)$", audit)
targets = re.findall(r"(?m)^#print axioms (\S+)$", audit)
allowed = {"propext", "Classical.choice", "Quot.sound"}


def check(cond, msg):
    if not cond:
        raise SystemExit(msg)


def run(*cmd, capture=False):
    print("+", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, stdout=subprocess.PIPE if capture else None,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if proc.returncode:
        if capture:
            print(proc.stdout)
        raise SystemExit(proc.returncode)
    return proc.stdout


check(len(set(targets)) == len(targets) and len(targets) > 0, "Missing or duplicate audit targets")
decls = []
for m in mods + ["Audit"]:
    path = root / (m + ".lean")
    src = path.read_text(encoding="utf-8-sig")
    check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|opaque)\b", src),
          f"Disallowed declaration or proof shortcut in {path.name}")
    ns = []
    for line in src.splitlines():
        words = line.split()
        if line.startswith("namespace "):
            ns.append(words[1])
        elif line.startswith("end ") and ns and words[1] == ns[-1]:
            ns.pop()
        elif line.startswith("theorem "):
            decls.append(".".join(ns + [words[1]]))
check(targets == decls, "The explicit audit list and theorem declarations differ")
run("lake", "build", "Audit")
out = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", capture=True)
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out)
check([name for name, _ in rows] == targets, "Expected the full audit output")
for name, deps in rows:
    bad = {a.strip() for a in deps.split(",") if a.strip()} - allowed
    check(not bad, f"Extra dependencies for {name} {sorted(bad)}")
print(f"Checked {len(rows)} theorem dependency reports", flush=True)
run("lake", "env", "leanchecker", "-v", *mods, "Audit")
if "--fresh" in sys.argv:
    run("lake", "env", "leanchecker", "-v", "--fresh", "Audit")
print("PASS", flush=True)
