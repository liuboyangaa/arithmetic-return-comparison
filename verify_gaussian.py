"""Check the source-level Gaussian comparison under the pinned Lake environment.

Run "lake env python verify_gaussian.py --gln PATH --fresh" after building
the standalone theorems. PATH is a checkout of the upstream source revision.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
opts = argparse.ArgumentParser(description=__doc__)
opts.add_argument("--gln", type=Path, required=True, help="Path to the source tree")
opts.add_argument("--compiled", type=Path, help="Reuse a directory of compiled gln objects")
opts.add_argument("--jobs", type=int, default=2, help="Maximum parallel source compilations")
opts.add_argument("--fresh", action="store_true", help="Replay the entire transitive import graph")
args = opts.parse_args()
source = args.gln.resolve()
outdir = root / ".lake" / "comparison-source"
updir = args.compiled.resolve() if args.compiled else outdir / "upstream"
ourdir = outdir / "bridge"
os.chdir(root)
lock = json.loads((root / "GaussianSources.json").read_text(encoding="utf-8"))
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "3")


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def relative(n, ext):
    check(re.fullmatch(r"[\w.'«»]+", n) and ".." not in n and not n.startswith("."), n)
    return Path(n.replace(".", "/") + ext)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


check(lock["revision"] == "9924a353b78b2920c20fdf585ae0e302d6206451", "Unexpected revision")
check(env.get("LEAN_PATH"), "Use lake env python verify_gaussian.py --gln PATH")
check((root / ".lake/build/lib/lean/Anchored.olean").is_file(), "Build the standalone project first")
check("version 4.34.1" in subprocess.check_output(["lean", "--version"], text=True),
      "Unexpected Lean version")
check(args.jobs > 0, "Supply a positive worker count")
modules = lock["upstream"]
print("Verifying", len(modules), "pinned Gaussian sources", flush=True)
for name, entry in modules.items():
    f = source / relative(name, ".lean")
    check(f.is_file() and sha(f) == entry["sha256"], f"Unexpected source bytes in {name}")
    check(set(entry["imports"]) <= modules.keys(), f"Missing dependencies for {name}")
for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
    if (source / name).is_file():
        check(sha(source / name) == lock["configuration"][name], "Unexpected " + name)
ourdir.mkdir(parents=True, exist_ok=True)
# Preserve the pinned mathlib environment and place our own object directories first.
env["LEAN_PATH"] = os.pathsep.join([str(ourdir), str(updir), env["LEAN_PATH"]])


def compile_original(name):
    obj = updir / relative(name, ".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    command = ["lean", "-j2", "-DautoImplicit=false", "-Dlinter.all=false",
               "-o", str(obj), str(relative(name, ".lean"))]
    if name.startswith("Motives.AbelianVarieties.BaseExistence."):
        # Use the s8_L1 inference depth specified in the pinned lakefile.
        command[1:4] = ["-j2", "-DautoImplicit=false", "-Dlinter.unusedSectionVars=false",
                        "-DmaxSynthPendingDepth=3"]
    subprocess.run(command, cwd=source, env=env, check=True)


if not args.compiled:
    from graphlib import TopologicalSorter
    sorter = TopologicalSorter({n: d["imports"] for n, d in modules.items()})
    sorter.prepare()
    pending = {}
    count = 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as workers:
        while sorter.is_active():
            for n in sorter.get_ready():
                pending[workers.submit(compile_original, n)] = n
            done, _ = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
            for job in done:
                job.result()
                sorter.done(pending.pop(job))
                count += 1
                if count % 50 == 0 or count == len(modules):
                    print(count, "of", len(modules), "compiled", flush=True)
else:
    print("Reusing supplied upstream objects. Use --fresh to check their declarations.", flush=True)
    for name in modules:
        check((updir / relative(name, ".olean")).is_file(), "Missing compiled module " + name)

from prepare_pinned import DIGESTS, PROJECTED, compile_pinned

check(lock["pinnedViews"] == DIGESTS, "Projection inputs differ from source manifest")
compile_pinned(source, outdir / "views", ourdir, env)
views = subprocess.run(["leanchecker", "-v", "PinnedUnits"], env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
print(views.stdout, end="", flush=True)
check(views.returncode == 0, "Projection replay failed")
check(sorted(re.findall(r"(?m)^replaying (\S+)$", views.stdout)) == sorted(PROJECTED),
      "Projection replay list differs from specification")

audit = (root / "Gaussian/Audit.lean").read_text(encoding="utf-8-sig")
names = re.findall(r"(?m)^import (Gaussian\.\w+)$", audit)
targets = re.findall(r"(?m)^#print axioms (\S+)$", audit)
check(names == lock["comparison"], "Module list differs from the source manifest")
check(targets and len(set(targets)) == len(targets), "Missing or duplicate audit declarations")
check(len({n.casefold() for n in names}) == len(names), "Duplicate module name")
seen = set()
decls = []
for n in names + ["Gaussian.Audit"]:
    f = relative(n, ".lean")
    body = f.read_text(encoding="utf-8-sig")
    check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|opaque)\b", body),
          "Forbidden proof shortcut in " + n)
    imports = set(re.findall(r"(?m)^import (Gaussian\.\w+)$", body))
    check(imports <= seen, "Out of order or cyclic imports in " + n)
    seen.add(n)
    ns = []
    for line in body.splitlines():
        words = line.split()
        if line.startswith("namespace "):
            ns.append(words[1])
        elif line.startswith("end ") and ns and words[1] == ns[-1]:
            ns.pop()
        elif line.startswith("theorem "):
            decls.append(".".join(ns + [words[1]]))
    obj = ourdir / relative(n, ".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    print("Checking", n, flush=True)
    proc = subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                           "-o", str(obj), str(f)], env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
check(decls == targets, "Audit does not list exactly the bridge theorems")
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                  proc.stdout)
check([n for n, _ in rows] == targets, "Incomplete axiom output")
for n, used in rows:
    bad = {a.strip() for a in used.split(",") if a.strip()} - {"Classical.choice", "propext", "Quot.sound"}
    check(not bad, "Extra dependencies for " + n + " " + str(bad))
print("Checked", len(rows), "source-bridge theorem dependency reports", flush=True)
# A single module prefix avoids repeating the search-path walk for
# every individual module. Require the exact list of replayed modules.
expected = sorted([*names, "Gaussian.Audit"])
replay = subprocess.run(["leanchecker", "-v", "Gaussian"], env=env, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
print(replay.stdout, end="", flush=True)
check(replay.returncode == 0, "Module replay failed")
ran = re.findall(r"(?m)^replaying (\S+)$", replay.stdout)
check(sorted(ran) == expected, "Replayed module list differs from the locked comparison")
print("Matched", len(ran), "module replays", flush=True)
if args.fresh:
    subprocess.run(["leanchecker", "-v", "--fresh", "Gaussian.Audit"], env=env, check=True)
print("PASS", flush=True)
