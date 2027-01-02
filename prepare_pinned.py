"""Build four reproducible projections of pinned gln sources on demand.

No upstream import is allowed to provide the almost-everywhere power
criterion through EveryPlace.Assembly. The final Schinzel reduction takes
that input as an explicit argument. The comparison proves it separately.
"""
from hashlib import sha256
from pathlib import Path
import subprocess

PREFIX = "AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny."
POWERS = "AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers."
DIGESTS = {
    "ChevalleyUnits": "c44893b0046eb45113dac1e5d77348550b56916c2dd15804ab20e41273ba6ea9",
    "WeilCriterion": "d4005bf29bac432d8df7d044d987f27eb83b15e86f999710cc188c8937d282ab",
    "WeilTotallyComplexCharacters": "ab1609bd172303af7aeab7a1bb4c6f6ad7ce88da4283f3ea350281b1323dd2fb",
    "WeilInfinityTypes": "a5961eb6a3d98dcb28836c685bbd89cdeb7cc5f99600b7b530c3e8c1632da891"
}
NAMES = ("Reduction", "Criterion", "Complex", "Infinity")
INPUTS = [PREFIX + name for name in DIGESTS]
PROJECTED = ["PinnedUnits." + name for name in NAMES]

def substitute(s, old, new):
    if s.count(old) != 1:
        raise ValueError(f"Expected one match for {old!r}")
    return s.replace(old, new)

def prepare(src, folder):
    dest = Path(folder) / "PinnedUnits"
    dest.mkdir(parents=True, exist_ok=True)
    for idx, ((name, digest), target) in enumerate(zip(DIGESTS.items(), NAMES, strict=True)):
        body = (Path(src) / ((PREFIX+name).replace(".", "/") + ".lean")).read_bytes()
        if sha256(body).hexdigest() != digest:
            raise ValueError(f"Source mismatch for {name}")
        s = body.decode("utf-8-sig")
        if idx == 0:
            s = substitute(s, "import AutomorphicForms.GeneralLinear.EveryPlace.Assembly",
                           "import " + POWERS + "SUnitsModPowers\nimport " + POWERS + "Chevalley")
            s = substitute(s, "chevalleySUnitCongruence_holds_schinzel :",
                "schinzel_of_power (power : GeneralLinearForms.ConverseTheoremPreliminaries.PowerInExtensionOfPowerModAlmostAll) :")
            s = substitute(s, "GeneralLinearForms.Main.Top.sUnitsModPowersFinite_holds",
                           "GeneralLinearForms.Proofs₂.SUnitsModuloPowers.main")
            s = substitute(s, "GeneralLinearForms.Main.Top.powerOfLocallyAlmostEverywherePower_holds",
                           "power")
        else:
            s = substitute(s, "import " + INPUTS[idx-1], "import " + PROJECTED[idx-1])
        notice = ("-- Derived at build time from constantterm/gln, Apache-2.0.\n"
                  "-- Changes to imports and Schinzel input specified by prepare_pinned.py.\n")
        (dest / (target + ".lean")).write_bytes((notice+s).encode("utf-8"))

def compile_pinned(src, folder, out, env):
    prepare(src, folder)
    Path(out, "PinnedUnits").mkdir(exist_ok=True, parents=True)
    for mod in PROJECTED:
        print("Checking projection", mod, flush=True)
        rel = mod.replace(".", "/")
        subprocess.run(["lean", "-DautoImplicit=false", "-Dlinter.all=false", "-o",
                        str(Path(out).resolve() / (rel+".olean")), rel+".lean"],
                       cwd=folder, env=env, check=True)
