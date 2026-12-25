"""Verify the standalone Lean project, with optional dependency and kernel checks."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.33.1"
FLT_URL = "https://github.com/anthropics/fermats-last-theorem.git"
PINS = {
    "flt_e2e": "6e837e75355538c7f80bab5b956861e86c4eacc2",
    "mathlib": "db584cd6d46c92f209a44c0f1c829460d327499d",
}
GOAL = "Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality"
STATEMENT_SHA256 = "60b7f8ea3e93e2a9b984e6d5192aaebd7b435e3394f44e012b30b84b887c2292"
FLT_TREE_SHA256 = "fc75a62e5d1cda4bae54ece102f64c4de85d2db54fe0b8ef2f7b3055e7cc2dd7"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXAMPLES = {
    GOAL,
    "CuspDisk.Generic.Fibre.bad_reduction_extension",
    "CuspDisk.Generic.Fibre.via_actual_kernel",
    "MazurApplication.rational_odd",
    "MazurApplication.five_integral",
    "MazurApplication.level_not_dvd_den",
    "MazurApplication.j_den_power_of_two",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def run(*cmd, capture=False, env=None):
    print("+", *cmd, flush=True)
    result = subprocess.run(
        cmd, cwd=ROOT, env=env, encoding="utf-8", errors="replace",
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None,
    )
    if capture:
        for line in result.stdout.splitlines():
            if not line.startswith("FLT_IMPORT "):
                print(line, flush=True)
    require(result.returncode == 0, f"{cmd[0]} exited with {result.returncode}")
    return result.stdout


def check_sources():
    require(read("lean-toolchain").strip() == TOOLCHAIN, "Unexpected toolchain")
    manifest = json.loads(read("lake-manifest.json"))
    packages = {p["name"]: p for p in manifest["packages"]}
    for name, rev in PINS.items():
        require(packages[name].get("rev") == rev, f"Unexpected pin for {name}")
    flt = packages["flt_e2e"]
    require(flt.get("url") == FLT_URL, "Unexpected FLT repository in lake-manifest.json")
    require(flt.get("inputRev") == PINS["flt_e2e"], "Unexpected FLT input revision")
    config = read("lakefile.toml")
    require(FLT_URL in config and PINS["flt_e2e"] in config, "Check lakefile.toml")
    header = f"theorem {GOAL} : ("
    entry = read("MazurOdd.lean")
    require(entry.count(header) == 1, "Expected exactly one public theorem header")
    statement, end, _ = entry.split(header)[1].partition(") := by")
    digest = hashlib.sha256(statement.encode("utf-8")).hexdigest()
    require(end and digest == STATEMENT_SHA256, f"Target statement changed: {digest}")
    print("Statement SHA-256", digest, flush=True)
    sources = {"MazurOdd": ROOT / "MazurOdd.lean"}
    sources.update({"MazurOdd." + f.stem: f for f in (ROOT / "MazurOdd").glob("*.lean")})
    seen, upstream = set(), set()
    todo = ["MazurOdd"]
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        for imp in re.findall(r"^import (\S+)", read(sources[module]), re.MULTILINE):
            if imp.startswith("MazurOdd."):
                todo.append(imp)
            elif imp.startswith(("Definitions.", "Theorems.", "P2M.")):
                upstream.add(imp)
    require(seen == set(sources), f"Unreachable modules: {set(sources) - seen}")
    print(f"Local modules: {len(seen)}. Direct FLT imports: {len(upstream)}.", flush=True)
    return seen, manifest


def check_closure(manifest):
    output = run("lake", "env", "lean", "-j2", "-s65536", "--run",
                 "scripts/ProofClosure.lean", "--imports", capture=True)
    require("CLOSURE_OK" in output.splitlines(), "Proof dependency audit incomplete")
    names = set(re.findall(r"^FLT_IMPORT (\S+)$", output, re.MULTILINE))
    require(len(names) == 10888, f"Unexpected FLT module count: {len(names)}")
    base = ROOT / manifest["packagesDir"] / "flt_e2e"
    digest = hashlib.sha256()
    for path in sorted(name.replace(".", "/") + ".lean" for name in names):
        content = (base / path).read_bytes().replace(b"\r\n", b"\n")
        sha = hashlib.sha256(content).hexdigest()
        digest.update(f"{sha}  {path}\n".encode("utf-8"))
    print("FLT source set SHA-256", digest.hexdigest())
    require(digest.hexdigest() == FLT_TREE_SHA256, "Check the imported FLT sources")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--closure", action="store_true", help="Trace the public theorem's proof terms")
    parser.add_argument("--replay", action="store_true", help="Kernel replay of all local library modules")
    args = parser.parse_args()
    modules, manifest = check_sources()
    run("lake", "--log-level=error", "build")
    for package, rev in PINS.items():
        folder = Path(manifest["packagesDir"]) / package
        head = run("git", "-C", str(folder), "rev-parse", "HEAD", capture=True)
        require(head.strip() == rev, f"Check the local checkout of {package}")
    version = run("lake", "env", "lean", "--version", capture=True)
    require("version 4.33.1," in version, "Unexpected Lean version")
    output = run("lake", "env", "lean", "Examples.lean", capture=True)
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    require({n for n, _ in reports} == EXAMPLES, "Missing or unexpected axiom reports")
    for name, report in reports:
        require({a.strip() for a in report.split(",")} == AXIOMS, f"Check axioms of {name}")
    if args.closure:
        check_closure(manifest)
    if args.replay:
        env = os.environ.copy()
        env.setdefault("LEAN_NUM_THREADS", "2")
        log = run("lake", "env", "leanchecker", "-v", "MazurOdd", capture=True, env=env)
        checked = set(re.findall(r"^replaying (\S+)$", log, re.MULTILINE))
        require(checked == modules, f"Unexpected module set: {checked ^ modules}")
        print(f"Kernel replay passed for {len(checked)} local modules.")
    print("All requested checks passed.")


if __name__ == "__main__":
    try:
        main()
    except OSError as err:
        sys.exit(str(err))
