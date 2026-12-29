"""Verify the Trott companion with Python 3.9+. Run with --help for options."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "Lean"
ARITH = ROOT / "Arithmetic"
EXPORT = ROOT / "Export"
NAME = "arxiv-2108.03664.lean"


def require(condition, message):
    if not condition:
        raise SystemExit("Failed: " + message)


def check_hashes(manifest):
    files = manifest.read_text(encoding="utf-8").splitlines()
    require(files, f"empty manifest {manifest.name}")
    for line in files:
        digest, rel = line.split("  ", 1)
        path = manifest.parent / rel
        require(path.is_file() and sha256(path.read_bytes()).hexdigest() == digest, rel)


def sources():
    check_hashes(ROOT / "SHA256SUMS")
    # Pin the upstream pair independently of the companion's manifest.
    inputs = EXPORT / "INPUTS.sha256"
    require(sha256(inputs.read_bytes()).hexdigest() ==
            "049ac64a11d91dd32cbb1baccc759be2555bcd3a97b67e6c8c10ca13036a5b5a",
            "upstream checksums")
    check_hashes(inputs)
    original = (EXPORT / "statements" / NAME).read_bytes()
    # Keep every definition and quantifier, remove only the unfinished proof
    # and express its goal as a proposition. The imports are deliberately smaller.
    spec = (LEAN / "TrottSpec.lean").read_text(encoding="utf-8")
    imports, body = spec.split("\n\n", 1)
    require(all(line.startswith("import Mathlib.") for line in imports.splitlines()),
            "unexpected specification import")
    expected = original.decode().split("\n\n", 1)[1]
    expected = expected.replace("theorem main :", "def OriginalQuestion : Prop :=", 1)
    expected = expected.replace(" := by\n  sorry", "", 1)
    require(body == expected, "upstream definitions or target changed")
    print("Public proof, original definitions and target proposition agree.", flush=True)

    hints = subprocess.check_output([sys.executable, "-B", "hints.py"], cwd=ARITH)
    require(hints == (LEAN / "Hints.lean").read_bytes(), "generated hint table")
    print("Regenerated the complete modular table byte for byte.", flush=True)


def run(cwd, *args):
    print("Running", *args, flush=True)
    subprocess.run(args, cwd=cwd, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="source, bounds and small unit tests only")
    mode.add_argument("--lean", action="store_true", help="also compile and replay the full companion")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent Lean modules (default 1)")
    parser.add_argument("--local", action="store_true", help="use a preconfigured Lean and LEAN_PATH")
    args = parser.parse_args()
    if args.jobs < 1 or ((args.local or args.jobs != 1) and not args.lean):
        parser.error("--jobs must be positive, and --local and --jobs require --lean")

    sources()
    scripts = ["bounds.py", "test_spacing.py"]
    if not args.quick:
        scripts += ["compare_spacing.py", "analytic_tests.py"]
    for script in scripts:
        run(ARITH, sys.executable, "-B", script)
    if args.lean:
        command = [sys.executable, "-B", "build.py", str(args.jobs)]
        if not args.local:
            # Lake uses the committed manifest. Request only the imports we need
            # and their transitive dependencies from the Mathlib cache.
            modules = sorted({line.split()[1] for path in LEAN.glob("*.lean")
                              for line in path.read_text(encoding="utf-8").splitlines()
                              if line.startswith("import Mathlib.")})
            run(LEAN, "lake", "exe", "cache", "get", *modules)
            command = ["lake", "env", *command]
        run(LEAN, *command)
    else:
        print("Lean was not run. Use --lean to compile and replay.")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
