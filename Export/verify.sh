#!/usr/bin/env bash
# Run with "bash verify.sh" to use the pinned Lake project.
# For a pre-provisioned Lean + Mathlib environment, run "bash verify.sh --local".
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  "") lake update mathlib
      lake exe cache get
      exec lake env bash verify.sh --local ;;
  --local) ;;
  *) echo "Use bash verify.sh [--local]" >&2; exit 2 ;;
esac
python3 - <<'PY'
from pathlib import Path
import hashlib
for line in Path('INPUTS.sha256').read_text().splitlines():
    expected, path = line.split('  ', 1)
    actual = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    if expected != actual:
        raise SystemExit('Hash mismatch for '+path)
    print(path, actual)
PY
export LEAN_NUM_THREADS=1
lean --version
paths=$(python3 -c 'import os
print(os.pathsep.join(os.path.abspath(p) for p in os.environ.get("LEAN_PATH","").split(os.pathsep)
                      if p and os.path.realpath(p) != os.path.realpath(".")))')
work=$(mktemp -d "${TMPDIR:-/tmp}/trott.XXXXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/OMAStatements"
cp statements/arxiv-2108.03664.lean "$work/OMAStatements/S_arxiv_2108_03664.lean"
cp proofs/arxiv-2108.03664.lean "$work/Candidate.lean"
cp Replay.lean Axioms.lean "$work/"
cd "$work"
export LEAN_PATH="$PWD:$paths"
options=(-j1 -s65536 -DElab.async=false -DautoImplicit=false)
echo "Compiling the original problem statement (one placeholder warning expected)"
lean "${options[@]}" -o OMAStatements/S_arxiv_2108_03664.olean OMAStatements/S_arxiv_2108_03664.lean
echo "Compiling the submitted proof"
lean "${options[@]}" -DwarningAsError=true -o Candidate.olean Candidate.lean
echo "Printing the checked declarations and their dependencies"
lean "${options[@]}" -DwarningAsError=true Axioms.lean
echo "Replaying without the problem's placeholder"
lean -j1 -s65536 --run Replay.lean
