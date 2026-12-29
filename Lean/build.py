"""Build the modules reachable from Results.lean and replay them in a fresh kernel.

Run via ../verify.py --lean. Direct invocation under lake env is useful
during development, when tracked files intentionally differ from their hashes.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ["lean", "-j1", "-s65536"]
STRICT = ["-DElab.async=false", "-DautoImplicit=false", "-DwarningAsError=true"]


def dependencies():
    """The sources use one plain import per line. Reject missing or unused modules."""
    files = {f.stem: f for f in ROOT.glob("*.lean") if f.stem != "Replay"}
    graph = {}
    pending = ["Results"]
    while pending:
        mod = pending.pop()
        if mod in graph:
            continue
        if mod not in files:
            raise ValueError(f"Unknown module {mod}")
        imports = re.findall(r"^import (\S+)$", files[mod].read_text(encoding="utf-8"), re.M)
        graph[mod] = [m for m in imports if not m.startswith("Mathlib.")]
        pending.extend(graph[mod])
    if set(files) != set(graph):
        raise ValueError(f"Unreachable modules: {sorted(set(files)-set(graph))}")
    return graph


def build(jobs):
    graph = dependencies()
    order = list(TopologicalSorter(graph).static_order())
    # Resolve relative Lake paths before changing directory. Local objects from a
    # previous build must never supply a missing proof.
    paths = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep)
             if p and Path(p).resolve() != ROOT]
    with tempfile.TemporaryDirectory(prefix="trott-") as work:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([work, *paths]),
                   LEAN_NUM_THREADS="1", MIMALLOC_PURGE_DELAY="12")
        shutil.copyfile(ROOT / "lean-toolchain", Path(work) / "lean-toolchain")
        for mod in [*order, "Replay"]:
            shutil.copyfile(ROOT / f"{mod}.lean", Path(work) / f"{mod}.lean")

        def run(*args):
            subprocess.run([*LEAN, *args], cwd=work, env=env, check=True)

        def compile_module(mod):
            print("Checking", mod, flush=True)
            run(*STRICT, "-o", mod+".olean", mod+".lean")

        run("--version")
        schedule = TopologicalSorter(graph)
        schedule.prepare()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            running = {}
            while schedule.is_active():
                for mod in schedule.get_ready():
                    running[pool.submit(compile_module, mod)] = mod
                for task in wait(running, return_when=FIRST_COMPLETED).done:
                    task.result()
                    schedule.done(running.pop(task))
        print(f"Replaying {len(order)} modules", flush=True)
        run("--run", "Replay.lean", *order)


if __name__ == "__main__":
    build(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
