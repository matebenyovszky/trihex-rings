"""Rebuild all 47 Lean files and replay the independent Python checks.

Usage: python verify.py [--python-only]
Needs Lean 4.33.1 and a built Mathlib at the revision given in README.md on LEAN_PATH.
"""
from pathlib import Path
import os, subprocess, sys
os.chdir(Path(__file__).resolve().parent)
steps = ["audit19.py", "rigidity23.py"]
if "--python-only" not in sys.argv:
    steps += ["check26.py", "check30.py", "check39.py", "check40.py", "check41.py"]
for step in steps:
    print("==", step, flush=True)
    subprocess.run([sys.executable, step], check=True)
print("All steps passed:", ", ".join(steps))
