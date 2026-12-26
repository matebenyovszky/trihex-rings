"""Run in a clean source directory under Lean 4.33.1 with built Mathlib on LEAN_PATH."""
import os, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.stdout.reconfigure(encoding="utf-8")
os.environ["LEAN_PATH"] = "."+os.pathsep+os.environ.get("LEAN_PATH","")
modules = ("Cert19 Data20 Groups19 All20 Layout20 Enum20 Enum20Fuel Finite26 Tables26 Ready26 Pairs26 "
           "Geometry14 Hex20 Cluster20 Motion20 Plane20 Link20 Final20 ThreeRings20 Admissible20 "
           "Wall23 Rigid23 Profile23 KernelSample26 KernelRigidity26 KernelFactor26").split()
def build(m):
    print("Checking",m,flush=True)
    out=subprocess.run(["lean","-j2","-s65536","-o",m+".olean","./"+m+".lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=out.stdout.decode("utf8")
    print(log,flush=True)
    if out.returncode or 'sorryAx' in log or 'declaration uses' in log:raise RuntimeError(m)
    if m=="KernelRigidity26":
        if "'Declarative.regular_rigidity' depends on axioms:" not in log:raise RuntimeError("Missing axiom dump")
        print("Verified",m,flush=True)
if __name__=="__main__":
    subprocess.run(["lean","--version"],check=True)
    pending=modules[:]
    todo={m:set(z.split()[1]for z in Path(m+".lean").read_text(encoding="utf-8").splitlines() if z.startswith("import "))&set(modules)for m in pending}
    with ThreadPoolExecutor(max_workers=2) as pool:
        while pending:
            ready=[m for m in pending if not todo[m].intersection(pending)]
            if not ready:raise RuntimeError(pending)
            list(pool.map(build,ready))
            pending=[m for m in pending if m not in ready]
    print(f"All {len(modules)} modules compiled.",flush=True)


