"""Run after check26.py and check30.py, without reusing Stage 39 object files."""
from pathlib import Path
import os,subprocess,re,sys
os.chdir(Path(__file__).resolve().parent)
sys.stdout.reconfigure(encoding="utf-8")
os.environ["LEAN_PATH"]="."+os.pathsep+os.environ.get("LEAN_PATH","")
mods="Flow39 Lift39 Separation39 Plane39".split()
names="continuous_family warp commute support physical family valid quantitative different alternative euclidean embedded family113".split()
def verify(log):
    for short in names:
        name="D39."+short
        h=re.search("'"+re.escape(name)+"' depends on axioms: "+r"\[([^\]]+)\]",log)
        if not h: raise RuntimeError(name)
        actual={x.strip()for x in h.group(1).split(',')}
        want={"propext","Classical.choice","Quot.sound"}
        if short in ("family","family113"): want.add("finite._native.native_decide.ax_1_1")
        if actual!=want:raise RuntimeError((name,actual))
    print("All 13 printed axiom lists agree.")
if __name__=="__main__":
    log=""
    for m in mods:
        print("Checking",m,flush=True)
        p=subprocess.run(["lean","-j3","-s65536","-o",m+".olean","./"+m+".lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output=p.stdout.decode("utf8")
        print(output,flush=True)
        if p.returncode or "sorryAx"in output:raise RuntimeError(m)
        log+=output+"\n"
    verify(log)
