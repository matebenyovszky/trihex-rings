"""Run after check26.py, check30.py, and check39.py."""
from pathlib import Path
import os,re,sys,subprocess
os.chdir(Path(__file__).resolve().parent)
sys.stdout.reconfigure(encoding="utf-8")
os.environ["LEAN_PATH"]="."+os.pathsep+os.environ.get("LEAN_PATH","")
mods="Radius40 Orbit40 Flipped40 Congruence40 Second40 Containment40".split()
names="single radial unique_center flipped clear ordered noncongruent iff_congruent excluded symmetric_test characterization containment".split()
def verify(log):
    for short in names:
        name="D40."+short
        h=re.search("'"+re.escape(name)+"' depends on axioms: "+r"\[([^\]]+)\]",log)
        if not h:raise RuntimeError(name)
        actual={x.strip()for x in h.group(1).split(',')}
        if actual!={"propext","Classical.choice","Quot.sound"}:raise RuntimeError((name,actual))
    print("All",len(names),"displayed theorems use only the three standard axioms.")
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
