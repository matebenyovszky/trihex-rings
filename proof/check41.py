"""Run after check40.py. Builds the last modules and lists the axioms behind every statement of the paper."""
from pathlib import Path
import os,re,subprocess,sys
os.chdir(Path(__file__).resolve().parent)
sys.stdout.reconfigure(encoding="utf-8")
os.environ["LEAN_PATH"]="."+os.pathsep+os.environ.get("LEAN_PATH","")
standard={"propext","Classical.choice","Quot.sound"}
native={"Declarative.lattice":31,"Declarative.factorization":47,"Declarative.rigidity":47,"D30.dichotomy":48,
 "Declarative.profiles":47,"D39.family113":1,"D39.family":1,"D39.euclidean":0,"D41.disk":0,
 "D40.iff_congruent":0,"D40.containment":0,"D40.characterization":0,"D41.counts":2,"D41.continuations":2}
def verify(log):
    for name,count in native.items():
        h=re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]+)\]",log)
        if not h: raise RuntimeError(name)
        used={x.strip() for x in h.group(1).split(",")}
        extra=used-standard
        if any("._native.native_decide." not in x for x in extra) or len(extra)!=count:
            raise RuntimeError((name,len(extra),sorted(extra)))
        print(f"{name}: standard axioms and {len(extra)} native evaluations")
if __name__=="__main__":
    log=""
    for m in ("Disk41","Count41","Statements41"):
        print("Checking",m,flush=True)
        p=subprocess.run(["lean","-j3","-s65536","-o",m+".olean","./"+m+".lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=p.stdout.decode("utf8")
        if p.returncode or "sorryAx" in out: raise RuntimeError(m+"\n"+out)
        log+=out+"\n"
    verify(log)
