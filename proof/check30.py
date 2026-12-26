"""Compile Stage 30 after the Stage 26 artifacts are on LEAN_PATH."""
from pathlib import Path
import subprocess,os,sys,re
os.chdir(Path(__file__).resolve().parent)
sys.stdout.reconfigure(encoding="utf-8")
os.environ["LEAN_PATH"] = "."+os.pathsep+os.environ.get("LEAN_PATH","")
mods="Euclid30 List30 Deform30 Local30 Inside30 Base30 Warp30 Example30".split()
counts={"Ax30.conjugates":0,"Ax30.turn_formula":0,"Ax30.swap_formula":0,"D30.valid":0,
        "D30.conditional":0,"D30.witness":1,"D30.rotation_only":2,"D30.classified":47,
        "D30.dichotomy":48}
def verify(data):
    for name,n in counts.items():
        p=re.search("'"+re.escape(name)+"' depends on axioms: "+r"\[([^\]]+)\]",data)
        if p is None:raise RuntimeError(name)
        ax=[a.strip()for a in p.group(1).split(",")]
        if {a for a in ax if "native_decide"not in a}!={"propext","Classical.choice","Quot.sound"} or len(ax)!=3+n:raise RuntimeError((name,ax))
    print("All expected axiom counts match.")
if __name__=="__main__":
    data=""
    for m in mods:
        print("Checking",m,flush=True)
        p=subprocess.run(["lean","-j3","-s65536","-o",m+".olean","./"+m+".lean"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=p.stdout.decode("utf8")
        print(out,flush=True)
        if p.returncode or "sorryAx"in out:raise RuntimeError(m)
        data+=out+"\n"
    verify(data)
