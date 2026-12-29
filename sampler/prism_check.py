"""Construct independent finite Markov chains for the generated sampler's plans."""
from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from os import environ
import re
from stateless import plan, draw

CASES = [
    ("ordinary", (2,1,0,-1), 4, 1, 4, 1),
    ("both_filters", (1,0,3,2,-5), 5, F(3,2), 4, F(4,5)),
    ("boundary", (5,5,5,5,-1), 3, 1, 4, F(3,4)),
    ("unreachable", (-30,2,0,-30), 3, 1, 4, 1),
    ("almost_equal", (0,F(1,10**32)), 3, 1, 2, F(1,2)),
    ("tiny_gap", (0,1), 4, 1, 2, F(7310585786300048792511592418218362743652,10**40)),
    ("few_bits", (0,0,0,0,0,0), 2, 1, 6, 1),
]


def model(counts,bits):
    m = (1<<bits)-1
    n = len(counts)
    lines = ["dtmc", "module tickets",f"  phase : [0..{bits}] init 0;",
             f"  u : [0..{m}] init 0;",f"  i : [0..{n-1}] init 0;",
             "  done : bool init false;",
             f"  [] phase<{bits} & u<={m//2} -> 1/2:(phase'=phase+1)&(u'=2*u) + 1/2:(phase'=phase+1)&(u'=2*u+1);"]
    for j,c in enumerate(counts):
        guard = f"  [] phase={bits} & !done & i={j}"
        if c:
            lines.append(guard+f" & u<{c} -> (done'=true);")
        if j+1<n:
            lines.append(guard+f" & u>={c} -> (u'=u-{c})&(i'={j+1});")
    lines += ["  [] done -> true;", "endmodule"]
    return "\n".join(lines)+"\n"


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    base=Path("models")
    base.mkdir(exist_ok=True)
    prism=environ.get("PRISM","prism")
    print(run([prism,"-version"],text=True,capture_output=True,check=True).stdout.strip())
    for name,x,h,t,k,p in CASES:
        counts,r = plan(x,bits=h,temperature=t,top_k=k,top_p=p)
        mod=base/(name+".pm")
        props=base/(name+".pctl")
        mod.write_text(model(counts,h))
        props.write_text("P=? [ F done ]\n"+"".join(
            f"P=? [ F (done & i={j}) ]\n" for j in range(len(counts))))
        proc = run([prism,str(mod),str(props),"-exact"],text=True,capture_output=True)
        log = proc.stdout+proc.stderr
        vals = [F(u) for u in re.findall(r"^Result[^:]*:\s*([0-9./]+)",log,re.M)]
        direct = [draw(counts,u) for u in range(1<<h)]
        assert not proc.returncode and vals==[F(1)]+[F(c,1<<h) for c in counts],log
        assert vals[1:]==[F(direct.count(j),1<<h) for j in range(len(counts))]
        print(f"PASS {name}  counts={counts}, r={r}, P(done)={vals[0]}, exact probabilities={list(map(str,vals[1:]))}")

if __name__=="__main__":
    main()
