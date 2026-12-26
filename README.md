# Recovering a tile from three prescribed trihex rings: proof supplement

- `paper.tex`, `paper.pdf`: the manuscript. Compile with XeLaTeX twice, next to `rings.pdf`.
- `figure/rings.py`: draws Figure 1. Run it from this folder with matplotlib installed: `python figure/rings.py`.
- `proof/`: 47 Lean modules, finite tables, LRAT certificates and two independent Python enumerations.

## Replay

Use Lean 4.33.1 and Mathlib at revision 0df444a360eaa60ab8c11dca51a86af692955474, built and on `LEAN_PATH`.
Work on a copy of `proof/`, because the build writes `.olean` files there.

    cd proof
    python verify.py                 # everything
    python verify.py --python-only   # the two enumerations, no Lean needed

| Statement in the paper | Lean name | Native evaluations |
|---|---|---:|
| Theorem 1, lattice | `Declarative.lattice` | 31 |
| Theorem 1, fundamental cell | `Declarative.factorization` | 47 |
| Theorem 1, reflected case | `Declarative.rigidity` | 47 |
| Theorem 1, equivalence | `D30.dichotomy` | 48 |
| Lemma 2 | `Declarative.profiles` | 47 |
| Proposition 3, family | `D39.family113`, `D39.family` | 1 |
| Proposition 3, distances | `D39.euclidean` | 0 |
| Proposition 3, disks | `D41.disk` | 0 |
| Proposition 3, noncongruence | `D40.iff_congruent` | 0 |
| Theorem 4 | `D40.containment`, `D40.characterization` | 0 |
| Arrangement counts and completions | `D41.counts`, `D41.continuations` | 2 |

Every theorem also uses the three standard Lean axioms. A native evaluation is trusted, not checked by the Lean kernel. `proof/Statements41.lean` prints the axioms of all these theorems and `check41.py` compares them with this table. The Python enumerations are a cross-check. No statement in the paper relies on them.

`audit19.py` rebuilds the 686 arrangements. `rigidity23.py` recomputes the 573 × 7 and 113 × 49 profiles.

## Files and licence

`MANIFEST.sha256` lists the hash of every file. Check it with `sha256sum -c MANIFEST.sha256`. The licence is CC BY 4.0, see `LICENSE.md`.
