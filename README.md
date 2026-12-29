# Noise stability of halfspaces at every correlation

Shrish Premkrishna · December 29, 2026

[Paper (PDF)](paper/halfspaces-every-correlation.pdf) · [LaTeX source](paper/main.tex) · [Each statement and its Lean theorem](claims.md) · [Programs](checks)

A halfspace is a function f(x) = sgn(a·x − t) on {−1, 1}ⁿ with one fixed value, 1 or −1, at all ties. Its noise stability at correlation r is S_r(f) = Σ_A r^|A| f̂(A)².

**Theorem 1.1.** For every n, every halfspace f on {−1, 1}ⁿ, with any threshold and either value at ties, and every 0 < r < 1,

S_r(f) > (2/π) arcsin r.

This is the inequality conjectured by [Gopi](https://gopisivakanth.github.io/files/UndergraduateThesis_IITBombay.pdf) in 2013. The right side is the limit for majorities of odd order.

**Corollary 1.2.** Let voters rank three candidates independently and uniformly, and let one weighted majority vote without ties decide each pair. Then some candidate beats both others with probability more than 3/4 + (3/(2π)) arcsin(1/3) = .91226…, the limit for simple majorities.

| r | Where it is proved |
|---|---|
| 0 < r < 1/2 | Sections 3 to 7 |
| r = 1/2 | Section 2, in three lines |
| 1/2 < r ≤ 9/10 | Sections 8 to 11 |
| 9/10 ≤ r < 1 | cited: [*No odd function is easier to predict from one bit in twenty than the limit of majorities*](https://github.com/ShrishPremkrishna/random-erasures-wide), Corollary 1.2 |

**Inputs.** For a halfspace of mean zero the squared first coefficients have sum at least 2/π ([proof](https://github.com/ShrishPremkrishna/halfspace-two-over-pi)), and the weight of degrees one and three is at least 7/(3π) ([proof](https://github.com/ShrishPremkrishna/halfspaces-degree-three)). The second one is used only for r < 1/2.

**What it does not say.** Theorem 1.1 compares with the limit of majorities, not with majority on n bits. For every odd n ≥ 5 there are halfspaces with smaller stability than majority on n bits at small r (Gopi, Section 3.2).

**Calculations.** The proof uses eight programs in exact arithmetic in `checks`: `tilt.py`, `small.py`, `scalar.py` and `finite.py` (with `arith.py` and the certificate `finite.jsonl`) below one half, `polar.py`, `shrink.py`, `factors.py` and `dual.py` above. They need Python 3.10 or later and nothing else, and take about half a minute together. `make check` runs them, compares the tables of the paper with their output, looks up the Lean names of claims.md and tests the displayed formulas on examples. `make pdf` builds the paper.

**Status.** AI systems (Anthropic Claude and OpenAI Codex) found the proof, formalized it in Lean and wrote the paper and the programs. No person has checked them. In literature searches on December 28 and 29, 2026 we found no earlier proof of Theorem 1.1. The search was not exhaustive.

**What is formal.** [lean/Challenge.lean](lean/Challenge.lean) states Theorem 1.1 and Corollary 1.2 with mathlib alone. [lean/Solution.lean](lean/Solution.lean) proves them from two hypotheses, the two bounds under Inputs, and [lean/Final.lean](lean/Final.lean) puts in their formal proofs, which are packages of their own. The range r ≥ 9/10 is proved in the package itself. Lean reports only the axioms `propext`, `Classical.choice` and `Quot.sound`. [claims.md](claims.md) compares each statement of the paper with its Lean declaration, and [lean/README.md](lean/README.md) says how to check the proof. The formal proof does not use the programs. Results of others that we only cite are not formalized, except where claims.md says so.

The text is under [CC BY 4.0](LICENSE-PAPER.txt), the code under the [MIT license](lean/LICENSE).
