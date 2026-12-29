# Noise stability of halfspaces at every correlation: the Lean proof

[Challenge.lean](Challenge.lean) states the results from mathlib alone. All names are relative to `EveryCorrelation`.

| Statement | Content |
|---|---|
| `comparison` | Theorem 1.1 of the [paper](../paper/halfspaces-every-correlation.pdf): S_r(f) > (2/π) arcsin r for 0 < r < 1 and every halfspace f, with every threshold and both values at ties |
| `condorcet` | Corollary 1.2, first part: with one weight vector and no ties, three candidates have a Condorcet winner with probability more than 3/4 + (3/(2π)) arcsin(1/3) |
| `condorcetLimit`, `condorcetSharp` | Corollary 1.2, second part: this is the limit for equal weights and odd numbers of voters, and the infimum over all weights without ties |
| `majorities`, `infimum` | (2/π) arcsin r is the limit of S_r for majorities of odd order and the infimum over all halfspaces, for 0 < r < 1 |
| `firstTwoLevels` | the theorem of [halfspace-two-over-pi](https://github.com/ShrishPremkrishna/halfspace-two-over-pi) on which the proof depends: the mean and the first coefficients of a halfspace have squared weight at least 2/π |
| `firstFourLevels` | the theorem of [halfspaces-degree-three](https://github.com/ShrishPremkrishna/halfspaces-degree-three) on which the proof depends below r = 1/2: the coefficients of the degrees 0 to 3 have squared weight more than 7/(3π) |
| `atZero` | an altered statement, with the correlation 0 included. It is false |

[Solution.lean](Solution.lean) proves `comparison` from `firstTwoLevels` and `firstFourLevels`, which alone need the other two packages, and the corollaries from `comparison`. It refutes `atZero`. [Final.lean](Final.lean) puts in the two theorems.

AI systems wrote this proof. No person has checked it.

| Folder | Content |
|---|---|
| `Below/` | the proof for 0 < r ≤ 1/2. [Below/One/Interfaces.lean](Below/One/Interfaces.lean) states its parts with their constants, [Below/Main.lean](Below/Main.lean) puts them together with the other two ranges. `Below/Tilt` is the remainder at one half, `Below/Nine` the comparison at 9/10, `Below/Copy` the interpolation, the square on a noisy copy and the Hermite tests, `Below/Small` the range of small fourth sums, `Below/Grid` and `Below/Price` the middle range with its finite list |
| `Band/` | the proof for 1/2 ≤ r ≤ 9/10. [Band/Interfaces.lean](Band/Interfaces.lean) states its parts, [Band/Main.lean](Band/Main.lean) joins them. `Band/Mask` is the inequality from a random part of the bits, `Band/Seven` the test with degree seven, `Band/Polar` the inverse bound in polar coordinates, `Band/Chi` the mean of the scalar error, `Band/Fifteen` the step that uses the inverse bound, `Band/Dual` the two squares at once, `Band/Need` tools for the last three |
| `Wide/`, `Common/`, `Erasure/` | the formal proof of the papers on random erasures that gives the range from 9/10 to 1. Many of its tools are used in the other folders. Its comments refer to the papers it comes from |
| `Cube/`, `Gauss/` | the cube and Gaussian integrals, from the same source |
| `Vote/` | Kalai's formula, the limit of simple majorities, and Corollary 1.2 |

The files `Tab*` and `Table*` are computed lists, and the kernel checks every entry.

## The statements of the paper

[claims.md](../claims.md) lists every statement of the paper with its name in Lean and says where the two differ.

| Section of the paper | Where |
|---|---|
| 2, preparations | `Erasure/`, `Below/Nine/Best.lean`, `Below/Tilt/Gate.lean`, `Band/Seven/Abs.lean` |
| 3, remainder at one half | `Below/Tilt`, `Below/Copy/Secant.lean` |
| 4, comparison at 9/10 | `Below/Nine` |
| 5, square on a noisy copy | `Below/Copy`, `Below/One/Normal.lean` |
| 6, small fourth sums | `Below/Small` |
| 7, middle fourth sums | `Below/Price`, `Below/Grid` |
| 8, inverse norm | `Band/Polar`, `Band/Cells.lean`, `Band/Paper.lean` |
| 9, small fourth sum above one half | `Band/Mask`, `Band/Seven`, `Band/Chi`, `Band/Fifteen`, `Band/Paper.lean` |
| 10 and 11, two squares and their errors | `Band/Dual` |
| 12, three candidates | `Vote/` |

The modules `Half.*` are those of halfspace-two-over-pi, and `ListConclusion` with its imports is the package on degree three. [lakefile.toml](lakefile.toml) fixes both by commit, and nothing of them is copied. They use the namespace `Halfspace`. Here the same basic definitions stand in the namespace `Every`.

## Check the proof

Use Bash, Python 3.11 or later, Git and [elan](https://github.com/leanprover/elan) in its default location. The toolchain and the manifest fix Lean and mathlib at v4.37.0-rc2. In this folder run

```bash
lake exe cache get
python3 build.py SolutionAudit
```

This compiles the whole proof with `firstTwoLevels` and `firstFourLevels` as hypotheses and prints the axioms. It needs neither of the other packages. For the theorem without hypotheses build the package on degree three first, by its own README. It has 14,180 files, and 2,916 of them are the part of halfspace-two-over-pi that is used. The recorded builds took 137 CPU hours for the other 11,264 files and 23 for halfspace-two-over-pi. Then run

```bash
python3 build.py
```

`DEGREE_THREE=folder` names a copy of that package that is already built. `build.py` compares its list of sources with the fixed commit and lets its own program compare all its sources and compiled files with that list. `JOBS=n` compiles n files at a time.

`build.py` scans all sources here, without their comments, for `sorry`, `axiom`, `native_decide`, `macro`, `notation` and other words that could weaken the check (the list is at its head), and stops at a hit. The files that define an abbreviation, a notation for interval arithmetic or a tactic that applies the lemmas on intervals, are excepted for it by name in the program. `python3 build.py --scan` does only this. Then it compiles [SolutionAudit.lean](SolutionAudit.lean), [Audit.lean](Audit.lean) and every file they import. It stops at any message of Lean and at an axiom report with an axiom other than `propext`, `Classical.choice` and `Quot.sound`, and compares the reports with [solution-audit.txt](solution-audit.txt) and [audit.txt](audit.txt).

The recorded build from an empty folder compiled the 495 files up to `SolutionAudit.lean` in 61 minutes, one file at a time on an Apple M4 Pro with 24 GB of memory. [ledger.txt](ledger.txt) has the hash, the seconds and the peak memory of every file. No file needed more than 2.1 GB of its own, or 4.8 GB together with the mapped libraries. The compiled files take 0.6 GB. `Final.lean` and `Audit.lean` were then compiled against the compiled package on degree three in under a minute.

[second-kernel.sh](second-kernel.sh) exports the proof of `comparison_of`, of the corollaries and of the two limits, with everything they use, mathlib included. Two proof checkers written independently of Lean's kernel read the export, and one of them compares the statements with those of `Challenge.lean`. The theorems on the degrees 0 and 1 and on the degrees 0 to 3 are hypotheses of the exported proof, so the verdicts do not cover the other two packages.

On December 29, 2026 both accepted the proof of the build above. The export has 1,010,777,339 bytes (SHA-256 `9f388572984588e52eb9bb1f8b6c5563e68c9b89a6c00ad01149b786f1f2cdff`). `con-leche` accepted all 77,476 declarations in verified mode, in 3 minutes with 8 threads and 9.2 GB of memory, and matched the six theorems with the statements of `Challenge.lean`. In trusted mode it refused the same proof when `atZero` takes the place of `comparison`, because the theorem has another type there. `nanoda` checked 79,848 declarations without a type error, with only the three standard axioms permitted, in 16 minutes with 8.4 GB. It also reported that it could not print the list of axioms, which is an error of its printer.
