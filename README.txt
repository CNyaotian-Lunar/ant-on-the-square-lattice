An ant on the square lattice — verification sources

Entry point: PaperSpec.lean, Ant.Site.Paper.fullStatement
Tested target: Lean 4.24.0 and mathlib v4.24.0. Python 3.10 or later.
Run from a clean environment with the Lean executable on PATH and the
prebuilt mathlib and its package dependencies on LEAN_PATH. Alternatively
use an existing compatible mathlib checkout and run
  lake env python -X utf8 /absolute/path/to/verify.py
Use absolute paths for LEAN_PATH. LEAN may point to the executable.
No libraries or toolchains are installed by verify.py. Do not reuse any
prebuilt project oleans. The script checks source hashes in dependency
order, uses a fresh temporary build directory, prints the theorem and
axiom inventory, then uses Lean.Environment.replay. A second pass
must reject an in-memory replacement of the proof by True.intro.
The replay uses the same Lean kernel and trusts the external libraries.
The reviewer should inspect the definitions even if all checks pass.
Review code before running. Not a licence grant or a publication.

Reading order:
PaperSpec.lean defines the independent marked lattice model with
nearest-neighbour reachability. Its equality critical_eq relates this to
Threshold.lean. RealAnt.lean model identifies M at every p in [0,1]
with the annealed square displacement from World.lean. The extra
extension away from this interval is only for polynomial comparisons.
RealCoeff.lean power computes the coefficient of R^k by convolution,
with r i standing for r_(i+1). WalkPaper.lean d continues at 0.
Its increment n is A_(n+1)-A_n. AntWindows.lean implements the
ten-letter signed word expansion. Invalid words have weight zero.
AntConclusion.lean closes the crossing argument via PairHook.lean.
See fullStatement, model, logDensity, d_eq, increment_eq,
Ant.exhaustive, Ant.distinctWords and Ant.Site.Grid.antThreshold.
The proof is an alternative derivation of the claims, not a verification
of every sentence of the spectral proof in the review manuscript.
