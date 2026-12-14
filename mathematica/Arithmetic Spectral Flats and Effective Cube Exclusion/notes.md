# Notes — Seer09, *Arithmetic Spectral Flats and Effective Cube Exclusion*

## What this paper is

A focused, effective companion to two source preprints from the same 2026
collection: *Euclidean geometry in the asymptotic spectrum of tensors*
(prices for placed tensors; shared-label cost = mean width of the convex hull;
spectral flats in every dimension) and *Schanuel's conjecture*
($\operatorname{trdeg}_{\Q}\Q(z,e^z)\ge\rkQ z$).

Main results: a quantitative quadrilateral lemma in CAT(0) spaces
($|AB^2-CD^2|\le6L\sqrt Q$); an effective Grassmannian estimate
$\eta\ge2.06\times10^{-16}(\Delta^{(2)}_p)^2$ ($\ell=2$, $m=4$); a quantitative
Lemma 9.5 modulus $\varepsilon_M$; explicit dyadic-line certificates
($e=6$, $L=6144$, $c_j=24576,6,3072,48,3072,48$ at the base case); a
finite-obstruction characterization for the square; a reduction of effective
spectral comparison (QSW) to a cone-representation bound (REP), proved for
path graph tensors and reduced in general to one named lemma (Lemma U); and a
proof-mined parameter bound $\Phi(\Delta^{-1},k,\pi,A)$ for §§9–15 of the
source programme, including a quantitative $r^*=0$ modulus
($u_n\le16/(n+16)$). Conditional inputs are flagged throughout.

## What we did to solve it

1. **Read and related the two source papers** (86 pp. and 21 pp.): extracted
   every theorem used downstream, built the structural dictionary, and listed
   the convex-hull problems P1–P9.
2. **Broke P2 into four milestones** and worked them in order, auditing each
   twice (several real errors found and fixed along the way — e.g. a missing
   $-EM^2$ in the tail identity, deficit nonnegativity in the averaging lemma,
   an $O(B^3)$ (not $O(B^2)$) format count, and a residual-bound flaw in the
   first Lemma 9.5 modulus, corrected to the $\tilde\Delta^4\eta^2$ term).
3. **Proved the quantitative core:** quadrilateral stability (QL), deficit
   propagation, move-graph averaging with GL-orbit uniformity (revised
   $\le18$-edge algorithm after spotting a direct-edge flaw), tail estimate,
   and the $\eta$ arithmetic.
4. **Made the local flattening effective:** axis offsets $2\sqrt{M\varepsilon}$,
   QL plane errors, residuals via the cube at side $\eta/8$, altimeter tail
   $D^2/(2r)$ — assembled into $\varepsilon_M$ with $c_*=10^{-8}$.
5. **Dyadic line + square:** finite-subsystem form of Thm 3.1(1) with closed-form
   $e,L,c_j$; square-obstruction certificates proved equivalent to
   $\Delta^{(2)}_p>0$ (hence vacuous over $\mathbb F_2$, where the square is
   realizable), with terminating test cases.
6. **REP/QSW:** proved REP$\Rightarrow$QSW with explicit $\log K$; proved REP
   for paths directly (interval LP/flow integrality); verified the two external
   citations by fetching them — [9] (arXiv:1609.07476) is complete-graph
   exponent bounds, *not* a bipartite characterization (general claim
   withdrawn), and [11] (arXiv:2411.15789) proves polynomial characterizations
   without exhibiting degrees (its §3 bounds are quantitative, §§2/4 are not).
   General REP is thereby reduced to Lemma U (uniform tensor-to-matrix
   separation; extract $T_0(D,\eta)$ from [11] §3).
7. **Mined §§9–15** into explicit parameter formulas and proved the §10
   profile modulus by iteration ($1/u_{n+1}\ge1/u_n+1/16$).
8. **Formalized the proved core in Lean** (Mathlib v4.36.0): QL in inner
   product spaces, deficit propagation, tail bound, $\eta$ arithmetic, counts,
   profile iteration, parameter choices. The checker file is standalone
   (main file inlined, `import Mathlib` only) so it builds as a single
   comparator module. It was validated by the comparator (all kernels accept;
   axioms only `propext`/`Classical.choice`/`Quot.sound`); two linter-only
   edits (`_hρ0`, exact-term example) were applied afterwards.

Open, explicitly: Lemma U / general REP degree bound, general bipartite
restriction beyond paths, full §§11–15 formalization.

## Files in this release

- `Seer09_ArithmeticSpectralFlats.tex` / `.pdf` — the paper (6 pp.)
- `Seer09_EuclideanSchanuel.lean` — Lean formalization of the proved core
- `Seer09_Checker.lean` — standalone checker (inlined main file + `#check`s,
  instantiations, `#print axioms`; rename to `Challenge.lean` for comparator)

## A.I. use

- Working on Research used some ideas with OpenAI release(preprint)
- Had some fun ideas used some open-source models(DeepSeek, GLM etc.) to make
- it into a feasible result still looking into the expansion.
- They can have mistakes but it mostly playing with ideas
- working on deep understanding solving some problems myself.
- will show more results on these time to time.

## Citations

- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*,
  preprint, 24 Nov 2026. (Source [E]; Thms 1.1/1.2, §§3–16 used throughout.)
- OpenAI, *Schanuel's conjecture*, preprint, 9 Dec 2026. (Source [S]; Thm 1.1,
  Thm 1.5, Corollaries 1.2–1.4.)
- V. Strassen, The asymptotic spectrum of tensors, *J. Reine Angew. Math.*
  384 (1988), 102–152.
- M. Christandl, K. Hoeberechts, H. Nieuwboer, P. Vrana, J. Zuiddam,
  Asymptotic tensor rank is characterized by polynomials, arXiv:2411.15789
  (2024, rev. 2026). [11 — verified: polynomials not exhibited; §3 bounds explicit]
- M. Christandl, P. Vrana, J. Zuiddam, Asymptotic tensor rank of graph tensors:
  beyond matrix multiplication, arXiv:1609.07476; *Comput. Complexity* 28
  (2019), 57–111. [9 — verified: complete-graph exponent bounds]
- M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Springer, 1999. (CAT(0) splitting, flat quadrilateral rigidity.)
- M. Mendel, A. Naor, Nonlinear spectral calculus and super-expanders,
  *Publ. Math. IHÉS* 119 (2014), 1–95. (Barycenter estimates in §11.)
- Lean 4.36.0 / Mathlib v4.36.0 (formalization toolchain); comparator kernels:
  Lean default/paranoid, lean4lean, nanoda, con-leche, con-ron (all accept).

*Seer09, December 2026.*
