# Notes — Seer09, *Arithmetic Spectral Flats and Effective Cube Exclusion*

## What this paper is

A focused, effective companion to two source preprints from the same 2026
collection: *Euclidean geometry in the asymptotic spectrum of tensors*
(prices for placed tensors; shared-label cost = mean width of the convex hull;
spectral flats in every dimension) and *Schanuel's conjecture*
($\operatorname{trdeg}_{\Q}\Q(z,e^z)\ge\rkQ z$). The sources do not cite each
other; the paper first maps their structural relation (dimension-forcing by
extremal exclusion, synchronization, averaging), then I developed 
**Arithmetic Spectral Flats and Effective Cube Exclusion** logic completed by A.I.:
what happens when every non-effective step (compactness, ultralimits, "choose large enough")
is replaced by an explicit formula in terms of the cube gap $\Delta$.

Main results: a quantitative quadrilateral lemma in CAT(0) spaces
($|AB^2-CD^2|\le6L\sqrt Q$); an effective Grassmannian estimate
$\eta\ge2.06\times10^{-16}(\Delta^{(2)}_p)^2$ ($\ell=2$, $m=4$); a quantitative
Lemma 9.5 modulus $\varepsilon_M$; explicit dyadic-line certificates
($e=6$, $L=6144$, $c_j=24576,6,3072,48,3072,48$ at the base case); a
finite-obstruction characterization for the square; a reduction of effective
spectral comparison (QSW) to a cone-representation bound (REP), proved for
path, tree and cycle graph tensors (edge-cut subsystems) and reduced in
general to one named lemma (Lemma U); and a
proof-mined parameter bound $\Phi(\Delta^{-1},k,\pi,A)$ for §§9–15 of the
source programme, including a quantitative $r^*=0$ modulus
($u_n\le16/(n+16)$). Conditional inputs are flagged throughout.

## Why this idea is interesting

The source existence proof for Euclidean flats is a contradiction argument whose
every quantitative step passes through compactness — correct mathematics, but with
no finite content: no format bound, no margin, no way to test a given configuration.
The paper shows the whole §§9–15 chain is *effective*: a single number, the cube gap
$\Delta$, controls every constant, square exclusion becomes a finite certificate
problem (decidable per format level), and spectral comparison reduces to one named
lemma (U) with an explicit $T_0$. Three consequences make this more than bookkeeping:
(i) the obstruction is isolated — cube exclusion is the *only* place where
dimension-forcing enters, everything downstream is explicit inequalities;
(ii) the proved REP zone now covers paths, trees, and cycles by integral flows
($t=1$), so the remaining difficulty in Lemma U is pinpointed to one quantitative
alignment estimate (Lemma Q) rather than the full minimax machinery;
(iii) citation verification ([9], [11]) prevents false dependencies downstream —
the programme's later papers can build on exactly what is proved here;
(iv) *Spectral Schanuel Inequality: A Price/Width Functional on Period Data*
is a downstream consumer — its symmetrized-hull price is assessed by these
flattening/cone methods, and its Lemma Q mirrors Lemma U here.

## What we did to solve it

1. **Read and related the two source papers** (86 pp. and 21 pp.): extracted
   every theorem used downstream, built the structural dictionary.
2. **Broke the programme into four milestones** and worked them in order, auditing each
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
   for paths directly (interval LP/flow integrality), extended to all tree/cycle
   edge-cut subsystems by subtree-sum/circulation flows (directed TU, $t=1$;
   `REP_tree_extension.md` + `REP_tree_check.py`); verified the two external
   citations by fetching them — [9] (arXiv:1609.07476) is complete-graph
   exponent bounds, *not* a bipartite characterization (general claim
   withdrawn), and [11] (arXiv:2411.15789) proves polynomial characterizations
   without exhibiting degrees (its §3 bounds are quantitative, §§2/4 are not).
   General REP is thereby reduced to Lemma U (uniform tensor-to-matrix
   separation), now instantiated in the paper with the explicit
   $T_0(k,D,\eta)=kN_1+\binom{k}{2}\lceil\log D/\log(1+\eta)\rceil+1$
   assembled from [11]'s verified §3 steps; the separation step
   remains modulo Sakabe minimax (cited) — quantitative attempt
   (DSW26 mirror-descent rates) reduces O1 to
   Lemma Q (finite-iterate alignment + unitary-net Lipschitz + precision).
7. **Mined §§9–15** into explicit parameter formulas and proved the §10
   profile modulus by iteration ($1/u_{n+1}\ge1/u_n+1/16$).
8. **Formalized the proved core in Lean** (Mathlib v4.36.0): QL in inner
   product spaces, deficit propagation, tail bound, $\eta$ arithmetic, counts,
   profile iteration, parameter choices. The checker file is standalone
   (main file inlined, `import Mathlib` only) so it builds as a single
   comparator module. Kernel validation: all comparator kernels accept;
   axioms only `propext`/`Classical.choice`/`Quot.sound`.
   (P7 lemmas formerly appended to this file — slice/square/vertex/
   edge relations and Lemma M1 union-bound arithmetic — have since
   been split into `lean/Seer09_EuclideanPoints.lean`
   with its own standalone checker `Seer09_EuclideanPoints_Checker.lean`; the *Arithmetic Spectral Flats*
   file and checker now contain the core only.) Post-split checker
   re-validated by the comparator: all five kernels accept,
   axioms only `propext`/`Classical.choice`/`Quot.sound`. its
   checker likewise validates (all kernels accept, standard axioms only).

Open, explicitly: Lemma U / general REP degree bound, general bipartite
restriction beyond tree/cycle edge-cut cases, full §§11–15 formalization.

## Files in this release

- `Seer09_Arithmetic_Spectral_Flats.tex` / `.pdf` — *Arithmetic Spectral Flats and Effective Cube Exclusion* (7 pp.)
- `Seer09_ArithmeticSpectralFlats.lean` — Lean formalization of the proved core
- `Seer09_ArithmeticSpectralFlats_Checker.lean` — standalone checker (inlined main file + `#check`s,
  instantiations, `#print axioms`; rename to `Challenge.lean` for comparator)

## A.I. USE

- DeepSeek V4.1 Flash (1214) converted my ideas and a few theorems into this paper.
- I am continuing to work on it myself — checking, correcting, and extending the arguments.
- There can be errors, so understanding comes first: every claim should be verified before it is relied on.
- Readers — human or AI — are welcome to understand it, correct it, upgrade it, or learn from it.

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
