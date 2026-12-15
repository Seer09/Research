# Notes — Seer09, *Euclidean Points over ℂ: Spectral Classification, Subrank, and the σₖ Problem*

## What this paper is

A companion to *Euclidean geometry in the asymptotic spectrum of tensors*
(source [E], OpenAI) and to
*Arithmetic Spectral Flats and Effective Cube Exclusion* (companion paper,
root `notes.md`): which finite tensor configurations are realizable by Euclidean
spectral points over ℂ, and what are the extremal exponents σₖ for graph
tensors? The triangle case is completely classified by the outer polytope
$\mathcal P=\{0\le u_{ij}\le1,\ \text{triangle inequalities},\ 2\le\sum u\le\log_2 7\}$,
with the Euclidean/support slice exactly the bottom face $\sum u=2$. Edge
equality is pinned by Alman–Li–Pratt uniqueness. The paper then treats the
square point (outside all Alman minimizer/maximizer sets tested), the wire
projection $\mathcal Z_{CR}$ (characterized modulo Lemma S, itself modulo
Sakabe + [10] Thm 3.29), the maximally-realizable projection
$\mathcal Z^{max}_{CR}=\{0\}$, the term-rank formula
$\mathrm{CR}_{1,2}(K_k(m))=2^{m_{12}+\min(\sum_{j\ge3}m_{1j},\sum_{j\ge3}m_{2j})}$,
and the σₖ programme: $\sigma_k\in[2k/3,k-1]$ for all $k\ge3$ (omission
patterns + recursion), $\sigma_3=2$, $\sigma_4\in[8/3,3]$. Border degeneration
$\Delta(8)\triangleright K_4(1)$ is proved impossible in edge and all edge-wise
bases, and tested impossible across Clifford (200), group-Fourier
($\mathbb Z_8$, $\mathbb Z_4\times\mathbb Z_2$, …) and Clifford+T (300) bases,
all of which admit uniform party marginals, plus 200 Givens-circuit bases
(generic angles, WP7). Nonlinear $\Delta_S$ code searches
(annealing/WalkSAT/SAT-CEGIS/$\mathbb F_{16}$) consistently fail to beat the
linear $2/3$ ratio. Conditional inputs (Sakabe minimax, [11] separation) are
flagged throughout; the full $\mathrm{Sym}^d$ spanning stays open at
$\omega$-strength.

## Why this idea is interesting

Three parties are completely classified — Euclidean points are exactly the bottom
face $\sum u=2$ of the outer polytope — so the triangle case is a finished
classification, not a bound. The interest is in what breaks next: on four parties
the square Euclidean point provably lies *outside* the support region
($E_4\not\subseteq S_4$), so Euclidean and support functionals, identical on
triangles and edges, genuinely diverge — the first place the two notions of
"geometric spectral point" part ways. The σₖ programme compresses the remaining
unknown into one interval per $k$ ($\sigma_4\in[8/3,3]$), with both ends now
understood structurally: the lower end is the pattern-LP optimum (saturated by a
symmetric candidate no known spectral point realizes) and the upper end is blocked
for quantum points *exactly* ($\sum x=3$ for all θ, WP7), for Euclidean points by
direction averaging, and for border degenerations by a uniform-marginals
obstruction that has survived every basis family tested (edge, edge-wise,
Clifford, Fourier, Givens). Resolving σ₄ either way — a nonlinear code beating
$2/3$, an exotic spectral point below 3, or a classification of sparse bases —
would settle a concrete question about the shape of the spectrum at $k=4$.
*Arithmetic Spectral Flats and Effective Cube Exclusion* supplies the
effective Lemma U/$T_0$ template reused here (tree/cycle edge-cut REP
included), and *Spectral Schanuel Inequality: A Price/Width Functional
on Period Data* gives the parallel minimum-width reading of Lemma M's
minimax.

## What we did to solve it

1. **Triangle classification:** outer polytope from triangle/price constraints;
   Euclidean slice = bottom face; edge cases via uniqueness. Square point
   tested against Alman minimizer/maximizer sets (outside all tested).
2. **Lemmas M/U/S assembly:** net-form Lemma M paragraph and explicit $T_0$
   assembly paragraph, modulo the cited Sakabe separation step only (all other
   steps verified in [11] text, as in *Arithmetic Spectral Flats and
   Effective Cube Exclusion*).
3. **CR projections:** wire projection characterized modulo Lemma S;
   maximally-realizable projection $=\{0\}$; $K_k(m)$ term-rank formula proved
   (an earlier mincut formula was withdrawn via a counterexample).
4. **σₖ programme:** omission-pattern + recursion proof of
   $\sigma_k\ge2k/3$ (WP6k: triple equalities
   $\sum_{e\subset S}x_e=2d_S$ by border-rank squeeze for $\langle2,2,2\rangle$;
   Euclidean $\sum x\ge3$ by direction averaging); $\sigma_4\in[8/3,3]$ (an
   earlier $\sigma_4=3$ claim via 1-factorization was withdrawn: permutation
   maps leave 56/64 off-diagonal terms); WP7: every quantum point has
   $\sum x=3$ (proved by uniform $K_4$ marginals — Route C closed for
   quantum points; `notes/WP7_sigma4_exploratory.md`).
5. **Border-degeneration impossibility:** simultaneous-relabeling averaging
   (edge basis, all diagonal $S$), weighted averaging with per-edge product
   measures $\mu_e$ (all edge-wise bases), LP certificates for uniform party
   marginals in 200 random Clifford + 300 Clifford+T bases, group Fourier
   bases, and 200 Givens-circuit bases (WP7, generic angles, supports
   $<500$ to $4096$); size-7 edge-basis LP search negative (2560 affine subsets + 3000
   random, margins $\approx0$).
6. **Nonlinear code searches (all negative, documented):** $m=4,R=11$ annealing
   best 2935 consistent (target 2048; linear 4096); $m=5,R=14$: 65536→60935;
   mixed triple+pair: 65536→59229; WalkSAT/SAT-CEGIS/algebraic $\mathbb F_{16}$/
   fiber-permutation all stuck. Free-code bound barriers recorded in
   `notes/WP6l_free_code_bound.md` (entropy $3N/4$, moment-system feasibility,
   rectangle classification, Sidorenko refuted by incumbent fibers).
   WP7 incremental anneal (own init $16384\to3132$ in 3.3M steps) reconfirms
   the plateau vs target 2048.
7. **Paper:** 7 pp. draft with TikZ slice + square figures, net-form Lemma M
   and $T_0$ assembly paragraphs, σ-recursion paragraph; recompiled clean
   after full audit (WP6_general/site/slice fixes, superseded pointers,
   README rewrite, Schanuel citation, unused bibitem removal; checker inlined
   block verified identical to main file).
8. **Formalized the arithmetic core in Lean** (slice/arc lemmas, net existence
   skeleton `exists_N0_formula`, `exists_x_of_net`, σ bounds): split from the
   original *Arithmetic Spectral Flats* Lean file into this folder's `Seer09_EuclideanPoints.lean` +
   standalone checker. Kernel validation: all comparator kernels accept
   (paranoid, lean4lean, nanoda, con-leche, con-ron, default); standard
   axioms only.

WP6 is General K-conjecture framwork(some calculation: I will open it later)
WP7 is quantum θ-scaning to prove E^θ(K₄) ≡ 3 [proved]

Open, explicitly: exact $\sigma_4$ in $[8/3,3]$ (WP7 exploratory: quantum
family closed $=3$, Givens bases obstructed, anneal plateau); general $\sigma_k$ ratio gap
($2k/3$ vs $k-1$); uniform party marginals for arbitrary basis supports;
unconditional Lemma U/M1 (Sakabe minimax reproof).

## Files in this release

- `tex/Seer09_Euclidean_Points_Over_C.tex` / `.pdf` — the paper (7 pp.)
- `lean/Seer09_EuclideanPoints.lean` — Lean formalization (arithmetic/slice core)
- `lean/Challenge.lean` — standalone checker
- `notes/` — Details

## A.I. USE

- DeepSeek V4.1 Flash (1214) converted my ideas and a few theorems into this paper.
- I am continuing to work on it myself — checking, correcting, and extending the arguments.
- There can be errors, so understanding comes first: every claim should be verified before it is relied on.
- Readers — human or AI — are welcome to understand it, correct it, upgrade it, or learn from it.

## Citations

- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*,
  preprint, 24 Nov 2026. (Source [E].)
- Seer09, *Arithmetic Spectral Flats and Effective Cube Exclusion*, 2026. (Companion paper; Lemma U assembly adapted from there — shared explicit-$T_0$ template.)
- Seer09, *Spectral Schanuel Inequality: A Price/Width Functional on Period Data*, 2026. (Companion paper; price/width (inradius vs average width) viewpoint parallel to Lemma M.)
- M. Christandl, K. Hoeberechts, H. Nieuwboer, P. Vrana, J. Zuiddam,
  arXiv:2411.15789. ([11]: §3 quantitative bounds; §§2/4 no degree bound in print.)
- J. Alman, M. Li, A. Pratt — uniqueness of minimizers (edge equality), as cited in [E]/[11].
- J. Sakabe — minimax separation (cited input for Lemmas M/U/S; not reproved).
- Mendel–Naor nonlinear spectral calculus (Barycenter/Grassmannian estimates via [E]).
- Lean 4.36.0 / Mathlib (toolchain); comparator kernels: default/paranoid, lean4lean, nanoda, con-leche, con-ron (all accept).

*Seer09, December 2026.*
