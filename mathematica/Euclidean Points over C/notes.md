# Notes — Seer09, *Euclidean Points over ℂ: Spectral Classification, Subrank, and the σₖ Problem*

## What this paper is

A companion to *Euclidean geometry in the asymptotic spectrum of tensors*
(source [E], workspace root) and to P2 (*Arithmetic Spectral Flats*, root
`notes.md`): which finite tensor configurations are realizable by Euclidean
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
all of which admit uniform party marginals. Nonlinear $\Delta_S$ code searches
(annealing/WalkSAT/SAT-CEGIS/$\mathbb F_{16}$) consistently fail to beat the
linear $2/3$ ratio. Conditional inputs (Sakabe minimax, [11] separation) are
flagged throughout; the full $\mathrm{Sym}^d$ spanning stays open at
$\omega$-strength.

## What we did to solve it

1. **Set up the folder and plan** (`PLAN.md`, WP0–WP6n): sources [E], [11]
   (Christandl et al., arXiv:2411.15789), Alman–Li–Pratt pinned first.
2. **Triangle classification:** outer polytope from triangle/price constraints;
   Euclidean slice = bottom face; edge cases via uniqueness. Square point
   tested against Alman minimizer/maximizer sets (outside all tested).
3. **Lemmas M/U/S assembly:** net-form Lemma M paragraph and explicit $T_0$
   assembly paragraph, modulo the cited Sakabe separation step only (all other
   steps verified in [11] text, as in P2).
4. **CR projections:** wire projection characterized modulo Lemma S;
   maximally-realizable projection $=\{0\}$; $K_k(m)$ term-rank formula proved
   (an earlier mincut formula was withdrawn via a counterexample).
5. **σₖ programme:** omission-pattern + recursion proof of
   $\sigma_k\ge2k/3$ (WP6k: triple equalities
   $\sum_{e\subset S}x_e=2d_S$ by border-rank squeeze for $\langle2,2,2\rangle$;
   Euclidean $\sum x\ge3$ by direction averaging); $\sigma_4\in[8/3,3]$ (an
   earlier $\sigma_4=3$ claim via 1-factorization was withdrawn: permutation
   maps leave 56/64 off-diagonal terms).
6. **Border-degeneration impossibility:** simultaneous-relabeling averaging
   (edge basis, all diagonal $S$), weighted averaging with per-edge product
   measures $\mu_e$ (all edge-wise bases), LP certificates for uniform party
   marginals in 200 random Clifford + 300 Clifford+T bases, group Fourier
   bases; size-7 edge-basis LP search negative (2560 affine subsets + 3000
   random, margins $\approx0$).
7. **Nonlinear code searches (all negative, documented):** $m=4,R=11$ annealing
   best 2935 consistent (target 2048; linear 4096); $m=5,R=14$: 65536→60935;
   mixed triple+pair: 65536→59229; WalkSAT/SAT-CEGIS/algebraic $\mathbb F_{16}$/
   fiber-permutation all stuck. Free-code bound barriers recorded in
   `notes/WP6l_free_code_bound.md` (entropy $3N/4$, moment-system feasibility,
   rectangle classification, Sidorenko refuted by incumbent fibers).
8. **Paper:** 7 pp. draft with TikZ slice + square figures, net-form Lemma M
   and $T_0$ assembly paragraphs, σ-recursion paragraph; recompiled clean
   after full audit (WP6_general/site/slice fixes, superseded pointers,
   README rewrite, Schanuel citation, unused bibitem removal; checker inlined
   block verified identical to main file).
9. **Formalized the arithmetic core in Lean** (slice/arc lemmas, net existence
   skeleton `exists_N0_formula`, `exists_x_of_net`, σ bounds): split from the
   original P2 file into this folder's `Seer09_P7_EuclideanPoints.lean` +
   standalone checker. Comparator-validated: all kernels accept (paranoid,
   lean4lean, nanoda, con-leche, con-ron, default), standard axioms only; two
   fixes during first run (double `Real.exp_neg` in `union_bound_exp`;
   trailing `ring` after `field_simp`).

Open, explicitly: exact $\sigma_4$ in $[8/3,3]$; general $\sigma_k$ ratio gap
($2k/3$ vs $k-1$); uniform party marginals for arbitrary basis supports;
unconditional Lemma U/M1 (Sakabe minimax reproof).

## A.I. use

- Working on Research used some ideas with OpenAI release(preprint)
- Had some fun ideas used some open-source models(DeepSeek, GLM etc.) to make
- it into a feasible result still looking into the expansion.
- They can have mistakes but it mostly playing with ideas
- working on deep understanding solving some problems myself.
- will show more results on these time to time.

## Files in this release

- `tex/Seer09_P7_EuclideanPoints.tex` / `Seer09_EuclideanPointsoverC.pdf` — the paper (7 pp.)
- `lean/Seer09_P7_EuclideanPoints.lean` — Lean formalization (arithmetic/slice core)
- `lean/Challenge.lean`
- `PLAN.md` — plan/status log WP0–WP6n; `notes/` — working notes (WP6k/WP6l/WP6n key)

## Citations

- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*,
  preprint, 24 Nov 2026. (Source [E].)
- Seer09, *Arithmetic spectral flats*, 2026. (Companion P2; Lemma U assembly dequeued from there.)
- M. Christandl, K. Hoeberechts, H. Nieuwboer, P. Vrana, J. Zuiddam,
  arXiv:2411.15789. ([11]: §3 quantitative bounds; §§2/4 no degree bound in print.)
- J. Alman, M. Li, A. Pratt — uniqueness of minimizers (edge equality), as cited in [E]/[11].
- J. Sakabe — minimax separation (cited input for Lemmas M/U/S; not reproved).
- Mendel–Naor nonlinear spectral calculus (Barycenter/Grassmannian estimates via [E]).
- Lean 4.36.0 / Mathlib (toolchain); comparator kernels: default/paranoid, lean4lean, nanoda, con-leche, con-ron (all accept).

*Seer09, December 2026.*
