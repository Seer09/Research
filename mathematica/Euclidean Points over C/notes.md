# Notes — Euclidean Points over ℂ: Spectral Classification, Subrank, and the σₖ Problem

## What this paper is

A companion to *Euclidean geometry in the asymptotic spectrum of tensors* (source [E], OpenAI) and to *Arithmetic Spectral Flats and Effective Cube Exclusion* (companion paper, root `notes.md`): which finite tensor configurations are realizable by Euclidean spectral points over $\mathbb{C}$, and what are the extremal exponents $\sigma_k$ for graph tensors?

The triangle case is completely classified by the outer polytope

$$
P = \lbrace u : 0 \le u_{ij} \le 1,\ \text{triangle inequalities},\ 2 \le \textstyle\sum u \le \log_2 7 \rbrace,
$$

with the Euclidean/support slice exactly the bottom face $\sum u = 2$. Edge equality is pinned by Alman–Li–Pratt uniqueness.

The paper then treats:

- the square point (outside all Alman minimizer/maximizer sets tested);
- the wire projection $\mathcal{Z}_{CR}$ (characterized modulo Lemma S, itself modulo Sakabe + [10] Thm 3.29);
- the maximally-realizable projection $\mathcal{Z}^{\max}_{CR} = \lbrace 0 \rbrace$;
- the term-rank formula

$$
\mathcal{CR}_{1,2}\bigl(\mathcal{K}_k(m)\bigr) = 2^{\,m_{12} + \min\left(\sum_{j \ge 3} m_{1j},\ \sum_{j \ge 3} m_{2j}\right)};
$$

- the $\sigma_k$ programme: $\sigma_k \in [2k/3,\ k-1]$ for all $k \ge 3$ (omission patterns + recursion), $\sigma_3 = 2$, and $\sigma_4 \in [8/3,\ 3]$.

Border degeneration $\Delta(8) \unrhd K_4(1)$ is proved impossible in edge and all edge-wise bases, and tested impossible across Clifford (200), group-Fourier ($\mathbb{Z}_8$, $\mathbb{Z}_4 \times \mathbb{Z}_2$, …) and Clifford+T (300) bases, all of which admit uniform party marginals, plus 200 Givens-circuit bases (generic angles, WP7). Nonlinear $\Delta_S$ code searches (annealing / WalkSAT / SAT-CEGIS / $\mathbb{F}_{16}$) consistently fail to beat the linear $2/3$ ratio.

Conditional inputs (Sakabe minimax, [11] separation) are flagged throughout; the full $\mathrm{Sym}^d$ spanning stays open at $\omega$-strength.

## Why this idea is interesting

Three parties are completely classified — Euclidean points are exactly the bottom
face $\sum u = 2$ of the outer polytope — so the triangle case is a finished
classification, not a bound. The interest is in what breaks next: on four parties
the square Euclidean point provably lies *outside* the support region
($E_4 \not\subseteq S_4$), so Euclidean and support functionals, identical on
triangles and edges, genuinely diverge — the first place the two notions of
"geometric spectral point" part ways. The $\sigma_k$ programme compresses the remaining
unknown into one interval per $k$ ($\sigma_4 \in [8/3,\, 3]$), with both ends now
understood structurally: the lower end is the pattern-LP optimum (saturated by a
symmetric candidate no known spectral point realizes) and the upper end is blocked
for quantum points *exactly* ($\sum x = 3$ for all $\theta$, WP7), for Euclidean points by
direction averaging, and for border degenerations by a uniform-marginals
obstruction that has survived every basis family tested (edge, edge-wise,
Clifford, Fourier, Givens). Resolving $\sigma_4$ either way — a nonlinear code beating
$2/3$, an exotic spectral point below $3$, or a classification of sparse bases —
would settle a concrete question about the shape of the spectrum at $k = 4$.
*Arithmetic Spectral Flats and Effective Cube Exclusion* supplies the
effective Lemma U/$T_0$ template reused here (tree/cycle edge-cut REP
included), and *Spectral Schanuel Inequality: A Price/Width Functional
on Period Data* gives the parallel minimum-width reading of Lemma M's
minimax.

## Files in this release

- [tex/Euclidean_Points_Over_C.tex](https://github.com/Seer09/Research/blob/main/mathematica/Euclidean%20Points%20over%20C/tex/Euclidean%20Points%20Over%20C.tex) / [.pdf](https://github.com/Seer09/Research/blob/main/mathematica/Euclidean%20Points%20over%20C/Euclidean%20Points%20Over%20C.pdf) — the paper (7 pp.)
- [notes](https://github.com/Seer09/Research/blob/main/mathematica/Euclidean%20Points%20over%20C/notes.md)

## A.I. USE

- DeepSeek V4.1 Flash (1214) converted my ideas and a few theorems into this paper.
- I am continuing to work on it myself — checking, correcting, and extending the arguments.
- There can be errors, so understanding comes first: every claim should be verified before it is relied on.
- Readers — human or AI — are welcome to understand it, correct it, upgrade it, or learn from it.

## Citations

- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*,
  preprint, 24 Nov 2026. (Source [E].)
- Seer09, *Arithmetic Spectral Flats and Effective Cube Exclusion*, 2026. (Companion paper; Lemma U assembly adapted from there — shared explicit-$T_0$ template.)
- Seer09, *Spectral Schanuel Inequality: A Price/Width Functional on Period Data*, 2026. (Companion paper; price/width (inradius vs average width) viewpoint      parallel to Lemma M.)
- M. Christandl, K. Hoeberechts, H. Nieuwboer, P. Vrana, J. Zuiddam,
  arXiv:2411.15789. ([11]: §3 quantitative bounds; §§2/4 no degree bound in print.)
- J. Alman, M. Li, A. Pratt — uniqueness of minimizers (edge equality), as cited in [E]/[11].
- J. Sakabe — minimax separation (cited input for Lemmas M/U/S; not reproved).
- Mendel–Naor nonlinear spectral calculus (Barycenter/Grassmannian estimates via [E]).
- Lean 4.36.0 / Mathlib (toolchain); comparator kernels: default/paranoid, lean4lean, nanoda, con-leche, con-ron (all accept).

*Seer09, December 2026.*
