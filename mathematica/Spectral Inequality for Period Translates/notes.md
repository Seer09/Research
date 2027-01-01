# Notes — Spectral Inequality for Period Translates: Frame Bounds, Evaluation–Interpolation, and the Functional Analogue

## What this paper is

height-finite sets $S_{k,d}$ in the quotient dual
$Q_d^*$ ($Q_d=A_d/I_d(H)$), frame operator $F_{k,d}=\sum vv^*$, inradius
$\rho_{k,d}$ — prove $\rho_{k,d}^2\ge\lambda_{\min}(F_{k,d})/N_{k,d}$ and
two-sided certificate $\sqrt{\lambda_{\min}/N}\le\rho\le\sqrt{\lambda_{\min}}$
(weights $O(1/\rho)$); $q$-generator theorem under Hypothesis H($d$)
(fixed-$d$ $\rho\ge k^{-o(1)}$; degree 1 unconditional given orbit estimate);
evaluation–interpolation bridge (spanning ⟺ Sym$^d$ multiplication restricts to
$\langle N\rangle$); Gate-2 negative evidence; jet theorem (proved modulo cited
Ax spanning, corrected $\kappa$ with node separations + explicit weights);
Remez-gap corollary with [S] §4.1 compatibility openly unresolved (OP6).
Only the spanning step of [S] is restated; no CAT(0) width theorem and no
equivalence with Schanuel is claimed. Sources: [S] *Schanuel's conjecture*
(Thm 1.1; spanning in every degree; orbit estimates §4) and [E] §5.2 mean width
($W(K)=\sqrt{2\pi}\,\mathbb{E}s_K(G)=\int s_K\,d\sigma_D$,
$\sigma_D(S^{D-1})=C_D=2\sqrt\pi\,\Gamma((D+1)/2)/\Gamma(D/2)\ge2$) with Thm 5.3
(shared-label price $=W$ on flats). [S] is a 2026 preprint claiming a proof via
arithmetic tensor geometry; this paper extracts its mechanism and tests the
reformulation without depending on verifying that proof.

## Idea :

Width is the one spectral quantity that is simultaneously a *price* (Thm 5.3:
shared-label cost on flats equals mean width) and a *geometric* quantity
(averaging support functions over directions). Pricing period data therefore asks
a sharp question: is transcendence forced by geometry — does positive width of the
translate hulls, in every degree, *equal* the transcendence bound? The answer
developed here is precise and two-sided. The naive average width fails (affine
vs linear spanning; argument sites scale wrongly), but the *minimum* width
(inradius at 0 of the symmetrized hull) is exactly spanning, and its average
shadow is the price: $W(S_{\mathrm{sym}})\ge C_D\rho_d\ge2\rho_d$. So Schanuel's
inequality becomes: symmetrized period hulls have positive inradius in every
degree — a minimum-width (doorway) statement, not an average-width one — with
quantitative content $\rho_d\ge k^{-o(1)}$ in lattice-normalized metrics,
conditional on one flagged height step (G1). The reformulation also explains
*why* symmetrization and degree-by-degree analysis are unavoidable: CAT(0)/flat
placements make width a price, but propagation across degrees is Zariski density,
not convex geometry (AF refuted).

## Files in this release

- [tex/Spectral Schanuel Inequality.tex](https://github.com/Seer09/Research/blob/main/mathematica/Spectral%20Inequality%20for%20Period%20Translates/tex/Spectral%20Inequality%20for%20Period%20Translates.tex) / [.pdf](https://github.com/Seer09/Research/blob/main/mathematica/Spectral%20Inequality%20for%20Period%20Translates/Spectral%20Inequality%20for%20Period%20Translates.pdf) — the paper (9 pp.)
- [notes](https://github.com/Seer09/Research/blob/main/mathematica/Spectral%20Inequality%20for%20Period%20Translates/notes.md)

## A.I. USE

- DeepSeek V4.1 Flash (1214) converted my ideas and a few theorems into this paper.
- I am continuing to work on it myself — checking, correcting, and extending the arguments.
- There can be errors, so understanding comes first: every claim should be verified before it is relied on.
- Readers — human or AI — are welcome to understand it, correct it, upgrade it, or learn from it.

## Citations

- OpenAI, *Schanuel's conjecture*, preprint, 9 Dec 2026. ([S]: Thm 1.1, Thm 1.5, §3.3, Lemma 3.1, §4.1.)
- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, 2026. ([E]: §5.2, Thm 5.3.)
- Seer09, *Arithmetic spectral flats and effective cube exclusion*, 2026. (Companion P2: CAT(0) QL; tree/cycle REP.)
- OpenAI, *Monodromy and algebraic relations among periods*, OpenAI Math
  Release preprint OAI:Monodromy-…-December-11-2026, 2026. ([19]: fixed-line test, orbit estimate Thm 6.1 — not on arXiv as of Dec 2026.)
- Bakker–Tsimerman, *Functional transcendence of periods and the geometric
  André–Grothendieck period conjecture*, Forum Math. Sigma 13 (2025) e97.
- Bertolin, *Périodes de 1-motifs et transcendance*, J. Number Theory 97 (2002).
- Ax, *On Schanuel's conjectures*, Ann. of Math. (2) 93 (1971), 252–268.
- Lean 4.36.0 / Mathlib; comparator kernels: default/paranoid, lean4lean, nanoda, con-leche, con-ron (all accept).

*Seer09, January 2027.*
