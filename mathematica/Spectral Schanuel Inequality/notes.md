# Notes — Spectral Schanuel Inequality: A Price/Width Functional on Period Data

## What this paper is

It put a price/width functional on period data $(z,e^z)$ — Galois translates
$v_g$ in $(\mathrm{Sym}^d)^*$ in every degree $d$ [S §3 mechanism], symmetrized
hull $S_{\mathrm{sym}}=\{\pm v_g\}$, origin-inradius $\rho_d$, price
$\mathcal P_d=W(S_{\mathrm{sym}})$ via [E] Thm 5.3 placement in a Euclidean flat —
and restate Schanuel's inequality $\mathrm{trdeg}_\mathbb{Q}\ge\mathrm{rk}_\mathbb{Q}$
as a mean-width/CAT(0) inequality. Sources: [S] *Schanuel's conjecture*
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

- `tex/Seer09_Spectral_Schanuel_Inequality.tex` / `.pdf` — the paper (5 pp.)
- `notes/` — Details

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

*Seer09, December 2026.*
