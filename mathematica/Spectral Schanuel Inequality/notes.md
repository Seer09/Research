# Notes — Seer09, *Spectral Schanuel Inequality: A Price/Width Functional on Period Data*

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

## Why this idea is interesting

(my idea expressed cleanly by A.I.)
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

## What we did to solve it

1. **W1.0 sources:** [S] Thm 1.1, period integrals, loop $\theta=2\pi i$,
   spanning for every $d$ (§3), orbit estimate (§4); [E] §5.2 normalization and
   Thm 5.3 price $=W$.
2. **W1.1 real forms:** [S] §3.3 pinned ($A_d$, $A_d\cong\mathrm{Sym}^dA_1$,
   translates evaluate at $g^{-1}$); monomial vs lattice vs Hodge real forms
   (positivity norm-invariant, quantitative values normalization-dependent);
   predicate refined to origin-inradius $\rho_d$ (minimum width alone
   insufficient — affine-hyperplane orbits).
3. **W1.2 toy verdicts (script-verified):** C3 refuted (rational scaling preserves
   rk, scales $W$; $(1,2)$ rk 1 $W{=}2$ vs $(1,\sqrt2)$ rk 2 $W{=}1.414$);
   C1 refuted both directions (hyperplane orbit $W>0$ but annihilated; $d=0$
   singleton unsymmetrized $W=0$ but spanning, $W(S_{\mathrm{sym}})=2$);
   C2 equivalence proved (linear algebra), $W(S_{\mathrm{sym}})\ge C_D\rho_d\ge2\rho_d$.
4. **W1.3 quantitative translation:** [S] §4.1 inputs (fine-sheet $o(e^{-Ck})$,
   gap $\ge\exp(-k^\gamma)$, orbit index $\le k^{o(1)}$ + subpower-height basis);
   conditional template $\rho_d\ge k^{-o(1)}$ with Cramer step flagged.
   W15 follow-up: [19] not on arXiv; internal Cramer/minor proof given; gap
   pinpointed to translate-entry heights (G1) inside [19] Thm 6.1; lattice
   normalization operative, Hodge pointwise only.
5. **W1.4 AF test:** mixed-volume/Kubota propagation refuted (fixed-ambient,
   average-based); finite Veronese counterexample ($\pm e_i$ span degree 1,
   rank $2<3$ in degree 2; script-verified).
6. **Spectral-price form (W1.6):** abstract placement via Thm 5.3 tautological;
   canonical realization through [19] presentations is the missing interface
   (heights ↔ certificate formats).
7. **Differential route (W1.7):** Thm 1.5 rewritten as inradius in quotients of
   $\Omega_{\mathbb{C}/\mathbb{Q}}$ — formal equivalence only (dual-basis
   normalization manufactures $\rho=1/\sqrt{2r}$; tuple-adapted test functionals).
8. **Paper rewrite (new Spectral Schanuel framing):** price/width functional on
   period data (§2: real form, symmetrized hull, price placement + CAT(0) remark
   via companion P2 quadrilateral stability), proved comparison + Conjecture
   (ρ_d>0 ∀d ⟺ trdeg≥rk; quantitative ρ_d≥k^{−o(1)} conditional), refuted forms
   with figure, quantitative template, AF refutation, 5 open problems.
   5 pp., recompiled clean.
9. **Lean:** 6 elementary skeletons (1-dim annihilator, hyperplane vanishing,
   triangle width, diamond inradius², average≥minimum, scaling homogeneity).
   Kernel validation: all comparator kernels accept (default/paranoid, lean4lean,
   nanoda, con-leche, con-ron); standard axioms only. No mean-width theory,
   spanning theorem, or Schanuel claim formalized.

Open, explicitly: unconditional $\rho_d$ bound (G1: translate-entry heights in
[19] Thm 6.1); canonical real-form comparison (lattice vs Hodge, uniformity in $d$);
spectral-price canonical realization; differential-route normalization;
CAT(0) width theory beyond flat placements (deficit-Q estimates uniform over placements).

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
- Lean 4.36.0 / Mathlib; comparator kernels: default/paranoid, lean4lean, nanoda, con-leche, con-ron (all accept).

*Seer09, December 2026.*
