# Notes — Arithmetic Spectral Flats and Effective Cube Exclusion

## What this paper is

A focused, effective companion to two source preprints from the same 2026
collection: *Euclidean geometry in the asymptotic spectrum of tensors*
(prices for placed tensors; shared-label cost = mean width of the convex hull;
spectral flats in every dimension) and *Schanuel's conjecture* 

$$
\mathrm{trdeg}_{\mathbb{Q}}\, \mathbb{Q}(z, e^{z}) \ge \mathrm{rk}_{\mathbb{Q}}\, z
$$ 

The sources do not cite each other; the paper first maps their structural
relation (dimension-forcing by extremal exclusion, synchronization,
averaging), then I developed
**Arithmetic Spectral Flats and Effective Cube Exclusion** logic completed by
A.I.: what happens when every non-effective step (compactness, ultralimits,
"choose large enough") is replaced by an explicit formula in terms of the
cube gap $`\Delta`$.

Main results: a quantitative quadrilateral lemma in CAT(0) spaces
($`|AB^2 - CD^2| \le 6L\sqrt{Q}`$); an effective Grassmannian estimate
$`\eta \ge 2.06 \times 10^{-16} \, \bigl(\Delta^{(2)}_p\bigr)^2`$
($`\ell = 2`$, $`m = 4`$); a quantitative Lemma 9.5 modulus $`\varepsilon_M`$;
explicit dyadic-line certificates ($`e = 6`$, $`L = 6144`$,
$`c_j = 24576,\, 6,\, 3072,\, 48,\, 3072,\, 48`$ at the base case); a
finite-obstruction characterization for the square; a reduction of effective
spectral comparison (QSW) to a cone-representation bound (REP), proved for
path, tree and cycle graph tensors (edge-cut subsystems) and reduced in
general to one named lemma (Lemma U); and a proof-mined parameter bound
$`\Phi(\Delta^{-1}, k, \pi, A)`$ for §§9–15 of the source programme, including
a quantitative $`r^* = 0`$ modulus ($`u_n \le \frac{16}{n+16}`$). Conditional
inputs are flagged throughout.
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

## Files in this release

- [Arithmetic_Spectral_Flats.tex](https://github.com/Seer09/Research/blob/main/mathematica/Arithmetic%20Spectral%20Flats%20and%20Effective%20Cube%20Exclusion/tex/Arithmetic%20Spectral%20Flats.tex) / [.pdf](https://github.com/Seer09/Research/blob/main/mathematica/Arithmetic%20Spectral%20Flats%20and%20Effective%20Cube%20Exclusion/Arithmetic%20Spectral%20Flats.pdf) — *Arithmetic Spectral Flats and Effective Cube Exclusion* (7 pp.)
- [notes.md](https://github.com/Seer09/Research/blob/main/mathematica/Arithmetic%20Spectral%20Flats%20and%20Effective%20Cube%20Exclusion/notes.md)

## A.I. USE

- DeepSeek V4.1 Flash (1214) converted my ideas and a few theorems into this paper.
- I am continuing to work on it myself — checking, correcting, and extending the arguments.
- There can be errors, so understanding comes first: every claim should be verified before it is relied on.
- Readers — human or AI — are welcome to understand it, correct it, upgrade it, or learn from it.

## Lean Formalisation

- They are in previous commits but kind of messy.
- working on extending this paper and idea then I will upload everything together.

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
