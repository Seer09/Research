import Mathlib

namespace Seer09P7EuclideanPoints

/-- Triangle slice characterization: `a, b, c ∈ [0,1]`, `a + b + c = 2` iff there are
`θ₁, θ₂, θ₃ ≥ 0` summing to `1` with `a = 1 - θ₃`, `b = 1 - θ₁`, `c = 1 - θ₂`
(the support-functional parameterisation of the Euclidean/support slice). -/
theorem slice_iff_exists_theta {a b c : ℝ} :
    (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ a + b + c = 2) ↔
    ∃ θ1 θ2 θ3 : ℝ, 0 ≤ θ1 ∧ 0 ≤ θ2 ∧ 0 ≤ θ3 ∧ θ1 + θ2 + θ3 = 1
      ∧ a = 1 - θ3 ∧ b = 1 - θ1 ∧ c = 1 - θ2 := by
  constructor
  · rintro ⟨ha0, ha1, hb0, hb1, hc0, hc1, hsum⟩
    refine ⟨1 - b, 1 - c, 1 - a, by linarith, by linarith, by linarith, by linarith,
      by ring, by ring, by ring⟩
  · rintro ⟨θ1, θ2, θ3, h1, h2, h3, hsum, ha, hb, hc⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩

/-- Square separation: the square's Euclidean wire values
(`1/2` on edges, `√2/2` on diagonals) admit no support parameters `θᵢ + θⱼ`. -/
theorem square_not_support :
    ¬ ∃ θ1 θ2 θ3 θ4 : ℝ, θ1 + θ2 = 1 / 2 ∧ θ2 + θ3 = 1 / 2 ∧ θ3 + θ4 = 1 / 2
      ∧ θ4 + θ1 = 1 / 2 ∧ θ1 + θ3 = Real.sqrt 2 / 2 ∧ θ2 + θ4 = Real.sqrt 2 / 2 := by
  rintro ⟨θ1, θ2, θ3, θ4, h12, h23, h34, h41, h13, h24⟩
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith [h12, h23, h34, h41, h13, h24, hsqrt]

/-- Vertex extremality in the triangle region: `a, c ≤ 1`, `a + b + c ≥ 2`, `b = 0`
force `(a, c) = (1, 1)` (flattening vertex). -/
theorem vertex_extreme {a b c : ℝ} (ha : a ≤ 1) (hc : c ≤ 1) (hsum : 2 ≤ a + b + c)
    (hb : b = 0) : a = 1 ∧ c = 1 := by
  constructor <;> linarith

/-- Edge relation (Schönhage degeneration output, arithmetic form):
`γ₂ = 1` and `γ₁ + γ₂ + γ₃ = 2` force `γ₁ + γ₃ = 1`. -/
theorem edge_relation {γ1 γ2 γ3 : ℝ} (h2 : γ2 = 1) (hsum : γ1 + γ2 + γ3 = 2) :
    γ1 + γ3 = 1 := by linarith

/-- Slice relation: on the plane `a + b + c = 2`, every degree-`d` monomial
identity `(a + b + c - 2) * a ^ d = 0` holds (failure of Sym^d independence
when `ω = 2` at γ-level). -/
theorem slice_monomial_relation {a b c : ℝ} (hsum : a + b + c = 2) (d : ℕ) :
    (a + b + c - 2) * a ^ d = 0 := by
  have h : a + b + c - 2 = 0 := by linarith
  rw [h]
  simp

/-- Existence of a dimension bound `N₀` dominating any real constant
(the arithmetic core of the union-bound choice in Lemma M1). -/
theorem exists_N0 (C : ℝ) : ∃ N : ℕ, C ≤ (N : ℝ) :=
  exists_nat_ge C

/-- Union-bound arithmetic: if `log (2M/δ) ≤ x` then `M * 2 * exp (-x) ≤ δ`. -/
theorem union_bound_exp {M δ x : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hx : Real.log (2 * M / δ) ≤ x) : M * 2 * Real.exp (-x) ≤ δ := by
  have hpos : (0 : ℝ) < 2 * M / δ := by positivity
  have h1 : Real.exp (-x) ≤ Real.exp (-Real.log (2 * M / δ)) :=
    Real.exp_le_exp.mpr (by linarith [hx])
  rw [Real.exp_neg, Real.exp_neg, Real.exp_log hpos, inv_div] at h1
  have h2 : M * 2 * Real.exp (-x) ≤ M * 2 * (δ / (2 * M)) := by
    rw [Real.exp_neg]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine h2.trans_eq ?_
  have hMne : M ≠ 0 := ne_of_gt hM
  field_simp

/-- Explicit `N₀` formula from the Lemma M1 net argument: for any
constants `B, eps, eta, delta` and dimension `d`, some natural `N`
is at least `(8B²/eps²)(2d²log(3√d/eta) + log(2/delta))`.
Arithmetic core only: existence of the volumetric net with the
corresponding cardinality bound is an input here, not proved. -/
theorem exists_N0_formula (B eps eta delta : ℝ) (d : ℕ) :
    ∃ N : ℕ, (8 * B ^ 2 / eps ^ 2)
      * (2 * (d : ℝ) ^ 2 * Real.log (3 * Real.sqrt (d : ℝ) / eta)
        + Real.log (2 / delta)) ≤ (N : ℝ) :=
  exists_nat_ge _

/-- Given a net-cardinality bound `M` (as a hypothesis) and failure
tolerance `δ > 0`, the union-bound threshold `x = log (2M/δ)` works:
`2M * exp (-x) ≤ δ`. Consumes `M`; does not prove a net of
cardinality `M` exists. -/
theorem exists_x_of_net {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ x : ℝ, Real.log (2 * M / δ) ≤ x ∧ M * 2 * Real.exp (-x) ≤ δ :=
  ⟨Real.log (2 * M / δ), le_refl _, union_bound_exp hM hδ le_rfl⟩


end Seer09P7EuclideanPoints

/-!
# Checker for `Seer09_P7_EuclideanPoints.lean` (comparator file)

Standalone: P7 lemmas inlined above (importing `Mathlib` only), so
this file builds as a single module (e.g. renamed to
`Challenge.lean`) in a Lake project requiring Mathlib v4.36.0,
with no other local modules on the search path. Only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) may appear.
-/

open Seer09P7EuclideanPoints

#check @Seer09P7EuclideanPoints.slice_iff_exists_theta
#check @Seer09P7EuclideanPoints.square_not_support
#check @Seer09P7EuclideanPoints.vertex_extreme
#check @Seer09P7EuclideanPoints.edge_relation
#check @Seer09P7EuclideanPoints.slice_monomial_relation
#check @Seer09P7EuclideanPoints.exists_N0
#check @Seer09P7EuclideanPoints.union_bound_exp
#check @Seer09P7EuclideanPoints.exists_N0_formula
#check @Seer09P7EuclideanPoints.exists_x_of_net

#print axioms Seer09P7EuclideanPoints.slice_iff_exists_theta
#print axioms Seer09P7EuclideanPoints.square_not_support
#print axioms Seer09P7EuclideanPoints.union_bound_exp
#print axioms Seer09P7EuclideanPoints.exists_x_of_net
