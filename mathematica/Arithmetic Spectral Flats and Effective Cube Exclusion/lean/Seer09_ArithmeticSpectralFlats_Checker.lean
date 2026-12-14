import Mathlib


/-!
# Seer09 — Euclidean prices, Schanuel dimension, and effective flats

Formalization (Lean 4.36.0 / Mathlib v4.36.0) of the proved core of the
accompanying paper `Seer09_ArithmeticSpectralFlats.tex`:

* `midpoint_identity` — parallelogram identity at a midpoint.
* `opp_sq_sub_le` / `quadrilateral_bound` — quantitative flat-quadrilateral
  lemma (Lemma QL) in real inner product spaces.
* `quadDeficit_nonneg` — the four-point deficit is nonnegative.
* `B_le`, `deficit_le`, `avg_deficit_le` — deficit propagation (Lemma 11.3 core).
* `exists_b` — the choice `b > 1 / η` from Lemma 2.2.
* `tail_bound` — altimeter tail estimate.
* `eta_exists` — the `η` arithmetic from a cube gap (Milestone 2 constants).
* `qbinom84`, `neighbors_m4` — Gaussian-binomial counts for `m = 4`.
* `sum_sq_le_card_mul_sum_sq` — Cauchy–Schwarz step for the variance bound.
* `profSeq`, `profSeq_bound` — the §10 profile iteration modulus
  `u_n ≤ 16 / (n + 16)`.
* `exists_alpha`, `exists_s0`, `A'_bound` — §11/§13/§15 parameter choices.

No `sorry` is used. CAT(0) spectral theory and the move-graph averaging are
inputs from the source papers, not reproved here.
-/

namespace Seer09ArithmeticSpectralFlats

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Midpoint of two points in a real inner product space. -/
noncomputable def midPt (A C : E) : E := (1 / 2 : ℝ) • (A + C)

theorem midPt_comm (A C : E) : midPt A C = midPt C A := by
  simp only [midPt, add_comm A C]

theorem midPt_sub_left (A C : E) : midPt A C - A = (1 / 2 : ℝ) • (C - A) := by
  simp only [midPt]
  module

/-- Distance from an endpoint to the midpoint is half the segment length. -/
theorem dist_endpoint_midPt (A C : E) : ‖A - midPt A C‖ = ‖A - C‖ / 2 := by
  have h : A - midPt A C = (1 / 2 : ℝ) • (A - C) := by
    simp only [midPt]
    module
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- Parallelogram identity at a midpoint:
`‖B - A‖² + ‖B - C‖² = 2‖B - m‖² + (1/2)‖A - C‖²` for `m` the midpoint of `AC`. -/
theorem midpoint_identity (B A C : E) :
    ‖B - A‖ ^ 2 + ‖B - C‖ ^ 2
      = 2 * ‖B - midPt A C‖ ^ 2 + (1 / 2) * ‖A - C‖ ^ 2 := by
  have h1 : B - A = (B - midPt A C) + (midPt A C - A) := by abel
  have h2 : B - C = (B - midPt A C) - (midPt A C - A) := by
    simp only [midPt]
    module
  have hpar := parallelogram_law_with_norm ℝ (B - midPt A C) (midPt A C - A)
  rw [← h1, ← h2] at hpar
  have hnorm : ‖midPt A C - A‖ = ‖A - C‖ / 2 := by
    rw [midPt_sub_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_sub_rev C A]
    ring
  have hnorm2 : ‖midPt A C - A‖ ^ 2 = ‖A - C‖ ^ 2 / 4 := by
    rw [hnorm]
    ring
  linarith [hpar, hnorm2]

/-- The quadrilateral deficit `(sides²) - (diagonals²)` of inequality (4.5). -/
noncomputable def quadDeficit (A B C D : E) : ℝ :=
  ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 - ‖A - C‖ ^ 2 - ‖B - D‖ ^ 2

theorem quadDeficit_nonneg {A B C D : E} :
    0 ≤ quadDeficit A B C D := by
  have hB := midpoint_identity B A C
  have hD := midpoint_identity D A C
  have hf : 0 ≤ 2 * ‖B - midPt A C‖ ^ 2 + 2 * ‖D - midPt A C‖ ^ 2 - ‖B - D‖ ^ 2 := by
    have hle : ‖B - D‖ ≤ ‖B - midPt A C‖ + ‖D - midPt A C‖ := by
      have h : B - D = (B - midPt A C) + (midPt A C - D) := by abel
      rw [h]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_sub_rev (midPt A C) D]
    have hsq : ‖B - D‖ ^ 2 ≤ (‖B - midPt A C‖ + ‖D - midPt A C‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [hsq, sq_nonneg (‖B - midPt A C‖ - ‖D - midPt A C‖)]
  have e1 : ‖A - B‖ ^ 2 = ‖B - A‖ ^ 2 := by rw [norm_sub_rev A B]
  have e2 : ‖C - D‖ ^ 2 = ‖D - C‖ ^ 2 := by rw [norm_sub_rev C D]
  unfold quadDeficit
  linarith [hB, hD, hf, e1, e2]

set_option maxHeartbeats 800000 in
/-- One pair of opposite sides: `|AB² - CD²| ≤ 6L√Q` in inner product spaces. -/
theorem opp_sq_sub_le {A B C D : E} {L : ℝ} (hL : 0 ≤ L)
    (hAB : ‖A - B‖ ≤ L) (hBC : ‖B - C‖ ≤ L) (hCD : ‖C - D‖ ≤ L)
    (_hDA : ‖D - A‖ ≤ L) (hAC : ‖A - C‖ ≤ L) (hBD : ‖B - D‖ ≤ L) :
    |‖A - B‖ ^ 2 - ‖C - D‖ ^ 2| ≤ 6 * L * Real.sqrt (quadDeficit A B C D) := by
  have hQnn : 0 ≤ quadDeficit A B C D := quadDeficit_nonneg
  have hB := midpoint_identity B A C
  have hD := midpoint_identity D A C
  have hA := midpoint_identity A B D
  have hC := midpoint_identity C B D
  have hN := midpoint_identity (midPt B D) A C
  -- squared-norm reversal equalities (linarith atoms)
  have rAB : ‖A - B‖ ^ 2 = ‖B - A‖ ^ 2 := by rw [norm_sub_rev A B]
  have rBC : ‖B - C‖ ^ 2 = ‖C - B‖ ^ 2 := by rw [norm_sub_rev B C]
  have rCD : ‖C - D‖ ^ 2 = ‖D - C‖ ^ 2 := by rw [norm_sub_rev C D]
  have rDA : ‖D - A‖ ^ 2 = ‖A - D‖ ^ 2 := by rw [norm_sub_rev D A]
  have rNA : ‖midPt B D - A‖ ^ 2 = ‖A - midPt B D‖ ^ 2 := by rw [norm_sub_rev (midPt B D) A]
  have rNC : ‖midPt B D - C‖ ^ 2 = ‖C - midPt B D‖ ^ 2 := by rw [norm_sub_rev (midPt B D) C]
  have hQf : quadDeficit A B C D
      = 2 * ‖B - midPt A C‖ ^ 2 + 2 * ‖D - midPt A C‖ ^ 2 - ‖B - D‖ ^ 2 := by
    unfold quadDeficit
    linarith [hB, hD, rAB, rCD]
  have hQf' : quadDeficit A B C D
      = 2 * ‖A - midPt B D‖ ^ 2 + 2 * ‖C - midPt B D‖ ^ 2 - ‖A - C‖ ^ 2 := by
    unfold quadDeficit
    linarith [hA, hC, rDA, rBC]
  have hmn : ‖midPt B D - midPt A C‖ ^ 2 = quadDeficit A B C D / 4 := by
    linarith [hN, hQf', rNA, rNC]
  have hmn_le : ‖midPt B D - midPt A C‖ ≤ Real.sqrt (quadDeficit A B C D) / 2 := by
    have h1 : ‖midPt B D - midPt A C‖
        = Real.sqrt (‖midPt B D - midPt A C‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    have h2 : Real.sqrt (quadDeficit A B C D / 4)
        = Real.sqrt (quadDeficit A B C D) / 2 := by
      rw [Real.sqrt_div hQnn]
      congr 1
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc ‖midPt B D - midPt A C‖ = Real.sqrt (‖midPt B D - midPt A C‖ ^ 2) := h1
      _ = Real.sqrt (quadDeficit A B C D / 4) := by rw [hmn]
      _ = Real.sqrt (quadDeficit A B C D) / 2 := h2
      _ ≤ Real.sqrt (quadDeficit A B C D) / 2 := le_rfl
  -- reversed norm bounds
  have hBA : ‖B - A‖ ≤ L := by rwa [norm_sub_rev B A]
  have hCB : ‖C - B‖ ≤ L := by rwa [norm_sub_rev C B]
  have hDC : ‖D - C‖ ≤ L := by rwa [norm_sub_rev D C]
  have sq_le : ∀ {x y : E}, ‖x - y‖ ≤ L → ‖x - y‖ ^ 2 ≤ L ^ 2 :=
    fun h => pow_le_pow_left₀ (norm_nonneg _) h 2
  have hBm_le : ‖B - midPt A C‖ ≤ L := by
    have hsq : ‖B - midPt A C‖ ^ 2 ≤ L ^ 2 := by
      nlinarith [hB, sq_le hBA, sq_le hBC, sq_nonneg ‖A - C‖]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hL] at hs
  have hCn_le : ‖C - midPt B D‖ ≤ L := by
    have hsq : ‖C - midPt B D‖ ^ 2 ≤ L ^ 2 := by
      nlinarith [hC, sq_le hCB, sq_le hCD, sq_nonneg ‖B - D‖]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hL] at hs
  have hBn : ‖B - midPt B D‖ = ‖B - D‖ / 2 := dist_endpoint_midPt B D
  have hCm : ‖C - midPt A C‖ = ‖A - C‖ / 2 := by
    have h := dist_endpoint_midPt C A
    rw [midPt_comm C A, norm_sub_rev C A] at h
    exact h
  have hBm_close : |‖B - midPt A C‖ - ‖B - D‖ / 2| ≤ Real.sqrt (quadDeficit A B C D) / 2 := by
    have h := abs_norm_sub_norm_le (B - midPt A C) (B - midPt B D)
    have hsub : (B - midPt A C) - (B - midPt B D) = midPt B D - midPt A C := by abel
    rw [hsub, hBn] at h
    exact h.trans hmn_le
  have hCn_close : |‖C - midPt B D‖ - ‖A - C‖ / 2| ≤ Real.sqrt (quadDeficit A B C D) / 2 := by
    have h := abs_norm_sub_norm_le (C - midPt B D) (C - midPt A C)
    have hsub : (C - midPt B D) - (C - midPt A C) = midPt A C - midPt B D := by abel
    rw [hsub, hCm] at h
    refine h.trans ?_
    rwa [norm_sub_rev (midPt A C) (midPt B D)]
  have ht1 : |‖B - midPt A C‖ ^ 2 - (‖B - D‖ / 2) ^ 2|
      ≤ L * Real.sqrt (quadDeficit A B C D) := by
    have hfact : ‖B - midPt A C‖ ^ 2 - (‖B - D‖ / 2) ^ 2
        = (‖B - midPt A C‖ - ‖B - D‖ / 2) * (‖B - midPt A C‖ + ‖B - D‖ / 2) := by ring
    have hsum : ‖B - midPt A C‖ + ‖B - D‖ / 2 ≤ 2 * L := by
      have hBD2 : ‖B - D‖ / 2 ≤ L := by linarith [hBD, hL]
      linarith [hBm_le, hBD2]
    rw [hfact, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖B - midPt A C‖ + ‖B - D‖ / 2)]
    have hmul := mul_le_mul hBm_close hsum (by positivity)
      (by positivity : (0 : ℝ) ≤ Real.sqrt (quadDeficit A B C D) / 2)
    refine hmul.trans_eq ?_
    ring
  have ht2 : |‖C - midPt B D‖ ^ 2 - (‖A - C‖ / 2) ^ 2|
      ≤ L * Real.sqrt (quadDeficit A B C D) := by
    have hfact : ‖C - midPt B D‖ ^ 2 - (‖A - C‖ / 2) ^ 2
        = (‖C - midPt B D‖ - ‖A - C‖ / 2) * (‖C - midPt B D‖ + ‖A - C‖ / 2) := by ring
    have hsum : ‖C - midPt B D‖ + ‖A - C‖ / 2 ≤ 2 * L := by
      have hAC2 : ‖A - C‖ / 2 ≤ L := by linarith [hAC, hL]
      linarith [hCn_le, hAC2]
    rw [hfact, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖C - midPt B D‖ + ‖A - C‖ / 2)]
    have hmul := mul_le_mul hCn_close hsum (by positivity)
      (by positivity : (0 : ℝ) ≤ Real.sqrt (quadDeficit A B C D) / 2)
    refine hmul.trans_eq ?_
    ring
  have hid : ‖A - B‖ ^ 2 - ‖C - D‖ ^ 2
      = 2 * (‖B - midPt A C‖ ^ 2 - (‖B - D‖ / 2) ^ 2)
        - 2 * (‖C - midPt B D‖ ^ 2 - (‖A - C‖ / 2) ^ 2) := by
    linarith [hB, hC, rAB, rBC, rCD]
  rw [hid]
  have habs : |(2 : ℝ) * (‖B - midPt A C‖ ^ 2 - (‖B - D‖ / 2) ^ 2)
        - 2 * (‖C - midPt B D‖ ^ 2 - (‖A - C‖ / 2) ^ 2)|
      ≤ 2 * |‖B - midPt A C‖ ^ 2 - (‖B - D‖ / 2) ^ 2|
        + 2 * |‖C - midPt B D‖ ^ 2 - (‖A - C‖ / 2) ^ 2| := by
    calc |(2 : ℝ) * (‖B - midPt A C‖ ^ 2 - (‖B - D‖ / 2) ^ 2)
          - 2 * (‖C - midPt B D‖ ^ 2 - (‖A - C‖ / 2) ^ 2)|
        ≤ |2 * (‖B - midPt A C‖ ^ 2 - (‖B - D‖ / 2) ^ 2)|
          + |2 * (‖C - midPt B D‖ ^ 2 - (‖A - C‖ / 2) ^ 2)| := abs_sub _ _
      _ = 2 * |‖B - midPt A C‖ ^ 2 - (‖B - D‖ / 2) ^ 2|
          + 2 * |‖C - midPt B D‖ ^ 2 - (‖A - C‖ / 2) ^ 2| := by
          rw [abs_mul, abs_mul]
          norm_num
  refine habs.trans ?_
  have hnn : 0 ≤ L * Real.sqrt (quadDeficit A B C D) := mul_nonneg hL (Real.sqrt_nonneg _)
  linarith [ht1, ht2, hnn]

set_option maxHeartbeats 400000 in
/-- **QL (inner product case).** Both pairs of opposite sides. -/
theorem quadrilateral_bound {A B C D : E} {L : ℝ} (hL : 0 ≤ L)
    (hAB : ‖A - B‖ ≤ L) (hBC : ‖B - C‖ ≤ L) (hCD : ‖C - D‖ ≤ L)
    (hDA : ‖D - A‖ ≤ L) (hAC : ‖A - C‖ ≤ L) (hBD : ‖B - D‖ ≤ L) :
    |‖A - B‖ ^ 2 - ‖C - D‖ ^ 2| ≤ 6 * L * Real.sqrt (quadDeficit A B C D)
      ∧ |‖B - C‖ ^ 2 - ‖D - A‖ ^ 2| ≤ 6 * L * Real.sqrt (quadDeficit A B C D) := by
  refine ⟨opp_sq_sub_le hL hAB hBC hCD hDA hAC hBD, ?_⟩
  have hperm : quadDeficit B C D A = quadDeficit A B C D := by
    simp only [quadDeficit, norm_sub_rev C A]
    ring
  have hCA : ‖C - A‖ ≤ L := by
    rwa [norm_sub_rev C A]
  rw [← hperm]
  exact opp_sq_sub_le hL hBC hCD hDA hAB hBD hCA

/-- Subadditivity with `B 0 = 0`, `B 1 = 1` gives `B s ≤ s`. -/
theorem B_le {B : ℕ → ℝ} {m : ℕ} (h0 : B 0 = 0) (h1 : B 1 = 1)
    (hsub : ∀ r s : ℕ, r + s ≤ m → B (r + s) ≤ B r + B s) :
    ∀ s : ℕ, s ≤ m → B s ≤ (s : ℝ) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp [h0]
  | succ s ih =>
    intro hs
    have hs' : s ≤ m := Nat.le_of_succ_le hs
    have h := hsub s 1 (by simpa using hs)
    have ih' := ih hs'
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [h, ih', h1]

/-- Deficit propagation: every deficit `r - B r` is at most `m - B m`. -/
theorem deficit_le {B : ℕ → ℝ} {m : ℕ} (h0 : B 0 = 0) (h1 : B 1 = 1)
    (hsub : ∀ r s : ℕ, r + s ≤ m → B (r + s) ≤ B r + B s) :
    ∀ r : ℕ, r ≤ m → (r : ℝ) - B r ≤ (m : ℝ) - B m := by
  intro r hr
  have hsplit := hsub r (m - r) (by omega)
  rw [Nat.add_sub_cancel' hr] at hsplit
  have hnn' := B_le h0 h1 hsub (m - r) (Nat.sub_le m r)
  have hcast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hr
  rw [hcast] at hnn'
  linarith [hsplit, hnn']

/-- Averaged quadrilateral deficits are at most the top deficit. -/
theorem avg_deficit_le {B : ℕ → ℝ} {m : ℕ} (h0 : B 0 = 0) (h1 : B 1 = 1)
    (hsub : ∀ r s : ℕ, r + s ≤ m → B (r + s) ≤ B r + B s)
    {r s : ℕ} (hrs : r + s ≤ m) :
    B r + B s - B (r + s) ≤ (m : ℝ) - B m := by
  have h := deficit_le h0 h1 hsub (r + s) hrs
  have hr0 := B_le h0 h1 hsub r (le_trans (Nat.le_add_right r s) hrs)
  have hs0 := B_le h0 h1 hsub s (le_trans (Nat.le_add_left s r) hrs)
  have hcast : ((r + s : ℕ) : ℝ) = (r : ℝ) + (s : ℝ) := by push_cast; ring
  rw [hcast] at h
  linarith [h, hr0, hs0]

/-- The Lemma 2.2 choice: some natural `b` with `b * η > 1` and `b ≤ 1/η + 1`. -/
theorem exists_b {η : ℝ} (hη : 0 < η) : ∃ b : ℕ, 1 < (b : ℝ) * η ∧ (b : ℝ) ≤ 1 / η + 1 := by
  refine ⟨⌊1 / η⌋₊ + 1, ?_, ?_⟩
  · have hlt : (1 : ℝ) / η < ⌊1 / η⌋₊ + 1 := Nat.lt_floor_add_one _
    have hcast : ((⌊1 / η⌋₊ + 1 : ℕ) : ℝ) = (⌊1 / η⌋₊ : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have h2 := (div_lt_iff₀ hη).mp hlt
    linarith [h2]
  · have hle : (⌊1 / η⌋₊ : ℝ) ≤ 1 / η :=
      Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / η)
    have hcast : ((⌊1 / η⌋₊ + 1 : ℕ) : ℝ) = (⌊1 / η⌋₊ : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [hle]

/-- Altimeter tail estimate. From `(r + Er)² ≤ r² + 2r·EM + D²`, `EM ≤ Er`,
`-D ≤ EM`, `2D ≤ r`: conclude `Er - EM ≤ D² / r`. -/
theorem tail_bound {r D EM Er : ℝ} (hr : 0 < r) (_hD : 0 ≤ D) (hrD : 2 * D ≤ r)
    (hge : EM ≤ Er) (hEM : -D ≤ EM)
    (hineq : (r + Er) ^ 2 ≤ r ^ 2 + 2 * r * EM + D ^ 2) :
    Er - EM ≤ D ^ 2 / r := by
  have hid : (Er - EM) * (2 * r + Er + EM) ≤ D ^ 2 := by
    have hId : (Er - EM) * (2 * r + Er + EM)
        = (r + Er) ^ 2 - r ^ 2 - 2 * r * EM - EM ^ 2 := by ring
    rw [hId]
    nlinarith [hineq, sq_nonneg EM]
  have hfac : r ≤ 2 * r + Er + EM := by
    have hEr : -D ≤ Er := le_trans hEM hge
    linarith [hrD, hEM, hEr]
  have hmul : (Er - EM) * r ≤ D ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hfac (by linarith [hge])) hid
  exact (le_div_iff₀ hr).mpr (by linarith [hmul])

/-- Final `η` arithmetic (Milestone 2, revised constants). -/
theorem eta_exists {Δ2 L : ℝ} (hΔ : 0 < Δ2) (hΔ2 : Δ2 ≤ 2) (hL : 1 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ 917 * L * Real.sqrt η + 6 * η < Δ2 ∧ η = (Δ2 / (1834 * L)) ^ 2 := by
  refine ⟨(Δ2 / (1834 * L)) ^ 2, by positivity, ?_, rfl⟩
  have hL0 : (0 : ℝ) < L := by linarith
  have hsqrt : Real.sqrt ((Δ2 / (1834 * L)) ^ 2) = Δ2 / (1834 * L) := by
    rw [Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have h1 : 917 * L * (Δ2 / (1834 * L)) = Δ2 / 2 := by
    have hLne : L ≠ 0 := ne_of_gt hL0
    field_simp
    ring
  have h2 : 6 * (Δ2 / (1834 * L)) ^ 2 < Δ2 / 2 := by
    have hL2 : (1834 : ℝ) ^ 2 ≤ (1834 * L) ^ 2 := by
      have h1L : (1 : ℝ) ≤ L ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show (0 : ℝ) ≤ L + 1 by linarith)]
      calc (1834 : ℝ) ^ 2 = (1834 : ℝ) ^ 2 * 1 := by ring
        _ ≤ (1834 : ℝ) ^ 2 * L ^ 2 :=
          mul_le_mul_of_nonneg_left h1L (by norm_num)
        _ = (1834 * L) ^ 2 := by ring
    have hstep : 6 * Δ2 ^ 2 < Δ2 / 2 * (1834 : ℝ) ^ 2 := by
      have hpos := mul_pos hΔ (show (0 : ℝ) < (1834 : ℝ) ^ 2 / 2 - 6 * Δ2 by nlinarith [hΔ2])
      nlinarith [hpos]
    have hge : Δ2 / 2 * (1834 : ℝ) ^ 2 ≤ Δ2 / 2 * (1834 * L) ^ 2 :=
      mul_le_mul_of_nonneg_left hL2 (by positivity)
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos (by positivity : (0 : ℝ) < 1834 * L) 2)]
    linarith [hstep, hge]
  linarith [h1, h2]

/-- Gaussian binomial count for `m = 4`: `C(8,4)_2 = 200787`. -/
theorem qbinom84 : (255 * 127 * 63 * 31) / (15 * 7 * 3 * 1) = 200787 := by norm_num

/-- Neighbours of a 4-subspace of `𝔽₂⁸`: `15 * 30 = 450`. -/
theorem neighbors_m4 : 15 * 30 = 450 := by norm_num

/-- Cauchy–Schwarz step for the variance bound. -/
theorem sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
  simpa using h

/-- §10 profile iteration: `u_{n+1} = u_n (1 + u_n/8) / (1 + u_n/4)`, `u_0 = 1`. -/
noncomputable def profSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => profSeq n * (1 + profSeq n / 8) / (1 + profSeq n / 4)

theorem profSeq_pos : ∀ n, 0 < profSeq n := by
  intro n
  induction n with
  | zero => norm_num [profSeq]
  | succ n ih =>
    simp only [profSeq]
    positivity

theorem profSeq_le_one : ∀ n, profSeq n ≤ 1 := by
  intro n
  induction n with
  | zero => norm_num [profSeq]
  | succ n ih1 =>
    have ih := profSeq_pos n
    simp only [profSeq]
    rw [div_le_one (by linarith : (0 : ℝ) < 1 + profSeq n / 4)]
    have h1 : (0 : ℝ) ≤ (1 - profSeq n) * (1 + profSeq n / 8) :=
      mul_nonneg (by linarith [ih1]) (by linarith [ih.le])
    have h2 : (0 : ℝ) ≤ profSeq n * (1 - profSeq n) :=
      mul_nonneg ih.le (by linarith [ih1])
    nlinarith [h1, h2, ih.le, ih1]

/-- Reciprocal step: `1 / u + 1 / 16 ≤ 1 / (u (1 + u/8) / (1 + u/4))` for `0 < u ≤ 1`. -/
theorem profSeq_recip_step (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    1 / u + 1 / 16 ≤ 1 / (u * (1 + u / 8) / (1 + u / 4)) := by
  have hune : u ≠ 0 := ne_of_gt hu
  have h3 : (1 / u + 1 / 16) * (u * (1 + u / 8)) ≤ 1 + u / 4 := by
    have h4 : (1 / u + 1 / 16) * (u * (1 + u / 8)) = (1 + u / 16) * (1 + u / 8) := by
      field_simp
    rw [h4]
    nlinarith [mul_nonneg hu.le (show (0 : ℝ) ≤ 8 - u by linarith [hu1])]
  rw [one_div_div, le_div_iff₀ (by positivity : (0 : ℝ) < u * (1 + u / 8))]
  exact h3

/-- Quantitative §10 modulus: `u_n ≤ 16 / (n + 16)`. -/
theorem profSeq_bound : ∀ n : ℕ, profSeq n ≤ 16 / ((n : ℝ) + 16) := by
  have hrec : ∀ n : ℕ, (n : ℝ) / 16 + 1 ≤ 1 / profSeq n := by
    intro n
    induction n with
    | zero =>
      simp [profSeq]
    | succ n ih =>
      have hpos := profSeq_pos n
      have hle1 := profSeq_le_one n
      have hstep := profSeq_recip_step (profSeq n) hpos hle1
      have hcast : ((n + 1 : ℕ) : ℝ) / 16 + 1 = (n : ℝ) / 16 + 1 + 1 / 16 := by
        push_cast
        ring
      rw [hcast]
      simp only [profSeq]
      refine le_trans ?_ hstep
      linarith [ih]
  intro n
  have hr := hrec n
  have h16 : (0 : ℝ) < (n : ℝ) / 16 + 1 := by positivity
  have hle : (1 / profSeq n)⁻¹ ≤ ((n : ℝ) / 16 + 1)⁻¹ :=
    inv_anti₀ h16 hr
  simp only [one_div, inv_inv] at hle
  refine hle.trans_eq ?_
  have harg : (n : ℝ) / 16 + 1 = ((n : ℝ) + 16) / 16 := by ring
  rw [harg, inv_div]

/-- §11 choice of `α = m - η/2` with `1 < α < m`, `α = (m - η)(1 + ε)`. -/
theorem exists_alpha {m η : ℝ} (_hm : 2 ≤ m) (hη : 0 < η) (hηm : η < m - 1) :
    ∃ α ε : ℝ, α = m - η / 2 ∧ ε = η / (2 * (m - η)) ∧ 1 < α ∧ α < m
      ∧ α = (m - η) * (1 + ε) := by
  have _hmη : (m : ℝ) - η ≠ 0 := by linarith
  refine ⟨m - η / 2, η / (2 * (m - η)), rfl, rfl, by linarith, by linarith, ?_⟩
  field_simp
  ring

/-- §13 choice of `s0` with `C * ρ ^ s0 ≤ 1 / 4` for `0 < ρ < 1`. -/
theorem exists_s0 {C ρ : ℝ} (hC : 0 < C) (_hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ s : ℕ, C * ρ ^ s ≤ 1 / 4 := by
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * C) by positivity) hρ1
  refine ⟨s, ?_⟩
  have h := mul_lt_mul_of_pos_left hs hC
  have hCne : C ≠ 0 := ne_of_gt hC
  have h4 : C * (1 / (4 * C)) = 1 / 4 := by field_simp
  rw [h4] at h
  linarith [h.le]

/-- §15 bound `A' ≤ A + 5` for `A : ℕ`, `0 < b ≤ 1/100`. -/
theorem A'_bound {A : ℕ} {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 100) :
    ⌈b * ⌈(A : ℝ) / b⌉₊ + 4⌉₊ ≤ A + 5 := by
  rw [Nat.ceil_le]
  have h1 : (⌈(A : ℝ) / b⌉₊ : ℝ) ≤ (A : ℝ) / b + 1 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (A : ℝ) / b by positivity)
    linarith [h.le]
  have h2 : b * (⌈(A : ℝ) / b⌉₊ : ℝ) ≤ (A : ℝ) + b := by
    have hbne : b ≠ 0 := ne_of_gt hb0
    have h := mul_le_mul_of_nonneg_left h1 hb0.le
    calc b * (⌈(A : ℝ) / b⌉₊ : ℝ) ≤ b * ((A : ℝ) / b + 1) := h
      _ = (A : ℝ) + b := by field_simp
  have hcast : ((A + 5 : ℕ) : ℝ) = (A : ℝ) + 5 := by push_cast; ring
  rw [hcast]
  linarith [h2, hb1]

end Seer09ArithmeticSpectralFlats

/-!
# Checker for `Seer09_ArithmeticSpectralFlats.lean` (comparator file)

Elaboration checks:
* every main theorem is present with the expected type (`#check`);
* concrete instantiations elaborate (QL at zero points, deficit propagation
  on the identity sequence, the `η` existence theorem at `Δ2 = 1, L = 1`);
* `#print axioms` for the main theorems — only the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`) may appear; in particular
  no `sorryAx`.

Standalone comparator file: the contents of `Seer09_ArithmeticSpectralFlats.lean`
are inlined above (importing `Mathlib` only), so this file builds as a
single module (e.g. renamed to `Challenge.lean`) in a Lake project
requiring Mathlib v4.36.0, with no other local modules on the search path.
-/

open Seer09ArithmeticSpectralFlats

#check @Seer09ArithmeticSpectralFlats.midpoint_identity
#check @Seer09ArithmeticSpectralFlats.opp_sq_sub_le
#check @Seer09ArithmeticSpectralFlats.quadrilateral_bound
#check @Seer09ArithmeticSpectralFlats.quadDeficit_nonneg
#check @Seer09ArithmeticSpectralFlats.deficit_le
#check @Seer09ArithmeticSpectralFlats.avg_deficit_le
#check @Seer09ArithmeticSpectralFlats.exists_b
#check @Seer09ArithmeticSpectralFlats.tail_bound
#check @Seer09ArithmeticSpectralFlats.eta_exists
#check @Seer09ArithmeticSpectralFlats.qbinom84
#check @Seer09ArithmeticSpectralFlats.neighbors_m4
#check @Seer09ArithmeticSpectralFlats.sum_sq_le_card_mul_sum_sq
#check @Seer09ArithmeticSpectralFlats.B_le
#check @Seer09ArithmeticSpectralFlats.profSeq_bound
#check @Seer09ArithmeticSpectralFlats.exists_alpha
#check @Seer09ArithmeticSpectralFlats.exists_s0
#check @Seer09ArithmeticSpectralFlats.A'_bound

/-- QL instantiated at coincident points in `ℝ`: all distances `0 ≤ 0`. -/
example :=
  quadrilateral_bound (E := ℝ) (L := 0) (A := 0) (B := 0) (C := 0) (D := 0)
    (by norm_num) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Deficit propagation on the identity sequence `B n = n`. -/
example : ∀ r : ℕ, r ≤ 5 → (r : ℝ) - (r : ℝ) ≤ (5 : ℝ) - (5 : ℝ) := by
  intro r hr
  exact deficit_le (B := fun n : ℕ => (n : ℝ)) (m := 5) rfl (by norm_num)
    (by intro a b _; simp) r hr

/-- The `η` existence theorem at `Δ2 = 1`, `L = 1`. -/
example : ∃ η : ℝ, 0 < η ∧ 917 * (1 : ℝ) * Real.sqrt η + 6 * η < 1
    ∧ η = (1 / (1834 * (1 : ℝ))) ^ 2 :=
  eta_exists (by norm_num) (by norm_num) (by norm_num)

/-- The `b`-choice at `η = 1/2`: some natural `b` with `b * (1/2) > 1`. -/
example : ∃ b : ℕ, 1 < (b : ℝ) * (1 / 2) ∧ (b : ℝ) ≤ 1 / (1 / 2 : ℝ) + 1 :=
  exists_b (by norm_num)

/-- Counts used in Milestone 2. -/
example : (255 * 127 * 63 * 31) / (15 * 7 * 3 * 1) = 200787 ∧ 15 * 30 = 450 :=
  ⟨qbinom84, neighbors_m4⟩

#print axioms Seer09ArithmeticSpectralFlats.midpoint_identity
#print axioms Seer09ArithmeticSpectralFlats.opp_sq_sub_le
#print axioms Seer09ArithmeticSpectralFlats.quadrilateral_bound
#print axioms Seer09ArithmeticSpectralFlats.quadDeficit_nonneg
#print axioms Seer09ArithmeticSpectralFlats.deficit_le
#print axioms Seer09ArithmeticSpectralFlats.avg_deficit_le
#print axioms Seer09ArithmeticSpectralFlats.exists_b
#print axioms Seer09ArithmeticSpectralFlats.tail_bound
#print axioms Seer09ArithmeticSpectralFlats.eta_exists
#print axioms Seer09ArithmeticSpectralFlats.qbinom84
/-- §10 profile bound at `n = 0`. -/
example : profSeq 0 ≤ 16 / ((0 : ℝ) + 16) := profSeq_bound 0

/-- §11 `α` choice at `m = 4`, `η = 1`. -/
example : ∃ α ε : ℝ, α = 4 - (1 : ℝ) / 2 ∧ ε = 1 / (2 * (4 - 1)) ∧ 1 < α ∧ α < 4
    ∧ α = (4 - 1) * (1 + ε) :=
  exists_alpha (by norm_num) (by norm_num) (by norm_num)

/-- §13 `s0` choice at `C = 1`, `ρ = 1/2`. -/
example : ∃ s : ℕ, (1 : ℝ) * (1 / 2) ^ s ≤ 1 / 4 :=
  exists_s0 (by norm_num) (by norm_num) (by norm_num)

/-- §15 `A'` bound at `A = 10`, `b = 1/100`. -/
example : ⌈(1 / 100 : ℝ) * ⌈((10 : ℕ) : ℝ) / (1 / 100)⌉₊ + 4⌉₊ ≤ 10 + 5 :=
  A'_bound (by norm_num) (by norm_num)

#print axioms Seer09ArithmeticSpectralFlats.sum_sq_le_card_mul_sum_sq
#print axioms Seer09ArithmeticSpectralFlats.profSeq_bound
#print axioms Seer09ArithmeticSpectralFlats.exists_alpha
#print axioms Seer09ArithmeticSpectralFlats.exists_s0
#print axioms Seer09ArithmeticSpectralFlats.A'_bound
