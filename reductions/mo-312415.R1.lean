-- Credit: statements/mo-312415.lean for its existing squares/bounded-range observation, which this proof develops.
-- Credit: @MBimrose
import OMAStatements.S_mo_312415

/-!
# Reduction `mo-312415.R1` — asymptotic normalization and the square brick

Target: `OMA.S_mo_312415.main`, the Cramér-analogue for the gap structure of
`S D` (values of binary quadratic forms of discriminant `D`): for every discriminant
`D` there is `cD > 0` with `[X, X + cD (log X)^2] ∩ S D ≠ ∅` for every real `X ≥ 2`.

This reduction changes nothing about `D` and isolates the *range of `X`*:

* `H1` (asymptotic core, the genuine open statement) is the target with the range
  restricted to `X ≥ 128`. It says nothing at all about `X ∈ [2, 128]`, so it is
  the asymptotic core equivalent to `main`, and it is where the analytic difficulty of the
  problem (Dietmann–Elsholtz `≫ log X / log log |D|` gaps live infinitely often)
  actually sits.
* `H2` (bounded range) is the same assertion for `2 ≤ X ≤ 128`. This one is **proved
  outright** in this file, from the elementary brick below: every positive square is
  represented by a form of every discriminant, and on `[2, 128]` the distance from `X`
  to the next square is at most `23`, while `(log X)^2 ≥ (log 2)^2 > 0.48`.

The brick `sq_mem_S` is the exact statement that "the squares `x ^ 2` supply the
bounded range": `x ^ 2 ∈ S D` for every discriminant `D`, via the explicit forms
`x ^ 2` (when `D = b ^ 2 - 4c`, i.e. `D ≡ 0 [ZMOD 4]`) and `x ^ 2 + x y - t y ^ 2`
(when `D = 1 + 4 t`, i.e. `D ≡ 1 [ZMOD 4]`).

Nothing here is deep; the point is that after this reduction the target's *only*
remaining input is `H1`, i.e. the statement that the gap bound `O((log X)^2)` holds
asymptotically for every discriminant — the Cramér-type input that no known method
provides, and that the Dietmann–Elsholtz lower bound shows cannot be improved below
`≫ log X / log log |D|` infinitely often.
-/

namespace OMA.R_mo_312415_R1

open OMA.S_mo_312415

/-- If `D ≡ 0` modulo `4` then `4` divides `D`. -/
lemma four_dvd_of_modEq_zero {D : ℤ} (h : D ≡ 0 [ZMOD 4]) : (4 : ℤ) ∣ D := by
  have hd : (4 : ℤ) ∣ (0 - D) := h.dvd
  have h' : (0 : ℤ) - D = -D := by ring
  rw [h'] at hd
  exact Int.dvd_neg.mp hd

/-- If `D ≡ 1` modulo `4` then `4` divides `D - 1`. -/
lemma four_dvd_pred_of_modEq_one {D : ℤ} (h : D ≡ 1 [ZMOD 4]) : (4 : ℤ) ∣ D - 1 := by
  have hd : (4 : ℤ) ∣ (1 - D) := h.dvd
  have h' : (1 : ℤ) - D = -(D - 1) := by ring
  rw [h'] at hd
  exact Int.dvd_neg.mp hd

/-- **The square brick.** Every positive square is represented by a form of discriminant
`D`, for every discriminant `D`. -/
theorem sq_mem_S {D : ℤ} (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) {m : ℕ} (hm : 0 < m) :
    m ^ 2 ∈ S D := by
  refine ⟨pow_pos hm 2, ?_⟩
  rcases hD with h0 | h1
  · obtain ⟨t, ht⟩ := four_dvd_of_modEq_zero h0
    -- the form `x ^ 2 - t * y ^ 2`, i.e. `a = 1`, `b = 0`, `c = -t`
    refine ⟨1, 0, -t, (m : ℤ), 0, ?_, ?_⟩
    · rw [ht]; ring
    · push_cast; ring
  · obtain ⟨t, ht⟩ := four_dvd_pred_of_modEq_one h1
    -- the form `x ^ 2 + x * y - t * y ^ 2`, i.e. `a = 1`, `b = 1`, `c = -t`
    refine ⟨1, 1, -t, (m : ℤ), 0, ?_, ?_⟩
    · have hD : D = 1 + 4 * t := by linarith
      rw [hD]; ring
    · push_cast; ring

/-- For a square discriminant `D = k ^ 2` (this includes `D = 0`) the set `S D` is all of
`ℕ⁺`: the form `k * x * y + n * y ^ 2` has discriminant `k ^ 2` and takes the value `n` at
`(0, 1)`. -/
theorem mem_S_of_sq_disc {D k : ℤ} (hk : D = k ^ 2) {n : ℕ} (hn : 0 < n) : n ∈ S D := by
  refine ⟨hn, ⟨0, k, (n : ℤ), 0, 1, ?_, ?_⟩⟩
  · rw [hk]; ring
  · push_cast; ring

/-- On the bounded range `2 ≤ X ≤ 128` the gap conjecture holds with the explicit constant
`60`: the next square above `X` is at distance at most `23`, and `60 * (log X)^2 > 24`
there because `log X ≥ log 2 > 0.693`. -/
theorem bounded_range {D : ℤ} (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ X : ℝ, 2 ≤ X → X ≤ 128 →
      ∃ n ∈ S D, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + cD * Real.log X ^ 2 := by
  refine ⟨60, by norm_num, ?_⟩
  intro X hX2 hX128
  -- the least integer `N ≥ X`
  set N : ℕ := ⌈X⌉₊ with hN
  have hXN : X ≤ (N : ℝ) := Nat.le_ceil X
  have hNX : (N : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN2 : 2 ≤ N := by
    rcases Nat.lt_or_ge N 2 with h | h
    · have hle : (N : ℝ) ≤ 1 := by
        have : N ≤ 1 := by omega
        exact_mod_cast this
      linarith
    · exact h
  have hN128 : N ≤ 128 := by
    have h129 : ((N : ℕ) : ℝ) < ((129 : ℕ) : ℝ) := by push_cast; linarith
    have : N < 129 := Nat.cast_lt.mp h129
    omega
  -- the next square is at distance at most `23`
  have hsq_le : (N.sqrt + 1) ^ 2 ≤ N + 23 := by
    have hlt : N < (12 : ℕ) ^ 2 := by norm_num; omega
    have hs11 : N.sqrt ≤ 11 := by
      have : N.sqrt < 12 := Nat.sqrt_lt'.mpr hlt
      omega
    have hsq : N.sqrt ^ 2 ≤ N := Nat.sqrt_le' N
    have hexp : (N.sqrt + 1) ^ 2 = N.sqrt ^ 2 + 2 * N.sqrt + 1 := by ring
    omega
  have hsq_ge : N ≤ (N.sqrt + 1) ^ 2 := le_of_lt (Nat.lt_succ_sqrt' N)
  have hm : 0 < N.sqrt + 1 := by omega
  refine ⟨(N.sqrt + 1) ^ 2, sq_mem_S hD hm, ?_, ?_⟩
  · calc X ≤ (N : ℝ) := hXN
      _ ≤ _ := by exact_mod_cast hsq_ge
  · have hcast : (((N.sqrt + 1) ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) + 23 := by exact_mod_cast hsq_le
    have hlogmono : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlogpos : (0.6931471803 : ℝ) ≤ Real.log X := le_trans (le_of_lt hlog2) hlogmono
    have hsqlog : (0.6931471803 : ℝ) ^ 2 ≤ Real.log X ^ 2 := by nlinarith
    nlinarith

/-- **Asymptotic core** (the genuine open statement): the gap conjecture for `X ≥ 128`.
Nothing is asserted about `2 ≤ X ≤ 128`. -/
def H1 : Prop :=
  ∀ D : ℤ, (D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) →
    ∃ cD : ℝ, 0 < cD ∧ ∀ X : ℝ, 128 ≤ X →
      ∃ n ∈ S D, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + cD * Real.log X ^ 2

/-- **Bounded range**: the gap conjecture for `2 ≤ X ≤ 128`. Proved in this file. -/
def H2 : Prop :=
  ∀ D : ℤ, (D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) →
    ∃ cD : ℝ, 0 < cD ∧ ∀ X : ℝ, 2 ≤ X → X ≤ 128 →
      ∃ n ∈ S D, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + cD * Real.log X ^ 2

/-- `H2` is proved outright: it is the bounded range, covered by the squares. -/
theorem h2_proof : H2 := fun _D hD => bounded_range hD

theorem main : H1 → H2 → type_of% @OMA.S_mo_312415.main := by
  intro h1 h2 D hD
  obtain ⟨c1, hc1, hH1⟩ := h1 D hD
  obtain ⟨c2, hc2, hH2⟩ := h2 D hD
  refine ⟨max c1 c2, lt_of_lt_of_le hc1 (le_max_left _ _), ?_⟩
  intro X hX
  by_cases h : 128 ≤ X
  · obtain ⟨n, hn, hlo, hhi⟩ := hH1 X h
    refine ⟨n, hn, hlo, le_trans hhi ?_⟩
    have hmono : c1 * Real.log X ^ 2 ≤ max c1 c2 * Real.log X ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    linarith
  · obtain ⟨n, hn, hlo, hhi⟩ := hH2 X hX (by linarith)
    refine ⟨n, hn, hlo, le_trans hhi ?_⟩
    have hmono : c2 * Real.log X ^ 2 ≤ max c1 c2 * Real.log X ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith

end OMA.R_mo_312415_R1
