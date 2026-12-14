import OMAStatements.S_mo_373935
import Mathlib

/-!
Credit: @bigdegenenergy

Separate the split hyperbolic quadratics over `ZMod 3` (allowing a permutation
of the coordinates) from the complementary prime/degree/polynomial cases.
For the split form, fix the first half `u` of the coordinates. If `u ≠ 0`,
then in `u ⋅ v = c` one can solve for a coordinate of `v` whose coefficient
is nonzero, leaving `3^(m-1)` choices. For `u = 0` there are `3^m` choices if
`c = 0` and none otherwise. This gives the signed fibre deviations in `H1`.
The maximum relative deviation is `2 / 3^m`. Coordinate projections bound
the functional rank by `2*m`, which is the only rank direction needed below.
In fact any factorization through fewer affine forms would give a nonzero
translation period, impossible by the nondegeneracy of the polar form.
The threshold for the split case is logarithmic, so taking its maximum with
the complementary threshold preserves the polynomial bound in the logarithm.
-/

namespace OMA.R_mo_373935_R1

open OMA.S_mo_373935 (HasRankAtMost IsEquidistributed)

/-- Exact fibre counts for a sum of hyperbolic pairs over the ternary field. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (e : Fin (m + m) ≃ Fin n), 0 < m → ∀ c : ZMod 3,
    ((Finset.univ.filter (fun x : Fin n → ZMod 3 =>
        (∑ i : Fin m, x (e (Fin.castAdd m i)) * x (e (Fin.natAdd m i))) = c)).card : ℝ) =
      (3 : ℝ) ^ (n - 1) + (if c = 0 then 2 else -1) * (3 : ℝ) ^ (m - 1)

/-- Uniform quantitative rank control outside the split ternary case. -/
def H2 : Prop :=
  ∀ (p d : ℕ) (hp : p.Prime), 0 < d →
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∃ R : ℝ → ℕ,
      (∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
        ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree = d →
          ¬(p = 3 ∧ d = 2 ∧ ∃ (m : ℕ) (e : Fin (m + m) ≃ Fin n),
            0 < m ∧ ∀ x : Fin n → ZMod p, MvPolynomial.eval x P =
              ∑ i : Fin m, x (e (Fin.castAdd m i)) * x (e (Fin.natAdd m i))) →
          ¬HasRankAtMost P d (R δ) → IsEquidistributed P δ) ∧
      (d < p → ∃ (C : ℝ) (e : ℕ), 0 < C ∧
        ∀ δ : ℝ, 0 < δ → (R δ : ℝ) ≤ C * (1 + Real.log (max 1 δ⁻¹)) ^ e)

theorem rank_mono {p n d r s : ℕ} {P : MvPolynomial (Fin n) (ZMod p)}
    (hrs : r ≤ s) (hr : HasRankAtMost P d r) : HasRankAtMost P d s := by
  rcases hr with ⟨k, hk, Q, B, hQ, hB⟩
  exact ⟨k, hk.trans hrs, Q, B, hQ, hB⟩

private theorem split_threshold (h : H1) {n m : ℕ} (e : Fin (m + m) ≃ Fin n)
    (hm : 0 < m) (P : MvPolynomial (Fin n) (ZMod 3))
    (hP : ∀ x : Fin n → ZMod 3, MvPolynomial.eval x P =
      ∑ i : Fin m, x (e (Fin.castAdd m i)) * x (e (Fin.natAdd m i)))
    {δ : ℝ} (hδ : 0 < δ)
    (hr : ¬HasRankAtMost P 2 (2 * ⌈1 + Real.log (max 1 δ⁻¹) / Real.log 3⌉₊)) :
    IsEquidistributed P δ := by
  have hn : m + m = n := by simpa using Fintype.card_congr e
  have hnrank : HasRankAtMost P 2 n := by
    refine ⟨n, le_rfl, MvPolynomial.X, fun x => MvPolynomial.eval x P, ?_, ?_⟩
    · intro i
      rw [MvPolynomial.totalDegree_X]
      decide
    · intro x
      simp
  have hlarge : 2 * ⌈1 + Real.log (max 1 δ⁻¹) / Real.log 3⌉₊ < n := by
    apply lt_of_not_ge
    intro hs
    exact hr (rank_mono hs hnrank)
  have hceil : ⌈1 + Real.log (max 1 δ⁻¹) / Real.log 3⌉₊ ≤ m := by omega
  have hreal : 1 + Real.log (max 1 δ⁻¹) / Real.log 3 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM : 0 < max (1 : ℝ) δ⁻¹ := zero_lt_one.trans_le (le_max_left _ _)
  have hlog : Real.log (3 * max 1 δ⁻¹) ≤ (m : ℝ) * Real.log 3 := by
    rw [Real.log_mul (by norm_num) hM.ne']
    have hdiv : Real.log (max 1 δ⁻¹) / Real.log 3 ≤ (m : ℝ) - 1 := by linarith
    have hmul := (div_le_iff₀ hl).mp hdiv
    linarith
  have hpow : 3 * max (1 : ℝ) δ⁻¹ ≤ (3 : ℝ) ^ m :=
    (Real.le_pow_iff_log_le (mul_pos (by norm_num) hM) (by norm_num)).mpr hlog
  have herr : (2 : ℝ) ≤ δ * (3 : ℝ) ^ m := by
    have hdiv : (3 : ℝ) / δ ≤ (3 : ℝ) ^ m := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hpow
    exact (by norm_num : (2 : ℝ) ≤ 3).trans (by
      simpa only [mul_comm] using (div_le_iff₀ hδ).mp hdiv)
  intro c
  change |((Finset.univ.filter (fun x => MvPolynomial.eval x P = c)).card : ℝ) -
    (3 : ℝ) ^ (n - 1)| ≤ δ * (3 : ℝ) ^ (n - 1)
  simp only [hP]
  rw [h n m e hm c, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (m - 1))]
  have hc : |(if c = 0 then (2 : ℝ) else -1)| ≤ 2 := by split <;> norm_num
  have hexp : n - 1 = m + (m - 1) := by omega
  calc
    _ ≤ 2 * (3 : ℝ) ^ (m - 1) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (δ * (3 : ℝ) ^ m) * (3 : ℝ) ^ (m - 1) :=
      mul_le_mul_of_nonneg_right herr (by positivity)
    _ = δ * (3 : ℝ) ^ (n - 1) := by rw [hexp, pow_add, mul_assoc]

private theorem split_threshold_bound (δ : ℝ) :
    ((2 * ⌈1 + Real.log (max 1 δ⁻¹) / Real.log 3⌉₊ : ℕ) : ℝ) ≤
      (4 + 2 / Real.log 3) * (1 + Real.log (max 1 δ⁻¹)) := by
  let a := Real.log (max 1 δ⁻¹)
  have ha : 0 ≤ a := Real.log_nonneg (le_max_left _ _)
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 1 + a / Real.log 3 by positivity)
  push_cast
  change 2 * (⌈1 + a / Real.log 3⌉₊ : ℝ) ≤ (4 + 2 / Real.log 3) * (1 + a)
  calc
    _ ≤ 2 * (1 + a / Real.log 3 + 1) := by linarith
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      nlinarith [inv_nonneg.mpr hl.le]

theorem main : H1 → H2 → type_of% @OMA.S_mo_373935.main := by
  intro h1 h2 p d hp hd
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨R, hR, hquant⟩ := h2 p d hp hd
  let T : ℝ → ℕ := fun δ => 2 * ⌈1 + Real.log (max 1 δ⁻¹) / Real.log 3⌉₊
  refine ⟨fun δ => max (R δ) (T δ), ?_, ?_⟩
  · intro δ hδ n hn P hdeg hnot
    by_cases hs : p = 3 ∧ d = 2 ∧ ∃ (m : ℕ) (e : Fin (m + m) ≃ Fin n),
      0 < m ∧ ∀ x : Fin n → ZMod p, MvPolynomial.eval x P =
        ∑ i : Fin m, x (e (Fin.castAdd m i)) * x (e (Fin.natAdd m i))
    · rcases hs with ⟨rfl, rfl, m, e, hm, he⟩
      exact split_threshold h1 e hm P he hδ
        (fun hr => hnot (rank_mono (le_max_right (R δ) (T δ)) hr))
    · exact hR δ hδ n hn P hdeg hs
        (fun hr => hnot (rank_mono (le_max_left (R δ) (T δ)) hr))
  · intro hdp
    obtain ⟨C, e, hC, hb⟩ := hquant hdp
    let K : ℝ := 4 + 2 / Real.log 3
    have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨C + K, max e 1, add_pos hC hK, ?_⟩
    intro δ hδ
    let z : ℝ := 1 + Real.log (max 1 δ⁻¹)
    have hz : 1 ≤ z := by
      dsimp [z]
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) δ⁻¹)]
    change ((max (R δ) (T δ) : ℕ) : ℝ) ≤ (C + K) * z ^ max e 1
    rw [Nat.cast_max]
    apply max_le
    · calc
        (R δ : ℝ) ≤ C * z ^ e := hb δ hδ
        _ ≤ C * z ^ max e 1 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (le_max_left _ _)) hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) (by positivity)
    · calc
        (T δ : ℝ) ≤ K * z := split_threshold_bound δ
        _ ≤ K * z ^ max e 1 := by
          have hh := pow_le_pow_right₀ hz (le_max_right e 1)
          rw [pow_one] at hh
          exact mul_le_mul_of_nonneg_left hh hK.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)

end OMA.R_mo_373935_R1
