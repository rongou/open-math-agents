import OMAStatements.S_mo_424659
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ hγS hγp hpa hγq hqm r hr0 hrs F D
  have hn : (2 : ℝ) < N := by exact_mod_cast hN
  have hn2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have ha : a = (N : ℝ) / ((N : ℝ) - 2) := by
    simp only [a, S]; field_simp
  have ha1 : 1 < a := by
    rw [ha, lt_div_iff₀ hn2]; linarith
  have ha0 : 0 < a := by linarith
  have hqS : q < S := lt_of_lt_of_le hqm (min_le_right _ _)
  have hq2 : 2 < q := by linarith
  have hSa : S = 2 * a := by simp only [a]; ring
  have hF : 0 < F := by
    simp only [F]; apply div_pos; nlinarith; linarith
  have hD : 0 < D := by
    simp only [D, F]
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    rw [hSa] at hqS ⊢
    nlinarith
  have hrk : ∀ k, r k = F + D * a ^ k := by
    intro k
    induction k with
    | zero => simp [hr0, D]
    | succ k ih =>
      have : a - 1 ≠ 0 := by linarith
      rw [hrs, ih]; simp only [D, F]; field_simp; ring
  have hsum : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have : a - 1 ≠ 0 := by linarith
      field_simp; ring
  refine ⟨hD, hsum, ?_, ?_⟩
  · have hx : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha1)
    have hlim : Tendsto (fun k : ℕ => a * (1 - (a⁻¹) ^ k) / ((a - 1) * (F * (a⁻¹) ^ k + D)))
        atTop (𝓝 (a * (1 - 0) / ((a - 1) * (F * 0 + D)))) := by
      apply Tendsto.div
      · exact (tendsto_const_nhds.sub hx).const_mul a
      · exact ((hx.const_mul F).add tendsto_const_nhds).const_mul (a - 1)
      · have : a - 1 ≠ 0 := by linarith
        simp [this, hD.ne']
    simp only [sub_zero, mul_one, mul_zero, zero_add] at hlim
    refine hlim.congr fun k => ?_
    rw [hsum, hrk]
    have hak : 0 < a ^ k := pow_pos ha0 k
    have : a - 1 ≠ 0 := by linarith
    have hr : F + D * a ^ k ≠ 0 := by positivity
    rw [inv_pow]
    field_simp
  · have hx : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha1)
    have hlim : Tendsto (fun k : ℕ => S / (F * (a⁻¹) ^ k + D))
        atTop (𝓝 (S / (F * 0 + D))) := by
      apply Tendsto.div tendsto_const_nhds
      · exact ((hx.const_mul F).add tendsto_const_nhds)
      · simp [hD.ne']
    simp only [mul_zero, zero_add] at hlim
    refine hlim.congr fun k => ?_
    rw [hr0, hrk k]
    have hak : 0 < a ^ k := pow_pos ha0 k
    have hr : F + D * a ^ k ≠ 0 := by positivity
    rw [inv_pow]
    field_simp

