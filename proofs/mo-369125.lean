import OMAStatements.S_mo_369125

open OMA.S_mo_369125

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_369125.main := by
  intro m x hx a ha
  obtain ⟨i0, hi0⟩ := hx
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact i0.elim0)
    exact_mod_cast this
  set r : ℝ := (∑ i, (1 - a * x i ^ 2) ^ 2) / m with hr
  have hE : ∀ n, expectedF m x a n = r ^ n := by
    intro n
    unfold expectedF
    rw [hr, div_pow, Fintype.sum_pow]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_pow]
  have hfun : expectedF m x a = fun n => r ^ n := funext hE
  have hr0 : 0 ≤ r := by
    rw [hr]; positivity
  set S2 : ℝ := ∑ i, x i ^ 2 with hS2
  set S4 : ℝ := ∑ i, x i ^ 4 with hS4
  have hS4pos : 0 < S4 := by
    rw [hS4]
    apply Finset.sum_pos' (fun i _ => by positivity)
    exact ⟨i0, Finset.mem_univ _, Even.pow_pos (by decide) hi0⟩
  have hsum : ∑ i, (1 - a * x i ^ 2) ^ 2 = (m : ℝ) + (a ^ 2 * S4 - 2 * a * S2) := by
    have h1 : ∑ i : Fin m, (1 : ℝ) = m := by simp
    rw [← h1, hS2, hS4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hmom : 2 * moment m x 2 / moment m x 4 = 2 * S2 / S4 := by
    unfold moment
    rw [hS2, hS4]
    field_simp
  have key : r ≤ 1 ↔ a ≤ 2 * moment m x 2 / moment m x 4 := by
    rw [hmom, le_div_iff₀ hS4pos, hr, div_le_one hmpos, hsum]
    constructor
    · intro h
      have : a * (a * S4 - 2 * S2) ≤ 0 := by nlinarith
      nlinarith [(mul_nonpos_iff.mp this)]
    · intro h
      nlinarith
  rw [← key, hfun]
  constructor
  · rintro ⟨L, hL⟩
    by_contra h
    push Not at h
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt h) L hL
  · intro h
    rcases h.lt_or_eq with h | h
    · exact ⟨0, tendsto_pow_atTop_nhds_zero_of_lt_one hr0 h⟩
    · refine ⟨1, ?_⟩
      rw [h]
      simp
