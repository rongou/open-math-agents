import FormalConjectures.ErdosProblems.«282»

/-! The numerator descent and step bound follow the merged proof. The eligible denominator set is a closed upper interval, so its infimum is the ceiling directly. -/

open Erdos282 Filter

lemma r0 {A x} (h : x ≤ 0) (t) : greedyUnitFractionRem A x t = 0 := by
  cases t <;> simp [greedyUnitFractionRem, h]

lemma m0 (p : ℕ) : ∀ (q : ℕ) (A : Set ℕ) (x : ℚ), x = p / q → x < 1 → (∀ m ∉ A, (m : ℚ) < 1 / x) →
    ∀ t, p ≤ t → greedyUnitFractionRem A x t = 0 := by
  induction p using Nat.strong_induction_on with | _ p u => ?_
  intro q A x e h1 v t w
  rcases le_or_gt x 0 with o | o
  · exact r0 o t
  obtain ⟨y, z⟩ := (div_pos_iff.mp (e ▸ o)).resolve_right (by norm_cast; simp)
  have d := Nat.le_ceil (1 / x)
  have j : {n : ℕ | n ∈ A ∧ 1/x ≤ n} = Set.Ici ⌈1/x⌉₊ := by
    ext m
    simp [Nat.ceil_le]
    grind
  have g := Nat.ceil_lt_add_one (one_div_pos.2 o).le
  have l : (0 : ℚ) < ⌈1 / x⌉₊ := (one_div_pos.2 o).trans_le d
  generalize ⌈1 / x⌉₊ = N at *
  rw [e, one_div_div, div_le_iff₀ y] at d
  rw [e, one_div_div, div_add_one y.ne', lt_div_iff₀ y] at g
  have a : q ≤ N * p := by exact_mod_cast d
  have b : N * p < q + p := by exact_mod_cast g
  rcases t with _ | t
  · simp_all
  rw [greedyUnitFractionRem, if_neg o.not_ge, j, csInf_Ici]
  have f : (p : ℚ) < q := (div_lt_one z).1 (e ▸ h1)
  have r : x - 1 / N = ((N * p - q : ℕ) : ℚ) / ((q * N : ℕ) : ℚ) := by
    rw [e, Nat.cast_sub a]; push_cast; field_simp
  rcases le_or_gt (x - 1 / N) 0 with h | h
  · exact r0 h t
  have := one_div_pos.2 l
  refine u _ (by omega) _ _ _ r (by linarith) ?_ t (by omega)
  intro m n
  by_cases s : m ∈ A
  · obtain rfl : m = N := by by_contra k; exact n ⟨s, k⟩
    rw [lt_div_iff₀ h, e]
    field_simp
    nlinarith
  · exact (v m s).trans (one_div_lt_one_div_of_lt h (by linarith))

theorem OMA.solution : type_of% @Erdos282.erdos_282.variants.fibonacci := by
  intro x c
  obtain ⟨p, y⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 c.1).le
  refine eventually_atTop.2 ⟨p, fun t w => m0 p x.den _ x ?_ c.2 (by simp) t w⟩
  simpa [y] using (Rat.num_div_den x).symm
