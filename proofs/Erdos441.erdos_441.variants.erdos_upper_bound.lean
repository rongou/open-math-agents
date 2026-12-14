import FormalConjectures.ErdosProblems.«441»

/-!
Shorter version of the merged proof (#546, #13914): the same argument (the elements up to sqrt N
inject into Icc 1 (sqrt N), and N / a is injective on the larger ones because lcm a b ≤ N),
with the real-number step done by Real.le_sqrt.
-/

open Nat Finset

lemma L (N a b : ℕ) (ha : 0 < a) (hab : a < b) (hl : a.lcm b ≤ N) : N / b < N / a := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  have key := Nat.mul_le_mul (le_of_dvd (by omega : 0 < c)
    (show a.gcd (a + c) ∣ c by rw [add_comm a c, gcd_add_self_right]; exact Nat.gcd_dvd_right a c)) hl
  rw [Nat.gcd_mul_lcm] at key
  refine (le_div_iff_mul_le ha).2 (Nat.le_of_mul_le_mul_right (?_ : _ * (a+c) ≤ N * _) (by omega))
  nlinarith [Nat.mul_le_mul_right a (div_mul_le_self N (a + c))]

theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.erdos_upper_bound := by
  refine ⟨0, fun N => ?_⟩
  have : Erdos441.g N ≤ 2 * sqrt N := csSup_le' fun _ ⟨A, hA, hl, e⟩ => e ▸ by
    rw [← card_filter_add_card_filter_not (fun a => a * a ≤ N)]
    have := (card_le_card fun a ha => mem_Icc.2 ⟨(mem_Icc.1 (hA (mem_filter.1 ha).1)).1,
      le_sqrt.2 (mem_filter.1 ha).2⟩).trans (card_Icc 1 (sqrt N)).le
    have anti : StrictAntiOn (N / ·) (A : Set ℕ) := fun a ha b hb hab =>
      L N a b (mem_Icc.1 (hA ha)).1 hab (hl a ha b hb)
    have : #(A.filter fun a => ¬ a * a ≤ N) ≤ #(Icc 1 (sqrt N)) := by
      refine card_le_card_of_injOn (N / ·) (fun a ha => ?_)
        (anti.injOn.mono (coe_subset.mpr (filter_subset _ _)))
      obtain ⟨ha, hs⟩ := mem_filter.mp ha
      obtain ⟨h0, hN⟩ := mem_Icc.mp (hA ha)
      have hlt : N / a < a := (div_lt_iff_lt_mul (by omega)).2 (lt_of_not_ge hs)
      exact mem_Icc.mpr ⟨div_pos hN (by omega), le_sqrt.2
        ((Nat.mul_le_mul_left _ hlt.le).trans (div_mul_le_self N a))⟩
    simp at *
    omega
  rw [add_zero, Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num]
  exact (show (Erdos441.g N : ℝ) ≤ 2 * sqrt N by exact_mod_cast this).trans
    (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num))
