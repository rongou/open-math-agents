import FormalConjectures.ErdosProblems.«291»

/-! At n = 2 * 3^(b+1), only 3^(b+1) and 2 * 3^(b+1) are multiples of 3^(b+1) up to n. -/

open Erdos291 Finset

theorem OMA.solution : type_of% @Erdos291.erdos_291.parts.ii := by
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  let q := 3 ^ (b + 1)
  have hq : 0 < q := by positivity
  have divL {k} (hk : k ∈ Icc 1 (2 * q)) : k ∣ L (2 * q) := dvd_lcm (f := id) hk
  obtain ⟨c, hc⟩ := divL (k := 2 * q) (by simp; omega)
  have hqL : q ∣ L (2 * q) := ⟨2 * c, by linarith⟩
  have h1 : L (2 * q) / q = 2 * c := by rw [hc, mul_right_comm, Nat.mul_div_cancel _ hq]
  have h2 : L (2 * q) / (2 * q) = c := by rw [hc, Nat.mul_div_cancel_left _ (by omega)]
  have ha : 3 ∣ a (2 * q) := by
    rw [a, ← sum_sdiff (show {q, 2 * q} ⊆ Icc 1 (2 * q) by simp [subset_iff]; omega),
      sum_pair (by omega), h1, h2]
    refine dvd_add (dvd_sum fun k hk => ?_) ⟨c, by ring⟩
    have hi := mem_sdiff.mp hk
    by_contra hbad
    obtain ⟨j, rfl⟩ :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hbad).pow_left (b + 1)).dvd_mul_right.mp
        (by rwa [Nat.mul_div_cancel' (divL hi.1)])
    have hj : j ≤ 2 := Nat.le_of_mul_le_mul_left (by have : q * j ≤ 2 * q := (mem_Icc.mp hi.1).2; linarith) hq
    interval_cases j <;> simp_all [q, mul_comm]
  refine ⟨2 * q, (by decide : 1 < 3).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _
    (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ h => by have := (mem_Icc.mp h).1; omega)))
    (Nat.dvd_gcd ha ((dvd_pow_self 3 (by omega)).trans hqL))), ?_⟩
  have : b + 1 < q := Nat.lt_pow_self (by decide)
  omega
