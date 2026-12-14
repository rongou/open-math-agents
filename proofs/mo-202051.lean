import OMAStatements.S_mo_202051

open OMA.S_mo_202051

theorem OMA.solution : type_of% @OMA.S_mo_202051.main := by
  intro X Y Z P _ _ _ _ _ _ _ _ n k hk hkn piPull inc j p dx dy dz push E u C h1 h2 h3 h4 h5 h6 h7 D q
  have key : ∀ a, push (u ^ a) = coeff k C a := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      rw [coeff]
      by_cases ha : a < k
      · rw [dif_pos ha, h6 a ha]
      · rw [dif_neg ha]
        have hs : u ^ a = u ^ (a - k) * u ^ k := by
          rw [← pow_add]
          congr 1
          omega
        rw [hs, h7, mul_neg, Finset.mul_sum, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi := i.isLt
        rw [show u ^ (a - k) * (p (C i) * u ^ i.val) = p (C i) * u ^ (a - k + i.val) by
          rw [pow_add]; ring, h5, ih _ (by omega)]
  have term : ∀ a, dy ((q • E) ^ (a + 1) * (piPull D) ^ (n - (a + 1)) * (n.choose (a + 1) : Y))
      = (n.choose (a + 1) : ℚ) * q ^ (a + 1) * (-1) ^ a
        * dz ((inc D) ^ (n - (a + 1)) * coeff k C a) := by
    intro a
    have e : (q • E) ^ (a + 1) * (piPull D) ^ (n - (a + 1)) * (n.choose (a + 1) : Y)
        = ((n.choose (a + 1) : ℚ) * q ^ (a + 1)) • (((piPull D) ^ (n - (a + 1)) * E ^ a) * E) := by
      simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]
      ring
    rw [e, map_smul, smul_eq_mul, h4, map_mul, map_pow, map_pow, h2, h3, neg_pow,
      show ((-1 : P)) ^ a = p ((-1) ^ a) by simp,
      ← map_pow, ← mul_assoc, ← map_mul, h5, key]
    have e2 : (inc D) ^ (n - (a + 1)) * (-1) ^ a * coeff k C a
        = ((-1 : ℚ) ^ a) • ((inc D) ^ (n - (a + 1)) * coeff k C a) := by
      rw [Algebra.smul_def]
      simp only [map_pow, map_neg, map_one]
      ring
    rw [e2, map_smul, smul_eq_mul]
    ring
  rw [add_comm, add_pow, Finset.sum_range_succ', map_add, map_sum, add_comm]
  congr 1
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [← map_pow, h1]
  · exact Finset.sum_congr rfl (fun a _ => term a)
