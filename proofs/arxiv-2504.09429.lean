import OMAStatements.S_arxiv_2504_09429

open OMA.S_arxiv_2504_09429
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09429.main := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  have pp := hp.pos
  have hd : ∀ n : ℕ, p ≤ 2 * n → n < p → p ∣ (2 * n).choose n := by
    intro n hn hnp
    exact hp.dvd_choose hnp (by omega) hn
  have hl : ∀ u v : ℕ, u < p →
      (2 * (u + p * v)).choose (u + p * v) ≡
        (2 * u).choose u * (2 * v).choose v [MOD p] := by
    intro u v hu
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := 2 * (u + p * v)) (k := u + p * v)
    have hmod : (u + p * v) % p = u := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    have hdiv : (u + p * v) / p = v := by
      rw [Nat.add_mul_div_left _ _ pp, Nat.div_eq_of_lt hu, zero_add]
    have he : 2 * (u + p * v) = 2 * u + p * (2 * v) := by ring
    rw [hmod, hdiv, he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ pp] at h
    rw [he]
    by_cases hc : 2 * u < p
    · rw [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, zero_add] at h
      exact h
    · have hc' : p ≤ 2 * u := by omega
      have hm : (2 * u) % p = 2 * u - p := by
        rw [Nat.mod_eq_sub_mod hc', Nat.mod_eq_of_lt (by omega)]
      have hz : (2 * u % p).choose u = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz, zero_mul] at h
      exact h.trans ((Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (hd u hc' hu) _)).symm)
  refine ⟨hl, ?_, hd, ?_⟩
  · intro u v hu
    simpa only [mul_pow] using (hl u v hu).pow 2
  · intro hp2
    have hcoeff : ∀ n : ℕ, (truncation p).coeff n =
        if n < p then (((2 * n).choose n : ℕ) : ZMod p) ^ 2 else 0 := by
      intro n
      simp only [truncation, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
        Finset.mem_range, Nat.cast_pow]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hcoeff]
      split_ifs with hnp
      · rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hd n (by omega) hnp)]
        simp
      · rfl
    · let n := (p - 1) / 2
      change (truncation p).coeff n ≠ 0
      rw [hcoeff, if_pos (show n < p by dsimp [n]; omega)]
      apply pow_ne_zero
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro h
      have hf : p ∣ (2 * n).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
      have := hp.dvd_factorial.mp hf
      dsimp [n] at this
      omega
