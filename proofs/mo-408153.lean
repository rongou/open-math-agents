import OMAStatements.S_mo_408153

open OMA.S_mo_408153

namespace OMA.P_mo_408153

lemma sq_step (x : ℤ) (k : ℕ) (h : (2:ℤ) ^ (k + 1) ∣ x - 1) : (2:ℤ) ^ (k + 2) ∣ x ^ 2 - 1 := by
  have h1 : (2:ℤ) ∣ x - 1 := dvd_trans (dvd_pow_self 2 (by omega)) h
  have h2 : (2:ℤ) ∣ x + 1 := by
    have := dvd_add h1 (dvd_refl (2:ℤ))
    rwa [show x - 1 + 2 = x + 1 by ring] at this
  have e1 : (2:ℤ) ^ (k + 2) = 2 ^ (k + 1) * 2 := by ring
  have e2 : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  rw [e1, e2]
  exact mul_dvd_mul h h2

lemma two_case (x : ℤ) (s : ℕ) (h : (8:ℤ) ∣ x - 1) : (2:ℤ) ^ (s + 3) ∣ x ^ (2 ^ s) - 1 := by
  induction s with
  | zero => norm_num; exact h
  | succ s ih =>
    have := sq_step (x ^ (2 ^ s)) (s + 2) ih
    rw [show s + 1 + 3 = s + 2 + 2 by omega, show 2 ^ (s + 1) = 2 ^ s * 2 from pow_succ 2 s,
      pow_mul]
    exact this

lemma part1 (p r : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) ^ (if p = 2 ∧ 0 < r then r + 2 else r + 1) ∣ a ^ ((p - 1) * p ^ r) - 1 := by
  by_cases h : p = 2 ∧ 0 < r
  · rw [if_pos h]
    obtain ⟨rfl, hr⟩ := h
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hodd : Odd a := by
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]; exact_mod_cast ha
    have h8 := Int.eight_dvd_sq_sub_one_of_odd hodd
    have := two_case (a ^ 2) s h8
    have e1 : (2 - 1) * 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; omega
    have e2 : s + 1 + 2 = s + 3 := by omega
    rw [e1, pow_mul, e2]
    exact_mod_cast this
  · rw [if_neg h]
    have := Fact.mk hp
    have hz : ((a : ℤ) : ZMod p) ≠ 0 := by
      intro h0; exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
    have hf := ZMod.pow_card_sub_one_eq_one hz
    have hd : (p : ℤ) ∣ a ^ (p - 1) - 1 := by
      have : ((1 : ℤ) : ZMod p) = ((a ^ (p - 1) : ℤ) : ZMod p) := by push_cast; rw [hf]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this
    have := dvd_sub_pow_of_dvd_sub (p := p) (a := a ^ (p - 1)) (b := (1:ℤ)) hd r
    rw [one_pow, ← pow_mul] at this
    exact_mod_cast this

lemma finish (p N e : ℕ) (hp : p.Prime) (hN : 0 < N) (a0 : ℤ) (ha0 : ¬ (p : ℤ) ∣ a0)
    (h1 : (p : ℤ) ^ e ∣ a0 ^ N - 1) (h2 : ¬ (p : ℤ) ^ (e + 1) ∣ a0 ^ N - 1) (d : ℤ)
    (hd : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → d ∣ a ^ N - 1) : d ∣ (p : ℤ) ^ e := by
  obtain ⟨u, hu⟩ := h1
  have hpu : ¬ (p : ℤ) ∣ u := by
    rintro ⟨v, rfl⟩
    exact h2 ⟨v, by rw [hu]; ring⟩
  obtain ⟨k, hk⟩ := hd u hpu
  have hc : IsCoprime d u := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    refine ⟨-k, u ^ M, ?_⟩
    linear_combination hk
  have hdu : d ∣ (p : ℤ) ^ e * u := hu ▸ hd a0 ha0
  exact hc.dvd_of_dvd_mul_right hdu

end OMA.P_mo_408153

theorem OMA.solution : type_of% @OMA.S_mo_408153.main := by
  intro p r hp e he
  have hN : 0 < (p - 1) * p ^ r := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  refine ⟨fun a ha => he ▸ OMA.P_mo_408153.part1 p r hp a ha, fun d hd => ?_⟩
  by_cases h2 : p = 2
  · subst h2
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have he1 : e = 1 := by simp at he; exact he
      subst he1
      exact OMA.P_mo_408153.finish 2 _ 1 Nat.prime_two hN 3 (by norm_num) (by norm_num)
        (by norm_num) d hd
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [if_pos ⟨rfl, by omega⟩] at he
      subst he
      apply OMA.P_mo_408153.finish 2 _ _ Nat.prime_two hN 5 (by norm_num) ?_ ?_ d hd
      · have := OMA.P_mo_408153.part1 2 (s + 1) Nat.prime_two 5 (by norm_num)
        rw [if_pos ⟨rfl, by omega⟩] at this
        exact this
      · intro hdiv
        have h0 : ((1 : ℤ) : ZMod (2 ^ (s + 2 + 2))) = ((5 ^ ((2 - 1) * 2 ^ (s + 1)) : ℤ) : ZMod (2 ^ (s + 2 + 2))) := by
          apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
          rw [show s + 2 + 2 = s + 1 + 2 + 1 by omega]
          exact_mod_cast hdiv
        push_cast at h0
        have h3 := orderOf_dvd_of_pow_eq_one h0.symm
        rw [ZMod.orderOf_five (s + 2)] at h3
        have h4 : 2 ^ (s + 2) ∣ 2 ^ (s + 1) := by simpa using h3
        have := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4
        omega
  · rw [if_neg (fun h => h2 h.1)] at he
    subst he
    have := Fact.mk hp
    have ha0 : ¬ (p : ℤ) ∣ 1 + p := by
      intro h
      have h1 : (p : ℤ) ∣ 1 := (dvd_add_left (dvd_refl _)).mp h
      have h1' : p ∣ 1 := by exact_mod_cast h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1')
    apply OMA.P_mo_408153.finish p _ _ hp hN (1 + p) ha0 ?_ ?_ d hd
    · have := OMA.P_mo_408153.part1 p r hp (1 + p) ha0
      rw [if_neg (fun h => h2 h.1)] at this
      exact this
    · intro hdiv
      have h0 : ((1 : ℤ) : ZMod (p ^ (r + 1 + 1))) = (((1 + p) ^ ((p - 1) * p ^ r) : ℤ) : ZMod (p ^ (r + 1 + 1))) := by
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        exact_mod_cast hdiv
      push_cast at h0
      have h3 := orderOf_dvd_of_pow_eq_one h0.symm
      rw [ZMod.orderOf_one_add_prime hp h2 (r + 1), pow_succ'] at h3
      have h4 : p * p ^ r ∣ (p - 1) * p ^ r := h3
      have h5 := Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos r) h4
      have h6 := Nat.le_of_dvd (by have := hp.two_le; omega) h5
      have := hp.two_le
      omega
