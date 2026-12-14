import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2
import Mathlib.NumberTheory.Fermat

private lemma odd_factor_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r ∈ n.primeFactors, r % 3 = 2 ∧ Odd (n.factorization r) := by
  by_contra! h
  have hprod := Nat.prod_primeFactors_pow_factorization (n := n) (by omega)
  apply_fun (fun x : ℕ => (x : ZMod 3)) at hprod
  simp only [Nat.cast_prod, Nat.cast_pow] at hprod
  have hone : (n : ZMod 3) = 1 := by
    rw [hprod]
    apply Finset.prod_eq_one
    intro r hr
    have hne : r % 3 ≠ 0 := by
      intro hz
      have := (Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_primeFactors hr)
      omega
    by_cases h1 : r % 3 = 1
    · have he : (r : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' r 1 3).2 h1
      simp [he]
    · have h2 : r % 3 = 2 := by omega
      have he : (r : ZMod 3) = -1 :=
        ((ZMod.natCast_eq_natCast_iff' r 2 3).2 h2).trans (by decide)
      rw [he]
      exact (Nat.not_odd_iff_even.mp (h r hr h2)).neg_one_pow
  have := (ZMod.natCast_eq_natCast_iff' n 1 3).1 hone
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2.H1 := by
  intro a ha h4
  have hn : (1 + 2 ^ a) % 3 = 2 := by
    obtain ⟨m, hm⟩ := h4
    rw [hm, pow_mul]
    have h := (show 2 ^ 4 ≡ 1 [MOD 3] by decide).pow m
    simpa [Nat.ModEq, Nat.add_mod, one_pow] using h.add_left 1
  obtain ⟨r, hr, h3, ho⟩ := odd_factor_mod_three hn
  refine ⟨r, hr, h3, ho, ?_⟩
  have hd := Nat.dvd_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [hk, pow_succ] at hd
    omega
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 a ∣ a)
  have hdiv : r ∣ (2 ^ m) ^ (2 ^ padicValNat 2 a) + 1 := by
    rwa [← pow_mul, mul_comm m, ← hm, add_comm]
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (Nat.prime_of_mem_primeFactors hr) hr2 hdiv
  exact ⟨k, by rw [hk, Nat.add_sub_cancel, mul_comm]⟩
