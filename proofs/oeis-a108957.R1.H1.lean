import OMAReductions.R_oeis_a108957_R1
import Mathlib

-- Step oeis-a108957.R1.H1: hypothesis H1 of reduction oeis-a108957.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a108957



namespace OMA.AuxStep

open Finset Nat ArithmeticFunction

private lemma geom_bound (P p a : ℕ) (hp : P + 1 ≤ p) :
    P * (∑ i ∈ range (a + 1), p ^ i) ≤ (P + 1) * p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [sum_range_succ, mul_add]
      have h1 : (P + 1) * p ^ a ≤ p ^ (a + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hp
      have h2 := ih.trans h1
      rw [Nat.add_mul, one_mul]
      omega

private lemma rough_sigma (P m : ℕ) (hP : 255 ≤ P) (hm : 0 < m)
    (hmB : m ≤ 3 * 4 ^ P) (hrough : ∀ p, Nat.Prime p → p ∣ m → P < p) :
    3 * ArithmeticFunction.sigma 1 m < 4 * m := by
  let r := m.primeFactors.card
  have hr : 4 * r < P + 1 := by
    have hprod : (P + 1) ^ r ≤ ∏ p ∈ m.primeFactors, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
        hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    have hbound := (hprod.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))).trans hmB
    by_contra! hh
    have hh1 : 4 ^ (P + 1) ≤ 4 ^ (4 * r) := Nat.pow_le_pow_right (by decide) hh
    have hh2 : 4 ^ (4 * r) ≤ (P + 1) ^ r := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hh3 := hh1.trans (hh2.trans hbound)
    rw [pow_succ] at hh3
    have := Nat.pow_pos (by decide : 0 < 4) (n := P)
    omega
  have hmult : P ^ r * ArithmeticFunction.sigma 1 m ≤ (P + 1) ^ r * m := by
    have h := Finset.prod_le_prod (s := m.primeFactors)
      (f := fun p => P * (∑ i ∈ range (m.factorization p + 1), p ^ i))
      (g := fun p => (P + 1) * p ^ m.factorization p)
      (fun _ _ => Nat.zero_le _) (fun p hp =>
        geom_bound P p _ (hrough p (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← Nat.prod_primeFactors_pow_factorization hm.ne'] at h
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne']
    simpa only [Nat.mul_one] using h
  have hpow : 3 * (P + 1) ^ r < 4 * P ^ r := by
    have hpos : (0 : ℚ) < (P : ℚ) + 1 := by positivity
    have hrq : 4 * (r : ℚ) < (P : ℚ) + 1 := by exact_mod_cast hr
    have hnn : (0 : ℚ) ≤ P := by positivity
    have hb := one_add_mul_le_pow (a := -(1 / ((P : ℚ) + 1))) (by
      have ht : (1 : ℚ) / ((P : ℚ) + 1) ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
      linarith) r
    have he : 1 + -(1 / ((P : ℚ) + 1)) = (P : ℚ) / ((P : ℚ) + 1) := by
      field_simp
      ring
    have hlt : (3 / 4 : ℚ) < 1 + (r : ℚ) * -(1 / ((P : ℚ) + 1)) := by
      have hrr : (r : ℚ) / ((P : ℚ) + 1) < 1 / 4 := (div_lt_iff₀ hpos).2 (by linarith)
      rw [mul_neg, mul_one_div]
      linarith
    have haa := hlt.trans_le hb
    rw [he, div_pow] at haa
    have haa' := (lt_div_iff₀ (pow_pos hpos r)).1 haa
    have hbq : 3 * ((P : ℚ) + 1) ^ r < 4 * (P : ℚ) ^ r := by linarith
    exact_mod_cast hbq
  have h3 := Nat.mul_le_mul_left 3 hmult
  have h4 := Nat.mul_lt_mul_of_pos_right hpow hm
  have hfinal : P ^ r * (3 * ArithmeticFunction.sigma 1 m) < P ^ r * (4 * m) := by
    calc
      P ^ r * (3 * ArithmeticFunction.sigma 1 m) = 3 * (P ^ r * ArithmeticFunction.sigma 1 m) := by ring
      _ ≤ 3 * ((P + 1) ^ r * m) := h3
      _ = (3 * (P + 1) ^ r) * m := by ring
      _ < (4 * P ^ r) * m := h4
      _ = P ^ r * (4 * m) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfinal

private lemma exists_term (B : ℕ) :
    ∃ n ∈ OMA.S_oeis_a108957.a108957Set, B < n := by
  let P := 2 * B + 256
  have hP : 255 ≤ P := by dsimp [P]; omega
  let Q := primorial P / 2
  have htw : 2 ∣ primorial P := Nat.prime_two.dvd_primorial_iff.2 (by omega)
  have hQ : 2 * Q = primorial P := Nat.mul_div_cancel' htw
  have hQpos : 0 < Q := by
    have := primorial_pos P
    omega
  have hQodd : Q % 2 = 1 := by
    have hnot := (Nat.squarefree_iff_prime_squarefree.1 (squarefree_primorial P)) 2 Nat.prime_two
    by_contra! hh
    have hd : 2 ∣ Q := Nat.dvd_of_mod_eq_zero (by omega)
    exact hnot (hQ ▸ Nat.mul_dvd_mul_left 2 hd)
  let n := if Q % 4 = 3 then Q else 3 * Q
  have hnmod : n % 4 = 3 := by
    dsimp [n]
    split
    · assumption
    · rw [Nat.mul_mod]
      omega
  have hnQ : Q ∣ n := by
    dsimp [n]
    split <;> simp
  have hnlo : Q ≤ n := by dsimp [n]; split <;> omega
  have hnhi : n ≤ 3 * 4 ^ P := by
    have hh := primorial_le_four_pow P
    dsimp [n]
    split <;> omega
  have hnb : B < n := by
    have hh : P ≤ primorial P := le_primorial_self
    have hPeq : P = 2 * B + 256 := rfl
    omega
  have hn2 : 2 ≤ n := by
    have hh : P ≤ primorial P := le_primorial_self
    omega
  have hndvd : ∀ p, Nat.Prime p → p ≠ 2 → p ≤ P → p ∣ n := by
    intro p hp hp2 hpP
    have hd : p ∣ primorial P := hp.dvd_primorial_iff.2 hpP
    rw [← hQ] at hd
    rcases hp.dvd_mul.1 hd with h | h
    · exact False.elim (hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))
    · exact h.trans hnQ
  refine ⟨n, ⟨hn2, ?_⟩, hnb⟩
  intro k hk
  change ArithmeticFunction.sigma 1 (n - 2 ^ k) < 2 * (n - 2 ^ k)
  have hoddrough : ∀ p, Nat.Prime p → p ≠ 2 → p ∣ n - 2 ^ k → P < p := by
    intro p hp hp2 hd
    by_contra! hle
    have hpn := hndvd p hp hp2 hle
    have hpow := (Nat.dvd_sub_iff_right hk.le hpn).1 hd
    have h2 := hp.dvd_of_dvd_pow hpow
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one)
  cases k with
  | zero =>
      simp only [pow_zero] at hk hoddrough ⊢
      let u := (n - 1) / 2
      have hu : n - 1 = 2 * u := by dsimp [u]; omega
      have huodd : Odd u := Nat.odd_iff.2 (by dsimp [u]; omega)
      have hurough : ∀ p, Nat.Prime p → p ∣ u → P < p := by
        intro p hp hd
        have hp2 : p ≠ 2 := by
          rintro rfl
          have h := Nat.mod_eq_zero_of_dvd hd
          have hh := Nat.odd_iff.1 huodd
          omega
        exact hoddrough p hp hp2 (hu ▸ dvd_mul_of_dvd_right hd 2)
      have hs := rough_sigma P u hP (by omega) (by omega) hurough
      rw [hu, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.2 huodd)]
      have hsig : ArithmeticFunction.sigma 1 2 = 3 := by decide
      rw [hsig]
      omega
  | succ k =>
      have ht : 2 ∣ 2 ^ (k + 1) := by rw [_root_.pow_succ']; exact dvd_mul_right _ _
      have hmod := Nat.mod_eq_zero_of_dvd ht
      have hm : 0 < n - 2 ^ (k + 1) := by omega
      have hrough : ∀ p, Nat.Prime p → p ∣ n - 2 ^ (k + 1) → P < p := by
        intro p hp hd
        have hp2 : p ≠ 2 := by
          rintro rfl
          have hh := Nat.mod_eq_zero_of_dvd hd
          omega
        exact hoddrough p hp hp2 hd
      have hs := rough_sigma P (n - 2 ^ (k + 1)) hP hm ((Nat.sub_le _ _).trans hnhi) hrough
      omega

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a108957_R1.H1 := by
  unfold OMA.R_oeis_a108957_R1.H1
  exact Set.infinite_of_forall_exists_gt OMA.AuxStep.exists_term
