import OMAStatements.S_mo_402357

open OMA.S_mo_402357

namespace OMA.P_mo_402357

lemma key (m n : ℕ) (hpair : ∀ d e : ℕ, d * e = n → (d + e) % m = 0)
    (hsq : ∀ d : ℕ, d * d ≠ n) :
    ((∑ d ∈ n.divisors, d : ℕ) : ZMod m) = 0 := by
  push_cast
  refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro a ha
    have hdvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' hdvd
    have h1 := hpair a (n / a) hmul
    have h2 : ((a + n / a : ℕ) : ZMod m) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h1)
    push_cast at h2
    exact h2
  · intro a ha _ heq
    have hdvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' hdvd
    rw [heq] at hmul
    exact hsq a hmul
  · intro a ha
    have hdvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have hn : n ≠ 0 := (Nat.mem_divisors.mp ha).2
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn⟩
  · intro a ha
    have hdvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have hn : n ≠ 0 := (Nat.mem_divisors.mp ha).2
    exact Nat.div_div_self hdvd hn

end OMA.P_mo_402357

theorem OMA.solution : type_of% @OMA.S_mo_402357.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k hp hperf
    have h := hperf.1
    rw [Nat.sum_properDivisors_prime_nsmul hp] at h
    have hlt : ∑ x ∈ Finset.range k, p ^ x < p ^ k :=
      Nat.geomSum_lt hp.two_le (fun x hx => Finset.mem_range.mp hx)
    omega
  · intro n hperf hmod
    have hn : 0 < n := hperf.2
    have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hperf
    have hm : n % 4 = 3 := hmod
    have hk := OMA.P_mo_402357.key 4 n ?_ ?_
    · rw [hs] at hk
      have h4 : (4 : ℕ) ∣ 2 * n := (ZMod.natCast_eq_zero_iff _ _).mp hk
      omega
    · intro d e hde
      subst hde
      have := Nat.mul_mod d e 4
      have h1 : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have h2 : e % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases hd : d % 4 <;> interval_cases he : e % 4 <;> omega
    · intro d hd
      subst hd
      have := Nat.mul_mod d d 4
      have h1 : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
      interval_cases hd : d % 4 <;> omega
  · intro n hperf hmod
    have hn : 0 < n := hperf.2
    have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hperf
    have hm : n % 3 = 2 := hmod
    have hk := OMA.P_mo_402357.key 3 n ?_ ?_
    · rw [hs] at hk
      have h4 : (3 : ℕ) ∣ 2 * n := (ZMod.natCast_eq_zero_iff _ _).mp hk
      omega
    · intro d e hde
      subst hde
      have := Nat.mul_mod d e 3
      have h1 : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h2 : e % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases hd : d % 3 <;> interval_cases he : e % 3 <;> omega
    · intro d hd
      subst hd
      have := Nat.mul_mod d d 3
      have h1 : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases hd : d % 3 <;> omega
