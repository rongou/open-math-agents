import OMAStatements.S_oeis_a287614

/-!
# A287614: factorization restricts the exponent

This shortens @agchua's existing proof using the same elementary factorization
argument. For odd exponents use a proper divisor of y; for even exponents
remove the power of two and use the odd-factor sum-of-powers identity.
The strict growth lemma replaces the original two quantitative growth lemmas.
No new mathematical result is claimed.
-/

namespace OMA.A287614Short

lemma gap_strictMono (x : ℕ) (hx : 1 ≤ x) :
    StrictMono (fun n : ℕ => (1+x)^n-x^n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := Nat.pow_le_pow_left (by omega : x ≤ 1+x) n
  have hm := Nat.mul_le_mul_right x h
  have hp : 0 < x^n := pow_pos (by omega) n
  rw [pow_succ,pow_succ,mul_add,mul_one]
  omega

end OMA.A287614Short

open OMA.S_oeis_a287614 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287614.main := by
  intro x y p hx hf hp hodd
  have hy0 : y ≠ 0 := by
    intro hy
    subst y
    norm_num [f] at hf
    have : p=2 := by exact_mod_cast hf.symm
    subst p
    norm_num at hodd
  have hy1 : y ≠ 1 := by
    intro hy
    subst y
    have : p=1 := by simpa [f] using hf.symm
    exact hp.ne_one this
  rcases Nat.even_or_odd y with hy | hy
  · right
    rw [f,Even.neg_pow hy] at hf
    have hn : (1+x)^y+x^y=p := by exact_mod_cast hf
    obtain ⟨k,m,hm,hym⟩ := Nat.exists_eq_two_pow_mul_odd hy0
    by_cases hm1 : m=1
    · refine ⟨k,?_,by simpa [hm1] using hym⟩
      by_contra hk
      have : k=0 := by omega
      subst k
      simp_all
    · exfalso
      have hm3 : 3 ≤ m := by obtain ⟨j,hj⟩ := hm; omega
      have hv : 0 < 2^k := pow_pos (by decide) k
      have hvy : 2^k < y := by nlinarith [hym]
      have hd : (1+x)^(2^k)+x^(2^k) ∣ p := by
        rw [← hn,hym,pow_mul,pow_mul]
        exact Odd.nat_add_dvd_pow_add_pow _ _ hm
      have ha := Nat.pow_lt_pow_right (by omega : 1<1+x) hvy
      have hb := Nat.pow_le_pow_right hx hvy.le
      have hc : 0 < x^(2^k) := pow_pos (by omega) _
      have he : 0 < (1+x)^(2^k) := pow_pos (by omega) _
      rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  · left
    refine ⟨?_,hy⟩
    rw [f,Odd.neg_pow hy] at hf
    have hn : (1+x)^y-x^y=p := by
      have hz : (((1+x)^y:ℕ):ℤ)=((p+x^y:ℕ):ℤ) := by push_cast; linarith
      have hh : (1+x)^y=p+x^y := by exact_mod_cast hz
      omega
    by_contra hnp
    obtain ⟨u,hu,hu2,huy⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2≤y) hnp
    have hd := Nat.pow_sub_pow_dvd_pow_sub_pow (1+x) x hu
    rw [hn] at hd
    have hs := OMA.A287614Short.gap_strictMono x hx
    have hlo := hs (show 1<u by omega)
    have hhi := hs huy
    simp only [pow_one] at hlo
    dsimp at hhi
    rw [hn] at hhi
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
