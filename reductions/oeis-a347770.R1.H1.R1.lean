import OMAReductions.R_oeis_a347770_R1

/-!
For a coprime mixed pair the exact power of two on the even side
has exponent one modulo four. The common divisor sum contains a
Mersenne factor, ruling out sums of coprime squares. A multiple of
five rules out exponents three modulo four by the norm form x²+2y².
-/

namespace OMA.R_oeis_a347770_R1_H1_R1
open OMA.S_oeis_a347770 OMA.R_oeis_a347770_R1 ArithmeticFunction

def H1 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → ¬ m.Coprime (s m) →
    (IsSquare (s m) ∨ ∃ q : ℕ, s m = 2 * q ^ 2) → s (s m) ≠ m

def H2 : Prop :=
  ∀ m t r : ℕ, Odd m → IsSquare m → Odd r → m.Coprime (s m) →
    s m = 2 ^ (4*t+1) * r^2 → s (s m) ≠ m

private lemma factor_three (N : ℕ) (h : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    by_cases h3 : p % 4 = 3
    · exact ⟨p,hp,hpn,h3⟩
    obtain ⟨b,rfl⟩ := hpn
    have hb0 : 0 < b := by
      by_contra! hh
      simp [show b = 0 by omega] at h
    have hb : b < p*b := by nlinarith [hp.two_le]
    rw [Nat.mul_mod] at h
    have h4 : b % 4 = 3 := by
      have hp4 := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases (p % 4) <;> omega
    obtain ⟨q,hq,hd,hq4⟩ := ih b hb h4
    exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hq4⟩

private lemma geometric (k : ℕ) :
    (∑ j ∈ Finset.range k, 2^j : ℕ) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma five (x y : ℕ) (h : 5 ∣ x^2 + 2*y^2) :
    5 ∣ x^2 ∧ 5 ∣ 2*y^2 := by
  have f : ∀ a b : ZMod 5, a^2 + 2*b^2 = 0 → a^2 = 0 ∧ 2*b^2 = 0 := by decide
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  exact f _ _ h

theorem main : H1 → H2 → OMA.R_oeis_a347770_R1.H1 := by
  intro shared residual m hm hs form hcycle
  by_cases hc : m.Coprime (s m)
  case neg => exact shared m hm hs hc form hcycle
  have he := s_even_of_odd_sq hm hs
  have hn : s m ≠ 0 := by
    intro h
    rw [h,s_zero] at hcycle
    obtain ⟨j,hj⟩ := hm; omega
  obtain ⟨a,u,hu,ha⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have ha0 : 0 < a := by
    by_contra! hz
    rw [show a = 0 by omega, pow_zero, one_mul] at ha
    exact (Nat.not_even_iff_odd.mpr hu) (ha ▸ he)
  have hsum : ∑ d ∈ (2^a*u).divisors, d = m + s m := by
    rw [← ha, sigma_eq, hcycle]
  have husq : IsSquare u := by
    by_contra hh
    have ho := ZMod.natCast_eq_one_iff_odd.mpr (hm.add_even he)
    rw [← hsum, sigma_cast a hu] at ho
    exact (Nat.not_even_iff_odd.mpr (ZMod.natCast_eq_one_iff_odd.mp ho)) (sigma_even hu hh)
  obtain ⟨r,hr⟩ := husq
  rw [← sq] at hr
  have hdiv : 2^(a+1)-1 ∣ m + s m := by
    rw [← hsum, ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
      (hu.coprime_two_left.pow_left a), sigma_one_apply_prime_pow Nat.prime_two]
    have hg := geometric (a+1)
    rw [show 2^(a+1)-1 = ∑ j ∈ Finset.range (a+1), 2^j by omega]
    exact dvd_mul_right _ _
  have hns : ¬ IsSquare (s m) := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hs
    have hxy : x.Coprime y := hc.of_dvd_left (hx ▸ dvd_mul_right x x : x ∣ m)
      |>.of_dvd_right (hy ▸ dvd_mul_right y y : y ∣ s m)
    have neg := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
      (show m + s m = x^2+y^2 by rw [hy,hx,sq,sq]) hxy
    have h4 : 4 ∣ 2^(a+1) := pow_dvd_pow 2 (show 2 ≤ a+1 by omega)
    have hpos : 0 < 2^(a+1) := by positivity
    obtain ⟨p,hp,hd,h3⟩ := factor_three (2^(a+1)-1) (by omega)
    exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hp,hd.trans hdiv,by omega⟩) neg h3
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with ⟨b,hb⟩ | h
    · exact False.elim (hns ⟨2^b*r, by rw [ha,hr,hb]; ring⟩)
    · exact h
  have hnot : ¬ 4 ∣ a+1 := by
    intro hd
    have hd5 : 5 ∣ 2^(a+1)-1 := by
      obtain ⟨j,hj⟩ := hd
      rw [hj,pow_mul]
      have aux : ∀ i : ℕ, (2^4)^i % 5 = 1 := by
        intro i
        induction i with
        | zero => decide
        | succ i ih => rw [pow_succ,Nat.mul_mod,ih]; decide
      have := aux j
      omega
    obtain ⟨x,hx⟩ := hs
    obtain ⟨y,hy⟩ := form.resolve_left hns
    rw [← sq] at hx
    have h := hd5.trans hdiv
    rw [hy,hx] at h
    have h5 := five x y h
    rw [hy,hx] at hc
    have := hc.gcd_eq_one
    have hdg := Nat.dvd_gcd h5.1 h5.2
    omega
  obtain ⟨b,hb⟩ := haodd
  have hform : a = 4*(a/4)+1 := by omega
  have hro : Odd r := Odd.of_dvd_nat hu (by rw [hr,sq]; exact dvd_mul_right _ _)
  exact residual m (a/4) r hm hs hro hc (by rw [ha,hr,← hform]) hcycle

end OMA.R_oeis_a347770_R1_H1_R1
