import OMAStatements.S_oeis_a388269
open Finset ArithmeticFunction

namespace O

lemma num_eq (s k : ℕ) (hk : 0 < k) :
    ((s : ℚ) / (k : ℚ)).num = ((s / Nat.gcd s k : ℕ) : ℤ) := by
  have hg : 0 < Nat.gcd s k := Nat.gcd_pos_of_pos_right s hk
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hs : s / Nat.gcd s k * Nat.gcd s k = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s k)
  have hkk : k / Nat.gcd s k * Nat.gcd s k = k := Nat.div_mul_cancel (Nat.gcd_dvd_right s k)
  have hk' : 0 < k / Nat.gcd s k := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right s k)) hg
  generalize s / Nat.gcd s k = a at *
  generalize k / Nat.gcd s k = b at *
  generalize Nat.gcd s k = g at *
  subst hs hkk
  have hq : ((a * g : ℕ) : ℚ) / ((b * g : ℕ) : ℚ) = ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hk'.ne'
    push_cast
    field_simp
  rw [hq, Rat.num_div_eq_of_coprime (by exact_mod_cast hk') (by simpa using hcop)]

lemma sig_le (k : ℕ) : sigma 1 k ≤ k * (Nat.divisors k).card := by
  rw [sigma_one_apply]
  calc ∑ d ∈ k.divisors, d ≤ ∑ _ ∈ k.divisors, k :=
        sum_le_sum (fun d hd => Nat.divisor_le hd)
    _ = k * k.divisors.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma cpos (k : ℕ) (hk : 0 < k) : 0 < (Nat.divisors k).card :=
  card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩

end O

open O in
theorem OMA.solution : type_of% @OMA.S_oeis_a388269.main := by
  constructor <;> rintro k ⟨hk, hdvd⟩ hodd <;> refine ⟨hodd, ?_⟩ <;> rw [num_eq _ _ hk]
  · set s := sigma 1 k
    have hg : 0 < Nat.gcd s k := Nat.gcd_pos_of_pos_right s hk
    have hcop : Nat.Coprime (s / Nat.gcd s k) (k / Nat.gcd s k) := Nat.coprime_div_gcd_div_gcd hg
    have hs : s / Nat.gcd s k * Nat.gcd s k = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s k)
    have hkk : k / Nat.gcd s k * Nat.gcd s k = k := Nat.div_mul_cancel (Nat.gcd_dvd_right s k)
    have h1 : s / Nat.gcd s k ∣ (Nat.divisors k).card * (k / Nat.gcd s k) := by
      apply Nat.dvd_of_mul_dvd_mul_right hg
      rw [hs, mul_assoc, hkk, mul_comm]
      exact hdvd
    have h2 : s / Nat.gcd s k ∣ (Nat.divisors k).card := hcop.dvd_of_dvd_mul_right h1
    have h3 := Nat.le_of_dvd (cpos k hk) h2
    exact_mod_cast h3
  · rw [Nat.gcd_eq_right hdvd]
    have h3 : sigma 1 k / k ≤ (Nat.divisors k).card :=
      Nat.div_le_of_le_mul (sig_le k)
    exact_mod_cast h3
