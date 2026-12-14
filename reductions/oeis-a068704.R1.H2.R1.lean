import OMAReductions.R_oeis_a068704_R1

-- Credit: @samuelmichelich (Codex, gpt-6.2-sol)

/-! Separate the alternating residue class modulo three from the power-of-ten
family and the remaining bases. In the power-of-ten family the decimal positions
are explicit, and pairing opposite terms excludes every odd index beyond one. -/

namespace OMA.R_oeis_a068704_R1_H2_R1

open Finset OMA.S_oeis_a068704

private theorem place_succ (a k : ℕ) : (a * (k + 1).choose 2 + (k + 1)) = (a * k.choose 2 + k)+(a*k+1) := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
  ring

private theorem exponent_succ (a j : ℕ) : (a * (j+1+1).choose 2 + (j+1)) = (a * (j+1).choose 2 + j) + (a * (j + 1) + 1) := by
  rw [Nat.choose_succ_succ' (j+1) 1, Nat.choose_one_right]
  ring

theorem double_exponent (a j : ℕ) : 2 * (a * (j+1).choose 2 + j) = a * j * (j + 1) + 2 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [exponent_succ, Nat.mul_add, ih]
    ring

private theorem pow_digits_length (k : ℕ) : (Nat.digits 10 (10 ^ k)).length = k + 1 := by
  rw [Nat.length_digits 10 _ (by decide) (by positivity), Nat.log_pow (by decide)]

theorem length_powerConcat (a k : ℕ) :
    (Nat.digits 10 (powerConcat (10 ^ a) k)).length = (a * (k + 1).choose 2 + (k + 1)) := by
  induction k with
  | zero =>
    change (Nat.digits 10 1).length = 1
    decide
  | succ k ih =>
    rw [powerConcat, concat10, mul_comm, add_comm, ← Nat.digits_append_digits (by decide)]
    rw [List.length_append, ih, ← pow_mul, pow_digits_length]
    exact (place_succ a (k+1)).symm

theorem powerConcat_eq_sum (a k : ℕ) :
    powerConcat (10 ^ a) k = ∑ j ∈ range (k + 1), 10 ^ (a * (j+1).choose 2 + j) := by
  induction k with
  | zero => simp [powerConcat]
  | succ k ih =>
    rw [powerConcat, concat10, length_powerConcat, ih, sum_range_succ _ (k+1), ← pow_mul, ← pow_add]
    have position : a*(k+1) + (a * (k + 1).choose 2 + (k + 1)) = (a * (k+1+1).choose 2 + (k+1)) := by
      rw [Nat.choose_succ_succ' (k+1) 1, Nat.choose_one_right]
      ring
    rw [position, add_comm]

private theorem sum_pair {κ : Type*} [AddCommMonoid κ] (f : ℕ → κ) (l : ℕ) :
    (∑ j ∈ range (2 * l + 2), f j) =
      ∑ j ∈ range (l + 1), (f j + f (2*l+1-j)) := by
  rw [show 2 * l + 2 = (l + 1) + (l + 1) by omega, sum_range_add]
  rw [← sum_range_reflect (fun j => f (l + 1 + j)), ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have bound := mem_range.mp hj
  congr 2
  omega

private theorem exponent_gap (a j r : ℕ) :
    (a * (j+2*r+1+1).choose 2 + (j+2*r+1)) = (a * (j+1).choose 2 + j) + (2*r+1)*(a*(j+r+1)+1) := by
  have expanded :
      a * (j + 2*r + 1) * (j + 2*r + 1 + 1) + 2 * (j + 2*r + 1) =
        (a*j*(j+1)+2*j) + 2*((2*r+1)*(a*(j+r+1)+1)) := by ring
  rw [← double_exponent, ← double_exponent, ← Nat.mul_add] at expanded
  omega

theorem factor_odd_index (a l : ℕ) :
    10 ^ (a*(l+1)+1) + 1 ∣ powerConcat (10 ^ a) (2*l+1) := by
  rw [powerConcat_eq_sum, sum_pair]
  apply Finset.dvd_sum
  intro j hj
  have bound : j ≤ l := by have := mem_range.mp hj; omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le bound
  subst l
  have pair : (10 : ℕ)^(a * (j+1).choose 2 + j) + 10^(a * (2*(j+r)+1-j+1).choose 2 + (2*(j+r)+1-j)) =
      10^(a * (j+1).choose 2 + j) * ((10^(a*(j+r+1)+1))^(2*r+1) + 1) := by
    rw [show 2*(j+r)+1-j = j+2*r+1 by omega, exponent_gap, pow_add,
      mul_comm (2*r+1), pow_mul]
    ring
  rw [pair]
  have odd : Odd (2*r+1) := ⟨r, rfl⟩
  have factor := Odd.nat_add_dvd_pow_add_pow (x := 10 ^ (a*(j+r+1)+1)) (y := 1) odd
  simp only [one_pow] at factor
  exact dvd_mul_of_dvd_right (by simpa only [add_comm] using factor) _

theorem not_prime_odd_index (a l : ℕ) (hl : 1 ≤ l) :
    ¬(powerConcat (10 ^ a) (2*l+1)).Prime := by
  intro prime
  let B := a*(l+1)+1
  have hb : 0 < B := by dsimp [B]; omega
  have hpow : 0 < (10 : ℕ)^B := by positivity
  have hlt : 10^B+1 < (10 : ℕ)^(a * (2*l+1+1).choose 2 + (2*l+1)) := by
    calc
      10^B+1 < 10^B*10 := by omega
      _ = (10 : ℕ)^(B+1) := (pow_succ _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        rw [show 2*l+1 = 0+2*l+1 by omega, exponent_gap]
        simp only [Nat.zero_add]
        change B + 1 ≤ (a * (0+1).choose 2 + 0) + (2*l+1)*B
        have h := Nat.mul_le_mul_right B (show 2 ≤ 2*l+1 by omega)
        omega
  have included : (10 : ℕ)^(a * (2*l+1+1).choose 2 + (2*l+1)) ≤ powerConcat (10^a) (2*l+1) := by
    rw [powerConcat_eq_sum, sum_range_succ]
    exact Nat.le_add_left _ _
  rcases prime.eq_one_or_self_of_dvd (10^B+1) (factor_odd_index a l) with one | all
  · omega
  · exact (hlt.trans_le included).ne all

/-- Decimal concatenation preserves the sum of its blocks modulo three. -/
private theorem concat_mod_three (a b : ℕ) : concat10 a b ≡ a+b [MOD 3] := by
  have decimal : 10 ≡ 1 [MOD 3] := by decide
  simpa only [concat10, one_pow, mul_one] using
    (((decimal.pow (Nat.digits 10 b).length).mul_left a).add_right b)

private theorem concat_mod_power_sum (n k : ℕ) :
    powerConcat n k ≡ ∑ j ∈ range (k+1), n^j [MOD 3] := by
  induction k with
  | zero => simp [powerConcat, Nat.ModEq]
  | succ k ih =>
    rw [powerConcat, sum_range_succ _ (k+1)]
    simpa only [add_comm] using
      (concat_mod_three (n^(k+1)) (powerConcat n k)).trans (ih.add_left (n^(k+1)))

private theorem three_dvd_alternating (n l : ℕ) (residue : n%3=2) :
    3 ∣ powerConcat n (2*l+1) := by
  apply Nat.modEq_zero_iff_dvd.mp
  apply (concat_mod_power_sum n (2*l+1)).trans
  apply Nat.modEq_zero_iff_dvd.mpr
  rw [sum_pair]
  apply Finset.dvd_sum
  intro j hj
  have bound : j ≤ l := by have := mem_range.mp hj; omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le bound
  subst l
  have sumPair : n^j + n^(2*(j+r)+1-j) = n^j * (n^(2*r+1)+1) := by
    rw [show 2*(j+r)+1-j = j+(2*r+1) by omega, pow_add]
    ring
  rw [sumPair]
  have odd : Odd (2*r+1) := ⟨r, rfl⟩
  have factor := Odd.nat_add_dvd_pow_add_pow (x := n) (y := 1) odd
  rw [one_pow] at factor
  exact dvd_mul_of_dvd_right ((show 3 ∣ n+1 by omega).trans factor) _

private theorem concat_mod_index (n k : ℕ) (residue : n%3=1) :
    powerConcat n k ≡ k+1 [MOD 3] := by
  have one : n ≡ 1 [MOD 3] := by simpa [Nat.ModEq] using residue
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powerConcat]
    have top : n^(k+1) ≡ 1 [MOD 3] := by simpa only [one_pow] using one.pow (k+1)
    simpa only [Nat.succ_eq_add_one, add_comm] using
      (concat_mod_three (n^(k+1)) (powerConcat n k)).trans (top.add ih)

private theorem base_le_concat {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    n ≤ powerConcat n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 j, powerConcat, concat10]
  calc
    n = n^1 := (pow_one n).symm
    _ ≤ n^(j+1) := Nat.pow_le_pow_right hn (by omega)
    _ ≤ n^(j+1)*10^(Nat.digits 10 (powerConcat n j)).length :=
      Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ _ := Nat.le_add_right _ _

private theorem prime_rules_out_three {n k : ℕ} (hn : 10 < n) (hk : 1 ≤ k)
    (prime : (powerConcat n k).Prime) : ¬3 ∣ powerConcat n k := by
  intro divides
  have big := base_le_concat (by omega : 0 < n) hk
  rcases prime.eq_one_or_self_of_dvd 3 divides with one | equal <;> omega

private theorem first_prime_exponent (a : ℕ) (prime : (powerConcat (10 ^ a) 1).Prime) :
    ∃ e : ℕ, a + 1 = 2 ^ e := by
  have digits : (Nat.digits 10 1).length = 1 := by decide
  have formula : powerConcat (10 ^ a) 1 = 10 ^ (a + 1) + 1 := by
    simp only [powerConcat, concat10, Nat.zero_add, pow_one, digits, pow_succ (10 : ℕ) a]
  obtain ⟨e, d, odd, split⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a + 1 ≠ 0)
  let b := (10 : ℕ) ^ (2 ^ e)
  have hb : 2 ≤ b := by
    have bounded := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ))
      (show 1 ≤ (2 : ℕ) ^ e from Nat.pow_pos (by decide : 0 < (2 : ℕ)))
    simpa only [pow_one, b] using (show 2 ≤ (10 : ℕ) by decide).trans bounded
  have prime' : (b ^ d + 1).Prime := by
    simpa only [formula, split, pow_mul, b] using prime
  have divisor := odd.nat_add_dvd_pow_add_pow (x := b) (y := 1)
  rw [one_pow] at divisor
  rcases prime'.eq_one_or_self_of_dvd (b + 1) divisor with one | equal
  · omega
  · have samePower : b ^ 1 = b ^ d := by rw [pow_one]; omega
    have sameExponent := Nat.pow_right_injective hb samePower
    exact ⟨e, by simpa only [← sameExponent, mul_one] using split⟩

/-- For bases in the alternating residue class, only the even indices are candidates. -/
def H1 : Prop := ∀ n : ℕ, 10 < n → n%3=2 →
  ∃ k : ℕ, 1 ≤ k ∧ Even k ∧ (powerConcat n k).Prime

/-- For powers of ten the candidates are given by explicit quadratic digit positions.
The first candidate can be prime only when its exponent is a power of two. -/
def H2 : Prop := ∀ a : ℕ, 2 ≤ a →
  ∃ k : ℕ, 1 ≤ k ∧ ((k = 1 ∧ ∃ e : ℕ, a + 1 = 2 ^ e) ∨ Even k) ∧ k%3≠2 ∧
    (∑ j ∈ range (k+1), 10 ^ (a*(j+1).choose 2+j)).Prime

/-- Other bases, with the modulo-three exclusion imposed when the base is one modulo three. -/
def H3 : Prop := ∀ n : ℕ, 10 < n → n%3≠2 → (∀ a : ℕ, n≠10^a) →
  ∃ k : ℕ, 1 ≤ k ∧ (n%3=1 → k%3≠2) ∧ (powerConcat n k).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a068704_R1.H2 := by
  intro alternating powers others n hn
  by_cases residue : n%3=2
  · obtain ⟨k, hk, _, prime⟩ := alternating n hn residue
    exact ⟨k, hk, prime⟩
  by_cases tenPower : ∃ a : ℕ, n=10^a
  · obtain ⟨a, rfl⟩ := tenPower
    have ha : 2 ≤ a := by
      by_contra! small
      have le := Nat.pow_le_pow_right (by decide : (0 : ℕ)<10) (show a≤1 by omega)
      exact (not_le_of_gt hn) (by simpa only [pow_one] using le)
    obtain ⟨k, hk, _, _, prime⟩ := powers a ha
    exact ⟨k, hk, by rwa [powerConcat_eq_sum]⟩
  · obtain ⟨k, hk, _, prime⟩ := others n hn residue (by simpa only [not_exists] using tenPower)
    exact ⟨k, hk, prime⟩

/-- The three restrictions discard only composite candidates. -/
theorem restrictions_necessary (tail : OMA.R_oeis_a068704_R1.H2) : H1 ∧ H2 ∧ H3 := by
  have indexFilter {n k : ℕ} (hn : 10 < n) (hk : 1 ≤ k)
      (prime : (powerConcat n k).Prime) (residue : n%3=1) : k%3≠2 := by
    intro excluded
    apply prime_rules_out_three hn hk prime
    exact Nat.modEq_zero_iff_dvd.mp <|
      (concat_mod_index n k residue).trans <|
        Nat.modEq_zero_iff_dvd.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn residue
    obtain ⟨k, hk, prime⟩ := tail n hn
    refine ⟨k, hk, ?_, prime⟩
    rcases Nat.even_or_odd k with even | ⟨l, rfl⟩
    · exact even
    · exact (prime_rules_out_three hn hk prime (three_dvd_alternating n l residue)).elim
  · intro a ha
    have hn : 10 < (10 : ℕ)^a := by
      have le := Nat.pow_le_pow_right (by decide : (0 : ℕ)<10) ha
      exact (by decide : 10 < (10 : ℕ)^2).trans_le le
    obtain ⟨k, hk, prime⟩ := tail (10^a) hn
    have residue : (10^a : ℕ)%3=1 := by
      have := (show 10 ≡ 1 [MOD 3] by decide).pow a
      simpa [Nat.ModEq] using this
    refine ⟨k, hk, ?_, indexFilter hn hk prime residue, ?_⟩
    · rcases Nat.even_or_odd k with even | ⟨l, rfl⟩
      · exact Or.inr even
      · by_cases zero : l = 0
        · subst l
          exact Or.inl ⟨rfl, first_prime_exponent a prime⟩
        · exact (not_prime_odd_index a l (by omega) prime).elim
    · rwa [powerConcat_eq_sum] at prime
  · intro n hn _ _
    obtain ⟨k, hk, prime⟩ := tail n hn
    exact ⟨k, hk, indexFilter hn hk prime, prime⟩

end OMA.R_oeis_a068704_R1_H2_R1
