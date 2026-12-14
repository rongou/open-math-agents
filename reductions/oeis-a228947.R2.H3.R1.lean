import OMAReductions.R_oeis_a228947_R2

/-!
Reduction R1 for `oeis-a228947.R2.H3`: eliminates `21 ∣ m` outright via `741/441 > 735/441`,
extracts the necessary divisibility `m ∣ σ(m^2)`, and splits the remainder into:
* `H1`: `3 ∣ m`, `5 ∤ m`, `7 ∤ m` (with `m ∣ σ(m^2)`).
* `H2`: `3 ∤ m` (with `m ∣ σ(m^2)`).
-/

namespace OMA.R_oeis_a228947_R2_H3_R1

open ArithmeticFunction

private theorem totient_three_bound (n : ℕ) :
    Nat.totient (3 * n) ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp
    · by_cases h3 : 3 ∣ n
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
        obtain ⟨k, rfl⟩ := h3
        have := ih k (by omega)
        omega
      · have hc : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr h3
        rw [Nat.totient_mul hc, Nat.totient_prime Nat.prime_three]
        have := Nat.totient_le n
        omega

private theorem sigma_twenty_one_bound (k : ℕ) (hk : 0 < k) :
    741 * k ^ 2 ≤ sigma 1 ((21 * k) ^ 2) := by
  let s : Finset ℕ := {1, 3, 7, 9, 21, 49, 63, 147, 441}
  have hs : ∀ d ∈ s, d ∣ 441 := by
    intro d hd
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hsum : (∑ d ∈ s, d) = 741 := by decide
  have hinj : Function.Injective (fun d : ℕ => d * k ^ 2) := by
    intro a b hab
    exact mul_right_cancel₀ (by positivity : k ^ 2 ≠ 0) hab
  have hsub :
      s.image (fun d => d * k ^ 2) ⊆ ((21 * k) ^ 2).divisors := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
    rw [mul_pow]
    exact mul_dvd_mul (hs d hd) (dvd_refl (k ^ 2))
  rw [sigma_one_apply]
  have h1 : 741 * k ^ 2 = ∑ d ∈ s.image (fun d => d * k ^ 2), d := by
    rw [Finset.sum_image hinj.injOn, ← Finset.sum_mul, hsum]
  rw [h1]
  exact Finset.sum_le_sum_of_subset hsub

private theorem no_twenty_one (m : ℕ) (hm : Odd m) (h21 : 21 ∣ m) :
    sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) := by
  obtain ⟨k, rfl⟩ := h21
  have hk : 0 < k := by
    obtain ⟨a, ha⟩ := hm
    omega
  have hs := sigma_twenty_one_bound k hk
  have ht : Nat.totient (21 * k) ≤ 14 * k := by
    rw [show 21 * k = 3 * (7 * k) by ring,
        show 14 * k = 2 * (7 * k) by ring]
    exact totient_three_bound (7 * k)
  have hmul := Nat.mul_le_mul_left (21 * k) ht
  have hsq : (21 * k) ^ 2 = 441 * k ^ 2 := by ring
  have hprod : 21 * k * (14 * k) = 294 * k ^ 2 := by ring
  have hk2 : 0 < k ^ 2 := by positivity
  intro he
  rw [OMA.R_oeis_a228947_R2.totient_sq, hsq] at he
  rw [hsq] at hs
  rw [hprod] at hmul
  linarith only [hs, hmul, hk2, he]

private theorem necessary_sigma_divisibility (m : ℕ)
    (he : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    m ∣ sigma 1 (m ^ 2) := by
  rw [he, OMA.R_oeis_a228947_R2.totient_sq, pow_two, ← mul_add]
  exact dvd_mul_right m (m + Nat.totient m)

def H1 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
    3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m →
    m ∣ sigma 1 (m ^ 2) →
    sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
    ¬ 3 ∣ m →
    m ∣ sigma 1 (m ^ 2) →
    sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R2.H3 := by
  intro h1 h2
  unfold OMA.R_oeis_a228947_R2.H3
  intro m hm hcard h15 he
  have hdiv := necessary_sigma_divisibility m he
  by_cases h3 : 3 ∣ m
  · have h5 : ¬ 5 ∣ m := by
      intro h5
      have hc : Nat.Coprime 3 5 := by decide
      exact h15 (hc.mul_dvd_of_dvd_of_dvd h3 h5)
    by_cases h7 : 7 ∣ m
    · have hc : Nat.Coprime 3 7 := by decide
      have h21 : 21 ∣ m := hc.mul_dvd_of_dvd_of_dvd h3 h7
      exact no_twenty_one m hm h21 he
    · exact h1 m hm hcard h3 h5 h7 hdiv he
  · exact h2 m hm hcard h3 hdiv he

end OMA.R_oeis_a228947_R2_H3_R1
