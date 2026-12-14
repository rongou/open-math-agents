import OMAReductions.R_oeis_a259916_R1

/-! Multiplying an index by the square of a prime already dividing it preserves every witness. -/

namespace OMA.R_oeis_a259916_R1_H2_R1

/-- The range covered by Zhi-Wei Sun's published table of witnesses. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 → ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n))

/-- It suffices to find witnesses for the remaining cubefree indices. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n) → ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n))

/-- Once p divides m, two more copies multiply the totient by a square. -/
private theorem lift_witness {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) (hm : ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * m))) :
    ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * (p * (p * m)))) := by
  obtain ⟨k, hk, hs, r, hr⟩ := hm
  refine ⟨k, hk, hs, p * r, ?_⟩
  have hd' : p ∣ k * m := dvd_mul_of_dvd_right hd k
  calc
    Nat.totient (k * (p * (p * m))) = Nat.totient (p * (p * (k * m))) := by congr 1; ring
    _ = p * (p * (r * r)) := by
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p (k * m)),
        Nat.totient_mul_of_prime_of_dvd hp hd', hr]
    _ = (p * r) * (p * r) := by ring

theorem main : H1 → H2 → OMA.R_oeis_a259916_R1.H2 := by
  intro finite_range cubefree_tail
  have all_indices (n : ℕ) : 0 < n →
      ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases small : n ≤ 1000
      · exact finite_range n hn small
      by_cases free : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n
      · exact cubefree_tail n (by omega) free
      push Not at free
      obtain ⟨p, hp, t, ht⟩ := free
      have tpos : 0 < t := by
        by_contra! h
        have hz : t = 0 := by omega
        simp [ht, hz] at hn
      have eqn : n = p * (p * (p * t)) := by rw [ht]; ring
      have pos := Nat.mul_pos hp.pos tpos
      have lt₁ : p * t < p * (p * t) := lt_mul_of_one_lt_left pos hp.one_lt
      have lt₂ : p * (p * t) < p * (p * (p * t)) :=
        lt_mul_of_one_lt_left (Nat.mul_pos hp.pos pos) hp.one_lt
      have smaller : p * t < n := eqn ▸ lt₁.trans lt₂
      rw [eqn]
      exact lift_witness hp (dvd_mul_right p t) (ih (p * t) smaller pos)
  intro n hn
  exact all_indices n (by omega)

end OMA.R_oeis_a259916_R1_H2_R1
