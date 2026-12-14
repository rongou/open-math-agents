import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R2_H1_R1

/-- Count the distinct least odd prime divisors of the successors in one small-prime class. -/
def H1 : Prop := by
  classical
  exact ∃ C B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    ∀ d : ℕ, d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
      ((n.primeFactors.filter fun p =>
        (p % 24 = 1 ∨ p % 24 = 19) ∧ 19 ≤ p ∧ n.factorization p = 1 ∧
        orderOf (2 : ZMod p) = d ∧ p ^ C < 2 ^ d).image
        (fun p : ℕ => (if p % 24 = 1 then (p + 1) / 2 else (p + 1) / 4).minFac)).card ≤ B

/-- Bound the congestion at a fixed odd divisor of the successors of simple primes of one order. -/
def H2 : Prop := by
  classical
  exact ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    ∀ d : ℕ, d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
      ∀ q : ℕ, Nat.Prime q → Odd q →
        (n.primeFactors.filter fun p =>
          (p % 24 = 1 ∨ p % 24 = 19) ∧ 19 ≤ p ∧ n.factorization p = 1 ∧
          orderOf (2 : ZMod p) = d ∧ q ∣ p + 1).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R2.H1 := by
  classical
  rintro ⟨C, B, hb⟩ ⟨K, hk⟩
  refine ⟨C, K * B, fun n hn ha d hd hnd => ?_⟩
  let f := fun p : ℕ => (if p % 24 = 1 then (p + 1) / 2 else (p + 1) / 4).minFac
  refine le_trans (Finset.card_le_mul_card_image (f := f) _ K ?_)
    (Nat.mul_le_mul_left K (hb n hn ha d hd hnd))
  intro q hq
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  have facts (p : ℕ) (hp : p % 24 = 1 ∨ p % 24 = 19) (h19 : 19 ≤ p) :
      (f p).Prime ∧ Odd (f p) ∧ f p ∣ p + 1 := by
    let u := if p % 24 = 1 then (p + 1) / 2 else (p + 1) / 4
    have hu : 1 < u ∧ u % 2 = 1 ∧ u ∣ p + 1 := by
      dsimp [u]
      split_ifs with h
      · exact ⟨by omega, by omega, ⟨2, by omega⟩⟩
      · exact ⟨by omega, by omega, ⟨4, by omega⟩⟩
    have hf : f p ∣ u := Nat.minFac_dvd u
    exact ⟨Nat.minFac_prime (show u ≠ 1 by omega),
      (Nat.odd_iff.mpr hu.2.1).of_dvd_nat hf, hf.trans hu.2.2⟩
  obtain ⟨_, hrmod, hr19, _⟩ := Finset.mem_filter.mp hr
  obtain ⟨hprime, hodd, _⟩ := facts r hrmod hr19
  apply le_trans (Finset.card_le_card ?_) (hk n hn ha d hd hnd (f r) hprime hodd)
  intro p hp
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpn, hm, h19, hsimple, ho, _⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hpn, hm, h19, hsimple, ho, he ▸ (facts p hm h19).2.2⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R2_H1_R1
