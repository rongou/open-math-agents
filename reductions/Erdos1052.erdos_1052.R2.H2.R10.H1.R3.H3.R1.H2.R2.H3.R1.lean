import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1

/- Bound the number of primes in the denominator that are not
supplied by the factor b. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ r b : ℕ, Odd r → r.Prime → 37 ≤ r →
    17*b = 2^(4*r)+1 →
    (∀ p : ℕ, p.Prime → p ∣ b → 2*(4*r) ∣ p-1) →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
      q ∉ ({17,5,19,23,137,151,547,4831,9661} : Finset ℕ)) →
    b*2^22*(∏ q ∈ S,(q+1)) = 2^(4*r+1)*173889*(∏ q ∈ S,q) →
    (S.filter (fun q => ¬ q ∣ b)).card ≤ K

/- For a bounded number of exceptional primes, products of their
successor ratios can only accumulate from above. The primes dividing
b contribute a product tending to one: each exceeds a, and their
product divides b, which grows at most exponentially in a. -/
def H2 : Prop :=
  ∀ C D K : ℕ, 0 < C → 0 < D →
    {a : ℕ | ∃ (b : ℕ) (S : Finset ℕ), 0 < b ∧ b ≤ 2^a ∧
      (∀ q ∈ S, q.Prime) ∧ (∀ q ∈ S, q ∣ b → a < q) ∧
      (S.filter (fun q => ¬ q ∣ b)).card ≤ K ∧
      (2^a+1)*C*(∏ q ∈ S,(q+1)) = 2^a*D*(∏ q ∈ S,q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2.H3 := by
  rintro ⟨K, bound⟩ compactness
  apply (compactness (2^22) (34*173889) K (by decide) (by decide)).subset
  intro a hw
  obtain ⟨⟨r, odd, prime, large, rfl⟩, b, hb, ord, S, good, bal⟩ := hw
  change 17*b = 2^(4*r)+1 at hb
  have bpos : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hb
  have bbound : b ≤ 2^(4*r) := by omega
  refine ⟨b, S, bpos, bbound, fun q h => (good q h).1, ?_,
    bound r b odd prime large hb ord S good bal, ?_⟩
  · intro q hq hd
    have h := Nat.le_of_dvd (by have := (good q hq).1.two_le; omega : 0 < q-1)
      (ord q (good q hq).1 hd)
    omega
  · rw [← hb]
    rw [pow_succ] at bal
    linear_combination (norm := ring) 17 * bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2_H3_R1
