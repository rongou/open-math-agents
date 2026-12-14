import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2

/-! Split the support modulo three and cancel the factor of three in the seed. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2_H2_R1

/-- A factor of three in the seed leaves at most three further factors
of three in the successor product. -/
def H1 : Prop :=
  ∀ (a seed : ℕ) (P : Finset ℕ), 3 ∣ seed → (∀ p ∈ P, ¬ 3 ∣ p) →
    2^20 * seed * (∏ p ∈ P, (p+1)) = 2^a * 1565001 * ∏ p ∈ P, p →
    (P.filter fun p => p % 3 = 2).card ≤ 3

/-- After extracting the exceptional primes, cancel the seed factor of
three. Bound the residue-one support uniformly in the exceptional primes. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (a r : ℕ) (E S : Finset ℕ),
    Odd a → a % 6 ≠ 3 → 2^a+1 = 3*r → E.card ≤ 3 →
    (∀ p ∈ E, p % 3 = 2) → (∀ p ∈ S, p % 3 = 1) →
    (∀ p ∈ E ∪ S, p.Prime ∧
      p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    2^20 * r * (∏ p ∈ E, (p+1)) * (∏ p ∈ S, (p+1)) =
      2^a * 521667 * (∏ p ∈ E, p) * ∏ p ∈ S, p →
    S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2.H2 := by
  intro budget ⟨K, bound⟩
  refine ⟨3+K, ?_⟩
  intro a P odd hmod primes balance
  have clean (p : ℕ) (hp : p ∈ P) : ¬ 3 ∣ p := by
    intro hd
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (primes p hp).1).mp hd
    exact (primes p hp).2 (by simp [← eq])
  have three : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  let E := P.filter fun p => p % 3 = 2
  let S := P.filter fun p => ¬ p % 3 = 2
  have small : E.card ≤ 3 := budget a _ P three clean balance
  have disj : Disjoint E S := Finset.disjoint_left.mpr fun p he hs =>
    (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp he).2
  have cover : E ∪ S = P := by ext p; simp [E, S]; tauto
  obtain ⟨r,hr⟩ := three
  have splitBal := balance
  rw [← cover, Finset.prod_union disj, Finset.prod_union disj, hr] at splitBal
  have rest : S.card ≤ K := by
    apply bound a r E S odd hmod hr small
    · exact fun p hp => (Finset.mem_filter.mp hp).2
    · intro p hp
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
      have nz := clean p hm
      rw [Nat.dvd_iff_mod_eq_zero] at nz
      omega
    · simpa only [cover] using primes
    · linarith only [splitBal]
  rw [← cover, Finset.card_union_of_disjoint disj]
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2_H2_R1
