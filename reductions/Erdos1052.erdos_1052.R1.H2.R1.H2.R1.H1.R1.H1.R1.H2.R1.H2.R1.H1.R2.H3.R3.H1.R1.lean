import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R3

/-!
When v₂(n) is 16 modulo 32, the Fermat prime 65537 divides the binary seed.
Four distinct successor certificates force its exponent to be a multiple of 16.
The given rational product then bounds the entire set of repeated odd primes
by 121. The open part becomes a bound on the number of large simple primes.
The passage from bounded support to finitely many unitary perfect numbers uses
the upstream formalization of Subbarao and Warren, Theorem 4.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R3_H1_R1

/-- A forced 65537-component with exponent at least 16, and bounded repeated support. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → padicValNat 2 n % 32 = 16 →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, S.card+3 ≤ z) → (∀ z ∈ S, 25000 ≤ z) →
    (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) →
    65537 ∈ S ∧ 16 ∣ n.factorization 65537 ∧ S.card ≤ 121

/-- Only simple primes at least 49468 are left to count. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      a % (2 * d) ≠ d) →
    2 ≤ S.card → ((∀ d ∈ [656, 688, 1168, 1328, 1520, 1744, 3072, 3520, 3664], a % (2 * d) ≠ d) ∧
  (∀ d ∈ [2960, 7024, 7408, 9040, 9232, 84864, 150144, 209024, 463488,
      580992, 659328, 808832, 917888, 972672, 1150592, 1354112, 1818688, 2226352,
      2240704, 2361280, 3703184, 3936368, 4136240, 4202864, 4279472, 4548944, 4635920,
      4779920, 4856912, 7566448, 7950640, 8078704, 8451280, 8587408, 8911120, 9023440,
      9472240], a % (2 * d) ≠ d)) →
    a % 32 = 16 →
    65537 ∈ S → 16 ∣ n.factorization 65537 → S.card ≤ 121 →
    (n.primeFactors.filter (fun q => 49468 ≤ q ∧ ¬ q^2 ∣ n)).card ≤ B

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R3.H1 := by
  intro seed tail
  obtain ⟨B,hB⟩ := tail
  let U := ⋃ k ∈ Set.Iic (B+132), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=k}
  have finite : U.Finite := (Set.finite_Iic (B+132)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A,hA⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A,?_⟩
  intro n hn hns S hS hsize hrat h4 h3 h5 h7 h19 hext h16 h64 h31 h223 h607 h3967
    h48 hthin hlarge h8191 h7933 h19423 gap phase hcard excludes hmod
  obtain ⟨hF,he,hsmall⟩ := seed n S hn hmod hS (fun z hz => (hsize z hz).2) hlarge hrat gap
  have simple := hB n hn hns S hS hsize hrat h4 h3 h5 h7 h19 hext h16 h64 h31 h223 h607 h3967
    h48 hthin hlarge h8191 h7933 h19423 gap phase hcard excludes hmod hF he hsmall
  let Q := n.primeFactors.filter (fun q => 49468 ≤ q ∧ ¬ q^2 ∣ n)
  let C : Finset ℕ := {2,3,5,7,19,31,223,607,3967,7933,19423}
  have hC : C.card=11 := by decide
  have cover : n.primeFactors ⊆ (S ∪ C) ∪ Q := by
    intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    have qn := Nat.dvd_of_mem_primeFactors hq
    by_cases qtwo : q=2
    · subst q; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by decide))
    by_cases rep : q^2 ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hS q).mpr ⟨pq,qtwo,rep⟩))
    by_cases small : q<49468
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      simpa only [C,Finset.mem_insert,Finset.mem_singleton] using gap q pq qn rep small
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,Nat.le_of_not_gt small,rep⟩)
  have size := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le S C) Q.card))
  have hQ : Q.card ≤ B := simple
  have hnB : n.primeFactors.card ≤ B+132 := size.trans ((Nat.add_le_add (Nat.add_le_add hsmall hC.le) hQ).trans_eq (Nat.add_comm _ _))
  apply hA
  exact ⟨n,Set.mem_biUnion (Set.mem_Iic.mpr hnB) ⟨hn,rfl⟩,rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R3_H1_R1
