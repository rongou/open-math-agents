import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Fixed-length products of prime abundancy factors have a gap below
-- each positive rational limit. Here the floor quotient approaches
-- the limiting ratio strictly from below after normalization.
def H1 : Prop :=
  ∀ b k Q C : ℕ, 1 ≤ b → 1 ≤ k → 1 ≤ Q →
    ∃ A : ℕ, ∀ a d : ℕ, ∀ U : Finset ℕ,
      let r := (2 ^ a + 1) / (2 ^ b + 1)
      k ≤ a → d.Prime → d ∣ 1 + r → U.card ≤ C →
      (∀ p ∈ U, Nat.Prime p) →
      (1 + d) * ((1 + r) / d) * (∏ p ∈ U, (1 + p)) =
        2 ^ (a + 1 - k) * Q * ∏ p ∈ U, p → a ≤ A

-- Uniformly bound the number of auxiliary primes in balanced factorizations.
def H2 : Prop :=
  ∀ q k v j b : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → 1 ≤ v → 1 ≤ j →
    2 ^ (k - 1) < q ^ (v + j) → 1 ≤ b → q ^ v = 2 ^ b + 1 →
    ∃ C : ℕ, ∀ m : ℕ, m.Prime → 3 ≤ m → m ≠ q →
      let a := b * m
      let r := (2 ^ a + 1) / (2 ^ b + 1)
      k ≤ a → 5 ≤ a → r.Prime → ¬ q ∣ 1 + r →
      ∀ (d : ℕ) (U : Finset ℕ), d.Prime → d < r → d ∣ 1 + r →
        2 * q ^ j ∣ 1 + d → d ∉ U → r ∉ U →
        U.card + 2 ≤ a + 1 - k →
        (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) →
        (1 + d) * ((1 + r) / d) * (∏ p ∈ U, (1 + p)) =
          2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ U, p → U.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro gap count q k v j b hq hn hk hv hj hw hb he
  obtain ⟨C, hc⟩ := count q k v j b hq hn hk hv hj hw hb he
  obtain ⟨A, ha⟩ := gap b k (q ^ j) C hb (by omega) (pow_pos hq.pos _)
  refine ⟨A, ?_⟩
  intro m hm h3 hne
  dsimp only
  intro hka h5 hr hqr d U hd hdr hdiv hqd hdu hru hcard hall hbal
  have hsize := hc m hm h3 hne hka h5 hr hqr d U hd hdr hdiv hqd hdu hru hcard hall hbal
  have hab := ha (b * m) d U hka hd hdiv hsize (fun p hp => (hall p hp).1) hbal
  exact le_trans (by simpa using Nat.mul_le_mul_right m hb) hab

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1
