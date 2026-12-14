import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2

/-! A run is partitioned into disjoint blocks. Each sufficiently long block must
contain a prime whose square divides the unitary perfect number. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2_H2_R1

/-- Bound the number of positions supported by repeated prime factors in one run. -/
def H1 : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ e → n.factorization p = e →
    let S := (n.primeFactors.erase 2).filter fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
    ∀ r k : ℕ, (∀ j ≤ k, 1 + 2 ^ j * (r - 1) ∈ S) →
      ((Finset.range (k + 1)).filter fun j =>
        (1 + 2 ^ j * (r - 1)) ^ 2 ∣ n).card ≤ B

/-- Bound uninterrupted runs of primes occurring to the first power.
For successive such primes the unitary divisor factor of the successor
is exactly twice its predecessor. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ e → n.factorization p = e →
    let S := (n.primeFactors.erase 2).filter fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
    ∀ r k : ℕ, (∀ j ≤ k, 1 + 2 ^ j * (r - 1) ∈ S ∧
      ¬ (1 + 2 ^ j * (r - 1)) ^ 2 ∣ n) → k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2.H2 := by
  classical
  intro hmult hsingle e
  obtain ⟨A, ha⟩ := hmult e
  obtain ⟨L, hl⟩ := hsingle e
  let w := L + 2
  refine ⟨(A + 1) * w, ?_⟩
  intro n p hn hp hp2 hmin he hpe S r k hrun
  by_contra! hlong
  let q := fun j : ℕ => 1 + 2 ^ j * (r - 1)
  let T := (Finset.range (k + 1)).filter fun j => (q j) ^ 2 ∣ n
  have hcap : T.card ≤ A := ha n p hn hp hp2 hmin he hpe r k hrun
  have shift (a j : ℕ) : 1 + 2 ^ j * (q a - 1) = q (a + j) := by
    simp [q, pow_add, Nat.mul_comm, Nat.mul_assoc]
  have hit (i : ℕ) (hi : i < A + 1) :
      ∃ t ∈ T, i * w ≤ t ∧ t < (i + 1) * w := by
    have hend : (i + 1) * w ≤ (A + 1) * w := Nat.mul_le_mul_right w hi
    by_contra! hmiss
    have hbad := hl n p hn hp hp2 hmin he hpe (q (i * w)) (L + 1)
    have himp : L + 1 ≤ L := by
      apply hbad
      intro j hj
      rw [shift]
      have ht : i * w + j < (i + 1) * w := by
        rw [Nat.add_mul]
        dsimp [w] at *
        omega
      have htk : i * w + j ≤ k := by omega
      refine ⟨hrun _ htk, ?_⟩
      intro hd
      have hm : i * w + j ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hd⟩
      exact (Nat.not_le_of_lt ht) (hmiss _ hm (by omega))
    omega
  choose f hf using hit
  have hcard := Finset.card_le_card_of_injOn
    (s := Finset.range (A + 1)) (t := T)
    (fun i => if h : i < A + 1 then f i h else 0)
  have hle : (Finset.range (A + 1)).card ≤ T.card := by
    apply hcard
    · intro i hi
      have h := Finset.mem_range.mp hi
      simpa [h] using (hf i h).1
    · intro i hi j hj hij
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      simp only [dif_pos hi', dif_pos hj'] at hij
      obtain ⟨_, hil, hiu⟩ := hf i hi'
      obtain ⟨_, hjl, hju⟩ := hf j hj'
      rcases lt_trichotomy i j with h | h | h
      · have hsep : (i + 1) * w ≤ j * w := Nat.mul_le_mul_right w h
        omega
      · exact h
      · have hsep : (j + 1) * w ≤ i * w := Nat.mul_le_mul_right w h
        omega
  simp only [Finset.card_range] at hle
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H2_R2_H2_R1
