import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1

open Erdos142 Filter Finset

/-- Partition an extremizer on the square interval into consecutive blocks.
Translation bounds every block occupancy by the interval extremal number. -/
def H1 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 1 ≤ N →
    ∃ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧
      r k (N ^ 2) = ∑ i ∈ range N, (A ∩ Icc (i*N+1) ((i+1)*N)).card ∧
      ∀ i ∈ range N, (A ∩ Icc (i*N+1) ((i+1)*N)).card ≤ r k N

/-- Sparse occupation of rich blocks. A block is rich when it exceeds
one sixteenth of the extremal occupancy at its own scale. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      16 * ((range N).filter fun i =>
        r k N < 16 * (A ∩ Icc (i*N+1) ((i+1)*N)).card).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2.H2 := by
  intro partition sparse k hk h5
  obtain ⟨L, hL⟩ := eventually_atTop.mp (sparse k hk h5)
  refine ⟨max L 1, Filter.Eventually.of_forall ?_⟩
  intro j N hN hd
  obtain ⟨A, hA, hsum, hcap⟩ := partition k N hk (by omega)
  let b := fun i => (A ∩ Icc (i*N+1) ((i+1)*N)).card
  let S := (range N).filter fun i => r k N < 16 * b i
  have hs : 16 * S.card ≤ N := hL N (by omega) A hA
  have htotal : 16 * r k (N^2) ≤ N * r k N + S.card * (16 * r k N) := by
    rw [hsum]
    change 16 * (∑ i ∈ range N, b i) ≤ _
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ range N, (r k N + if r k N < 16 * b i then 16 * r k N else 0) := by
        apply sum_le_sum
        intro i hi
        have hc : b i ≤ r k N := hcap i hi
        split <;> omega
      _ = _ := by simp [sum_add_distrib, Finset.sum_ite_irrel, ← Finset.sum_filter, S]
  have hscaled := Nat.mul_le_mul_right (r k N) hs
  have hsmall : 8 * r k (N^2) ≤ N * r k N := by nlinarith
  refine ⟨N^2, by nlinarith, le_rfl, ?_⟩
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  calc
    _ = 2^(3*j) * (8 * r k (N^2)) := by ring
    _ ≤ 2^(3*j) * (N * r k N) := Nat.mul_le_mul_left _ hsmall
    _ = N * (2^(3*j) * r k N) := by ring
    _ ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_left N hd

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1
