import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2

/-! Transfer a progression-free density bound from selected block lengths to all larger intervals. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2_H1_R1

open Erdos142

/-- A density estimate just at the prescribed sequence of block lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D : ℕ, ∀ n : ℕ, 1 ≤ n →
    let M := 2 ^ ((n + 2) ^ D)
    2 ^ (n + 2) * r k M < M

/-- Cover the interval by blocks of length M, padding the final block. -/
def H2 : Prop :=
  ∀ k M N : ℕ, 4 ≤ k → 0 < M → M ≤ N →
    M * r k N ≤ 2 * N * r k M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2.H1 := by
  intro sparse blocks k hk
  obtain ⟨D, hD⟩ := sparse k hk
  refine ⟨D, ?_⟩
  intro t N ht hN
  let n := Nat.log 2 t
  let M := 2 ^ ((n + 2) ^ D)
  have hn : 1 ≤ n := by
    dsimp [n]
    exact (Nat.le_log_of_pow_le (by decide) (by simpa using ht))
  have hM : 0 < M := by dsimp [M]; positivity
  have hscale : 2 ^ (n + 2) * r k M < M := hD n hn
  have ht' : t < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide) t
  have htM : 2 * t * r k M < M := by
    apply lt_of_le_of_lt _ hscale
    apply Nat.mul_le_mul_right
    rw [pow_succ]
    omega
  have hcover := Nat.mul_le_mul_left t (blocks k M N hk hM hN)
  have hstrict := Nat.mul_lt_mul_of_pos_left htM (lt_of_lt_of_le hM hN)
  by_contra! h
  have hbad := Nat.mul_le_mul_left M h
  nlinarith only [hcover, hstrict, hbad]

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2_H1_R1
