import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2_H1_R1

open Nat Finset
open scoped Classical

/-- The unrestricted smooth-number lower bound at a fixed power cutoff. -/
def H1 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ d : ℝ, 0 < d ∧ ∃ B : ℕ, ∀ T ≥ B,
    d * T ≤ (((range (T / 2)).filter fun n =>
      n ∈ smoothNumbers (nthRoot s T + 1)).card : ℝ)

/-- For a divisor-closed set of positive integers, stripping factors supported
on M gives a coprime member. Outside an exceptional set of size at most εN,
the stripped factor is bounded by a constant depending only on M and ε. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 0 < K ∧
    ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ range N → 0 ∉ A →
      (∀ a ∈ A, ∀ b : ℕ, b ∣ a → b ∈ A) →
      (A.card : ℝ) ≤ ε * N + K * ((A.filter fun n => n.Coprime M).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2.H1 := by
  classical
  intro density strip M s hM hs
  obtain ⟨d, hd, B, hB⟩ := density s hs
  obtain ⟨K, hK, bound⟩ := strip M hM (d / 2) (by positivity)
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  refine ⟨(d / 2) / K, by positivity, B, fun T hT => ?_⟩
  let A := (range (T / 2)).filter fun n => n ∈ smoothNumbers (nthRoot s T + 1)
  have ha : ∀ n, n ∈ A ↔ n < T / 2 ∧ n ∈ smoothNumbers (nthRoot s T + 1) := by
    intro n
    simp [A]
  have hbound := bound T A (by
    intro n hn
    exact mem_range.mpr (((ha n).mp hn).1.trans_le (Nat.div_le_self _ _))) (by
    intro hn
    exact ne_zero_of_mem_smoothNumbers (((ha 0).mp hn).2) rfl) (by
    intro a haA b hba
    obtain ⟨hlt, hsm⟩ := (ha a).mp haA
    exact (ha b).mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsm.1) hba).trans_lt hlt,
      mem_smoothNumbers_of_dvd hsm hba⟩)
  have heq : (A.filter fun n => n.Coprime M) =
      ((range (T / 2)).filter fun n =>
        n.Coprime M ∧ n ∈ smoothNumbers (nthRoot s T + 1)) := by
    ext n
    simp only [mem_filter, ha, mem_range]
    tauto
  rw [heq] at hbound
  have hlow : d * T ≤ (A.card : ℝ) := hB T hT
  rw [div_mul_eq_mul_div, div_le_iff₀ hk]
  linarith [hlow.trans hbound, mul_comm (K : ℝ)
    ((((range (T / 2)).filter fun n =>
      n.Coprime M ∧ n ∈ smoothNumbers (nthRoot s T + 1)).card) : ℝ)]

end OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2_H1_R1
