import OMAReductions.R_oeis_a046747_R1_H2_R1_H1_R1

open Finset Filter
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a046747_R1_H2_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk1
    norm_num at hk1
  obtain ⟨N, hN⟩ := h k hk_pos
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hnat := hN n hn
  dsimp only at hnat ⊢
  have hreal : (k : ℝ) * (((univ.filter fun B : Fin n → Fin (n + 1) → Bool =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => fun j => if B i j then (1 : ℝ) else 0)).card *
      2 ^ (n + 1) : ℕ) : ℝ)
      ≤ ((2 * (n + 2).choose 2 * 2 ^ ((n + 1) * n) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hS : (0 : ℝ) ≤ (((univ.filter fun B : Fin n → Fin (n + 1) → Bool =>
      (Function.Injective B ∧ ∀ i, B i ≠ fun _ => false) ∧
        ¬ LinearIndependent ℝ (fun i => fun j => if B i j then (1 : ℝ) else 0)).card *
      2 ^ (n + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith
