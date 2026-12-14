import OMAStatements.S_arxiv_2112_10140
import Mathlib

open OMA.S_arxiv_2112_10140

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  obtain ⟨N, hN⟩ := hb
  obtain ⟨m, hm⟩ := hnil
  let a : ℕ → V := fun n => Nat.rec v (fun i x => step A α i x + b i) n
  have ha : ∀ n, a (n + 1) = step A α n (a n) + b n := fun n => rfl
  have hstep : ∀ M j : ℕ, step A α (p * M + j) = step A α j := by
    intro M j
    simp [step, CharP.cast_eq_zero k p]
  have hL : ∀ M, N ≤ M → ∀ j, a (p * M + j) = transition A α j (a (p * M)) := by
    intro M hM j
    induction j with
    | zero => simp [transition]
    | succ j ih =>
      have hb0 : b (p * M + j) = 0 := hN _ (le_trans hM (le_trans (Nat.le_mul_of_pos_left M hp) (Nat.le_add_right _ _)))
      rw [← add_assoc, ha, ih, hb0, add_zero, hstep, transition, Module.End.mul_apply]
  have hT : ∀ i, a (p * (N + i)) = (transition A α p ^ i) (a (p * N)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hL (N + i) (Nat.le_add_right _ _) p
      rw [show p * (N + (i + 1)) = p * (N + i) + p by ring, this, ih, pow_succ',
        Module.End.mul_apply]
  have hz : ∀ M, N + m ≤ M → a (p * M) = 0 := by
    intro M hM
    obtain ⟨i, rfl⟩ : ∃ i, M = N + i := ⟨M - N, by omega⟩
    rw [hT, pow_eq_zero_of_le (by omega : m ≤ i) hm]
    rfl
  refine ⟨a, ⟨⟨p * (N + m), fun n hn => ?_⟩, rfl, ha⟩, ?_⟩
  · have h1 : N + m ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hn)
    have h2 := hL (n / p) (by omega) (n % p)
    rw [Nat.div_add_mod] at h2
    rw [h2, hz _ h1, map_zero]
  · rintro a' ⟨-, h0, hrec⟩
    funext n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hrec, ih, ha]
