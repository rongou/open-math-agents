import OMAStatements.S_oeis_a385736
import Mathlib.Tactic

open OMA.S_oeis_a385736

theorem OMA.solution : type_of% @OMA.S_oeis_a385736.main := by
  have ht (n : ℕ) : 2 * triangular n = n * (n + 1) := by
    unfold triangular
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]; ring
  intro n
  constructor
  · intro hn
    by_contra he
    apply hn
    by_cases b : n < 11
    · have small : ∀ m : Fin 11, ¬ exceptional (triangular m) →
          ∃ i j k : Fin 7, fits (triangular m) i j k := by
        unfold exceptional fits triangular
        decide
      obtain ⟨i, j, k, h⟩ := small ⟨n, b⟩ he
      exact ⟨i, j, k, h⟩
    · obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3*k+11 ∨ n = 3*k+12 ∨ n = 3*k+13 :=
        ⟨(n-11)/3, by omega⟩
      · refine ⟨2*k+7, 2*k+7, k+4, ?_⟩
        have := ht (2*k+7); have := ht (k+4); have := ht (3*k+11)
        unfold fits; (repeat' apply And.intro) <;> nlinarith
      · refine ⟨2*k+8, 2*k+8, k+3, ?_⟩
        have := ht (2*k+8); have := ht (k+3); have := ht (3*k+12)
        unfold fits; (repeat' apply And.intro) <;> nlinarith
      · refine ⟨2*k+8, 2*k+9, k+4, ?_⟩
        have := ht (2*k+8); have := ht (2*k+9); have := ht (k+4); have := ht (3*k+13)
        unfold fits; (repeat' apply And.intro) <;> nlinarith
  · intro he ⟨i, j, k, h⟩
    have hp : triangular n ≤ 55 := by
      rcases he with h | h | h | h | h | h <;> omega
    have hn : n < 11 := by nlinarith [ht n]
    have small : ∀ m : Fin 11, exceptional (triangular m) →
        ∀ i j k : Fin 7, ¬ fits (triangular m) i j k := by
      unfold exceptional fits triangular
      decide
    rcases h with ⟨hs, hk, hj, hi⟩
    have b (l : ℕ) (hl : 2 * triangular l ≤ 55) : l < 7 := by
      by_contra! hb
      have : 7 * 8 ≤ l * (l+1) := Nat.mul_le_mul hb (by omega)
      have := ht l
      omega
    exact small ⟨n, hn⟩ he ⟨i, b i (by omega)⟩ ⟨j, b j (by omega)⟩
      ⟨k, b k (by omega)⟩ ⟨hs, hk, hj, hi⟩
