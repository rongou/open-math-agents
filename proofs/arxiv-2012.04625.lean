import OMAStatements.S_arxiv_2012_04625
import Mathlib

open OMA.S_arxiv_2012_04625

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_04625.main := by
  intro b hb
  have R (k m : ℕ) (hm : m < b) : signFlip b (b * k + m) = -(b : ℤ) * signFlip b k + m := by
    unfold signFlip
    by_cases h : m ≠ 0 ∨ k ≠ 0
    · rw [add_comm, Nat.digits_add b (by omega) m k hm h]; simp only [Nat.ofDigits]; ring
    · simp_all [Nat.ofDigits]
  suffices ∀ N n n', n + n' ≤ N → signFlip b n = signFlip b n' → n = n' from ⟨fun n n' => this _ n n' le_rfl, R⟩
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
  intro n n' hN he
  have h0 : (0 : ℤ) < b := by omega
  rw [← Nat.div_add_mod n b, ← Nat.div_add_mod n' b, R _ _ (Nat.mod_lt _ (by omega)), R _ _ (Nat.mod_lt _ (by omega))] at he
  push_cast at he
  have := Int.emod_nonneg n h0.ne'
  have := Int.emod_nonneg n' h0.ne'
  have := Int.emod_lt_of_pos n h0
  have := Int.emod_lt_of_pos n' h0
  have hS : signFlip b (n / b) = signFlip b (n' / b) := by
    rcases lt_trichotomy (signFlip b (n / b)) (signFlip b (n' / b)) with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hS] at he
  have hm : n % b = n' % b := by zify; linarith
  obtain h5 | h5 := Nat.eq_zero_or_pos (n + n')
  · omega
  have := Nat.div_le_div_left (a := n) hb two_pos
  have := Nat.div_le_div_left (a := n') hb two_pos
  rw [← Nat.div_add_mod n b, ← Nat.div_add_mod n' b, ih _ _ (by omega) hS, hm]
