import OMAStatements.S_oeis_a073923
import Mathlib

open OMA.S_oeis_a073923

namespace OMA.S_oeis_a073923

lemma next_one : next [1] = 2 := by
  classical
  unfold next
  have h : ∃ k : ℕ, 2 ^ k ∉ [1] ∧ ([1].sum + 2 ^ k).Prime :=
    ⟨1, by simp, by norm_num⟩
  rw [dif_pos h]
  have : Nat.find h = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by simp, by norm_num⟩, ?_⟩
    intro m hm
    have : m = 0 := by omega
    subst this
    simp
  rw [this]; norm_num

lemma a_two : a 2 = 2 := by
  change [1, next [1]].getD 1 0 = 2
  rw [next_one]
  rfl

lemma flip_two : flipStep 2 = 3 := by
  classical
  unfold flipStep
  have h : ∃ k : ℕ, 2 < 2 ^^^ 2 ^ k ∧ (2 ^^^ 2 ^ k).Prime :=
    ⟨0, by decide, by decide⟩
  rw [dif_pos h, (Nat.find_eq_zero h).2 (by decide)]
  decide

end OMA.S_oeis_a073923

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073923.main) := by
  intro h
  have h2 := h 2 le_rfl
  have hb2 : b 2 = 3 := flip_two
  have hb1 : b 1 = 2 := rfl
  norm_num [a_two, hb2, hb1] at h2
