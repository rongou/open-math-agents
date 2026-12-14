import OMAReductions.R_oeis_a339607_R1
import Mathlib

-- Step oeis-a339607.R1.H1: hypothesis H1 of reduction oeis-a339607.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a339607


namespace OMA.AuxStep
open OMA.S_oeis_a339607

theorem next_not_mem (L : List ℕ) : next L ∉ L := by
  have hne : {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.digits 2 (wt (L.getLastD 0)) <:+: Nat.digits 2 m}.Nonempty := by
    refine ⟨2 ^ L.sum * max (wt (L.getLastD 0)) 1, ?_, ?_, ?_⟩
    · positivity
    · intro h
      have h1 : 2 ^ L.sum ≤ 2 ^ L.sum * max (wt (L.getLastD 0)) 1 :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h2 := List.le_sum_of_mem h
      have h3 : L.sum < 2 ^ L.sum := Nat.lt_two_pow_self
      omega
    · rcases Nat.eq_zero_or_pos (wt (L.getLastD 0)) with h | h
      · rw [h]; simp
      · have : max (wt (L.getLastD 0)) 1 = wt (L.getLastD 0) := by omega
        rw [this, Nat.digits_base_pow_mul (by norm_num : 1 < 2) h]
        exact (List.suffix_append _ _).isInfix
  exact (Nat.sInf_mem hne).2.1

theorem terms_ne : ∀ n, terms n ≠ [] := by
  intro n; cases n <;> simp [terms]

theorem terms_sub (i : ℕ) : ∀ d, ∀ x ∈ terms i, x ∈ terms (i + d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih => intro x hx; simp [← Nat.add_assoc, terms, ih x hx]

theorem last_mem (n : ℕ) : (terms n).getLastD 0 ∈ terms n := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (terms_ne n)]
  simp

theorem key (i j : ℕ) (h : i < j) : (terms i).getLastD 0 ≠ (terms j).getLastD 0 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, j' = i + d := ⟨j' - i, by omega⟩
  intro heq
  have h1 := terms_sub i d _ (last_mem i)
  have h2 : (terms (i + d + 1)).getLastD 0 = next (terms (i + d)) := by
    simp [terms]
  rw [h2] at heq
  rw [heq] at h1
  exact next_not_mem _ h1

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a339607_R1.H1 := by
  unfold OMA.R_oeis_a339607_R1.H1 OMA.S_oeis_a339607.a
  intro n m hn hm h
  rcases lt_trichotomy n m with h1 | h1 | h1
  · exact absurd h (OMA.AuxStep.key (n-1) (m-1) (by omega))
  · exact h1
  · exact absurd h.symm (OMA.AuxStep.key (m-1) (n-1) (by omega))
