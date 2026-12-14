import OMAStatements.S_mo_511338
import Mathlib

/-!
At k = 1 the lower bound allows weights strictly between zero and one.
For the family consisting of the empty set and a two-element universe,
the proposed inequality at either element reduces to t ≤ t².
-/


open OMA.S_mo_511338

noncomputable def a : Finset (Finset (Fin 2)) := {∅, Finset.univ}

theorem b : KUnionClosed 1 a := by
  unfold KUnionClosed a
  decide +kernel

theorem c : a.sup id = Finset.univ := by decide +kernel

theorem d (i : Fin 2) (t : ℝ) (g : 0 < t) (j : t < 1) :
    ¬ t * ∑ S ∈ a.filter (fun S => i ∉ S), ∏ _j ∈ S, t ≤
      ∑ S ∈ a.filter (fun S => i ∈ S), ∏ _j ∈ S, t := by
  have e : a.filter (fun S => i ∉ S) = {∅} := by
    fin_cases i <;> decide +kernel
  have f : a.filter (fun S => i ∈ S) = {Finset.univ} := by
    fin_cases i <;> decide +kernel
  rw [e, f]
  simpa [sq] using not_le.mpr (show t * t < t by nlinarith [mul_pos g (sub_pos.mpr j)])


open OMA.S_mo_511338

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511338.main) := by
  intro h
  obtain ⟨i, k⟩ := h 2 1 a (by decide) (by decide) b c
    (fun _ => (1 / 2 : ℝ)) (by intro j; norm_num)
  exact d i (1 / 2) (by norm_num) (by norm_num) k
