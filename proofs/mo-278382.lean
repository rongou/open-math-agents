import OMAStatements.S_mo_278382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278382.main := by
  classical
  refine ⟨Set.Ioo 0 1, Set.Ioo 2 3, Set.indicator (Set.Ioo 2 3) (fun _ => 1),
    isOpen_Ioo, isOpen_Ioo, ?_, ?_, ?_⟩
  · refine ⟨?_, 0, 1, ∅, fun x hx _ => ?_⟩
    · refine (continuousOn_const (c := (0:ℝ))).congr fun x hx => ?_
      have : x ∉ Set.Ioo (2:ℝ) 3 := fun h => by linarith [hx.2, h.1]
      simp [Set.indicator_of_notMem this]
    · have : x ∉ Set.Ioo (2:ℝ) 3 := fun h => by linarith [hx.2, h.1]
      simp [Set.indicator_of_notMem this]
  · refine ⟨?_, 1, 1, ∅, fun x hx _ => ?_⟩
    · refine (continuousOn_const (c := (1:ℝ))).congr fun x hx => ?_
      simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_mem hx]
  · rintro ⟨-, p, q, S, h⟩
    have hp : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine ((Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).sdiff S.finite_toSet).mono ?_
      intro x ⟨hx, hxS⟩
      obtain ⟨hq, hf⟩ := h x (Or.inl hx) hxS
      have : x ∉ Set.Ioo (2:ℝ) 3 := fun h => by linarith [hx.2, h.1]
      rw [Set.indicator_of_notMem this] at hf
      have := (div_eq_zero_iff.mp hf.symm).resolve_right hq
      exact this
    obtain ⟨x, hx, hxS⟩ :=
      ((Set.Ioo_infinite (show (2:ℝ) < 3 by norm_num)).sdiff S.finite_toSet).nonempty
    obtain ⟨-, hf⟩ := h x (Or.inr hx) hxS
    rw [Set.indicator_of_mem hx, hp] at hf
    simp at hf
