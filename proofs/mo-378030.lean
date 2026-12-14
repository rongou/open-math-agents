import OMAStatements.S_mo_378030
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_378030.main := by
  intro N _ ⟨q, hq⟩ _ φ hφ ⟨K, hK, hid⟩
  obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall 0
  have h (t : ℝ) (ht : R < |t|) : (φ (q, t)).2 = t := by
    rw [hid]
    intro h
    have := hR ⟨_, h, rfl⟩
    simp at this
    linarith
  have hT : R < |(|R| + 1)| := by rw [abs_of_pos (by positivity)]; linarith [le_abs_self R]
  obtain ⟨t, ht⟩ := intermediate_value_univ (f := fun t => (φ (q, t)).2) (-(|R| + 1)) (|R| + 1) (by fun_prop) (show (0 : ℝ) ∈ Set.Icc _ _ by
    rw [Set.mem_Icc, h _ (by rwa [abs_neg]), h _ hT]; constructor <;> linarith [abs_nonneg R])
  exact ⟨_, ⟨(q, t), ⟨hq, trivial⟩, rfl⟩, trivial, ht⟩
