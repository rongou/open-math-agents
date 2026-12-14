import OMAStatements.S_mo_369263

-- For k = R and K = L = C, the map s to the floor of Im (s I) takes the values 1 at the identity
-- and -1 at conjugation, so it is not constant and hence not in the range of baseChange.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369263.main) := fun h =>
  let ⟨_, hz⟩ := h ℝ ℂ ℂ fun s => ⌊(s .I).im⌋
  absurd ((congrFun hz 1).symm.trans (congrFun hz Complex.conjAe)) (by norm_num)
