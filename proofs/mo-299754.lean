import OMAStatements.S_mo_299754

open OMA.S_mo_299754 MvPolynomial

-- Y = real part of the second coordinate vanishes at l = (1,0), where act l is the identity, so f = 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299754.main) := fun h =>
  let ⟨f, hf, law⟩ := h 1 (fun l => (l.1.2.re : ℂ)) ⟨X 2, isHomogeneous_X _ 2, by simp [Fin.sum_univ_four, pderiv_X], by simp [coords]⟩ fun hh => by simpa using congrFun hh ⟨(0, 1), by simp⟩
  hf (by ext z; simpa [act] using law ⟨(1, 0), by simp⟩ z)
