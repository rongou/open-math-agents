import OMAReductions.R_mo_475391_R1

/-!
`largest A` is the maximum of the finite image of `bestForColumns A`, so it is a value
`bestForColumns A σ = matrixWord A (descendingRows A σ) σ`.
-/

namespace OMA.P_mo475391H2F1h

open OMA.S_mo_475391

theorem sol : OMA.R_mo_475391_R1.H2 := by
  intro m n A
  have hmem : largest A ∈ Finset.univ.image (bestForColumns A) := Finset.max'_mem _ _
  obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp hmem
  exact ⟨descendingRows A σ, σ, hσ.symm⟩

end OMA.P_mo475391H2F1h

theorem OMA.solution : OMA.R_mo_475391_R1.H2 := OMA.P_mo475391H2F1h.sol
