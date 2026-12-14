import OMAReductions.R_mo_52552_R1

theorem OMA.solution : OMA.R_mo_52552_R1.H1 := by
  intro G _ _ hs hH
  by_contra hG
  rw [not_subsingleton_iff_nontrivial] at hG
  have e := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)
  have h1 : Subsingleton (TensorProduct ℤ (Additive (Abelianization G)) (Rep.trivial ℤ G ℤ)) :=
    e.symm.toEquiv.subsingleton
  have h2 : Subsingleton (TensorProduct ℤ (Additive (Abelianization G)) ℤ) := h1
  have h3 : Subsingleton (Additive (Abelianization G)) :=
    (TensorProduct.rid ℤ (Additive (Abelianization G))).symm.toEquiv.subsingleton
  have h4 : Subsingleton (Abelianization G) := Additive.ofMul.subsingleton
  have h5 := IsSolvable.commutator_lt_top_of_nontrivial G
  have h6 : commutator G = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : Abelianization.of x = Abelianization.of 1 := Subsingleton.elim _ _
    rw [map_one] at this
    exact (QuotientGroup.eq_one_iff x).mp this
  rw [h6] at h5
  exact lt_irrefl _ h5
