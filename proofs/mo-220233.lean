import OMAStatements.S_mo_220233

open OMA.S_mo_220233

theorem OMA.solution : type_of% @OMA.S_mo_220233.main := by
  intro F k n _ _ _ _ _ _ ι G A hAG hcomm
  have hinj : Function.Injective (Matrix.GeneralLinearGroup.map (n := n) ι) := by
    intro a b hab
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have h := congrArg (fun g : GL n k => (g : Matrix n n k) i j) hab
    simp only [Matrix.GeneralLinearGroup.map_apply] at h
    exact ι.injective h
  refine ⟨A.map (Matrix.GeneralLinearGroup.map ι), ?_, ?_, ?_, ?_⟩
  · exact (Subgroup.map_le_iff_le_comap).mpr hAG
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    exact (hcomm a ha b hb).map _
  · exact Subgroup.comap_map_eq_self_of_injective hinj A
  · refine ⟨{P | ∀ y ∈ A.map (Matrix.GeneralLinearGroup.map ι),
        MvPolynomial.eval₂ ι (fun ij : n × n => (y : Matrix n n k) ij.1 ij.2) P = 0}, ?_⟩
    intro x
    constructor
    · intro hx P hP
      exact hP x hx
    · intro hx
      by_contra hxH
      have hex : ∀ a : A, ∃ ij : n × n,
          (x : Matrix n n k) ij.1 ij.2 ≠ ι ((a.1 : Matrix n n F) ij.1 ij.2) := by
        intro a
        by_contra hne
        push_neg at hne
        apply hxH
        refine ⟨a.1, a.2, ?_⟩
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        rw [Matrix.GeneralLinearGroup.map_apply]
        exact (hne (i, j)).symm
      choose f hf using hex
      haveI : Fintype A := Fintype.ofFinite A
      let P : MvPolynomial (n × n) F := ∏ a : A,
        (MvPolynomial.X (f a) - MvPolynomial.C ((a.1 : Matrix n n F) (f a).1 (f a).2))
      have hev : ∀ z : GL n k, MvPolynomial.eval₂ ι
          (fun ij : n × n => (z : Matrix n n k) ij.1 ij.2) P =
          ∏ a : A, ((z : Matrix n n k) (f a).1 (f a).2 - ι ((a.1 : Matrix n n F) (f a).1 (f a).2)) := by
        intro z
        simp only [P, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
          MvPolynomial.eval₂_C]
      have hP : P ∈ {P : MvPolynomial (n × n) F | ∀ y ∈ A.map (Matrix.GeneralLinearGroup.map ι),
          MvPolynomial.eval₂ ι (fun ij : n × n => (y : Matrix n n k) ij.1 ij.2) P = 0} := by
        rintro y ⟨b, hb, rfl⟩
        rw [hev]
        apply Finset.prod_eq_zero (Finset.mem_univ ⟨b, hb⟩)
        simp [Matrix.GeneralLinearGroup.map_apply]
      have h0 := hx P hP
      rw [hev] at h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨a, _, ha⟩ := h0
      exact hf a (sub_eq_zero.mp ha)
