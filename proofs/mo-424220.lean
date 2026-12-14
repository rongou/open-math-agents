import OMAStatements.S_mo_424220

private lemma pairing_single_true {R : Type} [CommRing R] (x : OMA.S_mo_424220.H1 R) (n : ℕ) :
    OMA.S_mo_424220.intersectionPairing R x (Finsupp.single (n, true) 1) = x (n, false) := by
  unfold OMA.S_mo_424220.intersectionPairing
  rw [Finsupp.linearCombination_apply]
  rw [Finsupp.sum, LinearMap.sum_apply]
  have hterm : ∀ p : ℕ × Bool,
      (x p • OMA.S_mo_424220.basisPairing R p) (Finsupp.single (n, true) 1) =
        if p = (n, false) then x (n, false) else 0 := by
    intro ⟨m, b⟩
    cases b with
    | false =>
      simp only [LinearMap.smul_apply, OMA.S_mo_424220.basisPairing, Bool.false_eq_true, ↓reduceIte,
        Finsupp.lapply_apply, Finsupp.single_apply, Prod.mk.injEq, and_true, smul_eq_mul]
      by_cases h : m = n
      · subst h; simp
      · simp [h, Ne.symm h]
    | true =>
      simp only [LinearMap.smul_apply, OMA.S_mo_424220.basisPairing, ↓reduceIte,
        LinearMap.neg_apply, Finsupp.lapply_apply, Finsupp.single_apply, Prod.mk.injEq,
        Bool.true_eq_false, and_false, ↓reduceIte, neg_zero, smul_zero]
  simp_rw [hterm]
  by_cases hmem : (n, false) ∈ x.support
  · simp [Finset.sum_ite_eq', hmem]
  · simp [Finsupp.notMem_support_iff.mp hmem]

private lemma pairing_single_false {R : Type} [CommRing R] (x : OMA.S_mo_424220.H1 R) (n : ℕ) :
    OMA.S_mo_424220.intersectionPairing R x (Finsupp.single (n, false) 1) = - x (n, true) := by
  unfold OMA.S_mo_424220.intersectionPairing
  rw [Finsupp.linearCombination_apply]
  rw [Finsupp.sum, LinearMap.sum_apply]
  have hterm : ∀ p : ℕ × Bool,
      (x p • OMA.S_mo_424220.basisPairing R p) (Finsupp.single (n, false) 1) =
        if p = (n, true) then - x (n, true) else 0 := by
    intro ⟨m, b⟩
    cases b with
    | false =>
      simp only [LinearMap.smul_apply, OMA.S_mo_424220.basisPairing, Bool.false_eq_true, ↓reduceIte,
        Finsupp.lapply_apply, Finsupp.single_apply, Prod.mk.injEq, Bool.false_eq_true, and_false,
        ↓reduceIte, smul_zero]
    | true =>
      simp only [LinearMap.smul_apply, OMA.S_mo_424220.basisPairing, ↓reduceIte,
        LinearMap.neg_apply, Finsupp.lapply_apply, Finsupp.single_apply, Prod.mk.injEq, and_true,
        smul_eq_mul]
      by_cases h : m = n
      · subst h; simp
      · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hmem : (n, true) ∈ x.support
  · simp [Finset.sum_ite_eq', hmem]
  · simp [Finsupp.notMem_support_iff.mp hmem]

theorem OMA.solution : type_of% @OMA.S_mo_424220.main := by
  intro R _ _
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    ext ⟨n, b⟩
    cases b with
    | false =>
      have h := pairing_single_true x n
      rw [hx] at h
      simpa using h.symm
    | true =>
      have h := pairing_single_false x n
      rw [hx] at h
      simp at h
      exact h
  · intro hsurj
    let φ : OMA.S_mo_424220.H1 R →ₗ[R] R :=
      Finsupp.linearCombination R (fun _ : ℕ × Bool => (1 : R))
    obtain ⟨x, hx⟩ := hsurj φ
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (x.support.image Prod.fst)
    have hnot : (n, false) ∉ x.support := by
      intro hmem
      exact hn (Finset.mem_image.mpr ⟨(n, false), hmem, rfl⟩)
    have hx0 : x (n, false) = 0 := Finsupp.notMem_support_iff.mp hnot
    have h1 : OMA.S_mo_424220.intersectionPairing R x (Finsupp.single (n, true) 1) = 1 := by
      rw [hx]
      simp [φ]
    rw [pairing_single_true, hx0] at h1
    exact zero_ne_one h1
