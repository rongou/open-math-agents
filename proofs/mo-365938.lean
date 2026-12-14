import OMAStatements.S_mo_365938

open OMA.S_mo_365938
open AlgebraicGeometry CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_365938.main := by
  intro h
  let A := CommRingCat.of ℂ
  let B := CommRingCat.of (MvPolynomial Unit ℂ)
  let c : A ⟶ B := CommRingCat.ofHom (algebraMap ℂ (MvPolynomial Unit ℂ))
  let e₀ : B ⟶ A := CommRingCat.ofHom (MvPolynomial.eval (fun _ : Unit => (0 : ℂ)))
  let e₁ : B ⟶ A := CommRingCat.ofHom (MvPolynomial.eval (fun _ : Unit => (1 : ℂ)))
  have hc₀ : c ≫ e₀ = 𝟙 A := by
    ext r
    change MvPolynomial.eval (fun _ : Unit => (0 : ℂ)) (MvPolynomial.C r) = r
    simp
  have hc₁ : c ≫ e₁ = 𝟙 A := by
    ext r
    change MvPolynomial.eval (fun _ : Unit => (1 : ℂ)) (MvPolynomial.C r) = r
    simp
  have hft : LocallyOfFiniteType (Spec.map c) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    change (algebraMap ℂ (MvPolynomial Unit ℂ)).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hd : Disjoint (Set.range (Spec.map e₀)) (Set.range (Spec.map e₁)) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    have hi := congrArg PrimeSpectrum.asIdeal hy
    have hx : MvPolynomial.X () ∈ (Spec.map e₀ x : PrimeSpectrum B).asIdeal := by
      change MvPolynomial.eval (fun _ : Unit => (0 : ℂ)) (MvPolynomial.X ()) ∈ x.asIdeal
      simp
    have hy' : MvPolynomial.X () ∈ (Spec.map e₁ y : PrimeSpectrum B).asIdeal := hi ▸ hx
    change MvPolynomial.eval (fun _ : Unit => (1 : ℂ)) (MvPolynomial.X ()) ∈ y.asIdeal at hy'
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using hy') isUnit_one)
  have he := Scheme.isEmpty_pullback (Spec.map e₀) (Spec.map e₁) hd
  have hh := h (Spec A) (Spec A) (Spec B) (𝟙 _) (𝟙 _) (Spec.map c)
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
    (by infer_instance)
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
    (by infer_instance)
    hft (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
    (Spec.map e₀) (Spec.map e₁) (by rw [← Spec.map_comp, hc₀, Spec.map_id])
    (by rw [← Spec.map_comp, hc₁, Spec.map_id])
  exact he.false hh.toNonempty.some
