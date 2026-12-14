import OMAStatements.S_mo_448808

open OMA.S_mo_448808

theorem OMA.solution : type_of% @OMA.S_mo_448808.main := by
  refine ⟨?_, ?_⟩
  · intro M F _ _ P hP b
    have hid : ∀ x (v : F x), P x x v = v := by
      intro x v
      apply (P x x).injective
      rw [hP x x x v]
    let φ : parallelEnd M F P →ₐ[ℝ] Module.End ℝ (F b) :=
      (Pi.evalAlgHom ℝ (fun x => Module.End ℝ (F x)) b).comp (parallelEnd M F P).val
    have hbij : Function.Bijective φ := by
      constructor
      · intro s t hst
        have hst' : s.val b = t.val b := hst
        apply Subtype.ext
        funext x
        apply LinearMap.ext
        intro v
        have hs := s.property b x (P x b v)
        have ht := t.property b x (P x b v)
        rw [hP x b x v, hid x v] at hs ht
        rw [← hs, ← ht, hst']
      · intro f
        refine ⟨⟨fun x => (P b x).toLinearMap ∘ₗ f ∘ₗ (P x b).toLinearMap, ?_⟩, ?_⟩
        · intro x y v
          change P x y (P b x (f (P x b v))) = P b y (f (P y b (P x y v)))
          rw [hP b x y, hP x y b]
        · apply LinearMap.ext
          intro v
          change P b b (f (P b b v)) = f v
          rw [hid b v, hid b]
    exact ⟨AlgEquiv.ofBijective φ hbij, fun s => rfl⟩
  · refine ⟨(LinearMap.inl ℝ ℝ ℝ) ∘ₗ (LinearMap.snd ℝ ℝ ℝ),
      (LinearMap.inr ℝ ℝ ℝ) ∘ₗ (LinearMap.fst ℝ ℝ ℝ), ?_⟩
    intro h
    have h2 := congrArg (fun g : Module.End ℝ (ℝ × ℝ) => (g (1, 0)).1) h
    simp at h2
