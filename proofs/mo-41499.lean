import OMAStatements.S_mo_41499

open OMA.S_mo_41499

universe u

lemma oma41499_homotopic_mul {X : Type u} [TopologicalSpace X]
    {f₀ f₁ g₀ g₁ : C(X, Circle)}
    (hf : f₀.Homotopic f₁) (hg : g₀.Homotopic g₁) :
    (f₀ * g₀).Homotopic (f₁ * g₁) := by
  rcases hf with ⟨F⟩
  rcases hg with ⟨H⟩
  refine ⟨{
    toContinuousMap := F.toContinuousMap * H.toContinuousMap
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    exact congrArg₂ (fun a b : Circle => a * b) (F.map_zero_left x) (H.map_zero_left x)
  · intro x
    exact congrArg₂ (fun a b : Circle => a * b) (F.map_one_left x) (H.map_one_left x)

lemma oma41499_wedgeFold_apply (z : CircleWedge) :
    wedgeFold z = wedgeLeft z * wedgeRight z := by
  classical
  change (if z.val.1 = 1 then z.val.2 else z.val.1) = z.val.1 * z.val.2
  by_cases h : z.val.1 = 1
  · simp [h]
  · have hz : z.val.2 = 1 := z.property.resolve_left h
    simp [h, hz]

theorem OMA.solution : type_of% @OMA.S_mo_41499.main := by
  let G (X : Type _) (t : TopologicalSpace X) : CommGroup (@CircleClasses X t) := by
    letI := t
    let c : Con C(X, Circle) :=
      { toSetoid := circleHomotopySetoid X
        mul' := fun hf hg => oma41499_homotopic_mul hf hg }
    exact Con.commGroup c
  refine ⟨G, ?_, ?_⟩
  · intro X t
    refine ⟨fun _ _ => rfl, rfl, fun _ => rfl, ?_⟩
    intro f g w hf hg
    have hw : wedgeFold.comp w = wedgeLeft.comp w * wedgeRight.comp w :=
      DFunLike.ext _ _ (fun x => oma41499_wedgeFold_apply (w x))
    rw [hw]
    change classOf (wedgeLeft.comp w * wedgeRight.comp w) = classOf (f * g)
    exact Quotient.sound (s := circleHomotopySetoid X) (oma41499_homotopic_mul hf hg)
  · intro X Y tX tY k
    let pull : CircleClasses Y → CircleClasses X :=
      Quotient.lift (s := circleHomotopySetoid Y) (fun f => classOf (f.comp k)) (by
        intro f g h
        change f.Homotopic g at h
        exact Quotient.sound (s := circleHomotopySetoid X)
          (h.comp (ContinuousMap.Homotopic.refl k)))
    refine ⟨{ toFun := pull, map_one' := ?_, map_mul' := ?_ }, ?_⟩
    · rfl
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro f g
      rfl
    · intro f
      rfl
