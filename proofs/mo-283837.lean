import OMAStatements.S_mo_283837

open OMA.S_mo_283837

private lemma corner_ext {A : Type} [CommRing A] {n : ℕ} {e : Matrix (Fin n) (Fin n) A}
    {he : e * e = e} {M N : CornerRing A n e he} (h : M.val = N.val) : M = N := by
  cases M; cases N; congr

private lemma corner_mul_left {A : Type} [CommRing A] {n : ℕ} {e : Matrix (Fin n) (Fin n) A}
    {he : e * e = e} (M : CornerRing A n e he) : e * M.val = M.val := by
  calc e * M.val = e * (e * M.val * e) := by rw [M.prop]
    _ = (e * e) * M.val * e := by simp only [Matrix.mul_assoc]
    _ = e * M.val * e := by rw [he]
    _ = M.val := M.prop

private lemma corner_mul_right {A : Type} [CommRing A] {n : ℕ} {e : Matrix (Fin n) (Fin n) A}
    {he : e * e = e} (M : CornerRing A n e he) : M.val * e = M.val := by
  calc M.val * e = (e * M.val * e) * e := by rw [M.prop]
    _ = e * M.val * (e * e) := by simp only [Matrix.mul_assoc]
    _ = e * M.val * e := by rw [he]
    _ = M.val := M.prop

theorem OMA.solution : type_of% @OMA.S_mo_283837.main := by
  intro A _ n e he
  let P : Submodule A (Fin n → A) := LinearMap.range (Matrix.mulVecLin e)
  have hP_fix : ∀ x : P, e.mulVec x.1 = x.1 := by
    rintro ⟨v, w, rfl⟩
    change e.mulVec (e.mulVec w) = e.mulVec w
    rw [Matrix.mulVec_mulVec, he]
  let proj : (Fin n → A) →ₗ[A] P :=
    { toFun := fun w => ⟨e.mulVec w, ⟨w, rfl⟩⟩
      map_add' := fun w₁ w₂ => Subtype.ext (Matrix.mulVec_add e w₁ w₂)
      map_smul' := fun c w => Subtype.ext (Matrix.mulVec_smul e c w) }
  let toEndFun : CornerRing A n e he → Module.End A P := fun M =>
    { toFun := fun x => ⟨M.val.mulVec x.1, ⟨M.val.mulVec x.1, by
        change e.mulVec (M.val.mulVec x.1) = M.val.mulVec x.1
        rw [Matrix.mulVec_mulVec, corner_mul_left M]⟩⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add M.val x.1 y.1)
      map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul M.val c x.1) }
  let fromEndFun : Module.End A P → CornerRing A n e he := fun f =>
    let M : Matrix (Fin n) (Fin n) A := Matrix.toLin'.symm (P.subtype.comp (f.comp proj))
    have hM_apply : ∀ w : Fin n → A, M.mulVec w = (f (proj w)).1 := fun w => by
      change Matrix.toLin' M w = (f (proj w)).1
      simp [M]
    ⟨M, by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro w
      change (e * M * e).mulVec w = M.mulVec w
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM_apply, hP_fix (f (proj (e.mulVec w)))]
      have hproj : proj (e.mulVec w) = proj w := Subtype.ext (by
        change e.mulVec (e.mulVec w) = e.mulVec w
        rw [Matrix.mulVec_mulVec, he])
      rw [hproj, hM_apply]⟩
  refine ⟨{
    toFun := toEndFun
    invFun := fromEndFun
    left_inv := fun M => by
      apply corner_ext
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro w
      change (fromEndFun (toEndFun M)).val.mulVec w = M.val.mulVec w
      have h1 : (fromEndFun (toEndFun M)).val.mulVec w = (toEndFun M (proj w)).1 := by
        change Matrix.toLin' (Matrix.toLin'.symm (P.subtype.comp ((toEndFun M).comp proj))) w = _
        simp
      rw [h1]
      change M.val.mulVec (e.mulVec w) = M.val.mulVec w
      rw [Matrix.mulVec_mulVec, corner_mul_right M]
    right_inv := fun f => by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (fromEndFun f).val.mulVec x.1 = (f x).1
      have h1 : (fromEndFun f).val.mulVec x.1 = (f (proj x.1)).1 := by
        change Matrix.toLin' (Matrix.toLin'.symm (P.subtype.comp (f.comp proj))) x.1 = _
        simp
      rw [h1]
      have hpx : proj x.1 = x := Subtype.ext (hP_fix x)
      rw [hpx]
    map_mul' := fun M N => by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (M.val * N.val).mulVec x.1 = M.val.mulVec (N.val.mulVec x.1)
      rw [← Matrix.mulVec_mulVec]
    map_add' := fun M N => by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (M.val + N.val).mulVec x.1 = M.val.mulVec x.1 + N.val.mulVec x.1
      rw [Matrix.add_mulVec]
  }⟩
