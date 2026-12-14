import OMAStatements.S_mo_507847

open scoped TensorProduct

namespace OMA.Mo507847

open OMA.S_mo_507847

universe u v

private theorem arrows {S : Type u} [CommRing S] (m n : Mat₂ S) :
    Function.Bijective (matrixToBundleArrow (m := m) (n := n)) := by
  let f := Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := S)
  have he (g : GL₂ S) (j : Fin 2) :
      (f g).toLinearEquiv (m.col j) = ((g : Mat₂ S) * m).col j := by
    change (Matrix.GeneralLinearGroup.toLin g).val (m.col j) = _
    rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply,
      ← Matrix.mulVec_single_one m j, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  constructor
  · intro a b h
    apply Subtype.ext
    apply f.injective
    apply Units.ext
    exact congrArg LinearEquiv.toLinearMap (congrArg Subtype.val h)
  · intro e
    let g : GL₂ S := f.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e.val)
    have hg : (f g).toLinearEquiv = e.val := by
      change (f (f.symm _)).toLinearEquiv = _
      rw [MulEquiv.apply_symm_apply]
      ext x
      rfl
    have hm : (g : Mat₂ S) * m = n := by
      ext i j
      exact congrFun ((he g j).symm.trans ((congrFun (congrArg DFunLike.coe hg) (m.col j)).trans
        (e.property j))) i
    exact ⟨⟨g, hm⟩, Subtype.ext hg⟩

private theorem tensorChange_smul {D A B : Type*} [CommRing D] [CommRing A] [CommRing B]
    [Algebra D A] [Algebra D B] {E : Type*} [AddCommGroup E] [Module D E]
    (f : A ≃ₐ[D] B) (a : A) (z : A ⊗[D] E) :
    let t := TensorProduct.congr f.toLinearEquiv (LinearEquiv.refl D E)
    t (a • z) = f a • t z := by
  dsimp only
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b e => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp [smul_add, hx, hy]

private noncomputable def awayChange {D : Type*} [CommRing D] (a b : D)
    (hab : a ∣ b ^ 2) (hba : b ∣ a ^ 2) :
    Localization.Away a ≃ₐ[D] Localization.Away b := by
  have ha : IsUnit (algebraMap D (Localization.Away b) a) :=
    (IsLocalization.Away.algebraMap_isUnit_iff b).2 ⟨2, hab⟩
  have hb : IsUnit (algebraMap D (Localization.Away a) b) :=
    (IsLocalization.Away.algebraMap_isUnit_iff a).2 ⟨2, hba⟩
  letI : IsLocalization.Away (a * b) (Localization.Away a) :=
    IsLocalization.Away.mul_of_isUnit a b hb
  letI : IsLocalization.Away (a * b) (Localization.Away b) :=
    IsLocalization.Away.mul_of_isUnit' a b ha
  exact IsLocalization.algEquiv (Submonoid.powers (a * b)) _ _

private theorem locally {R : Type u} [CommRing R] {E : Type v}
    [AddCommGroup E] [Module (DualNumber R) E]
    (h : LocallyFreeRankTwo (DualNumber R) E) (sections : Fin 2 → E) :
    IsLocallyRepresented (R := R) E sections := by
  intro p
  let f := (TrivSqZeroExt.fstHom R R R).toRingHom
  obtain ⟨s, hs, ⟨e⟩⟩ := h (PrimeSpectrum.comap f p)
  let r : R := s.fst
  refine ⟨r, hs, ?_⟩
  let a := algebraMap R (DualNumber R) r
  let d := s - a
  have hfst : d.fst = 0 := sub_self _
  have hd : d ^ 2 = 0 := by
    apply TrivSqZeroExt.ext
    · simp [pow_two, TrivSqZeroExt.fst_mul, hfst]
    · simp [pow_two, TrivSqZeroExt.snd_mul, hfst]
  have hab : a ∣ s ^ 2 := ⟨a + 2 * d, by
    calc
      s ^ 2 = (a + d) ^ 2 := by rw [show a + d = s by simp [d]]
      _ = a * (a + 2 * d) + d ^ 2 := by ring
      _ = _ := by rw [hd, add_zero]⟩
  have hba : s ∣ a ^ 2 := ⟨s - 2 * d, by
    calc
      a ^ 2 = (s - d) ^ 2 := by rw [show s - d = a by simp [d]]
      _ = s * (s - 2 * d) + d ^ 2 := by ring
      _ = _ := by rw [hd, add_zero]⟩
  let k := awayChange a s hab hba
  let T := Localization.Away a
  let t := TensorProduct.congr k.toLinearEquiv (LinearEquiv.refl (DualNumber R) E)
  let q := RingEquiv.piCongrRight (fun _ : Fin 2 => k.toRingEquiv)
  let e' : (Fin 2 → T) ≃ₗ[T] (T ⊗[DualNumber R] E) :=
    { (q.toAddEquiv.trans e.symm.toAddEquiv).trans t.symm.toAddEquiv with
      map_smul' := by
        intro c x
        change t.symm (e.symm (q (c • x))) = c • t.symm (e.symm (q x))
        have hq : q (c • x) = k c • q x := by
          funext i
          exact k.map_mul c (x i)
        apply t.injective
        rw [hq, LinearEquiv.map_smul, t.apply_symm_apply, tensorChange_smul,
          t.apply_symm_apply] }
  exact ⟨fun i j => e'.symm ((1 : T) ⊗ₜ[DualNumber R] sections j) i, e',
    fun j => e'.apply_symm_apply _⟩

end OMA.Mo507847

theorem OMA.solution : type_of% @OMA.S_mo_507847.main := by
  intro R _ _
  exact ⟨OMA.Mo507847.arrows, fun E _ _ h sections => OMA.Mo507847.locally h sections⟩
