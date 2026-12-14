import OMAStatements.S_mo_474198

open OMA.S_mo_474198

namespace OMA.P_mo_474198

open Module LinearMap in
theorem key {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f g : V →ₗ[K] W)
    (h : finrank K (range f) = finrank K (range g)) :
    ∃ (eV : V ≃ₗ[K] V) (eW : W ≃ₗ[K] W), ∀ v, g v = eW (f (eV v)) := by
  classical
  obtain ⟨Cf, hf⟩ := (ker f).exists_isCompl
  obtain ⟨Cg, hg⟩ := (ker g).exists_isCompl
  obtain ⟨Df, hDf⟩ := (range f).exists_isCompl
  obtain ⟨Dg, hDg⟩ := (range g).exists_isCompl
  have r1 := f.finrank_range_add_finrank_ker
  have r2 := g.finrank_range_add_finrank_ker
  have c1 := Submodule.finrank_add_eq_of_isCompl hDf
  have c2 := Submodule.finrank_add_eq_of_isCompl hDg
  let α : ker g ≃ₗ[K] ker f := LinearEquiv.ofFinrankEq _ _ (by omega)
  let φ : range g ≃ₗ[K] range f := LinearEquiv.ofFinrankEq _ _ h.symm
  let β : Df ≃ₗ[K] Dg := LinearEquiv.ofFinrankEq _ _ (by omega)
  have mk : ∀ (u : V →ₗ[K] W) (C : Submodule K V) (hC : IsCompl (ker u) C),
      ∃ e : C ≃ₗ[K] range u, ∀ c, (e c : W) = u c := by
    intro u C hC
    refine ⟨(Submodule.quotientEquivOfIsCompl _ _ hC).symm.trans u.quotKerEquivRange,
      fun c => ?_⟩
    have hs : (Submodule.quotientEquivOfIsCompl _ _ hC).symm c = Submodule.Quotient.mk (c : V) :=
      (LinearEquiv.symm_apply_eq _).2
        (Submodule.quotientEquivOfIsCompl_apply_mk_right hC c).symm
    rw [LinearEquiv.trans_apply, hs, LinearMap.quotKerEquivRange_apply_mk]
  obtain ⟨ef, hef⟩ := mk f Cf hf
  obtain ⟨eg, heg⟩ := mk g Cg hg
  let eV : V ≃ₗ[K] V := (Submodule.prodEquivOfIsCompl _ _ hg).symm.trans
    ((α.prodCongr (eg.trans (φ.trans ef.symm))).trans (Submodule.prodEquivOfIsCompl _ _ hf))
  let eW : W ≃ₗ[K] W := (Submodule.prodEquivOfIsCompl _ _ hDf).symm.trans
    ((φ.symm.prodCongr β).trans (Submodule.prodEquivOfIsCompl _ _ hDg))
  have hW : ∀ y : range f, eW y = (φ.symm y : W) := fun y => by
    simp only [eW, LinearEquiv.trans_apply, Submodule.prodEquivOfIsCompl_symm_apply_left,
      LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_zero, add_zero]
  refine ⟨eV, eW, fun v => ?_⟩
  have hv : v = Submodule.prodEquivOfIsCompl _ _ hg
      ((Submodule.prodEquivOfIsCompl _ _ hg).symm v) :=
    (LinearEquiv.apply_symm_apply _ _).symm
  have hfe : f (eV v) =
      ((φ (eg ((Submodule.prodEquivOfIsCompl _ _ hg).symm v).2)) : W) := by
    have : eV v = (α ((Submodule.prodEquivOfIsCompl _ _ hg).symm v).1 : V) +
        (ef.symm (φ (eg ((Submodule.prodEquivOfIsCompl _ _ hg).symm v).2)) : V) := rfl
    rw [this, map_add, LinearMap.mem_ker.mp (α _).2, zero_add, ← hef,
      LinearEquiv.apply_symm_apply]
  generalize (Submodule.prodEquivOfIsCompl _ _ hg).symm v = p at hv hfe
  rw [hfe, hW, LinearEquiv.symm_apply_apply, hv, Submodule.coe_prodEquivOfIsCompl', map_add,
    LinearMap.mem_ker.mp p.1.2, zero_add, heg]

end OMA.P_mo_474198

theorem OMA.solution : type_of% @OMA.S_mo_474198.main := by
  intro F _ m n A B
  constructor
  · rintro ⟨P, Q, rfl⟩
    have hP : IsUnit (↑P⁻¹ : Matrix (Fin m) (Fin m) F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
    have hQ : IsUnit (↑Q : Matrix (Fin n) (Fin n) F).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]
  · intro h
    obtain ⟨eV, eW, he⟩ := OMA.P_mo_474198.key A.mulVecLin B.mulVecLin h
    have inv1 : ∀ {k : ℕ} (e : (Fin k → F) ≃ₗ[F] (Fin k → F)),
        LinearMap.toMatrix' (e : (Fin k → F) →ₗ[F] (Fin k → F)) *
          LinearMap.toMatrix' (e.symm : (Fin k → F) →ₗ[F] (Fin k → F)) = 1 := by
      intro k e
      rw [← LinearMap.toMatrix'_comp]
      rw [show (e : (Fin k → F) →ₗ[F] (Fin k → F)).comp (e.symm : (Fin k → F) →ₗ[F] (Fin k → F))
        = LinearMap.id from LinearMap.ext fun x => by simp]
      exact LinearMap.toMatrix'_id
    let U : Matrix.GeneralLinearGroup (Fin m) F :=
      ⟨LinearMap.toMatrix' (eW : (Fin m → F) →ₗ[F] (Fin m → F)),
        LinearMap.toMatrix' (eW.symm : (Fin m → F) →ₗ[F] (Fin m → F)), inv1 eW,
        by simpa using inv1 eW.symm⟩
    let Vq : Matrix.GeneralLinearGroup (Fin n) F :=
      ⟨LinearMap.toMatrix' (eV : (Fin n → F) →ₗ[F] (Fin n → F)),
        LinearMap.toMatrix' (eV.symm : (Fin n → F) →ₗ[F] (Fin n → F)), inv1 eV,
        by simpa using inv1 eV.symm⟩
    refine ⟨U⁻¹, Vq, ?_⟩
    rw [inv_inv]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    refine LinearMap.ext fun v => ?_
    simpa [U, Vq] using he v
