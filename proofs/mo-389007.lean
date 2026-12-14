import OMAStatements.S_mo_389007

universe u

namespace OMA.S_mo_389007

section Proofs

/-- Given an `R`-algebra map `psi : Sym_S(Omega_{S/R}) -> A`, construct the corresponding
dual-number point `S -> A[epsilon]` via `s ↦ psi(s) + psi(iota(d s)) * epsilon`. -/
private noncomputable def tangentToDual {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
    (ψ : TangentBundleRing R S →ₐ[R] A) : S →ₐ[R] DualNumber A where
  toFun s :=
    TrivSqZeroExt.inl (ψ (tangentProjHom R S s)) +
      TrivSqZeroExt.inr (ψ (SymmetricAlgebra.ι S (KaehlerDifferential R S)
        (KaehlerDifferential.D R S s)))
  map_one' := by
    ext <;> simp
  map_mul' s t := by
    ext
    · simp [map_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero]
      rw [Derivation.leibniz, map_add, map_smul, map_smul, map_add]
      have hsmul : ∀ (c : S) (ω : KaehlerDifferential R S),
          ψ (c • SymmetricAlgebra.ι S (KaehlerDifferential R S) ω) =
            ψ (tangentProjHom R S c) * ψ (SymmetricAlgebra.ι S (KaehlerDifferential R S) ω) := by
        intro c ω
        rw [Algebra.smul_def, map_mul]
        rfl
      rw [hsmul, hsmul]
      change ψ (tangentProjHom R S s) *
          ψ (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S t)) +
        ψ (tangentProjHom R S t) *
          ψ (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s)) =
        ψ (tangentProjHom R S s) *
          ψ (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S t)) +
        ψ (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s)) *
          ψ (tangentProjHom R S t)
      ring
  map_zero' := by
    ext <;> simp
  map_add' s t := by
    ext <;> simp [map_add]
  commutes' r := by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        AlgHom.commutes]
      change algebraMap R A r =
        TrivSqZeroExt.fst (TrivSqZeroExt.inl (algebraMap R A r) : DualNumber A)
      simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        Derivation.map_algebraMap, map_zero]
      change (0 : A) =
        TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap R A r) : DualNumber A)
      simp

/-- Extract an `R`-derivation `S -> A` from a dual-number point `chi : S -> A[epsilon]`
lifting `algebraMap S A`. -/
private def dualPointToDeriv {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    (χ : S →ₐ[R] DualNumber A)
    (hχ : (TrivSqZeroExt.fstHom R A A).comp χ = IsScalarTower.toAlgHom R S A) :
    Derivation R S A where
  toFun s := (χ s).snd
  map_add' s t := by simp [map_add]
  map_smul' r s := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes]
    change TrivSqZeroExt.snd
        ((TrivSqZeroExt.inl (algebraMap R A r) : DualNumber A) * χ s) =
      algebraMap R A r * (χ s).snd
    simp
  map_one_eq_zero' := by simp
  leibniz' s t := by
    have hfst : ∀ x : S, (χ x).fst = algebraMap S A x := fun x =>
      AlgHom.congr_fun hχ x
    change TrivSqZeroExt.snd (χ (s * t)) = s • (χ t).snd + t • (χ s).snd
    rw [map_mul]
    change (χ s).fst * (χ t).snd + (χ s).snd * (χ t).fst =
      s • (χ t).snd + t • (χ s).snd
    rw [hfst s, hfst t, Algebra.smul_def, Algebra.smul_def]
    ring

/-- Construct a dual-number point `S -> A[epsilon]` lifting `algebraMap S A` from an
`R`-derivation `D : S -> A`. -/
private def derivToDualPoint {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    (D : Derivation R S A) :
    { ψ : S →ₐ[R] DualNumber A //
      (TrivSqZeroExt.fstHom R A A).comp ψ = IsScalarTower.toAlgHom R S A } :=
  ⟨{ toFun := fun s => TrivSqZeroExt.inl (algebraMap S A s) + TrivSqZeroExt.inr (D s)
     map_one' := by ext <;> simp
     map_mul' := fun s t => by
       ext
       · simp [map_mul]
       · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
           TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
           TrivSqZeroExt.fst_inr, add_zero, Derivation.leibniz, Algebra.smul_def]
         change algebraMap S A s * D t + algebraMap S A t * D s =
           algebraMap S A s * D t + D s * algebraMap S A t
         ring
     map_zero' := by ext <;> simp
     map_add' := fun s t => by ext <;> simp [map_add]
     commutes' := fun r => by
       ext
       · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
         rw [← IsScalarTower.algebraMap_apply R S A r]
         change algebraMap R A r =
           TrivSqZeroExt.fst (TrivSqZeroExt.inl (algebraMap R A r) : DualNumber A)
         simp
       · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
           Derivation.map_algebraMap]
         change (0 : A) =
           TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap R A r) : DualNumber A)
         simp },
   AlgHom.ext fun s => by simp⟩

/-- Equivalence between the fiber of `X(A[epsilon]) -> X(A)` over `algebraMap S A` and
`Derivation R S A`. -/
private def dualFiberEquivDerivation {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] :
    { ψ : S →ₐ[R] DualNumber A //
      (TrivSqZeroExt.fstHom R A A).comp ψ = IsScalarTower.toAlgHom R S A } ≃
    Derivation R S A where
  toFun ψ := dualPointToDeriv ψ.1 ψ.2
  invFun := derivToDualPoint
  left_inv ψ := by
    apply Subtype.ext
    apply AlgHom.ext
    intro s
    have hfst : (ψ.1 s).fst = algebraMap S A s := AlgHom.congr_fun ψ.2 s
    ext
    · simp [derivToDualPoint, hfst]
    · simp [derivToDualPoint, dualPointToDeriv]
  right_inv D := by
    ext s
    simp [dualPointToDeriv, derivToDualPoint]

/-- Given a dual-number point `chi : S -> A[epsilon]`, construct the corresponding
`R`-algebra homomorphism `Sym_S(Omega_{S/R}) -> A`. -/
private noncomputable def dualToTangent {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
    (χ : S →ₐ[R] DualNumber A) : TangentBundleRing R S →ₐ[R] A := by
  let φ : S →ₐ[R] A := (TrivSqZeroExt.fstHom R A A).comp χ
  let _ : Algebra S A := Algebra.compHom A φ.toRingHom
  have _ : IsScalarTower R S A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  let D : Derivation R S A := dualPointToDeriv χ (AlgHom.ext fun _ => rfl)
  let L : KaehlerDifferential R S →ₗ[S] A :=
    (KaehlerDifferential.linearMapEquivDerivation R S).symm D
  let g : SymmetricAlgebra S (KaehlerDifferential R S) →ₐ[S] A := SymmetricAlgebra.lift L
  exact
    { toRingHom := g.toRingHom
      commutes' := fun r => by
        change g (algebraMap S (SymmetricAlgebra S (KaehlerDifferential R S)) (algebraMap R S r)) =
          algebraMap R A r
        rw [g.commutes]
        exact φ.commutes r }

private theorem dualToTangent_proj {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
    (χ : S →ₐ[R] DualNumber A) (s : S) :
    dualToTangent χ (tangentProjHom R S s) = (χ s).fst := by
  let φ : S →ₐ[R] A := (TrivSqZeroExt.fstHom R A A).comp χ
  let _ : Algebra S A := Algebra.compHom A φ.toRingHom
  have _ : IsScalarTower R S A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  change SymmetricAlgebra.lift
      ((KaehlerDifferential.linearMapEquivDerivation R S).symm
        (dualPointToDeriv χ (AlgHom.ext fun _ => rfl)))
      (algebraMap S (SymmetricAlgebra S (KaehlerDifferential R S)) s) = (χ s).fst
  rw [AlgHom.commutes]
  rfl

private theorem dualToTangent_ι_D {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
    (χ : S →ₐ[R] DualNumber A) (s : S) :
    dualToTangent χ (SymmetricAlgebra.ι S (KaehlerDifferential R S)
      (KaehlerDifferential.D R S s)) = (χ s).snd := by
  let φ : S →ₐ[R] A := (TrivSqZeroExt.fstHom R A A).comp χ
  let _ : Algebra S A := Algebra.compHom A φ.toRingHom
  have _ : IsScalarTower R S A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  change SymmetricAlgebra.lift
      ((KaehlerDifferential.linearMapEquivDerivation R S).symm
        (dualPointToDeriv χ (AlgHom.ext fun _ => rfl)))
      (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s)) =
      (χ s).snd
  rw [SymmetricAlgebra.lift_ι_apply]
  have h := (KaehlerDifferential.linearMapEquivDerivation R S).apply_symm_apply
    (dualPointToDeriv χ (AlgHom.ext fun _ => rfl))
  have hs := Derivation.congr_fun h s
  exact hs

/-- Canonical equivalence `(Sym_S(Omega_{S/R}) ->_R A) ≃ (S ->_R A[epsilon])`. -/
private noncomputable def tangentFunctorEquiv {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A] :
    (TangentBundleRing R S →ₐ[R] A) ≃ (S →ₐ[R] DualNumber A) where
  toFun := tangentToDual
  invFun := dualToTangent
  left_inv ψ := by
    let φ : S →ₐ[R] A := ψ.comp (tangentProjHom R S)
    let _ : Algebra S A := Algebra.compHom A φ.toRingHom
    have _ : IsScalarTower R S A :=
      IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
    let ψS : SymmetricAlgebra S (KaehlerDifferential R S) →ₐ[S] A :=
      { toRingHom := ψ.toRingHom
        commutes' := fun _ => rfl }
    let ηS : SymmetricAlgebra S (KaehlerDifferential R S) →ₐ[S] A :=
      { toRingHom := (dualToTangent (tangentToDual ψ)).toRingHom
        commutes' := fun s => by
          change dualToTangent (tangentToDual ψ) (tangentProjHom R S s) = φ s
          rw [dualToTangent_proj]
          simp [tangentToDual, φ] }
    have hEq : ηS = ψS := by
      apply SymmetricAlgebra.algHom_ext
      apply (KaehlerDifferential.linearMapEquivDerivation R S).injective
      ext s
      change ηS (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s)) =
        ψS (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s))
      change dualToTangent (tangentToDual ψ)
          (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s)) =
        ψ (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s))
      rw [dualToTangent_ι_D]
      simp [tangentToDual]
    exact AlgHom.ext fun x => AlgHom.congr_fun hEq x
  right_inv χ := by
    apply AlgHom.ext
    intro s
    ext
    · simp [tangentToDual, dualToTangent_proj]
    · simp [tangentToDual, dualToTangent_ι_D]

private theorem tangentFunctorEquiv_natural {R X Y Z : Type u}
    [CommRing R] [CommRing X] [Algebra R X]
    [CommRing Y] [Algebra R Y] [CommRing Z] [Algebra R Z]
    (g : Y →ₐ[R] Z) (ψ : TangentBundleRing R X →ₐ[R] Y) :
    tangentFunctorEquiv (g.comp ψ) = (dualNumberMap g).comp (tangentFunctorEquiv ψ) := by
  apply AlgHom.ext
  intro x
  ext <;> simp [tangentFunctorEquiv, tangentToDual, dualNumberMap]

/-- Equivalence between `Derivation k S k` (for a `k`-point `p : S ->_k k`) and the Zariski
tangent space `(m_p / m_p^2)^*`. -/
private noncomputable def derivEquivZariski {k S : Type u}
    [Field k] [CommRing S] [Algebra k S] (p : S →ₐ[k] k) :
    let _ : Algebra S k := Algebra.compHom k p.toRingHom
    let _ : IsScalarTower k S k := IsScalarTower.of_algebraMap_eq fun r => (p.commutes r).symm
    Derivation k S k ≃ (zariskiCotangentSpace p →ₗ[k] k) := by
  let _ : Algebra S k := Algebra.compHom k p.toRingHom
  have _ : IsScalarTower k S k := IsScalarTower.of_algebraMap_eq fun r => (p.commutes r).symm
  let m : Ideal S := RingHom.ker p.toRingHom
  let m2sub : Submodule S m := Submodule.comap m.subtype (m ^ 2)
  have hmem_sub : ∀ s : S, s - algebraMap k S (p s) ∈ m := by
    intro s
    change p (s - algebraMap k S (p s)) = 0
    simp
  refine
    { toFun := fun D =>
        Submodule.liftQ (m2sub.restrictScalars k)
          (D.toLinearMap.comp (m.subtype.restrictScalars k)) ?_
      invFun := fun ℓ =>
        { toFun := fun s => ℓ (Submodule.Quotient.mk ⟨s - algebraMap k S (p s), hmem_sub s⟩)
          map_add' := fun s t => by
            have h : (⟨(s + t) - algebraMap k S (p (s + t)), hmem_sub (s + t)⟩ : m) =
                ⟨s - algebraMap k S (p s), hmem_sub s⟩ +
                ⟨t - algebraMap k S (p t), hmem_sub t⟩ := by
              apply Subtype.ext
              simp only [map_add, Submodule.coe_add]
              ring
            rw [h, Submodule.Quotient.mk_add, map_add]
          map_smul' := fun c s => by
            have h : (⟨c • s - algebraMap k S (p (c • s)), hmem_sub (c • s)⟩ : m) =
                c • (⟨s - algebraMap k S (p s), hmem_sub s⟩ : m) := by
              apply Subtype.ext
              rw [Submodule.coe_smul_of_tower]
              simp only [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
              ring
            rw [h, Submodule.Quotient.mk_smul, map_smul, RingHom.id_apply]
          map_one_eq_zero' := by
            have h : (⟨1 - algebraMap k S (p 1), hmem_sub 1⟩ : m) = 0 := by
              apply Subtype.ext
              simp
            change ℓ (Submodule.Quotient.mk ⟨1 - algebraMap k S (p 1), hmem_sub 1⟩) = 0
            rw [h, Submodule.Quotient.mk_zero, map_zero]
          leibniz' := fun s t => by
            let a : m := ⟨s - algebraMap k S (p s), hmem_sub s⟩
            let b : m := ⟨t - algebraMap k S (p t), hmem_sub t⟩
            let c : m := ⟨s * t - algebraMap k S (p (s * t)), hmem_sub (s * t)⟩
            have hdiff : c - (p s • b + p t • a) ∈ m2sub := by
              change ((c - (p s • b + p t • a) : m) : S) ∈ m ^ 2
              have hval : ((c - (p s • b + p t • a) : m) : S) = a.1 * b.1 := by
                simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower]
                simp only [a, b, c, map_mul, Algebra.smul_def]
                ring
              rw [hval, pow_two]
              exact Ideal.mul_mem_mul a.2 b.2
            have hq : (Submodule.Quotient.mk c : zariskiCotangentSpace p) =
                p s • Submodule.Quotient.mk b + p t • Submodule.Quotient.mk a := by
              rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
                ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
              exact hdiff
            change ℓ (Submodule.Quotient.mk c) =
              p s * ℓ (Submodule.Quotient.mk b) + p t * ℓ (Submodule.Quotient.mk a)
            rw [hq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] }
      left_inv := fun D => by
        ext s
        change D (s - algebraMap k S (p s)) = D s
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      right_inv := fun ℓ => by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on _ q fun x => ?_
        have hpx : p x.1 = 0 := x.2
        have hx : (⟨x.1 - algebraMap k S (p x.1), hmem_sub x.1⟩ : m) = x := by
          apply Subtype.ext
          simp [hpx]
        change ℓ (Submodule.Quotient.mk ⟨x.1 - algebraMap k S (p x.1), hmem_sub x.1⟩) =
          ℓ (Submodule.Quotient.mk x)
        rw [hx] }
  · intro x hx
    change D x.1 = 0
    have hx2 : x.1 ∈ m * m := by
      rw [← pow_two]
      exact hx
    refine Submodule.mul_induction_on hx2 ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      have hpa : p a = 0 := ha
      have hpb : p b = 0 := hb
      change p a * D b + p b * D a = 0
      rw [hpa, hpb, zero_mul, zero_mul, add_zero]
    · intro u v hu hv
      rw [map_add, hu, hv, add_zero]

/-- Helper: lift an `R`-algebra map `g : S -> A` sending `f` to a unit to `Localization.Away f`. -/
private noncomputable def liftAwayAlgHom {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
    (f : S) (g : S →ₐ[R] A) (hf : IsUnit (g f)) :
    Localization.Away f →ₐ[R] A where
  toRingHom := IsLocalization.Away.lift f hf
  commutes' r := by
    have h1 : algebraMap R (Localization.Away f) r =
        algebraMap S (Localization.Away f) (algebraMap R S r) :=
      IsScalarTower.algebraMap_apply R S (Localization.Away f) r
    change (IsLocalization.Away.lift f hf) (algebraMap R (Localization.Away f) r) =
      algebraMap R A r
    rw [h1, IsLocalization.Away.lift_eq f hf]
    exact g.commutes r

private theorem liftAwayAlgHom_comp {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
    (f : S) (g : S →ₐ[R] A) (hf : IsUnit (g f)) :
    (liftAwayAlgHom f g hf).comp (IsScalarTower.toAlgHom R S (Localization.Away f)) = g := by
  apply AlgHom.ext
  intro s
  exact IsLocalization.Away.lift_eq f hf s

private theorem liftAwayAlgHom_unique {R S A : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
    (f : S) {h₁ h₂ : Localization.Away f →ₐ[R] A}
    (heq : h₁.comp (IsScalarTower.toAlgHom R S (Localization.Away f)) =
      h₂.comp (IsScalarTower.toAlgHom R S (Localization.Away f))) :
    h₁ = h₂ := by
  apply AlgHom.ext
  intro x
  have hring : h₁.toRingHom = h₂.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun s => AlgHom.congr_fun heq s)
  exact RingHom.congr_fun hring x

end Proofs

end OMA.S_mo_389007

theorem OMA.solution : type_of% @OMA.S_mo_389007.main := by
  open OMA.S_mo_389007 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Universal functor-of-points equivalence TX(A) ≃ X(A[epsilon])
    intro R S _ _ _
    refine ⟨fun A _ _ => tangentFunctorEquiv, ?_, ?_, ?_⟩
    · intro A _ _ ψ
      apply AlgHom.ext
      intro s
      simp [tangentFunctorEquiv, tangentToDual]
    · intro A _ _ φ
      apply AlgHom.ext
      intro s
      ext
      · simp only [tangentFunctorEquiv, Equiv.coe_fn_mk, tangentToDual, AlgHom.coe_mk,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.comp_apply,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          TrivSqZeroExt.inlAlgHom_apply]
        congr 1
        exact SymmetricAlgebra.algebraMap_leftInverse (R := S) (M := KaehlerDifferential R S) s
      · simp only [tangentFunctorEquiv, Equiv.coe_fn_mk, tangentToDual, AlgHom.coe_mk,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.comp_apply,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
          TrivSqZeroExt.inlAlgHom_apply]
        change φ (SymmetricAlgebra.algebraMapInv (R := S) (M := KaehlerDifferential R S)
          (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s))) = 0
        rw [SymmetricAlgebra.algebraMapInv_ι, map_zero]
    · intro A B _ _ _ _ f ψ
      exact tangentFunctorEquiv_natural f ψ
  · -- Part 2: Fiber over any A-point = Derivation R S A ≃ (Omega_{S/R} ->_S A)
    intro R S A _ _ _ _ _ _ _
    refine ⟨dualFiberEquivDerivation,
      dualFiberEquivDerivation.trans (KaehlerDifferential.linearMapEquivDerivation R S).toEquiv.symm,
      ?_, ?_⟩
    · intro ψ s
      rfl
    · intro ψ
      exact (KaehlerDifferential.linearMapEquivDerivation R S).apply_symm_apply
        (dualFiberEquivDerivation ψ)
  · -- Part 3: Fiber over a k-rational point p = Zariski tangent space (m_p / m_p^2)^*
    intro k S _ _ _ p
    let _ : Algebra S k := Algebra.compHom k p.toRingHom
    have _ : IsScalarTower k S k := IsScalarTower.of_algebraMap_eq fun r => (p.commutes r).symm
    let e : { ψ : S →ₐ[k] DualNumber k // (TrivSqZeroExt.fstHom k k k).comp ψ = p } ≃
        (zariskiCotangentSpace p →ₗ[k] k) :=
      dualFiberEquivDerivation.trans (derivEquivZariski p)
    refine ⟨e, fun ψ x => ?_⟩
    rfl
  · -- Part 4: Localization compatibility and Yoneda isomorphism Sym_{S_f}(Omega_{S_f/R}) ≃ (Sym_S(Omega_{S/R}))_f
    intro R S _ _ _ f
    refine ⟨fun A _ _ ψ => TrivSqZeroExt.isUnit_iff_isUnit_fst, ?_⟩
    let S_f := Localization.Away f
    let T_S := TangentBundleRing R S
    let T_Sf := TangentBundleRing R S_f
    let T_S_f := Localization.Away (tangentProjHom R S f)
    have hTower_TS : IsScalarTower R T_S T_S_f :=
      IsScalarTower.of_algebraMap_eq fun r =>
        IsScalarTower.algebraMap_apply R T_S T_S_f r
    let ι_loc : T_S →ₐ[R] T_S_f :=
      @IsScalarTower.toAlgHom R T_S T_S_f _ _ _ _ _ _ hTower_TS
    let j_S : S →ₐ[R] S_f := IsScalarTower.toAlgHom R S S_f
    -- Build toFun : T_Sf ->_R T_S_f
    let α0 : S →ₐ[R] DualNumber T_S_f := tangentFunctorEquiv ι_loc
    have hα0_unit : IsUnit (α0 f) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      simp only [α0, tangentFunctorEquiv, Equiv.coe_fn_mk, tangentToDual, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      exact IsLocalization.Away.algebraMap_isUnit (tangentProjHom R S f)
    let α : S_f →ₐ[R] DualNumber T_S_f := liftAwayAlgHom f α0 hα0_unit
    let toFun : T_Sf →ₐ[R] T_S_f := tangentFunctorEquiv.symm α
    -- Build invFun : T_S_f ->_R T_Sf
    let β : S →ₐ[R] DualNumber T_Sf := (tangentFunctorEquiv (AlgHom.id R T_Sf)).comp j_S
    let γ : T_S →ₐ[R] T_Sf := tangentFunctorEquiv.symm β
    have hγ_unit : IsUnit (γ (tangentProjHom R S f)) := by
      have hfst : γ (tangentProjHom R S f) =
          tangentProjHom R S_f (algebraMap S S_f f) := by
        have h1 := AlgHom.congr_fun (by
          apply AlgHom.ext
          intro s
          simp [tangentFunctorEquiv, tangentToDual] :
            (TrivSqZeroExt.fstHom R T_Sf T_Sf).comp (tangentFunctorEquiv γ) =
              γ.comp (tangentProjHom R S)) f
        rw [Equiv.apply_symm_apply] at h1
        change (γ.comp (tangentProjHom R S)) f = tangentProjHom R S_f (algebraMap S S_f f)
        rw [← h1]
        simp [β, j_S, tangentFunctorEquiv, tangentToDual]
        rfl
      rw [hfst]
      exact (IsLocalization.Away.algebraMap_isUnit f).map (tangentProjHom R S_f).toRingHom
    let invFun : T_S_f →ₐ[R] T_Sf := liftAwayAlgHom (tangentProjHom R S f) γ hγ_unit
    -- toFun.comp invFun = id
    have h_right : toFun.comp invFun = AlgHom.id R T_S_f := by
      apply liftAwayAlgHom_unique (tangentProjHom R S f)
      have hcomp : (toFun.comp invFun).comp ι_loc = toFun.comp γ := by
        rw [AlgHom.comp_assoc, liftAwayAlgHom_comp]
      change (toFun.comp invFun).comp ι_loc = (AlgHom.id R T_S_f).comp ι_loc
      rw [hcomp, AlgHom.id_comp]
      apply tangentFunctorEquiv.injective
      rw [tangentFunctorEquiv_natural toFun γ, Equiv.apply_symm_apply]
      have h1 : (dualNumberMap toFun).comp β =
          ((dualNumberMap toFun).comp (tangentFunctorEquiv (AlgHom.id R T_Sf))).comp j_S := rfl
      rw [h1, ← tangentFunctorEquiv_natural toFun (AlgHom.id R T_Sf),
        AlgHom.comp_id, Equiv.apply_symm_apply]
      exact liftAwayAlgHom_comp f α0 hα0_unit
    -- invFun.comp toFun = id
    have h_left : invFun.comp toFun = AlgHom.id R T_Sf := by
      apply tangentFunctorEquiv.injective
      apply liftAwayAlgHom_unique f
      rw [tangentFunctorEquiv_natural invFun toFun, Equiv.apply_symm_apply, AlgHom.comp_assoc,
        liftAwayAlgHom_comp f α0 hα0_unit, ← tangentFunctorEquiv_natural invFun ι_loc]
      have hinv : invFun.comp ι_loc = γ := liftAwayAlgHom_comp (tangentProjHom R S f) γ hγ_unit
      rw [hinv, Equiv.apply_symm_apply]
    refine ⟨AlgEquiv.ofAlgHom toFun invFun h_right h_left, fun s => ?_⟩
    change toFun (tangentProjHom R S_f (algebraMap S S_f s)) =
      ι_loc (tangentProjHom R S s)
    have h1 : (TrivSqZeroExt.fstHom R T_S_f T_S_f)
        (tangentFunctorEquiv toFun (algebraMap S S_f s)) =
        toFun (tangentProjHom R S_f (algebraMap S S_f s)) := by
      simp [tangentFunctorEquiv, tangentToDual]
    rw [← h1, Equiv.apply_symm_apply]
    have h2 : α (j_S s) = α0 s := AlgHom.congr_fun (liftAwayAlgHom_comp f α0 hα0_unit) s
    change (TrivSqZeroExt.fstHom R T_S_f T_S_f) (α (j_S s)) = ι_loc (tangentProjHom R S s)
    rw [h2]
    simp [α0, tangentFunctorEquiv, tangentToDual]
