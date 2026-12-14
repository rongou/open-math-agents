import OMAStatements.S_mo_383416

/-
The crux is existence of a lift from a finite-dimensional stage.

  ∀ (C : Type u) (E : Type v) [CStarAlgebra C] [CStarAlgebra E]
    [FiniteDimensional ℂ C], IsAF E → ∀ (β : KZero C →+ KZero E),
      (∀ x ∈ positiveCone C, β x ∈ positiveCone E) →
      β (unitClass C) = unitClass E →
      ∃ g : C →⋆ₐ[ℂ] E, ∀ p : Projection C,
        projectionClass (mapProjection g.toNonUnitalStarAlgHom p) =
          β (projectionClass p).

Choose a projection representing the image of one minimal projection
from each simple summand. The repeated block sum of those projections
has the class of the target unit. AF cancellation provides the
matrix that compresses the block representation to the target.
-/

open OMA.S_mo_383416

namespace OMA.AF383416

universe u v w

variable {A : Type u} {B : Type v} {D : Type w}
variable [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra D]

private theorem class_eq_of_equiv {p q : Projection A}
    (h : MurrayVonNeumannEquivalent p q) : projectionClass p = projectionClass q := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.subset_closure (Or.inl ⟨p, q, h, rfl⟩)

private theorem class_eq_add_of_block {p q r : Projection A} (h : r.1 = p.1 + q.1)
    (hr : (h ▸ r.2.val) = blockSumMatrix p q) :
    projectionClass r = projectionClass p + projectionClass q := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.subset_closure (Or.inr ⟨p, q, r, h, hr, rfl⟩)

private def kZeroLift {G : Type*} [AddCommGroup G] (f : Projection A → G)
    (he : ∀ p q, MurrayVonNeumannEquivalent p q → f p = f q)
    (ha : ∀ p q r, ∀ h : r.1 = p.1 + q.1,
      (h ▸ r.2.val) = blockSumMatrix p q → f r = f p + f q) : KZero A →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    rcases hx with ⟨p, q, hpq, rfl⟩ | ⟨p, q, r, h, hr, rfl⟩
    · simp [he p q hpq]
    · simp [ha p q r h hr])

private theorem kZeroLift_projectionClass {G : Type*} [AddCommGroup G]
    (f : Projection A → G) (he) (ha) (p : Projection A) :
    kZeroLift f he ha (projectionClass p) = f p := by
  change (FreeAbelianGroup.lift f) (FreeAbelianGroup.of p) = f p
  simp

private theorem map_rect_mul (h : A →⋆ₙₐ[ℂ] B) {l m n : Type*} [Fintype m]
    (a : Matrix l m A) (b : Matrix m n A) :
    (a * b).map h = a.map h * b.map h := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private theorem map_rect_conjTranspose (h : A →⋆ₙₐ[ℂ] B) {m n : Type*}
    (a : Matrix m n A) : a.conjTranspose.map h = (a.map h).conjTranspose := by
  ext i j
  simp [Matrix.conjTranspose_apply, map_star]

private theorem map_equiv (h : A →⋆ₙₐ[ℂ] B) {p q : Projection A}
    (hpq : MurrayVonNeumannEquivalent p q) :
    MurrayVonNeumannEquivalent (mapProjection h p) (mapProjection h q) := by
  obtain ⟨w, hw, hw'⟩ := hpq
  refine ⟨w.map h, ?_, ?_⟩
  · change _ = p.2.val.map h
    erw [← map_rect_conjTranspose h w, ← map_rect_mul h w.conjTranspose w, hw]
  · change _ = q.2.val.map h
    erw [← map_rect_conjTranspose h w, ← map_rect_mul h w w.conjTranspose, hw']

private theorem map_block (h : A →⋆ₙₐ[ℂ] B) (p q : Projection A) :
    (blockSumMatrix p q).map h = blockSumMatrix (mapProjection h p) (mapProjection h q) := by
  ext i j
  change h (Matrix.fromBlocks p.2.val 0 0 q.2.val
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
      Matrix.fromBlocks (p.2.val.map h) 0 0 (q.2.val.map h)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private noncomputable def kZeroMap (h : A →⋆ₙₐ[ℂ] B) : KZero A →+ KZero B :=
  kZeroLift (projectionClass ∘ mapProjection h)
    (fun _ _ hpq => class_eq_of_equiv (map_equiv h hpq)) (by
      intro p q r hr hblock
      rcases r with ⟨n, r⟩
      change n = p.1 + q.1 at hr
      subst n
      apply class_eq_add_of_block rfl
      change r.val = blockSumMatrix p q at hblock
      change r.val.map h = _
      rw [hblock, map_block h p q])

private theorem kZeroMap_projectionClass (h : A →⋆ₙₐ[ℂ] B) (p : Projection A) :
    kZeroMap h (projectionClass p) = projectionClass (mapProjection h p) :=
  kZeroLift_projectionClass _ _ _ p

private theorem mapProjection_comp (g : B →⋆ₙₐ[ℂ] D) (h : A →⋆ₙₐ[ℂ] B)
    (p : Projection A) : mapProjection (g.comp h) p = mapProjection g (mapProjection h p) := by
  rcases p with ⟨n, p⟩
  congr

private theorem equiv_refl (p : Projection A) : MurrayVonNeumannEquivalent p p := by
  refine ⟨p.2.val, ?_, ?_⟩ <;> rw [p.2.property.2, p.2.property.1]

private theorem equiv_symm {p q : Projection A} (hpq : MurrayVonNeumannEquivalent p q) :
    MurrayVonNeumannEquivalent q p := by
  obtain ⟨w, hw, hw'⟩ := hpq
  exact ⟨w.conjTranspose, by simpa using hw', by simpa using hw⟩

private theorem equiv_trans {p q r : Projection A} (hpq : MurrayVonNeumannEquivalent p q)
    (hqr : MurrayVonNeumannEquivalent q r) : MurrayVonNeumannEquivalent p r := by
  obtain ⟨w, hw, hw'⟩ := hpq
  obtain ⟨v, hv, hv'⟩ := hqr
  refine ⟨v * w, ?_, ?_⟩
  · calc
      (v * w).conjTranspose * (v * w) =
          w.conjTranspose * (v.conjTranspose * v) * w := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = w.conjTranspose * (w * w.conjTranspose) * w := by rw [hv, hw']
      _ = p.2.val := by
        rw [← Matrix.mul_assoc w.conjTranspose w w.conjTranspose, Matrix.mul_assoc
          (w.conjTranspose * w) w.conjTranspose w, hw, p.2.property.1]
  · calc
      (v * w) * (v * w).conjTranspose = v * (w * w.conjTranspose) * v.conjTranspose := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = v * (v.conjTranspose * v) * v.conjTranspose := by rw [hw', hv]
      _ = r.2.val := by
        rw [← Matrix.mul_assoc v v.conjTranspose v, Matrix.mul_assoc
          (v * v.conjTranspose) v v.conjTranspose, hv', r.2.property.1]

private theorem reindex_mul {i j k i' j' k' : Type*} [Fintype j] [Fintype j']
    (ei : i ≃ i') (ej : j ≃ j') (ek : k ≃ k') (a : Matrix i j A) (b : Matrix j k A) :
    Matrix.reindex ei ej a * Matrix.reindex ej ek b = Matrix.reindex ei ek (a * b) :=
  Matrix.submatrix_mul_equiv a b ei.symm ej.symm ek.symm

private theorem reindex_conjTranspose {i j i' j' : Type*} (ei : i ≃ i')
    (ej : j ≃ j') (a : Matrix i j A) :
    (Matrix.reindex ei ej a).conjTranspose = Matrix.reindex ej ei a.conjTranspose := rfl

private def blockProjection (p q : Projection A) : Projection A :=
  ⟨p.1 + q.1, ⟨blockSumMatrix p q, by
    constructor
    · unfold blockSumMatrix
      rw [reindex_mul, Matrix.fromBlocks_multiply]
      simp [p.2.property.1, q.2.property.1]
    · unfold blockSumMatrix
      rw [reindex_conjTranspose, Matrix.fromBlocks_conjTranspose]
      simp [p.2.property.2, q.2.property.2]⟩⟩

private theorem blockProjection_congr {p p' q q' : Projection A}
    (hp : MurrayVonNeumannEquivalent p p') (hq : MurrayVonNeumannEquivalent q q') :
    MurrayVonNeumannEquivalent (blockProjection p q) (blockProjection p' q') := by
  obtain ⟨w, hw, hw'⟩ := hp
  obtain ⟨v, hv, hv'⟩ := hq
  refine ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks w 0 0 v), ?_, ?_⟩
  · change _ = blockSumMatrix p q
    unfold blockSumMatrix
    erw [reindex_conjTranspose, reindex_mul, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]
    simp [Matrix.reindex_apply, hw, hv] <;> rfl
  · change _ = blockSumMatrix p' q'
    unfold blockSumMatrix
    erw [reindex_conjTranspose, reindex_mul, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]
    simp [Matrix.reindex_apply, hw', hv'] <;> rfl

private theorem equiv_of_reindex {p q : Projection A} (e : Fin p.1 ≃ Fin q.1)
    (h : q.2.val = Matrix.reindex e e p.2.val) : MurrayVonNeumannEquivalent p q := by
  let ep : Fin p.1 ≃ Fin p.1 := Equiv.refl _
  refine ⟨Matrix.reindex e ep p.2.val, ?_, ?_⟩
  · rw [reindex_conjTranspose, reindex_mul, p.2.property.2, p.2.property.1]
    rfl
  · rw [reindex_conjTranspose, reindex_mul, p.2.property.2, p.2.property.1, h]

private def emptyProjection : Projection A := ⟨0, ⟨0, by simp⟩⟩

private theorem blockProjection_comm (p q : Projection A) :
    MurrayVonNeumannEquivalent (blockProjection p q) (blockProjection q p) := by
  let e : Fin (p.1 + q.1) ≃ Fin (q.1 + p.1) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  apply equiv_of_reindex (p := blockProjection p q) (q := blockProjection q p) e
  ext i j
  change Matrix.fromBlocks q.2.val 0 0 p.2.val
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
      Matrix.fromBlocks p.2.val 0 0 q.2.val
        (finSumFinEquiv.symm (e.symm i)) (finSumFinEquiv.symm (e.symm j))
  have he (x : Fin (q.1 + p.1)) :
      (finSumFinEquiv.symm : Fin (p.1 + q.1) ≃ Fin p.1 ⊕ Fin q.1) (e.symm x) =
        (Equiv.sumComm _ _) (finSumFinEquiv.symm x) := by
    change finSumFinEquiv.symm (finSumFinEquiv ((Equiv.sumComm _ _) (finSumFinEquiv.symm x))) = _
    exact Equiv.symm_apply_apply _ _
  rw [he i, he j]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

private theorem blockProjection_zero (p : Projection A) :
    MurrayVonNeumannEquivalent (blockProjection p (emptyProjection (A := A))) p := by
  let e : Fin (p.1 + 0) ≃ Fin p.1 := finSumFinEquiv.symm.trans (Equiv.sumEmpty _ _)
  apply equiv_of_reindex (p := blockProjection p emptyProjection) (q := p) e
  ext i j
  change p.2.val i j = Matrix.fromBlocks p.2.val 0 0 (0 : Matrix (Fin 0) (Fin 0) A)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))
  simp

private theorem blockProjection_assoc (p q r : Projection A) :
    MurrayVonNeumannEquivalent (blockProjection (blockProjection p q) r)
      (blockProjection p (blockProjection q r)) := by
  let el : (Fin p.1 ⊕ Fin q.1) ⊕ Fin r.1 ≃ Fin ((p.1 + q.1) + r.1) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let er : Fin p.1 ⊕ (Fin q.1 ⊕ Fin r.1) ≃ Fin (p.1 + (q.1 + r.1)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let a := Equiv.sumAssoc (Fin p.1) (Fin q.1) (Fin r.1)
  let e := el.symm.trans (a.trans er)
  apply equiv_of_reindex (p := blockProjection (blockProjection p q) r)
    (q := blockProjection p (blockProjection q r)) e
  ext i j
  change Matrix.fromBlocks p.2.val 0 0 (blockSumMatrix q r)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
    Matrix.fromBlocks (blockSumMatrix p q) 0 0 r.2.val
      (finSumFinEquiv.symm (e.symm i)) (finSumFinEquiv.symm (e.symm j))
  obtain ⟨i, rfl⟩ := er.surjective i
  obtain ⟨j, rfl⟩ := er.surjective j
  have hleft (t) : finSumFinEquiv.symm (er t) =
      (Equiv.sumCongr (Equiv.refl (Fin p.1))
        (finSumFinEquiv : Fin q.1 ⊕ Fin r.1 ≃ Fin (q.1 + r.1))) t :=
    Equiv.symm_apply_apply _ _
  have hright (t) : finSumFinEquiv.symm (e.symm (er t)) =
      (Equiv.sumCongr (finSumFinEquiv : Fin p.1 ⊕ Fin q.1 ≃ Fin (p.1 + q.1))
        (Equiv.refl (Fin r.1))) (a.symm t) := by
    change finSumFinEquiv.symm (el (a.symm (er.symm (er t)))) = _
    rw [Equiv.symm_apply_apply]
    exact Equiv.symm_apply_apply _ _
  rw [hleft, hleft, hright, hright]
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [a, Equiv.sumAssoc, blockSumMatrix, Matrix.reindex_apply]


private def projectionSetoid (A : Type u) [CStarAlgebra A] : Setoid (Projection A) where
  r := MurrayVonNeumannEquivalent
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

private def ProjectionMonoid (A : Type u) [CStarAlgebra A] := Quotient (projectionSetoid A)

private def projectionMonoidMk (p : Projection A) : ProjectionMonoid A :=
  Quotient.mk (projectionSetoid A) p

private def projectionMonoidAdd : ProjectionMonoid A → ProjectionMonoid A → ProjectionMonoid A :=
  Quotient.map₂ blockProjection (fun _ _ h _ _ h' => blockProjection_congr h h')

private instance : AddCommMonoid (ProjectionMonoid A) where
  zero := projectionMonoidMk emptyProjection
  add := projectionMonoidAdd
  add_assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro p q r
    exact Quotient.sound (blockProjection_assoc p q r)
  add_comm := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q
    exact Quotient.sound (blockProjection_comm p q)
  add_zero := by
    intro x
    refine Quotient.inductionOn x ?_
    intro p
    exact Quotient.sound (blockProjection_zero p)
  zero_add := by
    intro x
    refine Quotient.inductionOn x ?_
    intro p
    exact Quotient.sound (equiv_trans (blockProjection_comm emptyProjection p)
      (blockProjection_zero p))
  nsmul := fun n x => Nat.rec (projectionMonoidMk emptyProjection)
    (fun _ y => projectionMonoidAdd y x) n
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl

private abbrev ProjectionLocalization (A : Type u) [CStarAlgebra A] :=
  Localization (⊤ : Submonoid (Multiplicative (ProjectionMonoid A)))

private def projectionLocalizationMap :
    (⊤ : Submonoid (Multiplicative (ProjectionMonoid A))).LocalizationMap
      (ProjectionLocalization A) := Localization.monoidOf _

private noncomputable def localizedProjectionClass (p : Projection A) :
    Additive (ProjectionLocalization A)ˣ :=
  Additive.ofMul ((projectionLocalizationMap.map_units
    ⟨Multiplicative.ofAdd (projectionMonoidMk p), trivial⟩).unit)

private theorem localizedProjectionClass_eq_of_equiv {p q : Projection A}
    (h : MurrayVonNeumannEquivalent p q) :
    localizedProjectionClass p = localizedProjectionClass q := by
  change Additive.toMul (localizedProjectionClass p) =
    Additive.toMul (localizedProjectionClass q)
  apply Units.ext
  change projectionLocalizationMap (Multiplicative.ofAdd (projectionMonoidMk p)) =
    projectionLocalizationMap (Multiplicative.ofAdd (projectionMonoidMk q))
  rw [show projectionMonoidMk p = projectionMonoidMk q from Quotient.sound h]

private theorem localizedProjectionClass_block (p q : Projection A) :
    localizedProjectionClass (blockProjection p q) =
      localizedProjectionClass p + localizedProjectionClass q := by
  change Additive.toMul (localizedProjectionClass (blockProjection p q)) =
    Additive.toMul (localizedProjectionClass p) * Additive.toMul (localizedProjectionClass q)
  apply Units.ext
  change projectionLocalizationMap
      (Multiplicative.ofAdd (projectionMonoidMk p) * Multiplicative.ofAdd (projectionMonoidMk q)) =
    projectionLocalizationMap (Multiplicative.ofAdd (projectionMonoidMk p)) *
      projectionLocalizationMap (Multiplicative.ofAdd (projectionMonoidMk q))
  exact map_mul _ _ _

private theorem blockProjection_eq_of_matrix {p q r : Projection A}
    (h : r.1 = p.1 + q.1) (hr : (h ▸ r.2.val) = blockSumMatrix p q) :
    r = blockProjection p q := by
  rcases r with ⟨n, r⟩
  change n = p.1 + q.1 at h
  subst n
  change r.val = blockSumMatrix p q at hr
  exact congrArg (Sigma.mk (p.1 + q.1)) (Subtype.ext hr)

private noncomputable def projectionLocalizationFromKZero :
    KZero A →+ Additive (ProjectionLocalization A)ˣ :=
  kZeroLift localizedProjectionClass (fun _ _ h => localizedProjectionClass_eq_of_equiv h)
    (fun p q r h hr => by
      rw [blockProjection_eq_of_matrix h hr, localizedProjectionClass_block])

private theorem exists_stabilizing_projection {p q : Projection A}
    (h : projectionClass p = projectionClass q) :
    ∃ r : Projection A, MurrayVonNeumannEquivalent (blockProjection r p)
      (blockProjection r q) := by
  have he := congrArg (projectionLocalizationFromKZero (A := A)) h
  simp only [projectionLocalizationFromKZero, kZeroLift_projectionClass] at he
  have hm : projectionLocalizationMap (Multiplicative.ofAdd (projectionMonoidMk p)) =
      projectionLocalizationMap (Multiplicative.ofAdd (projectionMonoidMk q)) :=
    congrArg (fun x : Additive (ProjectionLocalization A)ˣ =>
      (Additive.toMul x : (ProjectionLocalization A)ˣ).val) he
  obtain ⟨c, hc⟩ := (projectionLocalizationMap.eq_iff_exists).mp hm
  obtain ⟨r, hr⟩ := Quotient.exists_rep (Additive.ofMul c.val : ProjectionMonoid A)
  refine ⟨r, ?_⟩
  change @Setoid.r _ (projectionSetoid A) (blockProjection r p) (blockProjection r q)
  apply Quotient.exact
  change projectionMonoidMk (blockProjection r p) = projectionMonoidMk (blockProjection r q)
  change projectionMonoidMk r + projectionMonoidMk p =
    projectionMonoidMk r + projectionMonoidMk q
  change projectionMonoidMk r = (Additive.ofMul c.val : ProjectionMonoid A) at hr
  rw [hr]
  exact hc

private theorem exists_unitary_intertwiner {p q z : A}
    (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q) (hz : z * p = q * z)
    (hu : IsUnit z) :
    ∃ u : A, star u * u = 1 ∧ u * star u = 1 ∧ u * p = q * u := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing (A := A)
  have hzs : p * star z = star z * q := by
    simpa only [star_mul, hp.star_eq, hq.star_eq] using congrArg star hz
  have hc : Commute p (star z * z) := by
    show p * (star z * z) = (star z * z) * p
    rw [← mul_assoc, hzs, mul_assoc, ← hz, mul_assoc]
  have habs : Commute p (CFC.abs z) := (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hdunit : IsUnit (CFC.abs z) := by
    apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [pow_two, CFC.abs_mul_abs]
    exact (isUnit_star.mpr hu).mul hu
  let d := hdunit.unit
  have hd : (d : A) = CFC.abs z := hdunit.unit_spec
  have hsd : star d = d := by
    apply Units.ext
    change star (d : A) = (d : A)
    rw [hd]
    exact (CFC.abs_nonneg z).isSelfAdjoint.star_eq
  let u : Aˣ := hu.unit * d⁻¹
  have huv : (u : A) = z * (↑d⁻¹ : A) := by
    change (hu.unit : A) * (↑d⁻¹ : A) = _
    rw [hu.unit_spec]
  have hstarInv : star (↑d⁻¹ : A) = (↑d⁻¹ : A) := by
    change (↑(star (d⁻¹)) : A) = ↑d⁻¹
    rw [star_inv, hsd]
  have hus : star u * u = 1 := by
    apply Units.ext
    change star (u : A) * (u : A) = 1
    rw [huv, star_mul, hstarInv]
    calc
      ((↑d⁻¹ : A) * star z) * (z * (↑d⁻¹ : A)) =
        (↑d⁻¹ : A) * (star z * z) * (↑d⁻¹ : A) := by simp only [mul_assoc]
      _ = ((↑d⁻¹ : A) * d) * ((d : A) * (↑d⁻¹ : A)) := by
        rw [← CFC.abs_mul_abs, ← hd]
        simp only [mul_assoc]
      _ = 1 := by simp
  refine ⟨u, congrArg (fun a : Aˣ => (a : A)) hus, ?_, ?_⟩
  · have hu' : u * star u = 1 := by
      calc
        u * star u = (u * star u) * (u * u⁻¹) := by simp
        _ = u * (star u * u) * u⁻¹ := by simp only [mul_assoc]
        _ = 1 := by simp [hus]
    exact congrArg (fun a : Aˣ => (a : A)) hu'
  · rw [huv]
    have hdcomm : Commute p (d : A) := by rw [hd]; exact habs
    have hdicomm : Commute (↑d⁻¹ : A) p := (hdcomm.units_inv_right).symm
    rw [mul_assoc, hdicomm.eq, ← mul_assoc, hz, mul_assoc]

private theorem equiv_of_close_projections {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hclose : ‖q - p‖ < 1 / 2) :
    ∃ w : A, star w * w = p ∧ w * star w = q := by
  let z := q * p + (1 - q) * (1 - p)
  have hp2 : p * p = p := hp.isIdempotentElem
  have hq2 : q * q = q := hq.isIdempotentElem
  have hp0 : (1 - p) * p = 0 := by simp [sub_mul, hp2]
  have hq0 : q * (1 - q) = 0 := by simp [mul_sub, hq2]
  have hz : z * p = q * z := by
    simp only [z, add_mul, mul_add, mul_assoc, hp2, hp0, mul_zero, add_zero, ← mul_assoc q q p,
      hq2, ← mul_assoc q (1 - q) (1 - p), hq0, zero_mul]
  have hdiff : 1 - z = (q - p) * (1 - p) - (q - p) * p := by
    simp only [z, sub_mul, mul_sub, one_mul, mul_one, hp2]
    noncomm_ring
  have hnorm : ‖1 - z‖ < 1 := by
    have hp' := hp.norm_le
    have hp'' := hp.one_sub.norm_le
    have hpd := norm_nonneg (q - p)
    rw [hdiff]
    calc
      ‖(q - p) * (1 - p) - (q - p) * p‖ ≤
          ‖(q - p) * (1 - p)‖ + ‖(q - p) * p‖ := norm_sub_le _ _
      _ ≤ ‖q - p‖ * ‖1 - p‖ + ‖q - p‖ * ‖p‖ :=
        add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _ ≤ ‖q - p‖ + ‖q - p‖ := by
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hp'' hpd
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hp' hpd
      _ < 1 := by linarith
  have hunit : IsUnit z := by simpa using isUnit_one_sub_of_norm_lt_one hnorm
  obtain ⟨u, hu, hu', hcomm⟩ := exists_unitary_intertwiner
    hp.isSelfAdjoint hq.isSelfAdjoint hz hunit
  refine ⟨u * p, ?_, ?_⟩
  · rw [star_mul, hp.isSelfAdjoint.star_eq]
    calc
      (p * star u) * (u * p) = p * (star u * u) * p := by simp only [mul_assoc]
      _ = p := by rw [hu, mul_one, hp2]
  · rw [star_mul, hp.isSelfAdjoint.star_eq, hcomm]
    calc
      (q * u) * (p * star u) = q * (u * p) * star u := by simp only [mul_assoc]
      _ = (q * q) * (u * star u) := by rw [hcomm]; simp only [mul_assoc]
      _ = q := by rw [hq2, hu', mul_one]


private theorem matrix_equiv_of_close [PartialOrder A] [StarOrderedRing A] {n : ℕ} {p q : OMA.S_mo_383416.MatrixProjection A n}
    (hclose : ‖CStarMatrix.ofMatrix q.val - CStarMatrix.ofMatrix p.val‖ < 1 / 2) :
    OMA.S_mo_383416.MurrayVonNeumannEquivalent ⟨n, p⟩ ⟨n, q⟩ := by
  have hp : IsStarProjection (CStarMatrix.ofMatrix p.val) := ⟨p.property.1, p.property.2⟩
  have hq : IsStarProjection (CStarMatrix.ofMatrix q.val) := ⟨q.property.1, q.property.2⟩
  obtain ⟨w, hw, hw'⟩ := equiv_of_close_projections hp hq hclose
  exact ⟨CStarMatrix.ofMatrix.symm w, hw, hw'⟩

set_option maxHeartbeats 600000 in
private theorem extend_compatible_stages
    (F : ℕ → StarSubalgebra ℂ A) (hF : Monotone F)
    (hfin : ∀ n, FiniteDimensional ℂ (F n))
    (hdense : Dense (⋃ n, (F n : Set A)))
    (f : ∀ n, F n →⋆ₐ[ℂ] B)
    (hcompat : ∀ n m (hnm : n ≤ m) (x : F n), f m ⟨x, hF hnm x.property⟩ = f n x) :
    ∃ h : A →⋆ₐ[ℂ] B, ∀ n (x : F n), h x = f n x := by
  let S : StarSubalgebra ℂ A := ⨆ n, F n
  have hS : (S : Set A) = ⋃ n, (F n : Set A) :=
    StarSubalgebra.coe_iSup_of_directed hF.directed_le
  have hs : Dense (S : Set A) := hS.symm ▸ hdense
  have hmem (x : S) : ∃ n, (x : A) ∈ F n := by
    have hx := x.property
    change (x : A) ∈ (S : Set A) at hx
    rw [hS, Set.mem_iUnion] at hx
    exact hx
  let g (x : S) : B := f (hmem x).choose ⟨x, (hmem x).choose_spec⟩
  have hg (x : S) (n : ℕ) (hx : (x : A) ∈ F n) : g x = f n ⟨x, hx⟩ := by
    let m := (hmem x).choose
    exact (hcompat m (max m n) (le_max_left _ _) ⟨x, (hmem x).choose_spec⟩).symm.trans
      (hcompat n (max m n) (le_max_right _ _) ⟨x, hx⟩)
  have hall (n : ℕ) : F n ≤ S := le_iSup F n
  have hpair (x y : S) : ∃ n, (x : A) ∈ F n ∧ (y : A) ∈ F n := by
    obtain ⟨n, hn⟩ := hmem x
    obtain ⟨m, hm⟩ := hmem y
    exact ⟨max n m, hF (le_max_left _ _) hn, hF (le_max_right _ _) hm⟩
  have hgunif : UniformContinuous g := by
    apply LipschitzWith.uniformContinuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    obtain ⟨n, hx, hy⟩ := hpair x y
    letI : FiniteDimensional ℂ (F n) := hfin n
    letI : CompleteSpace (F n) := FiniteDimensional.complete ℂ (F n)
    rw [hg x n hx, hg y n hy, NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, dist_eq_norm]
    change ‖(f n) (⟨x, hx⟩ - ⟨y, hy⟩)‖ ≤ ‖(⟨x, hx⟩ : F n) - ⟨y, hy⟩‖
    letI : NonUnitalCStarAlgebra (F n) := {}
    exact NonUnitalStarAlgHom.norm_apply_le (f n).toNonUnitalStarAlgHom _
  let k : A → B := hs.extend g
  have hk : Continuous k := (hs.uniformContinuous_extend hgunif).continuous
  have hkg (x : S) : k x = g x := hs.extend_eq hgunif.continuous x
  have hstage (n : ℕ) (x : F n) : k x = f n x :=
    (hkg ⟨x, hall n x.property⟩).trans (hg _ n x.property)
  have hdr : DenseRange ((↑) : S → A) := hs.denseRange_val
  refine ⟨{ toFun := k
            map_zero' := (hstage 0 0).trans (map_zero _)
            map_one' := (hstage 0 1).trans (map_one _)
            map_add' := ?MapAdd
            map_mul' := ?MapMul
            map_star' := ?MapStar
            commutes' := ?MapScalars }, hstage⟩
  case MapAdd =>
    intro x y
    refine hdr.induction_on₂ (p := fun a b => k (a + b) = k a + k b) ?_ ?_ x y
    · exact isClosed_eq (hk.comp (continuous_fst.add continuous_snd))
        ((hk.comp continuous_fst).add (hk.comp continuous_snd))
    intro a b
    obtain ⟨n, hx, hy⟩ := hpair a b
    exact (hstage n (⟨a, hx⟩ + ⟨b, hy⟩)).trans ((map_add (f n) _ _).trans
      (congrArg₂ (· + ·) (hstage n ⟨a, hx⟩).symm (hstage n ⟨b, hy⟩).symm))
  case MapMul =>
    intro x y
    refine hdr.induction_on₂ (p := fun a b => k (a * b) = k a * k b) ?_ ?_ x y
    · exact isClosed_eq (hk.comp (continuous_fst.mul continuous_snd))
        ((hk.comp continuous_fst).mul (hk.comp continuous_snd))
    intro a b
    obtain ⟨n, hx, hy⟩ := hpair a b
    exact (hstage n (⟨a, hx⟩ * ⟨b, hy⟩)).trans ((map_mul (f n) _ _).trans
      (congrArg₂ (· * ·) (hstage n ⟨a, hx⟩).symm (hstage n ⟨b, hy⟩).symm))
  case MapStar =>
    intro x
    refine hdr.induction_on (p := fun a => k (star a) = star (k a)) x ?_ ?_
    · exact isClosed_eq (hk.comp continuous_star) hk.star
    intro a
    obtain ⟨n, hx⟩ := hmem a
    exact (hstage n (star ⟨a, hx⟩)).trans
      ((map_star (f n) _).trans (congrArg star (hstage n ⟨a, hx⟩).symm))
  case MapScalars =>
    intro z
    exact (hstage 0 (algebraMap ℂ (F 0) z)).trans ((f 0).commutes z)

private def projectionCut (t : ℝ) : ℝ := min 1 (max 0 (3 * t - 1))

private theorem projectionCut_continuous : Continuous projectionCut :=
  continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub
    continuous_const))

private theorem projectionCut_eq_zero {t : ℝ} (ht : t ≤ 1 / 3) : projectionCut t = 0 := by
  unfold projectionCut
  rw [max_eq_left (by linarith : 3 * t - 1 ≤ 0), min_eq_right zero_le_one]

private theorem projectionCut_eq_one {t : ℝ} (ht : 2 / 3 ≤ t) : projectionCut t = 1 := by
  unfold projectionCut
  exact min_eq_left ((show 1 ≤ 3 * t - 1 by linarith).trans (le_max_right _ _))

private theorem spectral_cut_of_near_idempotent (a : A) (ha : IsSelfAdjoint a)
    (had : ‖a * a - a‖ < 1 / 9) :
    IsStarProjection (cfc projectionCut a) ∧
      ‖cfc projectionCut a - a‖ ≤ 2 * ‖a * a - a‖ := by
  have hf : Continuous (fun t : ℝ => t * t - t) := (continuous_id.mul continuous_id).sub continuous_id
  have hcalc : cfc (fun t : ℝ => t * t - t) a = a * a - a := by
    rw [cfc_sub (fun t : ℝ => t * t) (fun t : ℝ => t) a,
      cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) a, cfc_id' ℝ a ha]
  have hb (t : ℝ) (ht : t ∈ spectrum ℝ a) : |t * t - t| ≤ ‖a * a - a‖ := by
    rw [← hcalc]
    exact norm_apply_le_norm_cfc (fun t : ℝ => t * t - t) a ht hf.continuousOn ha
  have hgap (t : ℝ) (ht : t ∈ spectrum ℝ a) : t ≤ 1 / 3 ∨ 2 / 3 ≤ t := by
    by_contra! hgap
    have hh := (le_abs_self (t - t * t)).trans_lt
      (lt_of_le_of_lt (by simpa only [abs_sub_comm] using hb t ht) had)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hgap.1))
      (sub_nonneg.mpr (le_of_lt hgap.2))]
  have hc : IsSelfAdjoint (cfc projectionCut a) := cfc_predicate _ _
  refine ⟨⟨?_, hc⟩, ?_⟩
  · show cfc projectionCut a * cfc projectionCut a = cfc projectionCut a
    rw [← cfc_mul projectionCut projectionCut a projectionCut_continuous.continuousOn
      projectionCut_continuous.continuousOn]
    apply cfc_congr
    intro t ht
    rcases hgap t ht with h | h
    · simp [projectionCut_eq_zero h]
    · simp [projectionCut_eq_one h]
  · have he : cfc (fun t : ℝ => projectionCut t - t) a = cfc projectionCut a - a := by
      rw [cfc_sub projectionCut (fun t : ℝ => t) a projectionCut_continuous.continuousOn
        continuous_id.continuousOn, cfc_id' ℝ a ha]
    rw [← he]
    apply norm_cfc_le (by positivity)
    intro t ht
    rw [Real.norm_eq_abs]
    have hbt := hb t ht
    rcases hgap t ht with h | h
    · rw [projectionCut_eq_zero h, zero_sub, abs_neg]
      have hh : (1 : ℝ) / 2 ≤ |t - 1| := by
        rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
        linarith
      have hmul : |t| * |t - 1| = |t * t - t| := by rw [← abs_mul]; ring_nf
      nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg t)]
    · rw [projectionCut_eq_one h, abs_sub_comm 1 t]
      have hh : (1 : ℝ) / 2 ≤ |t| := by rw [abs_of_nonneg (by linarith : 0 ≤ t)]; linarith
      have hmul : |t| * |t - 1| = |t * t - t| := by rw [← abs_mul]; ring_nf
      nlinarith [mul_le_mul_of_nonneg_right hh (abs_nonneg (t - 1))]

private noncomputable def cutProjectionValue (a : A) : A :=
  cfc projectionCut a

private theorem map_cutProjectionValue (j : A →⋆ₐ[ℂ] B) (a : A)
    (ha : IsSelfAdjoint a) : j (cutProjectionValue a) = cutProjectionValue (j a) :=
  j.map_cfc projectionCut a projectionCut_continuous.continuousOn
    (AddMonoidHomClass.continuous_of_bound j.toNonUnitalStarAlgHom 1
      (by simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le j.toNonUnitalStarAlgHom))
    ha (ha.map j)

private theorem cutProjectionValue_spec (a : A) (ha : IsSelfAdjoint a)
    (had : ‖a * a - a‖ < 1 / 9) :
    IsStarProjection (cutProjectionValue a) ∧
      ‖cutProjectionValue a - a‖ ≤ 2 * ‖a * a - a‖ :=
  spectral_cut_of_near_idempotent a ha had

private theorem selfAdjoint_eq_zero_of_pow_eq_zero {x : A} (hx : IsSelfAdjoint x)
    (n : ℕ) (hn : x ^ n = 0) : x = 0 := by
  induction n with
  | zero =>
    have h : (1 : A) = 0 := by simpa using hn
    calc
      x = 1 * x := (one_mul x).symm
      _ = 0 * x := congrArg (· * x) h
      _ = 0 := zero_mul x
  | succ n ih =>
    cases n with
    | zero => simpa using hn
    | succ n =>
      apply ih
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      rw [star_pow, hx.star_eq, ← pow_add]
      have hpower : n.succ + n.succ = n.succ.succ + n := by omega
      rw [hpower, pow_add, hn, zero_mul]

private theorem finiteDimensional_isSemisimpleRing [FiniteDimensional ℂ A] :
    IsSemisimpleRing A := by
  letI : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply eq_bot_iff.mpr
  intro x hx
  have hx' : star x * x ∈ Ring.jacobson A := (Ring.jacobson A).mul_mem_left (star x) hx
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have hp := Ideal.pow_mem_pow hx' n
  rw [hn] at hp
  have hsa : IsSelfAdjoint (star x * x) := by simp [IsSelfAdjoint, star_mul]
  exact Ideal.mem_bot.mpr ((CStarRing.star_mul_self_eq_zero_iff x).mp
    (selfAdjoint_eq_zero_of_pow_eq_zero hsa n (Ideal.mem_bot.mp hp)))

private theorem compatible_stages_of_successors
    (F : ℕ → StarSubalgebra ℂ A) (hF : Monotone F)
    (P : ∀ n, (F n →⋆ₐ[ℂ] B) → Prop)
    (h0 : ∃ g, P 0 g)
    (hs : ∀ n g, P n g → ∃ g', P (n + 1) g' ∧
      ∀ x : F n, g' ⟨x, hF (Nat.le_succ n) x.property⟩ = g x) :
    ∃ f : ∀ n, F n →⋆ₐ[ℂ] B, (∀ n, P n (f n)) ∧
      ∀ n m (hnm : n ≤ m) (x : F n), f m ⟨x, hF hnm x.property⟩ = f n x := by
  let next (n : ℕ) (g : {g // P n g}) : {g' // P (n + 1) g'} :=
    ⟨(hs n g.val g.property).choose, (hs n g.val g.property).choose_spec.1⟩
  let f' : ∀ n, {g // P n g} := Nat.rec ⟨h0.choose, h0.choose_spec⟩ next
  let f (n : ℕ) := (f' n).val
  have hsucc (n : ℕ) (x : F n) :
      f (n + 1) ⟨x, hF (Nat.le_succ n) x.property⟩ = f n x :=
    (hs n (f n) (f' n).property).choose_spec.2 x
  refine ⟨f, fun n => (f' n).property, ?_⟩
  intro n m hnm
  induction hnm with
  | refl =>
    intro x
    rfl
  | @step k hnk ih =>
    intro x
    exact (hsucc k ⟨x, hF hnk x.property⟩).trans (ih x)

private noncomputable abbrev stageCStarAlgebra (S : StarSubalgebra ℂ A) (hfin : FiniteDimensional ℂ S) :
    CStarAlgebra S := by
  letI : FiniteDimensional ℂ S := hfin
  letI : CompleteSpace S := FiniteDimensional.complete ℂ S
  exact {}

set_option maxHeartbeats 700000 in
private theorem projection_agreement_of_compatible_stages
    (F : ℕ → StarSubalgebra ℂ A) (hF : Monotone F)
    (hfin : ∀ n, FiniteDimensional ℂ (F n))
    (hdense : Dense (⋃ n, (F n : Set A)))
    (α : KZero A →+ KZero B)
    (f : ∀ n, F n →⋆ₐ[ℂ] B)
    (hcompat : ∀ n m (hnm : n ≤ m) (x : F n), f m ⟨x, hF hnm x.property⟩ = f n x)
    (hAgree : ∀ n, letI := stageCStarAlgebra (F n) (hfin n); ∀ q : Projection (F n),
      projectionClass (mapProjection (f n).toNonUnitalStarAlgHom q) =
        α (projectionClass (mapProjection (F n).subtype.toNonUnitalStarAlgHom q)))
    (hApprox : ∀ p : Projection A, ∃ n, letI := stageCStarAlgebra (F n) (hfin n); ∃ q : Projection (F n),
      MurrayVonNeumannEquivalent (mapProjection (F n).subtype.toNonUnitalStarAlgHom q) p) :
    ∃ h : A →⋆ₙₐ[ℂ] B,
      ∀ p : Projection A, projectionClass (mapProjection h p) = α (projectionClass p) := by
  obtain ⟨h, hh⟩ := extend_compatible_stages F hF hfin hdense f hcompat
  refine ⟨h.toNonUnitalStarAlgHom, ?_⟩
  intro p
  obtain ⟨n, q, hqp⟩ := hApprox p
  letI := stageCStarAlgebra (F n) (hfin n)
  let j := (F n).subtype.toNonUnitalStarAlgHom
  have he : h.toNonUnitalStarAlgHom.comp j = (f n).toNonUnitalStarAlgHom := by
    ext1 x
    exact hh n x
  calc
    projectionClass (mapProjection h.toNonUnitalStarAlgHom p) =
        projectionClass (mapProjection h.toNonUnitalStarAlgHom (mapProjection j q)) :=
      (class_eq_of_equiv (map_equiv _ hqp)).symm
    _ = projectionClass (mapProjection (f n).toNonUnitalStarAlgHom q) := by
      rw [← mapProjection_comp, he]
    _ = α (projectionClass (mapProjection j q)) := hAgree n q
    _ = α (projectionClass p) := congrArg α (class_eq_of_equiv hqp)

private def stageMatrixMap {ι : Type*} [Fintype ι] [DecidableEq ι] (S : StarSubalgebra ℂ A) :
    CStarMatrix (ι) (ι) S →⋆ₐ[ℂ] CStarMatrix (ι) (ι) A where
  toFun x := CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm x).map S.subtype)
  map_zero' := by ext i j; rfl
  map_one' := by
    change CStarMatrix.ofMatrix ((1 : Matrix (ι) (ι) S).map S.subtype) = _
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, CStarMatrix.one_apply, hij]
  map_add' x y := by ext i j; rfl
  map_mul' x y := by
    ext i k
    change S.subtype ((x * y) i k) = ∑ j, S.subtype (x i j) * S.subtype (y j k)
    simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' x := by
    ext i j
    change S.subtype (star (x j i)) = star (S.subtype (x j i))
    exact map_star S.subtype _
  commutes' z := by
    change CStarMatrix.ofMatrix ((algebraMap ℂ (Matrix (ι) (ι) S) z).map S.subtype) = _
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, CStarMatrix.one_apply, hij]

private theorem dense_stage_matrices [PartialOrder A] [StarOrderedRing A]
    (F : ℕ → StarSubalgebra ℂ A) (hF : Monotone F)
    (hdense : Dense (⋃ n, (F n : Set A))) (ι : Type*) [Fintype ι] :
    Dense {x : CStarMatrix (ι) (ι) A | ∃ n, ∀ i j, x i j ∈ F n} := by
  classical
  let T : Set A := ⋃ n, (F n : Set A)
  let U : Set (ι → A) := Set.pi Set.univ fun _ => T
  have hU : Dense U := dense_pi Set.univ (fun _ _ => hdense)
  have hM : Dense (Set.pi Set.univ (fun _ : ι => U) : Set (Matrix (ι) (ι) A)) :=
    dense_pi Set.univ (fun _ _ => hU)
  let e : Matrix (ι) (ι) A ≃L[ℂ] CStarMatrix (ι) (ι) A := CStarMatrix.ofMatrixL
  refine (e.surjective.denseRange.dense_image e.continuous hM).mono ?_
  rintro x ⟨m, hm, rfl⟩
  have hentries (i j : ι) : ∃ n, m i j ∈ F n := by
    have hij := (hm i (Set.mem_univ i)) j (Set.mem_univ j)
    exact Set.mem_iUnion.mp hij
  let N := Finset.univ.sup fun ij : ι × ι => (hentries ij.1 ij.2).choose
  refine ⟨N, fun i j => hF ?_ (hentries i j).choose_spec⟩
  exact Finset.le_sup (f := fun ij : ι × ι => (hentries ij.1 ij.2).choose)
    (Finset.mem_univ (i,j))

set_option maxHeartbeats 600000 in
private theorem approximate_af_projection
    (F : ℕ → StarSubalgebra ℂ A) (hF : Monotone F)
    (hfin : ∀ n, FiniteDimensional ℂ (F n))
    (hdense : Dense (⋃ n, (F n : Set A))) (p : Projection A) :
    ∃ n, letI := stageCStarAlgebra (F n) (hfin n); ∃ q : Projection (F n),
      MurrayVonNeumannEquivalent (mapProjection (F n).subtype.toNonUnitalStarAlgHom q) p := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing (A := A)
  obtain ⟨d, p⟩ := p
  letI : CStarAlgebra (CStarMatrix (Fin d) (Fin d) A) := inferInstance
  let P : CStarMatrix (Fin d) (Fin d) A := CStarMatrix.ofMatrix p.val
  have hP : IsStarProjection P := ⟨p.property.1, p.property.2⟩
  let selfAdj (x : CStarMatrix (Fin d) (Fin d) A) := (1 / 2 : ℝ) • (x + star x)
  have hc : Continuous selfAdj := by
    unfold selfAdj
    fun_prop
  have hfix : selfAdj P = P := by
    unfold selfAdj
    rw [hP.isSelfAdjoint.star_eq]
    module
  let U : Set (CStarMatrix (Fin d) (Fin d) A) := {x | ‖selfAdj x - P‖ < 1 / 4 ∧
    ‖selfAdj x * selfAdj x - selfAdj x‖ < 1 / 9}
  have hU : IsOpen U := (isOpen_lt (hc.sub continuous_const).norm continuous_const).inter
    (isOpen_lt ((hc.mul hc).sub hc).norm continuous_const)
  have hPU : P ∈ U := by
    change ‖selfAdj P - P‖ < _ ∧ ‖selfAdj P * selfAdj P - selfAdj P‖ < _
    rw [hfix, hP.isIdempotentElem.eq, sub_self, norm_zero]
    exact ⟨by norm_num, by norm_num⟩
  have hD := dense_stage_matrices F hF hdense (Fin d)
  obtain ⟨x, hx, hxU⟩ := hD.exists_mem_open hU ⟨P, hPU⟩
  obtain ⟨n, hn⟩ := hx
  letI := stageCStarAlgebra (F n) (hfin n)
  letI := CStarAlgebra.spectralOrder (F n)
  letI := CStarAlgebra.spectralOrderedRing (A := F n)
  letI : CStarAlgebra (CStarMatrix (Fin d) (Fin d) (F n)) := inferInstance
  let j := stageMatrixMap (ι := Fin d) (F n)
  let x' : CStarMatrix (Fin d) (Fin d) (F n) :=
    CStarMatrix.ofMatrix (fun i j => ⟨x i j, hn i j⟩)
  have hjx : j x' = x := rfl
  let a := (1 / 2 : ℝ) • (x' + star x')
  have ha : IsSelfAdjoint a := by
    change star ((1 / 2 : ℝ) • (x' + star x')) = _
    simp [star_smul, star_add, add_comm, a]
  have hja : j a = selfAdj x := by
    ext i k
    rfl
  have ha' : IsSelfAdjoint (selfAdj x) := hja ▸ ha.map j
  change ‖selfAdj x - P‖ < 1 / 4 ∧
    ‖selfAdj x * selfAdj x - selfAdj x‖ < 1 / 9 at hxU
  obtain ⟨hq, hdist⟩ := cutProjectionValue_spec _ ha' hxU.2
  let Q := cutProjectionValue a
  have hjQ : j Q = cutProjectionValue (selfAdj x) := by
    rw [← hja]
    exact map_cutProjectionValue j a ha
  have hinj : Function.Injective j := by
    intro b c h
    ext i k
    exact congrFun (congrFun h i) k
  have hQ : IsStarProjection Q := by
    refine ⟨?_, ?_⟩
    · apply hinj
      rw [map_mul, hjQ, hq.isIdempotentElem.eq]
    · apply hinj
      rw [map_star, hjQ, hq.isSelfAdjoint.star_eq]
  let q : MatrixProjection (F n) d :=
    ⟨CStarMatrix.ofMatrix.symm Q, hQ.isIdempotentElem, hQ.isSelfAdjoint.star_eq⟩
  let q' : MatrixProjection A d :=
    ⟨CStarMatrix.ofMatrix.symm (j Q), (hQ.isIdempotentElem.map j),
      (hQ.isSelfAdjoint.map j).star_eq⟩
  have hclose : ‖j Q - P‖ < 1 / 2 := by
    rw [hjQ]
    calc
      ‖cutProjectionValue (selfAdj x) - P‖ ≤
          ‖cutProjectionValue (selfAdj x) - selfAdj x‖ + ‖selfAdj x - P‖ := by
            simpa only [sub_add_sub_cancel] using
              norm_add_le (cutProjectionValue (selfAdj x) - selfAdj x) (selfAdj x - P)
      _ < 1 / 2 := by linarith [hxU.1, hxU.2]
  have he : MurrayVonNeumannEquivalent (⟨d, p⟩ : Projection A) ⟨d, q'⟩ :=
    matrix_equiv_of_close (by simpa [q', P] using hclose)
  exact ⟨n, ⟨d, q⟩, equiv_symm he⟩

open scoped Matrix

private theorem gram_eq_zero {i j : Type*} [Fintype i] (x : Matrix i j A)
    (hx : xᴴ * x = 0) : x = 0 := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing (A := A)
  ext a b
  have hsum : (∑ k, star (x k b) * x k b) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hx b) b
  exact (CStarRing.star_mul_self_eq_zero_iff _).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => star_mul_self_nonneg (x k b)).mp
      hsum a (Finset.mem_univ a))

private theorem right_support {i j : Type*} [Fintype i] [Fintype j]
    {p : Matrix j j A} (hp : p * p = p) (hp' : pᴴ = p)
    {x : Matrix i j A} (hx : xᴴ * x = p) : x * p = x := by
  apply sub_eq_zero.mp
  apply gram_eq_zero
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hp', Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ x, hx, hp, sub_self]

private theorem starMap_reflect_isUnit [FiniteDimensional ℂ A] (j : A →⋆ₐ[ℂ] B)
    (hj : Function.Injective j) {x : A} (hx : IsUnit (j x)) : IsUnit x := by
  haveI : IsClosed (j.range : Set B) :=
    Submodule.closed_of_finiteDimensional (LinearMap.range j.toAlgHom.toLinearMap)
  let e := StarAlgEquiv.ofInjective j hj
  have he : IsUnit (e x) := (StarSubalgebra.coe_isUnit j.range).mp hx
  simpa only [e.symm_apply_apply] using he.map e.symm

private def liftStageMatrix {ι κ : Type*} {S : StarSubalgebra ℂ A}
    (X : Matrix ι κ A) (hX : ∀ i j, X i j ∈ S) : Matrix ι κ S :=
  fun i j => ⟨X i j, hX i j⟩

private theorem stageMatrixMap_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : StarSubalgebra ℂ A) :
    Function.Injective (stageMatrixMap (ι := ι) S) := by
  intro x y h
  ext i j
  exact congrFun (congrFun h i) j

set_option maxHeartbeats 700000 in
private theorem detect_stage_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℕ → StarSubalgebra ℂ A) (hF : Monotone F)
    (hfin : ∀ n, FiniteDimensional ℂ (F n)) (hdense : Dense (⋃ n, (F n : Set A)))
    {P Q : Matrix ι ι A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (n : ℕ) (hPn : ∀ i j, P i j ∈ F n) (hQn : ∀ i j, Q i j ∈ F n)
    {U : Matrix ι ι A} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hUP : U * P = Q * U) :
    ∃ m, ∃ hnm : n ≤ m, ∃ V : Matrix ι ι (F m),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      V * liftStageMatrix P (fun i j => hF hnm (hPn i j)) =
        liftStageMatrix Q (fun i j => hF hnm (hQn i j)) * V := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing (A := A)
  letI : CStarAlgebra (CStarMatrix ι ι A) := inferInstance
  let p := CStarMatrix.ofMatrix P
  let q := CStarMatrix.ofMatrix Q
  let u := CStarMatrix.ofMatrix U
  let glue (x : CStarMatrix ι ι A) := q * x * p + (1 - q) * x * (1 - p)
  have hc : Continuous glue := by unfold glue; fun_prop
  have hgu : glue u = u := by
    have hcomm : u * p = q * u := hUP
    have hp : p * p = p := hP.isIdempotentElem
    have hq : q * q = q := hQ.isIdempotentElem
    unfold glue
    simp only [← hcomm, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp]
    abel
  have hui : IsUnit u := ⟨⟨u, star u, hU', hU⟩, rfl⟩
  have hopen : IsOpen {x | IsUnit (glue x)} := Units.isOpen.preimage hc
  obtain ⟨x, ⟨k, hk⟩, hx⟩ := (dense_stage_matrices F hF hdense ι).exists_mem_open
    hopen ⟨u, by simp only [Set.mem_setOf_eq, hgu, hui]⟩
  let m := max n k
  have hnm : n ≤ m := le_max_left _ _
  have hkm : k ≤ m := le_max_right _ _
  letI := stageCStarAlgebra (F m) (hfin m)
  letI := CStarAlgebra.spectralOrder (F m)
  letI := CStarAlgebra.spectralOrderedRing (A := F m)
  letI : CStarAlgebra (CStarMatrix ι ι (F m)) := inferInstance
  letI : FiniteDimensional ℂ (F m) := hfin m
  letI : FiniteDimensional ℂ (CStarMatrix ι ι (F m)) :=
    let e : Matrix ι ι (F m) ≃L[ℂ] CStarMatrix ι ι (F m) := CStarMatrix.ofMatrixL
    FiniteDimensional.of_surjective e.toLinearEquiv.toLinearMap e.surjective
  let j := stageMatrixMap (ι := ι) (F m)
  have hj := stageMatrixMap_injective (ι := ι) (F m)
  let p' := CStarMatrix.ofMatrix (liftStageMatrix P (fun i j => hF hnm (hPn i j)))
  let q' := CStarMatrix.ofMatrix (liftStageMatrix Q (fun i j => hF hnm (hQn i j)))
  let x' := CStarMatrix.ofMatrix
    (liftStageMatrix (CStarMatrix.ofMatrix.symm x) (fun i j => hF hkm (hk i j)))
  have hp' : IsStarProjection p' := by
    refine ⟨hj ?_, hj ?_⟩
    · rw [map_mul]
      exact hP.isIdempotentElem
    · rw [map_star]
      exact hP.isSelfAdjoint.star_eq
  have hq' : IsStarProjection q' := by
    refine ⟨hj ?_, hj ?_⟩
    · rw [map_mul]
      exact hQ.isIdempotentElem
    · rw [map_star]
      exact hQ.isSelfAdjoint.star_eq
  let z := q' * x' * p' + (1 - q') * x' * (1 - p')
  have hjz : j z = glue x := by
    simp only [z, map_add, map_mul, map_sub, map_one]
    rfl
  have hz : IsUnit z := starMap_reflect_isUnit j hj (hjz.symm ▸ hx)
  have hp0 : (1 - p') * p' = 0 := by simp [sub_mul, hp'.isIdempotentElem.eq]
  have hq0 : q' * (1 - q') = 0 := by simp [mul_sub, hq'.isIdempotentElem.eq]
  have hzp : z * p' = q' * z := by
    have hp2 : p' * p' = p' := hp'.isIdempotentElem
    have hq2 : q' * q' = q' := hq'.isIdempotentElem
    calc
      z * p' = q' * x' * p' := by
        simp only [z, add_mul]
        rw [mul_assoc (q' * x') p' p', hp2,
          mul_assoc ((1 - q') * x') (1 - p') p', hp0, mul_zero, add_zero]
      _ = q' * z := by
        simp only [z, mul_add]
        rw [← mul_assoc q' (q' * x') p', ← mul_assoc q' q' x', hq2,
          ← mul_assoc q' ((1 - q') * x') (1 - p'), ← mul_assoc q' (1 - q') x',
          hq0, zero_mul, zero_mul, add_zero]
  obtain ⟨v, hv, hv', hvp⟩ := exists_unitary_intertwiner hp'.isSelfAdjoint hq'.isSelfAdjoint hzp hz
  exact ⟨m, hnm, CStarMatrix.ofMatrix.symm v, hv, hv', hvp⟩

private theorem detect_stage_equivalence {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : ℕ → StarSubalgebra ℂ A) (hF : Monotone F)
    (hfin : ∀ n, FiniteDimensional ℂ (F n)) (hdense : Dense (⋃ n, (F n : Set A)))
    {p : Matrix ι ι A} {q : Matrix κ κ A}
    (hp : p * p = p) (hps : pᴴ = p) (hq : q * q = q) (hqs : qᴴ = q)
    (n : ℕ) (hpn : ∀ i j, p i j ∈ F n) (hqn : ∀ i j, q i j ∈ F n)
    {w : Matrix κ ι A} (hw : wᴴ * w = p) (hw' : w * wᴴ = q) :
    ∃ m, ∃ hnm : n ≤ m, ∃ v : Matrix κ ι (F m),
      vᴴ * v = liftStageMatrix p (fun i j => hF hnm (hpn i j)) ∧
      v * vᴴ = liftStageMatrix q (fun i j => hF hnm (hqn i j)) := by
  let P : Matrix (ι ⊕ κ) (ι ⊕ κ) A := Matrix.fromBlocks p 0 0 0
  let Q : Matrix (ι ⊕ κ) (ι ⊕ κ) A := Matrix.fromBlocks 0 0 0 q
  let U : Matrix (ι ⊕ κ) (ι ⊕ κ) A := Matrix.fromBlocks (1 - p) wᴴ w (1 - q)
  have hP : IsStarProjection P := by
    constructor
    · change P * P = P
      simp [P, Matrix.fromBlocks_multiply, hp]
    · change Pᴴ = P
      simp [P, Matrix.fromBlocks_conjTranspose, hps]
  have hQ : IsStarProjection Q := by
    constructor
    · change Q * Q = Q
      simp [Q, Matrix.fromBlocks_multiply, hq]
    · change Qᴴ = Q
      simp [Q, Matrix.fromBlocks_conjTranspose, hqs]
  have hPn (i j) : P i j ∈ F n := by
    cases i <;> cases j <;> simp [P, hpn]
  have hQn (i j) : Q i j ∈ F n := by
    cases i <;> cases j <;> simp [Q, hqn]
  have hwp := right_support hp hps hw
  have hwq : wᴴ * q = wᴴ := right_support hq hqs (by simpa using hw')
  have hqw : q * w = w := by
    simpa [Matrix.conjTranspose_mul, hqs] using congrArg Matrix.conjTranspose hwq
  have hpw : p * wᴴ = wᴴ := by
    simpa [Matrix.conjTranspose_mul, hps] using congrArg Matrix.conjTranspose hwp
  have hU : Uᴴ = U := by simp [U, Matrix.fromBlocks_conjTranspose, hps, hqs]
  have hu2 : U * U = 1 := by
    rw [← Matrix.fromBlocks_one]
    simp [U, Matrix.fromBlocks_multiply, Matrix.sub_mul, Matrix.mul_sub,
      hp, hq, hw, hw', hwp, hwq, hqw, hpw]
  have hUP : U * P = Q * U := by
    simp [U, P, Q, Matrix.fromBlocks_multiply, Matrix.sub_mul, Matrix.mul_sub,
      hp, hq, hwp, hqw]
  obtain ⟨m, hnm, V, hV, hV', hVP⟩ := detect_stage_unitary F hF hfin hdense hP hQ n
    hPn hQn (show Uᴴ * U = 1 by rw [hU, hu2]) (show U * Uᴴ = 1 by rw [hU, hu2]) hUP
  let p' := liftStageMatrix p (fun i j => hF hnm (hpn i j))
  let q' := liftStageMatrix q (fun i j => hF hnm (hqn i j))
  let P' : Matrix (ι ⊕ κ) (ι ⊕ κ) (F m) := Matrix.fromBlocks p' 0 0 0
  let Q' : Matrix (ι ⊕ κ) (ι ⊕ κ) (F m) := Matrix.fromBlocks 0 0 0 q'
  have hPle : liftStageMatrix P (fun i j => hF hnm (hPn i j)) = P' := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    cases i <;> cases j <;> rfl
  have hQle : liftStageMatrix Q (fun i j => hF hnm (hQn i j)) = Q' := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    cases i <;> cases j <;> rfl
  rw [hPle, hQle] at hVP
  have hp' : p' * p' = p' := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    simpa [Matrix.mul_apply, p', liftStageMatrix] using congrFun (congrFun hp i) j
  have hps' : p'ᴴ = p' := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    simpa [p', liftStageMatrix] using congrFun (congrFun hps i) j
  have hP' : P' * P' = P' := by simp [P', Matrix.fromBlocks_multiply, hp']
  have hPs' : P'ᴴ = P' := by simp [P', Matrix.fromBlocks_conjTranspose, hps']
  let W := V * P'
  let v := W.toBlocks₂₁
  have hW : W = Q' * W * P' := by
    change V * P' = Q' * (V * P') * P'
    rw [← Matrix.mul_assoc Q' V P', ← hVP, Matrix.mul_assoc, hP', Matrix.mul_assoc, hP']
  have hwblock : W = Matrix.fromBlocks 0 0 v 0 := by
    have hzero₁ : W.toBlocks₁₁ = 0 := by
      conv_lhs => rw [hW, ← Matrix.fromBlocks_toBlocks W]
      simp [P', Q', Matrix.fromBlocks_multiply]
    have hzero₂ : W.toBlocks₁₂ = 0 := by
      conv_lhs => rw [hW, ← Matrix.fromBlocks_toBlocks W]
      simp [P', Q', Matrix.fromBlocks_multiply]
    have hzero₃ : W.toBlocks₂₂ = 0 := by
      conv_lhs => rw [hW, ← Matrix.fromBlocks_toBlocks W]
      simp [P', Q', Matrix.fromBlocks_multiply]
    nth_rw 1 [← Matrix.fromBlocks_toBlocks W]
    rw [hzero₁, hzero₂, hzero₃]
  have hv₁ : Wᴴ * W = P' := by
    change (V * P')ᴴ * (V * P') = P'
    rw [Matrix.conjTranspose_mul, hPs', Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V P',
      hV, Matrix.one_mul, hP']
  have hv₂ : W * Wᴴ = Q' := by
    change (V * P') * (V * P')ᴴ = Q'
    rw [Matrix.conjTranspose_mul, hPs', Matrix.mul_assoc, ← Matrix.mul_assoc P' P' Vᴴ,
      hP', ← Matrix.mul_assoc, hVP, Matrix.mul_assoc, hV', Matrix.mul_one]
  refine ⟨m, hnm, v, ?_, ?_⟩
  · simpa [hwblock, P', Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] using
      congrArg Matrix.toBlocks₁₁ hv₁
  · simpa [hwblock, Q', Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] using
      congrArg Matrix.toBlocks₂₂ hv₂

section FiniteStructure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

private abbrev MatrixProduct (d : ι → ℕ) := ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℂ

private def matrixUnit (d : ι → ℕ) (a : ι) (i j : Fin (d a)) : MatrixProduct d :=
  Pi.single a (Matrix.single i j 1)

private theorem matrixUnit_mul_apply (a : ι) (i j : Fin (d a)) (x : MatrixProduct d) :
    matrixUnit d a i j * x = ∑ l, x a j l • matrixUnit d a i l := by
  funext b
  by_cases h : b = a
  · subst b
    simp only [Pi.mul_apply, matrixUnit, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply]
    ext s t
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hs : s = i
    · subst s
      rw [Matrix.single_mul_apply_same]
      simp
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hs]
      simp [Ne.symm hs]
  · simp only [Pi.mul_apply, matrixUnit, Pi.single_eq_of_ne h, zero_mul, Finset.sum_apply,
      Pi.smul_apply, smul_zero, Finset.sum_const_zero]

private theorem sum_matrixUnit_diag :
    (∑ a : ι, ∑ i : Fin (d a), matrixUnit d a i i) = 1 := by
  funext a
  simp only [Finset.sum_apply, Pi.one_apply, matrixUnit]
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same, Matrix.sum_single_one]
  · intro b hb hab
    simp [Pi.single_eq_of_ne (Ne.symm hab)]
  · simp

private theorem matrixUnit_sum (x : MatrixProduct d) :
    (∑ a : ι, ∑ i, ∑ j, x a i j • matrixUnit d a i j) = x := by
  funext a
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · simp only [matrixUnit, Pi.smul_apply, Pi.single_eq_same, Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.sum_sum_single (x a)
  · intro b hb hab
    simp [matrixUnit, Pi.single_eq_of_ne (Ne.symm hab)]
  · simp

private theorem weighted_star_equiv [FiniteDimensional ℂ A] (f : MatrixProduct d ≃ₐ[ℂ] A) :
    Nonempty (MatrixProduct d ≃⋆ₐ[ℂ] A) := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing (A := A)
  let e (a : ι) (i j : Fin (d a)) := f (matrixUnit d a i j)
  let z := ∑ a : ι, ∑ i : Fin (d a), ∑ j : Fin (d a), star (e a i j) * e a i j
  have hpos : 0 ≤ z := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro i hi
    exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg _
  have he1 : (∑ a : ι, ∑ i : Fin (d a), e a i i) = 1 := by
    simpa only [e, map_sum, map_one] using congrArg f (sum_matrixUnit_diag (d := d))
  have hzker (x : A) (hx : z * x = 0) : x = 0 := by
    have hzsum : (∑ a : ι, ∑ i : Fin (d a), ∑ j : Fin (d a),
        star (e a i j * x) * (e a i j * x)) = 0 := by
      simpa only [z, Finset.sum_mul, Finset.mul_sum, star_mul, mul_assoc, mul_zero] using
        congrArg (star x * ·) hx
    have hnon (a : ι) (i j : Fin (d a)) : 0 ≤ star (e a i j * x) * (e a i j * x) :=
      star_mul_self_nonneg _
    have hzero (a : ι) (i j : Fin (d a)) : e a i j * x = 0 := by
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hnon b k l)).mp hzsum a (Finset.mem_univ a)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun l _ => hnon a k l)).mp ha i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnon a i l)).mp hi j (Finset.mem_univ j)
    calc
      x = (∑ a : ι, ∑ i : Fin (d a), e a i i) * x := by rw [he1, one_mul]
      _ = 0 := by simp [Finset.sum_mul, hzero]
  have hzinj : Function.Injective ((LinearMap.mulLeft ℂ z) : A →ₗ[ℂ] A) := by
    intro x y h
    change z * x = z * y at h
    exact sub_eq_zero.mp (hzker (x - y) (by rw [mul_sub, h, sub_self]))
  have hzsurj : Function.Surjective ((LinearMap.mulLeft ℂ z) : A →ₗ[ℂ] A) :=
    LinearMap.injective_iff_surjective.mp hzinj
  obtain ⟨r, hr⟩ := hzsurj 1
  change z * r = 1 at hr
  have hr' : r * z = 1 := by
    apply hzinj
    change z * (r * z) = z * 1
    rw [← mul_assoc, hr, one_mul, mul_one]
  have hzunit : IsUnit z := ⟨⟨z, r, hr, hr'⟩, rfl⟩
  have hzexpand (x : MatrixProduct d) :
      z * f x = ∑ a : ι, ∑ i : Fin (d a), ∑ j : Fin (d a), ∑ l : Fin (d a),
        x a j l • (star (e a i j) * e a i l) := by
    simp only [z, Finset.sum_mul, mul_assoc]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp only [e, ← map_mul, matrixUnit_mul_apply, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  have hzstar (x : MatrixProduct d) : z * f x = star (f (star x)) * z := by
    have hzsa := hpos.isSelfAdjoint.star_eq
    conv_rhs => rw [← hzsa, ← star_mul]
    rw [hzexpand x, hzexpand (star x)]
    simp only [star_sum, star_smul, star_mul, star_star, Pi.star_apply, Matrix.star_apply]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_comm
  let s := CFC.sqrt z
  have hss : s * s = z := CFC.sqrt_mul_sqrt_self z hpos
  have hs : star s = s := (CFC.sqrt_nonneg z).isSelfAdjoint.star_eq
  have hsu : IsUnit s := (CFC.isUnit_sqrt_iff_isStrictlyPositive).mpr (hzunit.isStrictlyPositive hpos)
  let U := hsu.unit
  have hU : (U : A) = s := hsu.unit_spec
  have hUs : star U = U := by
    apply Units.ext
    change star (U : A) = (U : A)
    rw [hU, hs]
  let c : A ≃ₐ[ℂ] A := MulSemiringAction.toAlgEquiv _ A (ConjAct.toConjAct U)
  let g := f.trans c
  have hg (x : MatrixProduct d) : g x = s * f x * ↑U⁻¹ := by
    change (U : A) * f x * ↑U⁻¹ = _
    rw [hU]
  refine ⟨{ __ := g, map_smul' := map_smul g, map_star' := ?_ }⟩
  intro x
  change g (star x) = star (g x)
  rw [hg, hg, star_mul, star_mul, hs]
  have hsi : star (↑U⁻¹ : A) = (↑U⁻¹ : A) := by
    change (↑(star U⁻¹) : A) = _
    rw [star_inv, hUs]
  rw [hsi]
  have hsq := hzstar (star x)
  rw [star_star, ← hss] at hsq
  have hleft : (↑U⁻¹ : A) * s = 1 := by rw [← hU]; exact U.inv_val
  have hright : s * (↑U⁻¹ : A) = 1 := by rw [← hU]; exact U.val_inv
  simpa only [mul_assoc, ← mul_assoc (↑U⁻¹ : A) s, hleft, one_mul, hright, mul_one] using
    congrArg (fun a : A => (↑U⁻¹ : A) * a * (↑U⁻¹ : A)) hsq

private def inclusionMatrix {m n : Type*} [DecidableEq m] {R : Type*} [Zero R] [One R]
    (e : n ↪ m) : Matrix m n R :=
  Matrix.of fun i j => if i = e j then 1 else 0

private theorem inclusionMatrix_gram {m n R : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq n] [Semiring R] [StarRing R] (e : n ↪ m) :
    (inclusionMatrix (R := R) e)ᴴ * inclusionMatrix (R := R) e = (1 : Matrix n n R) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inclusionMatrix, Matrix.of_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (e i)]
  · simp [e.injective.eq_iff]
  · intro k hk hki
    simp [hki]
  · simp

private theorem inclusionMatrix_range {m n R : Type*} [Fintype n] [DecidableEq m]
    [Semiring R] [StarRing R] (e : n ↪ m) :
    inclusionMatrix (R := R) e * (inclusionMatrix (R := R) e)ᴴ =
      Matrix.diagonal (fun i => @ite R (i ∈ Set.range e) (Classical.propDecidable _) 1 0) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inclusionMatrix, Matrix.of_apply,
    Matrix.diagonal_apply, apply_ite star, star_one, star_zero]
  by_cases hr : i ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hr
    rw [Finset.sum_eq_single k]
    · simp [eq_comm]
    · intro l hl hlk
      simp [e.injective.eq_iff, Ne.symm hlk]
    · simp
  · simp only [hr, if_false, ite_self]
    exact Finset.sum_eq_zero fun k _ => by simp [show i ≠ e k from fun h => hr ⟨k, h.symm⟩]

private theorem scalar_projection_factor {m : Type*} [Fintype m] [DecidableEq m]
    {p : Matrix m m ℂ} (hp : p * p = p) (hs : pᴴ = p) :
    ∃ r : ℕ, ∃ W : Matrix m (Fin r) ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = p := by
  classical
  have hh : p.IsHermitian := hs
  let u := hh.eigenvectorUnitary
  let v : m → ℂ := RCLike.ofReal ∘ hh.eigenvalues
  have hd : Unitary.conjStarAlgAut ℂ _ (star u) p = Matrix.diagonal v :=
    hh.conjStarAlgAut_star_eigenvectorUnitary
  have hd2 : Matrix.diagonal v * Matrix.diagonal v = Matrix.diagonal v := by
    rw [← hd, ← map_mul, hp]
  have hv (i : m) : v i = 0 ∨ v i = 1 := by
    rw [Matrix.diagonal_mul_diagonal] at hd2
    have h : v i * v i = v i := by simpa using congrFun (congrFun hd2 i) i
    have hz : v i * (v i - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  let T := {i : m // v i = 1}
  let e0 : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let e := e0.toEmbedding.trans (Function.Embedding.subtype (fun i : m => v i = 1))
  let J : Matrix m (Fin (Fintype.card T)) ℂ := inclusionMatrix e
  have hJ : Jᴴ * J = 1 := inclusionMatrix_gram e
  have hJ' : J * Jᴴ = Matrix.diagonal v := by
    change inclusionMatrix (R := ℂ) e * (inclusionMatrix (R := ℂ) e)ᴴ = _
    rw [inclusionMatrix_range]
    congr 1
    funext i
    have hmem : i ∈ Set.range e ↔ v i = 1 := by
      constructor
      · rintro ⟨k, rfl⟩
        exact (e0 k).property
      · intro hi
        exact ⟨e0.symm ⟨i, hi⟩, congrArg Subtype.val (e0.apply_symm_apply ⟨i, hi⟩)⟩
    rcases hv i with h | h <;> simp [hmem, h]
  refine ⟨_, (u : Matrix m m ℂ) * J, ?_, ?_⟩
  · have hu : (u : Matrix m m ℂ)ᴴ * (u : Matrix m m ℂ) = 1 :=
      Unitary.coe_star_mul_self u
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((u : Matrix m m ℂ)ᴴ),
      hu, Matrix.one_mul, hJ]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J, hJ']
    rw [← Matrix.mul_assoc]
    change Unitary.conjStarAlgAut ℂ _ u (Matrix.diagonal v) = p
    exact hh.spectral_theorem.symm

private theorem scalar_equiv_of_trace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {p : Matrix m m ℂ} {q : Matrix n n ℂ}
    (hp : p * p = p) (hp' : pᴴ = p) (hq : q * q = q) (hq' : qᴴ = q)
    (ht : p.trace = q.trace) :
    ∃ w : Matrix n m ℂ, wᴴ * w = p ∧ w * wᴴ = q := by
  obtain ⟨r, x, hx, hx'⟩ := scalar_projection_factor hp hp'
  obtain ⟨s, y, hy, hy'⟩ := scalar_projection_factor hq hq'
  have hr : p.trace = (r : ℂ) := by
    rw [← hx', Matrix.trace_mul_comm, hx, Matrix.trace_one, Fintype.card_fin]
  have hs : q.trace = (s : ℂ) := by
    rw [← hy', Matrix.trace_mul_comm, hy, Matrix.trace_one, Fintype.card_fin]
  have hrs : r = s := by exact_mod_cast hr.symm.trans (ht.trans hs)
  subst s
  refine ⟨y * xᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc yᴴ y xᴴ, hy, Matrix.one_mul, hx']
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc xᴴ x yᴴ, hx, Matrix.one_mul, hy']

private def flattenBlock {i j : Type*} (f : A ≃⋆ₐ[ℂ] MatrixProduct d)
    (x : Matrix i j A) (a : ι) : Matrix (i × Fin (d a)) (j × Fin (d a)) ℂ :=
  Matrix.of fun s t => f (x s.1 t.1) a s.2 t.2

private theorem flatten_injective {i j : Type*} (f : A ≃⋆ₐ[ℂ] MatrixProduct d) :
    Function.Injective (flattenBlock (i := i) (j := j) f) := by
  intro p q h
  ext s t
  apply f.injective
  funext a
  exact Matrix.ext fun k l => congrFun (congrFun (congrFun h a) (s,k)) (t,l)

private def unflattenBlocks {i j : Type*} (f : A ≃⋆ₐ[ℂ] MatrixProduct d)
    (M : ∀ a, Matrix (i × Fin (d a)) (j × Fin (d a)) ℂ) : Matrix i j A :=
  Matrix.of fun s t => f.symm fun a k l => M a (s,k) (t,l)

private theorem flatten_unflatten {i j : Type*} (f : A ≃⋆ₐ[ℂ] MatrixProduct d)
    (M : ∀ a, Matrix (i × Fin (d a)) (j × Fin (d a)) ℂ) (a : ι) :
    flattenBlock f (unflattenBlocks f M) a = M a := by
  ext ⟨s,k⟩ ⟨t,l⟩
  change f (f.symm (fun a k l => M a (s,k) (t,l))) a k l = _
  exact congrArg (fun z : MatrixProduct d => z a k l)
    (f.apply_symm_apply (fun a k l => M a (s,k) (t,l)))

private theorem flatten_mul {i j k : Type*} [Fintype j]
    (f : A ≃⋆ₐ[ℂ] MatrixProduct d) (p : Matrix i j A) (q : Matrix j k A) (a : ι) :
    flattenBlock f (p * q) a = flattenBlock f p a * flattenBlock f q a := by
  ext ⟨s,b⟩ ⟨t,c⟩
  change f ((p * q) s t) a b c = _
  simp [Matrix.mul_apply, map_sum, map_mul, Finset.sum_apply, Matrix.sum_apply,
    flattenBlock, Fintype.sum_prod_type]

private theorem flatten_star {i j : Type*} (f : A ≃⋆ₐ[ℂ] MatrixProduct d)
    (p : Matrix i j A) (a : ι) : flattenBlock f pᴴ a = (flattenBlock f p a)ᴴ := by
  ext ⟨s,b⟩ ⟨t,c⟩
  change f (star (p t s)) a b c = _
  rw [map_star]
  rfl

private theorem finiteDimensional_star_structure [FiniteDimensional ℂ A] :
    ∃ n : ℕ, ∃ d : Fin n → ℕ, (∀ a, NeZero (d a)) ∧
      Nonempty (A ≃⋆ₐ[ℂ] MatrixProduct d) := by
  letI : IsSemisimpleRing A := finiteDimensional_isSemisimpleRing
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  obtain ⟨f⟩ := weighted_star_equiv e.symm
  exact ⟨n, d, hd, ⟨f.symm⟩⟩

private theorem trace_flatten_block (f : A ≃⋆ₐ[ℂ] MatrixProduct d)
    (p q : Projection A) (a : ι) :
    (flattenBlock f (blockProjection p q).2.val a).trace =
      (flattenBlock f p.2.val a).trace + (flattenBlock f q.2.val a).trace := by
  simp only [Matrix.trace, Fintype.sum_prod_type]
  let g (i : Fin (p.1 + q.1)) := ∑ j : Fin (d a),
    f ((blockProjection p q).2.val i i) a j j
  change (∑ i, g i) = _
  rw [← Equiv.sum_comp finSumFinEquiv g]
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change f (Matrix.fromBlocks p.2.val 0 0 q.2.val
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))) a j j = _
    rw [Equiv.symm_apply_apply]
    rfl
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change f (Matrix.fromBlocks p.2.val 0 0 q.2.val
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))) a j j = _
    rw [Equiv.symm_apply_apply]
    rfl

private theorem finite_cancel [FiniteDimensional ℂ A] {r p q : Projection A}
    (he : MurrayVonNeumannEquivalent (blockProjection r p) (blockProjection r q)) :
    MurrayVonNeumannEquivalent p q := by
  obtain ⟨n, d, hd, ⟨f⟩⟩ := finiteDimensional_star_structure (A := A)
  obtain ⟨w, hw, hw'⟩ := he
  have htrace (a : Fin n) :
      (flattenBlock f p.2.val a).trace = (flattenBlock f q.2.val a).trace := by
    have hw₁ := congrArg (fun x => (flattenBlock f x a).trace) hw
    have hw₂ := congrArg (fun x => (flattenBlock f x a).trace) hw'
    change (flattenBlock f (wᴴ * w) a).trace =
      (flattenBlock f (blockProjection r p).2.val a).trace at hw₁
    change (flattenBlock f (w * wᴴ) a).trace =
      (flattenBlock f (blockProjection r q).2.val a).trace at hw₂
    rw [flatten_mul, trace_flatten_block] at hw₁ hw₂
    exact add_left_cancel (hw₁.symm.trans ((Matrix.trace_mul_comm _ _).trans hw₂))
  have h (a : Fin n) : ∃ v : Matrix (Fin q.1 × Fin (d a)) (Fin p.1 × Fin (d a)) ℂ,
      vᴴ * v = flattenBlock f p.2.val a ∧ v * vᴴ = flattenBlock f q.2.val a := by
    apply scalar_equiv_of_trace _ _ _ _ (htrace a)
    · rw [← flatten_mul, p.2.property.1]
    · rw [← flatten_star, p.2.property.2]
    · rw [← flatten_mul, q.2.property.1]
    · rw [← flatten_star, q.2.property.2]
  choose v hv hv' using h
  refine ⟨unflattenBlocks f v, ?_, ?_⟩
  · apply flatten_injective f
    funext a
    rw [flatten_mul, flatten_star, flatten_unflatten, hv]
  · apply flatten_injective f
    funext a
    rw [flatten_mul, flatten_star, flatten_unflatten, hv']

end FiniteStructure

private def entriesIn {S : StarSubalgebra ℂ A} (p : Projection A) : Prop :=
  ∀ i j, p.2.val i j ∈ S

private theorem entriesIn_mapStage (S : StarSubalgebra ℂ A) (hS : FiniteDimensional ℂ S) :
    letI := stageCStarAlgebra S hS
    ∀ p : Projection S, entriesIn (S := S) (mapProjection S.subtype.toNonUnitalStarAlgHom p) :=
  fun p =>
  fun i j => (p.2.val i j).property

private theorem entriesIn_block {S : StarSubalgebra ℂ A} {p q : Projection A}
    (hp : entriesIn (S := S) p) (hq : entriesIn (S := S) q) :
    entriesIn (S := S) (blockProjection p q) := by
  intro i j
  change Matrix.fromBlocks p.2.val 0 0 q.2.val
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) ∈ S
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
  · apply hp
  · exact S.zero_mem
  · exact S.zero_mem
  · apply hq

private def stageProjection {S : StarSubalgebra ℂ A} (p : Projection A)
    (hp : entriesIn (S := S) p) : Projection S :=
  ⟨p.1, ⟨liftStageMatrix p.2.val hp, by
    constructor
    · apply Matrix.ext
      intro i j
      apply Subtype.ext
      simpa [Matrix.mul_apply, liftStageMatrix] using congrFun (congrFun p.2.property.1 i) j
    · apply Matrix.ext
      intro i j
      apply Subtype.ext
      exact congrFun (congrFun p.2.property.2 i) j⟩⟩

private theorem map_stageProjection {S : StarSubalgebra ℂ A} (hS : FiniteDimensional ℂ S)
    (p : Projection A) (hp : entriesIn (S := S) p) :
    letI := stageCStarAlgebra S hS
    mapProjection S.subtype.toNonUnitalStarAlgHom (stageProjection p hp) = p := by
  exact Sigma.ext (show p.1 = p.1 from rfl) (heq_of_eq (Subtype.ext rfl))

private theorem stageProjection_block {S : StarSubalgebra ℂ A} (hS : FiniteDimensional ℂ S)
    (p q : Projection A) (hp : entriesIn (S := S) p) (hq : entriesIn (S := S) q) :
    letI := stageCStarAlgebra S hS
    stageProjection (blockProjection p q) (entriesIn_block hp hq) =
      blockProjection (stageProjection p hp) (stageProjection q hq) := by
  refine Sigma.ext (show p.1 + q.1 = p.1 + q.1 from rfl) ?_
  apply heq_of_eq
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  change Matrix.fromBlocks p.2.val 0 0 q.2.val
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
    ((Matrix.fromBlocks (liftStageMatrix p.2.val hp) 0 0 (liftStageMatrix q.2.val hq)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) : S) : A)
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

set_option maxHeartbeats 1600000 in
private theorem af_projection_cancel (hA : IsAF A) {p q : Projection A}
    (h : projectionClass p = projectionClass q) : MurrayVonNeumannEquivalent p q := by
  obtain ⟨r, hr⟩ := exists_stabilizing_projection h
  obtain ⟨F, hF, hfin, hdense⟩ := hA
  have approx (x : Projection A) : ∃ n, ∃ y : Projection A,
      entriesIn (S := F n) y ∧ MurrayVonNeumannEquivalent y x := by
    obtain ⟨n, hn⟩ := approximate_af_projection F hF hfin hdense x
    letI := stageCStarAlgebra (F n) (hfin n)
    obtain ⟨y, hy⟩ := hn
    exact ⟨n, _, entriesIn_mapStage (F n) (hfin n) y, hy⟩
  obtain ⟨np, p', hp, hpe⟩ := approx p
  obtain ⟨nq, q', hq, hqe⟩ := approx q
  obtain ⟨nr, r', hr', hre⟩ := approx r
  let n := max np (max nq nr)
  have henp : entriesIn (S := F n) p' := fun i j => hF (show np ≤ n by omega) (hp i j)
  have henq : entriesIn (S := F n) q' := fun i j => hF (show nq ≤ n by omega) (hq i j)
  have henr : entriesIn (S := F n) r' := fun i j => hF (show nr ≤ n by omega) (hr' i j)
  have he : MurrayVonNeumannEquivalent (blockProjection r' p') (blockProjection r' q') :=
    equiv_trans (blockProjection_congr hre hpe)
      (equiv_trans hr (blockProjection_congr (equiv_symm hre) (equiv_symm hqe)))
  obtain ⟨w, hw, hw'⟩ := he
  let rp := blockProjection r' p'
  let rq := blockProjection r' q'
  obtain ⟨m, hnm, v, hv, hv'⟩ := detect_stage_equivalence F hF hfin hdense
    rp.2.property.1 rp.2.property.2 rq.2.property.1 rq.2.property.2 n
    (entriesIn_block henr henp) (entriesIn_block henr henq) hw hw'
  letI := stageCStarAlgebra (F m) (hfin m)
  letI := hfin m
  have hmp : entriesIn (S := F m) p' := fun i j => hF hnm (henp i j)
  have hmq : entriesIn (S := F m) q' := fun i j => hF hnm (henq i j)
  have hmr : entriesIn (S := F m) r' := fun i j => hF hnm (henr i j)
  have hvb : MurrayVonNeumannEquivalent
      (stageProjection rp (entriesIn_block hmr hmp))
      (stageProjection rq (entriesIn_block hmr hmq)) := ⟨v, hv, hv'⟩
  change MurrayVonNeumannEquivalent
    (stageProjection (blockProjection r' p') (entriesIn_block hmr hmp))
    (stageProjection (blockProjection r' q') (entriesIn_block hmr hmq)) at hvb
  rw [stageProjection_block (hfin m) r' p' hmr hmp,
    stageProjection_block (hfin m) r' q' hmr hmq] at hvb
  have hstage := finite_cancel hvb
  have hamb := map_equiv (F m).subtype.toNonUnitalStarAlgHom hstage
  rw [map_stageProjection (hfin m) p' hmp, map_stageProjection (hfin m) q' hmq] at hamb
  exact equiv_trans (equiv_symm hpe) (equiv_trans hamb hqe)

section MatrixUnits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

private theorem matrixUnit_star (a : ι) (i j : Fin (d a)) :
    star (matrixUnit d a i j) = matrixUnit d a j i := by
  funext b
  by_cases h : b = a
  · subst b
    simp only [Pi.star_apply, matrixUnit, Pi.single_eq_same]
    change (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1
    rw [Matrix.conjTranspose_single, star_one]
  · simp [matrixUnit, Pi.single_eq_of_ne h]

private theorem matrixUnit_mul_same (a : ι) (i j k l : Fin (d a)) :
    matrixUnit d a i j * matrixUnit d a k l =
      if j = k then matrixUnit d a i l else 0 := by
  funext b
  by_cases h : b = a
  · subst b
    by_cases hjk : j = k
    · subst k
      simp [matrixUnit]
    · simp [matrixUnit, hjk]
  · by_cases hjk : j = k <;> simp [matrixUnit, Pi.single_eq_of_ne h, hjk]

private theorem matrixUnit_mul_ne {a b : ι} (h : a ≠ b)
    (i j : Fin (d a)) (k l : Fin (d b)) :
    matrixUnit d a i j * matrixUnit d b k l = 0 := by
  funext c
  by_cases hc : c = a
  · subst c
    simp [matrixUnit, Pi.single_eq_of_ne h]
  · simp [matrixUnit, Pi.single_eq_of_ne hc]

private theorem matrixUnit_projection (a : ι) (i : Fin (d a)) :
    IsStarProjection (matrixUnit d a i i) := by
  constructor
  · change matrixUnit d a i i * matrixUnit d a i i = _
    simp [matrixUnit_mul_same]
  · exact matrixUnit_star a i i

private theorem scalar_right_support {x p : B} (hp : IsStarProjection p)
    (hx : star x * x = p) : x * p = x := by
  apply sub_eq_zero.mp
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  simp only [star_sub, star_mul, hp.isSelfAdjoint.star_eq, sub_mul,
    mul_sub, mul_assoc, ← mul_assoc (star x) x, hx, hp.isIdempotentElem.eq, sub_self]

private theorem sum_cross_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → B) (h : ∀ i j, i ≠ j → x i * y j = 0) :
    (∑ i, x i) * (∑ i, y i) = ∑ i, x i * y i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · intro j hj hji
    exact h i j hji.symm
  · simp

private theorem finite_unitary_conjugacy_product
    (z : ∀ a, Fin (d a))
    (f g : MatrixProduct d →⋆ₐ[ℂ] B)
    (v : ι → B)
    (hv : ∀ a, star (v a) * v a = f (matrixUnit d a (z a) (z a)))
    (hv' : ∀ a, v a * star (v a) = g (matrixUnit d a (z a) (z a))) :
    ∃ u : unitary B, ∀ x, Unitary.conjStarAlgAut ℂ B u (f x) = g x := by
  classical
  let e := matrixUnit d
  let F (a : ι) (i : Fin (d a)) := f (e a i (z a))
  let G (a : ι) (i : Fin (d a)) := g (e a i (z a))
  let X (a : ι) (i : Fin (d a)) := G a i * v a * star (F a i)
  have hF (a : ι) (i : Fin (d a)) :
      star (F a i) * F a i = f (e a (z a) (z a)) := by
    simp [F, e, ← map_star, ← map_mul, matrixUnit_star, matrixUnit_mul_same]
  have hG (a : ι) (i : Fin (d a)) :
      star (G a i) * G a i = g (e a (z a) (z a)) := by
    simp [G, e, ← map_star, ← map_mul, matrixUnit_star, matrixUnit_mul_same]
  have hsF (a : ι) (i : Fin (d a)) :
      F a i * f (e a (z a) (z a)) = F a i := by
    simp [F, e, ← map_mul, matrixUnit_mul_same]
  have hsG (a : ι) (i : Fin (d a)) :
      G a i * g (e a (z a) (z a)) = G a i := by
    simp [G, e, ← map_mul, matrixUnit_mul_same]
  have hsV (a : ι) : v a * f (e a (z a) (z a)) = v a :=
    scalar_right_support ⟨(matrixUnit_projection a (z a)).isIdempotentElem.map f,
      (matrixUnit_projection a (z a)).isSelfAdjoint.map f⟩ (hv a)
  have hsV' (a : ι) : star (v a) * g (e a (z a) (z a)) = star (v a) :=
    scalar_right_support ⟨(matrixUnit_projection a (z a)).isIdempotentElem.map g,
      (matrixUnit_projection a (z a)).isSelfAdjoint.map g⟩ (by simpa using hv' a)
  have hleftV (a : ι) : g (e a (z a) (z a)) * v a = v a := by
    rw [← hv', mul_assoc, hv, hsV]
  have hleftV' (a : ι) : f (e a (z a) (z a)) * star (v a) = star (v a) := by
    rw [← hv, mul_assoc, hv', hsV']
  have hX (a : ι) (i : Fin (d a)) :
      star (X a i) * X a i = f (e a i i) := by
    simp only [X, star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (G a i)) (G a i), hG, ← mul_assoc (g (e a (z a) (z a))) (v a),
      hleftV, ← mul_assoc (star (v a)) (v a), hv,
      ← mul_assoc (F a i) (f (e a (z a) (z a))), hsF]
    simp [F, e, ← map_star, ← map_mul, matrixUnit_star, matrixUnit_mul_same]
  have hX' (a : ι) (i : Fin (d a)) :
      X a i * star (X a i) = g (e a i i) := by
    simp only [X, star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (F a i)) (F a i), hF,
      ← mul_assoc (f (e a (z a) (z a))) (star (v a)), hleftV',
      ← mul_assoc (v a) (star (v a)), hv',
      ← mul_assoc (G a i) (g (e a (z a) (z a))), hsG]
    simp [G, e, ← map_star, ← map_mul, matrixUnit_star, matrixUnit_mul_same]
  have hoff (h : MatrixProduct d →⋆ₐ[ℂ] B) (a b : Sigma fun a => Fin (d a)) (hab : a ≠ b) :
      star (h (e a.1 a.2 (z a.1))) * h (e b.1 b.2 (z b.1)) = 0 := by
    rw [← map_star, ← map_mul]
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    change h (star (matrixUnit d a i (z a)) * matrixUnit d b j (z b)) = 0
    rw [matrixUnit_star]
    by_cases h : a = b
    · subst b
      have hij : i ≠ j := fun hij => hab (by subst j; rfl)
      rw [matrixUnit_mul_same, if_neg hij, map_zero]
    · rw [matrixUnit_mul_ne h, map_zero]
  let Y (a : Sigma fun a => Fin (d a)) := X a.1 a.2
  let U := ∑ a, Y a
  have hsum (h : MatrixProduct d →⋆ₐ[ℂ] B) :
      (∑ a : Sigma fun a => Fin (d a), h (e a.1 a.2 a.2)) = 1 := by
    rw [Fintype.sum_sigma]
    simpa only [e, map_sum, map_one] using congrArg h (sum_matrixUnit_diag (d := d))
  have hu : star U * U = 1 := by
    change star (∑ a, Y a) * (∑ a, Y a) = _
    rw [star_sum, sum_cross_diagonal]
    · simp only [Y, hX]
      exact hsum f
    · intro a b hab
      simp only [Y, X, star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star (G a.1 a.2)) (G b.1 b.2), hoff g a b hab, zero_mul]
      simp
  have hu' : U * star U = 1 := by
    change (∑ a, Y a) * star (∑ a, Y a) = _
    rw [star_sum, sum_cross_diagonal]
    · simp only [Y, hX']
      exact hsum g
    · intro a b hab
      simp only [Y, X, star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star (F a.1 a.2)) (F b.1 b.2), hoff f a b hab, zero_mul]
      simp
  let u : unitary B := ⟨U, hu, hu'⟩
  have hinter (a : ι) (i j : Fin (d a)) : U * f (e a i j) = g (e a i j) * U := by
    have hleft (b : Sigma fun a => Fin (d a)) :
        Y b * f (e a i j) = if b = ⟨a,i⟩ then G a i * v a * star (F a j) else 0 := by
      rcases b with ⟨b,k⟩
      by_cases h : b = a
      · subst b
        have hprod : star (F a k) * f (e a i j) =
            if k = i then star (F a j) else 0 := by
          by_cases hki : k = i <;> simp [F, e, ← map_star, ← map_mul,
            matrixUnit_star, matrixUnit_mul_same, hki]
        simp only [Y, X, mul_assoc, hprod]
        by_cases hki : k = i
        · subst k
          simp [mul_assoc]
        · have hk : (⟨a,k⟩ : Sigma fun a => Fin (d a)) ≠ ⟨a,i⟩ :=
            fun h => hki (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          simp [hk, hki]
      · have h' : (⟨b,k⟩ : Sigma fun a => Fin (d a)) ≠ ⟨a,i⟩ :=
          fun hb => h (congrArg Sigma.fst hb)
        simp [h', Y, X, F, e, mul_assoc, ← map_star, ← map_mul,
          matrixUnit_star, matrixUnit_mul_ne h]
    have hright (b : Sigma fun a => Fin (d a)) :
        g (e a i j) * Y b = if b = ⟨a,j⟩ then G a i * v a * star (F a j) else 0 := by
      rcases b with ⟨b,k⟩
      by_cases h : b = a
      · subst b
        by_cases hkj : k = j
        · subst k
          simp only [Y, X, if_pos rfl, ← mul_assoc]
          have hprod : g (e a i j) * G a j = G a i := by
            simp [G, e, ← map_mul, matrixUnit_mul_same]
          rw [hprod]
          rfl
        · have hk : (⟨a,k⟩ : Sigma fun a => Fin (d a)) ≠ ⟨a,j⟩ :=
            fun h => hkj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          simp only [Y, X, if_neg hk, ← mul_assoc]
          have hprod : g (e a i j) * G a k = 0 := by
            simp [G, e, ← map_mul, matrixUnit_mul_same, Ne.symm hkj]
          rw [hprod, zero_mul, zero_mul]
      · have h' : (⟨b,k⟩ : Sigma fun a => Fin (d a)) ≠ ⟨a,j⟩ :=
          fun hb => h (congrArg Sigma.fst hb)
        simp [h', Y, X, G, e, ← mul_assoc, ← map_mul, matrixUnit_mul_ne (Ne.symm h)]
    simp only [U, Finset.sum_mul, Finset.mul_sum, hleft, hright, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  refine ⟨u, fun x => ?_⟩
  have hx : U * f x = g x * U := by
    conv_lhs => rw [← matrixUnit_sum x]
    conv_rhs => rw [← matrixUnit_sum x]
    simp_rw [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => congrArg (fun y => x a i j • y) (hinter a i j)
  rw [Unitary.conjStarAlgAut_apply]
  change U * f x * star U = g x
  rw [hx, mul_assoc, hu', mul_one]

end MatrixUnits

private def oneEntry (x : A) : Matrix (Fin 1) (Fin 1) A := Matrix.of fun _ _ => x

private theorem oneEntry_mul (x y : A) : oneEntry (x * y) = oneEntry x * oneEntry y := by
  ext i j
  simp [oneEntry, Matrix.mul_apply, Fin.sum_univ_one]

private theorem oneEntry_star (x : A) : oneEntry (star x) = (oneEntry x)ᴴ := rfl

private def elementProjection (x : A) (hx : IsStarProjection x) : Projection A :=
  ⟨1, ⟨oneEntry x, by
    constructor
    · rw [← oneEntry_mul, hx.isIdempotentElem.eq]
    · rw [← oneEntry_star, hx.isSelfAdjoint.star_eq]⟩⟩

private theorem elementProjection_map (f : A →⋆ₙₐ[ℂ] B) (x : A) (hx : IsStarProjection x) :
    mapProjection f (elementProjection x hx) =
      elementProjection (f x) ⟨hx.isIdempotentElem.map f, hx.isSelfAdjoint.map f⟩ := rfl

private theorem element_equiv_of_class (hA : IsAF A) {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : projectionClass (elementProjection p hp) = projectionClass (elementProjection q hq)) :
    ∃ w : A, star w * w = p ∧ w * star w = q := by
  obtain ⟨w, hw, hw'⟩ := af_projection_cancel hA h
  change Matrix (Fin 1) (Fin 1) A at w
  change wᴴ * w = oneEntry p at hw
  change w * wᴴ = oneEntry q at hw'
  refine ⟨w 0 0, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_one, elementProjection, oneEntry] using
      congrFun (congrFun hw (0 : Fin 1)) (0 : Fin 1)
  · simpa [Matrix.mul_apply, Fin.sum_univ_one, elementProjection, oneEntry] using
      congrFun (congrFun hw' (0 : Fin 1)) (0 : Fin 1)

private theorem finite_unitary_conjugacy [FiniteDimensional ℂ A] (hB : IsAF B)
    (f g : A →⋆ₐ[ℂ] B)
    (h : ∀ p : Projection A, projectionClass (mapProjection f.toNonUnitalStarAlgHom p) =
      projectionClass (mapProjection g.toNonUnitalStarAlgHom p)) :
    ∃ u : unitary B, ∀ x, Unitary.conjStarAlgAut ℂ B u (f x) = g x := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := finiteDimensional_star_structure (A := A)
  let z (a : Fin n) : Fin (d a) := ⟨0, Nat.pos_of_ne_zero (hd a).out⟩
  let ff := f.comp e.symm.toStarAlgHom
  let gg := g.comp e.symm.toStarAlgHom
  have hv (a : Fin n) : ∃ w : B,
      star w * w = ff (matrixUnit d a (z a) (z a)) ∧
      w * star w = gg (matrixUnit d a (z a) (z a)) := by
    let m := matrixUnit d a (z a) (z a)
    have hm := matrixUnit_projection a (z a)
    have hs : IsStarProjection (e.symm m) :=
      ⟨hm.isIdempotentElem.map e.symm, hm.isSelfAdjoint.map e.symm⟩
    exact element_equiv_of_class hB
      ⟨hs.isIdempotentElem.map f, hs.isSelfAdjoint.map f⟩
      ⟨hs.isIdempotentElem.map g, hs.isSelfAdjoint.map g⟩
      (h (elementProjection (e.symm m) hs))
  choose w hw hw' using hv
  obtain ⟨u, hu⟩ := finite_unitary_conjugacy_product z ff gg w hw hw'
  exact ⟨u, fun x => by simpa [ff, gg] using hu (e x)⟩

noncomputable section

private def sizedProjection {i : Type*} [Fintype i] [DecidableEq i]
    (p : Matrix i i A) (hp : IsStarProjection p) : Projection A :=
  let e := Fintype.equivFin i
  ⟨_, ⟨Matrix.reindex e e p, by
    constructor
    · rw [reindex_mul, hp.isIdempotentElem.eq]
    · rw [reindex_conjTranspose, show pᴴ = p from hp.isSelfAdjoint.star_eq]⟩⟩

private theorem sized_equiv {i j : Type*} [Fintype i] [DecidableEq i]
    [Fintype j] [DecidableEq j] {p : Matrix i i A} {q : Matrix j j A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    {w : Matrix j i A} (hw : wᴴ * w = p) (hw' : w * wᴴ = q) :
    MurrayVonNeumannEquivalent (sizedProjection p hp) (sizedProjection q hq) := by
  refine ⟨Matrix.reindex (Fintype.equivFin j) (Fintype.equivFin i) w, ?_, ?_⟩
  · erw [reindex_conjTranspose, reindex_mul, hw]
    rfl
  · erw [reindex_conjTranspose, reindex_mul, hw']
    rfl

private theorem elementProjection_one : elementProjection (1 : A) (by simp) =
    (⟨1, ⟨1, by simp⟩⟩ : Projection A) := by
  refine Sigma.ext (show (1 : ℕ) = 1 from rfl) ?_
  apply heq_of_eq
  apply Subtype.ext
  change oneEntry (1 : A) = (1 : Matrix (Fin 1) (Fin 1) A)
  apply Matrix.ext
  intro i j
  have h : i = j := Subsingleton.elim i j
  subst j
  exact (Matrix.one_apply_eq i).symm

private theorem starProjection_orthogonal_sum {R : Type*} [Ring R] [StarRing R]
    {i : Type*} {s : Finset i} {p : i → R}
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) :
    IsStarProjection (∑ i ∈ s, p i) := by
  classical
  constructor
  · change (∑ i ∈ s, p i) * (∑ i ∈ s, p i) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hp i hi).isIdempotentElem
    · intro j hj hji
      exact ho i hi j hj hji.symm
    · simp [hi]
  · change star (∑ i ∈ s, p i) = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun i hi => (hp i hi).isSelfAdjoint.star_eq

private theorem class_orthogonal_pair {i : Type*} [Fintype i] [DecidableEq i]
    {p q : Matrix i i A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : p * q = 0) (hqp : q * p = 0) (hs : IsStarProjection (p + q)) :
    projectionClass (sizedProjection (p + q) hs) =
      projectionClass (sizedProjection p hp) + projectionClass (sizedProjection q hq) := by
  rw [← class_eq_add_of_block (r := blockProjection (sizedProjection p hp) (sizedProjection q hq))
    rfl rfl]
  apply Eq.symm
  apply class_eq_of_equiv
  let E : i ≃ Fin (Fintype.card i) := Fintype.equivFin i
  let e := (Equiv.sumCongr E E).trans finSumFinEquiv
  let w : Matrix i (i ⊕ i) A := Matrix.of fun a b => Sum.elim (p a) (q a) b
  have hp' : pᴴ = p := hp.isSelfAdjoint.star_eq
  have hq' : qᴴ = q := hq.isSelfAdjoint.star_eq
  have h₁ : wᴴ * w = Matrix.fromBlocks p 0 0 q := by
    apply Matrix.ext
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · change (pᴴ * p) a b = p a b
      rw [hp', hp.isIdempotentElem.eq]
    · change (pᴴ * q) a b = (0 : Matrix i i A) a b
      rw [hp', hpq]
    · change (qᴴ * p) a b = (0 : Matrix i i A) a b
      rw [hq', hqp]
    · change (qᴴ * q) a b = q a b
      rw [hq', hq.isIdempotentElem.eq]
  have h₂ : w * wᴴ = p + q := by
    ext a b
    change (∑ k : i ⊕ i, w a k * star (w b k)) = p a b + q a b
    rw [Fintype.sum_sum_type]
    change (p * pᴴ) a b + (q * qᴴ) a b = _
    rw [hp', hq',
      hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  refine ⟨Matrix.reindex E e w, ?_, ?_⟩
  · erw [reindex_conjTranspose, reindex_mul, h₁]
    ext a b
    change Matrix.fromBlocks p 0 0 q (e.symm a) (e.symm b) =
      Matrix.fromBlocks (Matrix.reindex E E p) 0 0 (Matrix.reindex E E q)
        (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
    change Matrix.fromBlocks p 0 0 q
        ((Equiv.sumCongr E E).symm (finSumFinEquiv.symm a))
        ((Equiv.sumCongr E E).symm (finSumFinEquiv.symm b)) = _
    have h (x y : Fin (Fintype.card i) ⊕ Fin (Fintype.card i)) :
        Matrix.fromBlocks p 0 0 q ((Equiv.sumCongr E E).symm x) ((Equiv.sumCongr E E).symm y) =
          Matrix.fromBlocks (Matrix.reindex E E p) 0 0 (Matrix.reindex E E q) x y := by
      cases x <;> cases y <;> rfl
    exact h _ _
  · erw [reindex_conjTranspose, reindex_mul, h₂]
    rfl

private theorem sized_own (p : Projection A) :
    projectionClass (sizedProjection p.2.val ⟨p.2.property.1, p.2.property.2⟩) =
      projectionClass p := by
  apply Eq.symm
  apply class_eq_of_equiv
  exact equiv_of_reindex (Fintype.equivFin (Fin p.1)) rfl

private theorem sized_zero (i : Type*) [Fintype i] [DecidableEq i] :
    projectionClass (sizedProjection (0 : Matrix i i A) (by simp)) = 0 := by
  have he : MurrayVonNeumannEquivalent (sizedProjection (0 : Matrix i i A) (by simp))
      (emptyProjection (A := A)) := by
    let W := (0 : Matrix (Fin 0) (Fin (Fintype.card i)) A)
    change ∃ w : Matrix (Fin 0) (Fin (Fintype.card i)) A, wᴴ * w = 0 ∧ w * wᴴ = 0
    exact ⟨W, by simp [W], by simp [W]⟩
  rw [class_eq_of_equiv he]
  apply add_left_cancel (a := projectionClass (emptyProjection (A := A)))
  rw [add_zero, ← class_eq_add_of_block
    (r := blockProjection (emptyProjection (A := A)) emptyProjection) rfl rfl]
  exact class_eq_of_equiv (blockProjection_zero _)

private theorem class_orthogonal_sum {i k : Type*} [Fintype i] [DecidableEq i]
    (s : Finset k) (p : k → Matrix i i A)
    (hp : ∀ a, IsStarProjection (p a)) (ho : ∀ a b, a ≠ b → p a * p b = 0) (hs) :
    projectionClass (sizedProjection (∑ a ∈ s, p a) hs) =
      ∑ a ∈ s, projectionClass (sizedProjection (p a) (hp a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sized_zero (A := A) i
  | @insert a s ha ih =>
      let hsum : IsStarProjection (∑ b ∈ s, p b) :=
        starProjection_orthogonal_sum (s := s) (p := p) (fun b _ => hp b) (fun b _ c _ => ho b c)
      have h₁ : p a * (∑ b ∈ s, p b) = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun b hb => ho a b (fun hab => ha (hab ▸ hb))
      have h₂ : (∑ b ∈ s, p b) * p a = 0 := by
        rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun b hb => ho b a (fun hab => ha (hab ▸ hb))
      have hEq : (∑ b ∈ insert a s, p b) = p a + ∑ b ∈ s, p b :=
        Finset.sum_insert ha
      have hsum' : IsStarProjection (p a + ∑ b ∈ s, p b) := hEq ▸ hs
      calc
        _ = projectionClass (sizedProjection (p a + ∑ b ∈ s, p b) hsum') := by
          congr 1
          refine Sigma.ext (show Fintype.card i = Fintype.card i from rfl) ?_
          exact heq_of_eq (Subtype.ext (congrArg
            (Matrix.reindex (Fintype.equivFin i) (Fintype.equivFin i)) hEq))
        _ = projectionClass (sizedProjection (p a) (hp a)) +
            projectionClass (sizedProjection (∑ b ∈ s, p b) hsum) :=
          class_orthogonal_pair (hp a) hsum h₁ h₂ hsum'
        _ = _ := by rw [ih hsum, Finset.sum_insert ha]

private theorem blockDiagonal_projection {k : Type*} [DecidableEq k] [Fintype k]
    (p : k → Projection A) :
    IsStarProjection (Matrix.blockDiagonal' (fun a => (p a).2.val)) := by
  constructor
  · change Matrix.blockDiagonal' _ * Matrix.blockDiagonal' _ = _
    rw [← Matrix.blockDiagonal'_mul]
    congr 1
    funext a
    exact (p a).2.property.1
  · change (Matrix.blockDiagonal' _)ᴴ = _
    rw [Matrix.blockDiagonal'_conjTranspose]
    congr 1
    funext a
    exact (p a).2.property.2

private def sparseProjectionMatrix {k : Type*} [DecidableEq k]
    (p : k → Projection A) (a : k) :
    Matrix (Σ b, Fin (p b).1) (Σ b, Fin (p b).1) A :=
  Matrix.blockDiagonal' (Pi.single a (p a).2.val)

private theorem class_blockDiagonal_single {k : Type*} [DecidableEq k] [Fintype k]
    (p : k → Projection A) (a : k)
    (h : IsStarProjection (sparseProjectionMatrix p a)) :
    projectionClass (sizedProjection (sparseProjectionMatrix p a) h) =
      projectionClass (p a) := by
  classical
  let sparse (a : k) : ∀ b : k, Matrix (Fin (p b).1) (Fin (p b).1) A :=
    Pi.single a (p a).2.val
  let I := Sigma fun b => Fin (p b).1
  let E : Fin (p a).1 ↪ I :=
    ⟨fun u => ⟨a,u⟩, fun b c h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let J : Matrix I (Fin (p a).1) A := inclusionMatrix E
  let X := J * (p a).2.val
  have hJ : Jᴴ * J = 1 := inclusionMatrix_gram E
  have hX : Xᴴ * X = (p a).2.val := by
    change (J * (p a).2.val)ᴴ * (J * (p a).2.val) = _
    rw [Matrix.conjTranspose_mul, (p a).2.property.2, Matrix.mul_assoc,
      ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, (p a).2.property.1]
  have hx_apply (b : k) (i : Fin (p b).1) (j : Fin (p a).1) :
      X ⟨b,i⟩ j = if h : b = a then (p a).2.val (h ▸ i) j else 0 := by
    change (∑ t, (if (⟨b,i⟩ : I) = ⟨a,t⟩ then (1 : A) else 0) * (p a).2.val t j) = _
    by_cases h : b = a
    · subst b
      simp [Finset.sum_ite_eq', Sigma.mk.injEq, heq_eq_eq, ite_mul]
    · have hne (t : Fin (p a).1) : (⟨b,i⟩ : I) ≠ ⟨a,t⟩ :=
        fun h' => h (congrArg Sigma.fst h')
      simp [h, hne]
  have hX' : X * Xᴴ = Matrix.blockDiagonal' (sparse a) := by
    ext ⟨b,i⟩ ⟨c,j⟩
    change (∑ t, X ⟨b,i⟩ t * star (X ⟨c,j⟩ t)) =
      Matrix.blockDiagonal' (sparse a) ⟨b,i⟩ ⟨c,j⟩
    by_cases hb : b = a
    · subst b
      by_cases hc : c = a
      · subst c
        simp only [hx_apply, dif_pos rfl, Matrix.blockDiagonal'_apply_eq, sparse, Pi.single_eq_same]
        change ((p a).2.val * (p a).2.valᴴ) i j = _
        rw [(p a).2.property.2, (p a).2.property.1]
      · simp [hx_apply, hc, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hc)]
    · by_cases hc : c = b
      · subst c
        simp [hx_apply, hb, sparse, Matrix.blockDiagonal'_apply_eq, Pi.single_eq_of_ne hb]
      · simp [hx_apply, hb, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hc)]
  rw [← sized_own (p a)]
  exact (class_eq_of_equiv (sized_equiv ⟨(p a).2.property.1, (p a).2.property.2⟩
    h hX hX')).symm

private theorem class_blockDiagonal {k : Type*} [DecidableEq k] [Fintype k]
    (p : k → Projection A) :
    projectionClass (sizedProjection (Matrix.blockDiagonal' (fun a => (p a).2.val))
      (blockDiagonal_projection p)) = ∑ a, projectionClass (p a) := by
  classical
  let sparse (a : k) : ∀ b : k, Matrix (Fin (p b).1) (Fin (p b).1) A :=
    Pi.single a (p a).2.val
  let P := fun a => Matrix.blockDiagonal' (sparse a)
  have hs : ∀ a, IsStarProjection (P a) := by
    intro a
    constructor
    · change Matrix.blockDiagonal' _ * Matrix.blockDiagonal' _ = _
      rw [← Matrix.blockDiagonal'_mul]
      congr 1
      funext b
      by_cases hab : b = a
      · subst b
        simpa [sparse] using (p a).2.property.1
      · simp [sparse, Pi.single_eq_of_ne hab]
    · change (Matrix.blockDiagonal' _)ᴴ = _
      rw [Matrix.blockDiagonal'_conjTranspose]
      congr 1
      funext b
      by_cases hab : b = a
      · subst b
        simpa [sparse] using (p a).2.property.2
      · simp [sparse, Pi.single_eq_of_ne hab]
  have ho : ∀ a b, a ≠ b → P a * P b = 0 := by
    intro a b hab
    change Matrix.blockDiagonal' _ * Matrix.blockDiagonal' _ = _
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_zero]
    congr 1
    funext c
    by_cases hc : c = a
    · subst c
      simp [sparse, Pi.single_eq_of_ne hab]
    · simp [sparse, Pi.single_eq_of_ne hc]
  have hsum : (∑ a, P a) = Matrix.blockDiagonal' (fun a => (p a).2.val) := by
    let L := Matrix.blockDiagonal'AddMonoidHom (fun b => Fin (p b).1) (fun b => Fin (p b).1) A
    change (∑ a, L (sparse a)) = L (fun a => (p a).2.val)
    rw [← map_sum L]
    congr 1
    funext a
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single a]
    · simp [sparse]
    · intro b hb hba
      simp [sparse, Pi.single_eq_of_ne hba.symm]
    · simp

  have hcomponent (a : k) :
      projectionClass (sizedProjection (P a) (hs a)) = projectionClass (p a) :=
    class_blockDiagonal_single p a (hs a)
  have h := class_orthogonal_sum Finset.univ P hs ho (hsum.symm ▸ blockDiagonal_projection p)
  calc
    _ = projectionClass (sizedProjection (∑ a, P a)
        (hsum.symm ▸ blockDiagonal_projection p)) := by
      congr 1
      refine Sigma.ext (show Fintype.card _ = Fintype.card _ from rfl) ?_
      exact heq_of_eq (Subtype.ext (congrArg
        (Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _)) hsum.symm))
    _ = ∑ a, projectionClass (p a) := by simpa only [hcomponent] using h

section Generation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

private theorem class_eq_sum_of_trace (f : A ≃⋆ₐ[ℂ] MatrixProduct d)
    (z : ∀ a, Fin (d a)) (p : Projection A) (r : ι → ℕ)
    (ht : ∀ a, (flattenBlock f p.2.val a).trace = (r a : ℂ)) :
    projectionClass p =
      ∑ a, r a • projectionClass
        (elementProjection (f.symm (matrixUnit d a (z a) (z a)))
          ⟨(matrixUnit_projection a (z a)).isIdempotentElem.map f.symm,
            (matrixUnit_projection a (z a)).isSelfAdjoint.map f.symm⟩) := by
  classical
  let m (a : ι) := elementProjection (f.symm (matrixUnit d a (z a) (z a)))
    ⟨(matrixUnit_projection a (z a)).isIdempotentElem.map f.symm,
      (matrixUnit_projection a (z a)).isSelfAdjoint.map f.symm⟩
  let I := Sigma fun a => Fin (r a)
  let fam (i : I) := m i.1
  let Y := Matrix.blockDiagonal' (fun i : I => (fam i).2.val)
  have hY := blockDiagonal_projection fam
  have htr (a : ι) : (flattenBlock f Y a).trace = (r a : ℂ) := by
    simp only [Matrix.trace, Fintype.sum_prod_type]
    have hdiag (i : Sigma fun i : I => Fin (fam i).1) (j : Fin (d a)) :
        (flattenBlock f Y a).diag (i,j) =
          if i.1.1 = a then (if j = z a then (1 : ℂ) else 0) else 0 := by
      rcases i with ⟨⟨b,l⟩,k⟩
      change f (Y ⟨⟨b,l⟩,k⟩ ⟨⟨b,l⟩,k⟩) a j j = _
      dsimp only [Y]
      rw [Matrix.blockDiagonal'_apply_eq]
      change f (f.symm (matrixUnit d b (z b) (z b))) a j j = _
      rw [show f (f.symm (matrixUnit d b (z b) (z b))) = matrixUnit d b (z b) (z b)
        from f.apply_symm_apply _]
      by_cases h : b = a
      · subst b
        by_cases hj : j = z a
        · subst j
          simp [matrixUnit]
        · simp [matrixUnit, Matrix.single_apply, hj, Ne.symm hj]
      · simp [h, matrixUnit, Pi.single_eq_of_ne (Ne.symm h)]
    simp_rw [hdiag]
    change (∑ i : Sigma fun i : I => Fin 1, ∑ j : Fin (d a),
      if i.1.1 = a then (if j = z a then (1 : ℂ) else 0) else 0) = _
    rw [Fintype.sum_sigma]
    simp only [Fin.sum_univ_one]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      simp [hba]
    · simp
  have he (a : ι) : ∃ v : Matrix ((Sigma fun i : I => Fin (fam i).1) × Fin (d a))
        (Fin p.1 × Fin (d a)) ℂ,
      vᴴ * v = flattenBlock f p.2.val a ∧ v * vᴴ = flattenBlock f Y a := by
    apply scalar_equiv_of_trace _ _ _ _ ((ht a).trans (htr a).symm)
    · rw [← flatten_mul, p.2.property.1]
    · rw [← flatten_star, p.2.property.2]
    · rw [← flatten_mul, hY.isIdempotentElem.eq]
    · rw [← flatten_star, show Yᴴ = Y from hY.isSelfAdjoint.star_eq]
  choose v hv hv' using he
  have heq : MurrayVonNeumannEquivalent
      (sizedProjection p.2.val ⟨p.2.property.1, p.2.property.2⟩) (sizedProjection Y hY) := by
    apply sized_equiv _ _ (w := unflattenBlocks f v)
    · apply flatten_injective f
      funext a
      rw [flatten_mul, flatten_star, flatten_unflatten, hv]
    · apply flatten_injective f
      funext a
      rw [flatten_mul, flatten_star, flatten_unflatten, hv']
  rw [← sized_own p, class_eq_of_equiv heq, class_blockDiagonal fam, Fintype.sum_sigma]
  change (∑ a, ∑ _ : Fin (r a), projectionClass (m a)) = _
  simp [m]

private theorem class_generated_by_minimal (f : A ≃⋆ₐ[ℂ] MatrixProduct d)
    (z : ∀ a, Fin (d a)) (p : Projection A) :
    ∃ r : ι → ℕ, projectionClass p =
      ∑ a, r a • projectionClass
        (elementProjection (f.symm (matrixUnit d a (z a) (z a)))
          ⟨(matrixUnit_projection a (z a)).isIdempotentElem.map f.symm,
            (matrixUnit_projection a (z a)).isSelfAdjoint.map f.symm⟩) := by
  have fact (a : ι) := scalar_projection_factor
    (show flattenBlock f p.2.val a * flattenBlock f p.2.val a = _ by
      rw [← flatten_mul, p.2.property.1])
    (show (flattenBlock f p.2.val a)ᴴ = _ by rw [← flatten_star, p.2.property.2])
  choose r w hw hw' using fact
  refine ⟨r, class_eq_sum_of_trace f z p r ?_⟩
  intro a
  rw [← hw', Matrix.trace_mul_comm, hw, Matrix.trace_one, Fintype.card_fin]

private theorem unitClass_eq_sum (f : A ≃⋆ₐ[ℂ] MatrixProduct d) (z : ∀ a, Fin (d a)) :
    unitClass A = ∑ a, d a • projectionClass
      (elementProjection (f.symm (matrixUnit d a (z a) (z a)))
        ⟨(matrixUnit_projection a (z a)).isIdempotentElem.map f.symm,
          (matrixUnit_projection a (z a)).isSelfAdjoint.map f.symm⟩) := by
  rw [show unitClass A = projectionClass (elementProjection (1 : A) (by simp)) from
    congrArg projectionClass elementProjection_one.symm]
  apply class_eq_sum_of_trace
  intro a
  change (∑ k : Fin 1 × Fin (d a), f (1 : A) a k.2 k.2) = _
  rw [Fintype.sum_prod_type]
  simp [Matrix.one_apply_eq]

end Generation

end

section Realization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

private def amplification (p : ι → Projection B) (x : MatrixProduct d) :
    Matrix (Sigma fun a => Fin (d a) × Fin (p a).1)
      (Sigma fun a => Fin (d a) × Fin (p a).1) B :=
  Matrix.blockDiagonal' fun a =>
    Matrix.kroneckerMap (fun (c : ℂ) (y : B) => c • y) (x a) (p a).2.val

private theorem amplification_mul (p : ι → Projection B) (x y : MatrixProduct d) :
    amplification p (x * y) = amplification p x * amplification p y := by
  rw [amplification, amplification, amplification, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext a
  let L : ℂ →ₗ[ℂ] B →ₗ[ℂ] B := (Algebra.lsmul ℂ ℂ B).toLinearMap
  have hc (c c' : ℂ) (b b' : B) : L (c * c') (b * b') = L c b * L c' b' := by
    change (c * c') • (b * b') = (c • b) * (c' • b')
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h := Matrix.kroneckerMapBilinear_mul_mul L hc (x a) (y a) (p a).2.val (p a).2.val
  rw [(p a).2.property.1] at h
  exact h

private theorem amplification_star (p : ι → Projection B) (x : MatrixProduct d) :
    amplification p (star x) = (amplification p x)ᴴ := by
  rw [amplification, amplification, Matrix.blockDiagonal'_conjTranspose]
  congr 1
  funext a
  ext ⟨i,j⟩ ⟨k,l⟩
  change star (x a k i) • (p a).2.val j l = star (x a k i • (p a).2.val l j)
  rw [star_smul]
  exact congrArg (star (x a k i) • ·)
    (congrFun (congrFun (p a).2.property.2 j) l).symm

private def amplification_hom (p : ι → Projection B) :
    MatrixProduct d →⋆ₙₐ[ℂ]
      Matrix (Sigma fun a => Fin (d a) × Fin (p a).1)
        (Sigma fun a => Fin (d a) × Fin (p a).1) B where
  toFun := amplification p
  map_zero' := by
    unfold amplification
    rw [← Matrix.blockDiagonal'_zero]
    congr 1
    funext a
    exact Matrix.kroneckerMap_zero_left _ (zero_smul ℂ) _
  map_add' x y := by
    rw [amplification, amplification, amplification, ← Matrix.blockDiagonal'_add]
    congr 1
    funext a
    change Matrix.kroneckerMap _ (x a + y a) _ = _
    exact Matrix.kroneckerMap_add_left _ (fun c c' v => add_smul c c' v) _ _ _
  map_mul' := amplification_mul p
  map_smul' c x := by
    rw [amplification, amplification, ← Matrix.blockDiagonal'_smul]
    congr 1
    funext a
    change Matrix.kroneckerMap _ (c • x a) _ = _
    ext i j
    exact smul_assoc c (x a i.1 j.1) ((p a).2.val i.2 j.2)
  map_star' := amplification_star p

private theorem projection_amplification_unit (p : ι → Projection B) :
    IsStarProjection (amplification (d := d) p 1) := by
  have h : IsStarProjection (1 : MatrixProduct d) := by simp
  exact ⟨h.isIdempotentElem.map (amplification_hom p),
    h.isSelfAdjoint.map (amplification_hom p)⟩

private noncomputable def compression_hom {i : Type*} [Fintype i] [DecidableEq i]
    (R : MatrixProduct d →⋆ₙₐ[ℂ] Matrix i i B) (W : Matrix (Fin 1) i B)
    (hW : Wᴴ * W = R 1) (hW' : W * Wᴴ = 1) :
    MatrixProduct d →⋆ₐ[ℂ] Matrix (Fin 1) (Fin 1) B where
  toFun x := W * R x * Wᴴ
  map_zero' := by simp
  map_one' := by rw [← hW, ← Matrix.mul_assoc, hW', Matrix.one_mul, hW']
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' x y := by
    simp only [map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, ← Matrix.mul_assoc (R x) (R 1),
      ← map_mul, mul_one]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      Matrix.mul_smul, Matrix.smul_mul, ← hW, ← Matrix.mul_assoc, hW', Matrix.one_mul, hW']
  map_star' x := by
    change W * R (star x) * Wᴴ = (W * R x * Wᴴ)ᴴ
    rw [map_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rfl

private theorem sized_class_reindex {i j : Type*} [Fintype i] [DecidableEq i]
    [Fintype j] [DecidableEq j] (e : i ≃ j) {p : Matrix i i B} {q : Matrix j j B}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (he : Matrix.reindex e e p = q) :
    projectionClass (sizedProjection p hp) = projectionClass (sizedProjection q hq) := by
  apply class_eq_of_equiv
  apply sized_equiv hp hq (w := Matrix.reindex e (Equiv.refl i) p)
  · rw [reindex_conjTranspose, reindex_mul,
      show pᴴ = p from hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    rfl
  · rw [reindex_conjTranspose, reindex_mul,
      show pᴴ = p from hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    exact he

private def amplificationIndexEquiv (p : ι → Projection B) :
    (Σ a, Fin (d a) × Fin (p a).1) ≃ (Σ i : (Σ a, Fin (d a)), Fin (p i.1).1) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, (x.1.2, x.2)⟩
  left_inv := by rintro ⟨a, i, j⟩; rfl
  right_inv := by rintro ⟨⟨a, i⟩, j⟩; rfl

private theorem amplification_diagonal (p : ι → Projection B) (c : ∀ a, Fin (d a) → ℂ) :
    Matrix.reindex (amplificationIndexEquiv p) (amplificationIndexEquiv p)
      (amplification p (fun a => Matrix.diagonal (c a))) =
    Matrix.blockDiagonal' (fun i : (Σ a, Fin (d a)) => c i.1 i.2 • (p i.1).2.val) := by
  ext ⟨⟨a, i⟩, s⟩ ⟨⟨b, j⟩, t⟩
  change Matrix.blockDiagonal'
      (fun a => Matrix.kroneckerMap (fun (c : ℂ) (y : B) => c • y)
        (Matrix.diagonal (c a)) (p a).2.val) ⟨a, (i, s)⟩ ⟨b, (j, t)⟩ =
    Matrix.blockDiagonal' (fun i : (Σ a, Fin (d a)) => c i.1 i.2 • (p i.1).2.val)
      ⟨⟨a, i⟩, s⟩ ⟨⟨b, j⟩, t⟩
  by_cases hab : a = b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq]
    change Matrix.diagonal (c a) i j • (p a).2.val s t = _
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.blockDiagonal'_apply_eq]
      rfl
    · have h : (⟨a, i⟩ : Σ a, Fin (d a)) ≠ ⟨a, j⟩ :=
        fun hh => hij (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)
      rw [Matrix.diagonal_apply_ne _ hij, Matrix.blockDiagonal'_apply_ne _ _ _ h, zero_smul]
  · have h : (⟨a, i⟩ : Σ a, Fin (d a)) ≠ ⟨b, j⟩ :=
      fun hh => hab (congrArg Sigma.fst hh)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab, Matrix.blockDiagonal'_apply_ne _ _ _ h]

private theorem amplification_unit_class (p : ι → Projection B) :
    projectionClass (sizedProjection (amplification (d := d) p 1)
      (projection_amplification_unit p)) = ∑ a, d a • projectionClass (p a) := by
  classical
  have he := amplification_diagonal p (fun a (_ : Fin (d a)) => 1)
  have h : (fun a => Matrix.diagonal (fun _ : Fin (d a) => (1 : ℂ))) = (1 : MatrixProduct d) := by
    funext a
    exact Matrix.diagonal_one
  rw [h] at he
  simp only [one_smul] at he
  rw [sized_class_reindex (amplificationIndexEquiv p) _ (blockDiagonal_projection _) he,
    class_blockDiagonal, Fintype.sum_sigma]
  simp

private theorem amplification_matrixUnit_class (p : ι → Projection B)
    (a : ι) (i : Fin (d a)) (hp : IsStarProjection (amplification p (matrixUnit d a i i))) :
    projectionClass (sizedProjection (amplification p (matrixUnit d a i i)) hp) =
      projectionClass (p a) := by
  classical
  let I := Σ b, Fin (d b)
  let s : I := ⟨a, i⟩
  let c (b : ι) (j : Fin (d b)) : ℂ := if (⟨b, j⟩ : I) = s then 1 else 0
  have hdiag : (fun b => Matrix.diagonal (c b)) = matrixUnit d a i i := by
    funext b
    by_cases hb : b = a
    · subst b
      ext j k
      by_cases hjk : j = k
      · subst k
        by_cases hj : j = i
        · subst j
          simp [c, s, matrixUnit]
        · simp [c, s, matrixUnit, Matrix.single_apply, hj, Ne.symm hj]
      · by_cases hj : j = i
        · subst j
          simp [matrixUnit, Matrix.single_apply, Matrix.diagonal_apply_ne _ hjk, hjk]
        · simp [matrixUnit, Matrix.single_apply, Matrix.diagonal_apply_ne _ hjk, Ne.symm hj]
    · have hc : c b = 0 := by
        funext j
        have hn : (⟨b, j⟩ : I) ≠ s := fun hh => hb (congrArg Sigma.fst hh)
        simp [c, hn]
      simp [hc, matrixUnit, Pi.single_eq_of_ne hb]
  let fam (t : I) : Projection B := p t.1
  have hc : (fun t : I => c t.1 t.2 • (fam t).2.val) = Pi.single s (fam s).2.val := by
    funext t
    by_cases ht : t = s
    · subst t
      simp [c, s]
    · rw [Pi.single_eq_of_ne ht]
      change (if t = s then (1 : ℂ) else 0) • (fam t).2.val = 0
      rw [if_neg ht, zero_smul]
  have he := amplification_diagonal p c
  change Matrix.reindex (amplificationIndexEquiv p) (amplificationIndexEquiv p)
      (amplification p (fun b => Matrix.diagonal (c b))) =
    Matrix.blockDiagonal' (fun t : I => c t.1 t.2 • (fam t).2.val) at he
  rw [hdiag, hc] at he
  change _ = sparseProjectionMatrix fam s at he
  have htarget : IsStarProjection (sparseProjectionMatrix fam s) := by
    rw [← he]
    constructor
    · change _ * _ = _
      rw [reindex_mul, hp.isIdempotentElem.eq]
    · change _ᴴ = _
      rw [reindex_conjTranspose, show (amplification p (matrixUnit d a i i))ᴴ =
        amplification p (matrixUnit d a i i) from hp.isSelfAdjoint.star_eq]
  exact (sized_class_reindex (amplificationIndexEquiv p) hp htarget he).trans
    (class_blockDiagonal_single fam s htarget)


private def oneMatrixEvaluation : Matrix (Fin 1) (Fin 1) B →⋆ₐ[ℂ] B where
  toFun M := M 0 0
  map_zero' := rfl
  map_one' := Matrix.one_apply_eq _
  map_add' _ _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply, Fin.sum_univ_one]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change c • (1 : Matrix (Fin 1) (Fin 1) B) 0 0 = c • (1 : B)
    rw [Matrix.one_apply_eq]
  map_star' _ := rfl

private theorem class_compression {i : Type*} [Fintype i] [DecidableEq i]
    (R : MatrixProduct d →⋆ₙₐ[ℂ] Matrix i i B) (W : Matrix (Fin 1) i B)
    (hW : Wᴴ * W = R 1) (hW' : W * Wᴴ = 1)
    (x : MatrixProduct d) (hx : IsStarProjection x) :
    let g := oneMatrixEvaluation.comp (compression_hom R W hW hW')
    projectionClass (elementProjection (g x)
      ⟨hx.isIdempotentElem.map g, hx.isSelfAdjoint.map g⟩) =
    projectionClass (sizedProjection (R x)
      ⟨hx.isIdempotentElem.map R, hx.isSelfAdjoint.map R⟩) := by
  dsimp only
  let X := R x
  let V := W * X
  have hX : X * X = X := hx.isIdempotentElem.map R
  have hXs : Xᴴ = X := hx.isSelfAdjoint.map R
  have hin : Vᴴ * V = X := by
    change (W * X)ᴴ * (W * X) = X
    rw [Matrix.conjTranspose_mul, hXs, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW]
    change X * (R 1 * R x) = X
    rw [← map_mul R, one_mul, hX]
  have hout : V * Vᴴ = oneEntry (oneMatrixEvaluation (compression_hom R W hW hW' x)) := by
    calc
      V * Vᴴ = W * (X * X) * Wᴴ := by
        change (W * X) * (W * X)ᴴ = _
        rw [Matrix.conjTranspose_mul, hXs]
        simp only [Matrix.mul_assoc]
      _ = W * X * Wᴴ := by rw [hX]
      _ = _ := by
        ext s t
        have hs : s = 0 := Subsingleton.elim _ _
        have ht : t = 0 := Subsingleton.elim _ _
        subst s
        subst t
        rfl
  apply Eq.symm
  apply class_eq_of_equiv
  let e := Fintype.equivFin i
  let f : Fin 1 ≃ Fin 1 := Equiv.refl _
  refine ⟨Matrix.reindex f e V, ?_, ?_⟩
  · change (Matrix.reindex f e V)ᴴ * Matrix.reindex f e V = Matrix.reindex e e X
    erw [reindex_conjTranspose, reindex_mul, hin]
  · change Matrix.reindex f e V * (Matrix.reindex f e V)ᴴ = _
    erw [reindex_conjTranspose, reindex_mul, hout]
    rfl

end Realization

set_option maxHeartbeats 1000000 in
private theorem finite_stage_lift [FiniteDimensional ℂ A] (hB : IsAF B) (β : KZero A →+ KZero B)
    (hpos : ∀ x ∈ positiveCone A, β x ∈ positiveCone B)
    (hunit : β (unitClass A) = unitClass B) :
    ∃ g : A →⋆ₐ[ℂ] B, ∀ p : Projection A,
      projectionClass (mapProjection g.toNonUnitalStarAlgHom p) = β (projectionClass p) := by
  classical
  obtain ⟨n, d, hd, ⟨e⟩⟩ := finiteDimensional_star_structure (A := A)
  let z (a : Fin n) : Fin (d a) := ⟨0, Nat.pos_of_ne_zero (hd a).out⟩
  let m (a : Fin n) := matrixUnit d a (z a) (z a)
  have hm (a : Fin n) : IsStarProjection (e.symm (m a)) :=
    ⟨(matrixUnit_projection a (z a)).isIdempotentElem.map e.symm,
      (matrixUnit_projection a (z a)).isSelfAdjoint.map e.symm⟩
  let q (a : Fin n) : Projection A := elementProjection (e.symm (m a)) (hm a)
  have hex (a : Fin n) : ∃ p : Projection B, projectionClass p = β (projectionClass (q a)) :=
    hpos _ ⟨q a, rfl⟩
  choose p hp using hex
  let I := Σ a, Fin (d a) × Fin (p a).1
  let R : MatrixProduct d →⋆ₙₐ[ℂ] Matrix I I B := amplification_hom p
  let P : Projection B := sizedProjection (R 1) (projection_amplification_unit p)
  let U : Projection B := ⟨1, ⟨1, by simp⟩⟩
  have hP : projectionClass P = projectionClass U := by
    change projectionClass (sizedProjection (amplification (d := d) p 1)
      (projection_amplification_unit p)) = unitClass B
    rw [amplification_unit_class, ← hunit, unitClass_eq_sum e z, map_sum]
    simp only [map_nsmul]
    exact Finset.sum_congr rfl fun a _ => congrArg (d a • ·) (hp a)
  obtain ⟨w, hw, hw'⟩ := af_projection_cancel hB hP
  let E := Fintype.equivFin I
  let F : Fin 1 ≃ Fin 1 := Equiv.refl _
  let W := Matrix.reindex F E.symm w
  have hW : Wᴴ * W = R 1 := by
    change (Matrix.reindex F E.symm w)ᴴ * Matrix.reindex F E.symm w = _
    erw [reindex_conjTranspose, reindex_mul, hw]
    change Matrix.reindex E.symm E.symm (Matrix.reindex E E (R 1)) = R 1
    ext i j
    simp [Matrix.reindex_apply]
  have hW' : W * Wᴴ = 1 := by
    change Matrix.reindex F E.symm w * (Matrix.reindex F E.symm w)ᴴ = _
    erw [reindex_conjTranspose, reindex_mul, hw']
    rfl
  let G := oneMatrixEvaluation.comp (compression_hom R W hW hW')
  let g := G.comp e.toStarAlgHom
  have hagree (a : Fin n) : projectionClass (mapProjection g.toNonUnitalStarAlgHom (q a)) =
      β (projectionClass (q a)) := by
    rw [← hp a]
    have hg : g (e.symm (m a)) = G (m a) := by
      change G (e (e.symm (m a))) = G (m a)
      rw [e.apply_symm_apply]
    let hx := matrixUnit_projection a (z a)
    have hc := class_compression R W hW hW' (m a) hx
    change projectionClass (elementProjection (G (m a)) _) =
      projectionClass (sizedProjection (R (m a)) _) at hc
    calc
      _ = projectionClass (elementProjection (G (m a))
          ⟨hx.isIdempotentElem.map G, hx.isSelfAdjoint.map G⟩) := by
        congr 1
        exact Sigma.ext (show (1 : ℕ) = 1 from rfl)
          (heq_of_eq (Subtype.ext (congrArg oneEntry hg)))
      _ = projectionClass (sizedProjection (R (m a))
          ⟨hx.isIdempotentElem.map R, hx.isSelfAdjoint.map R⟩) := hc
      _ = _ := amplification_matrixUnit_class p a (z a) _
  refine ⟨g, fun x => ?_⟩
  obtain ⟨r, hr⟩ := class_generated_by_minimal e z x
  change projectionClass x = ∑ a, r a • projectionClass (q a) at hr
  have hg := congrArg (kZeroMap g.toNonUnitalStarAlgHom) hr
  have hb := congrArg β hr
  simp only [map_sum, map_nsmul, kZeroMap_projectionClass, hagree] at hg hb
  exact hg.trans hb.symm

private theorem kZeroMap_unit (h : A →⋆ₐ[ℂ] B) :
    kZeroMap h.toNonUnitalStarAlgHom (unitClass A) = unitClass B := by
  unfold unitClass
  rw [← elementProjection_one, ← elementProjection_one, kZeroMap_projectionClass]
  congr 1
  exact Sigma.ext (show (1 : ℕ) = 1 from rfl) (heq_of_eq (Subtype.ext
    (congrArg oneEntry (map_one h))))

private theorem conjugation_preserves_projection_class (u : unitary A) (p : Projection A) :
    projectionClass (mapProjection
      ((Unitary.conjStarAlgAut ℂ A u).toStarAlgHom.toNonUnitalStarAlgHom) p) =
      projectionClass p := by
  apply class_eq_of_equiv
  apply equiv_symm
  rcases p with ⟨n, p⟩
  let d : Matrix (Fin n) (Fin n) A := Matrix.diagonal fun _ => (u : A)
  have hdstar : dᴴ = Matrix.diagonal (fun _ => star (u : A)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d, Matrix.conjTranspose_apply]
    · simp [d, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hd : dᴴ * d = 1 := by
    rw [hdstar, show d = Matrix.diagonal (fun _ : Fin n => (u : A)) from rfl,
      Matrix.diagonal_mul_diagonal]
    simp [Unitary.coe_star_mul_self]
  refine ⟨d * p.val, ?_, ?_⟩
  · change (d * p.val)ᴴ * (d * p.val) = p.val
    rw [Matrix.conjTranspose_mul, p.property.2]
    calc
      (p.val * dᴴ) * (d * p.val) = p.val * (dᴴ * d) * p.val := by simp [Matrix.mul_assoc]
      _ = p.val := by rw [hd, Matrix.mul_one, p.property.1]
  · change (d * p.val) * (d * p.val)ᴴ =
      p.val.map ((Unitary.conjStarAlgAut ℂ A u).toStarAlgHom.toNonUnitalStarAlgHom)
    rw [Matrix.conjTranspose_mul, p.property.2]
    have hp : (d * p.val) * (p.val * dᴴ) = (d * p.val) * dᴴ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc p.val p.val, p.property.1]
    rw [hp, hdstar]
    ext i j
    rw [Matrix.mul_diagonal]
    change (Matrix.diagonal (fun _ : Fin n => (u : A)) * p.val) i j * star (u : A) =
      Unitary.conjStarAlgAut ℂ A u (p.val i j)
    rw [Matrix.diagonal_mul]
    rfl

end OMA.AF383416

open OMA.AF383416

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_383416.main := by
  intro A B _ _ hA hB α hpos hunit
  obtain ⟨F, hF, hfin, hdense⟩ := hA
  let P (n : ℕ) (g : F n →⋆ₐ[ℂ] B) : Prop :=
    letI := stageCStarAlgebra (F n) (hfin n)
    ∀ q : Projection (F n),
      projectionClass (mapProjection g.toNonUnitalStarAlgHom q) =
        α (projectionClass (mapProjection (F n).subtype.toNonUnitalStarAlgHom q))
  have hfinite : ∀ n, ∃ g, P n g := by
    intro n
    letI := stageCStarAlgebra (F n) (hfin n)
    letI := hfin n
    let j := (F n).subtype
    let β := α.comp (kZeroMap j.toNonUnitalStarAlgHom)
    have hβpos : ∀ x ∈ positiveCone (F n), β x ∈ positiveCone B := by
      rintro _ ⟨q, rfl⟩
      change α (kZeroMap j.toNonUnitalStarAlgHom (projectionClass q)) ∈ _
      rw [kZeroMap_projectionClass]
      apply hpos
      exact ⟨mapProjection j.toNonUnitalStarAlgHom q, rfl⟩
    have hβunit : β (unitClass (F n)) = unitClass B := by
      change α (kZeroMap j.toNonUnitalStarAlgHom (unitClass (F n))) = _
      rw [kZeroMap_unit, hunit]
    obtain ⟨g, hg⟩ := finite_stage_lift hB β hβpos hβunit
    refine ⟨g, fun q => ?_⟩
    have he := hg q
    change _ = α (kZeroMap j.toNonUnitalStarAlgHom (projectionClass q)) at he
    rw [kZeroMap_projectionClass] at he
    exact he
  have hstep (n : ℕ) (g : F n →⋆ₐ[ℂ] B) (hg : P n g) :
      ∃ g', P (n + 1) g' ∧
        ∀ x : F n, g' ⟨x, hF (Nat.le_succ n) x.property⟩ = g x := by
    obtain ⟨g', hg'⟩ := hfinite (n + 1)
    letI := stageCStarAlgebra (F n) (hfin n)
    letI := stageCStarAlgebra (F (n + 1)) (hfin (n + 1))
    letI := hfin n
    let incl := StarSubalgebra.inclusion (hF (Nat.le_succ n))
    let g₀ := g'.comp incl
    have hsub : (F (n + 1)).subtype.toNonUnitalStarAlgHom.comp
        incl.toNonUnitalStarAlgHom = (F n).subtype.toNonUnitalStarAlgHom := by
      ext x
      rfl
    have hagree (q : Projection (F n)) :
        projectionClass (mapProjection g₀.toNonUnitalStarAlgHom q) =
          projectionClass (mapProjection g.toNonUnitalStarAlgHom q) := by
      change projectionClass (mapProjection (g'.toNonUnitalStarAlgHom.comp
        incl.toNonUnitalStarAlgHom) q) = _
      rw [mapProjection_comp, hg' (mapProjection incl.toNonUnitalStarAlgHom q),
        ← mapProjection_comp, hsub]
      exact (hg q).symm
    obtain ⟨u, hu⟩ := finite_unitary_conjugacy hB g₀ g hagree
    let c := (Unitary.conjStarAlgAut ℂ B u).toStarAlgHom
    refine ⟨c.comp g', ?_, hu⟩
    letI := stageCStarAlgebra (F (n + 1)) (hfin (n + 1))
    intro q
    change projectionClass (mapProjection (c.toNonUnitalStarAlgHom.comp
      g'.toNonUnitalStarAlgHom) q) = _
    rw [mapProjection_comp, conjugation_preserves_projection_class]
    exact hg' q
  obtain ⟨f, hf, hcompat⟩ :=
    compatible_stages_of_successors F hF P (hfinite 0) hstep
  exact projection_agreement_of_compatible_stages F hF hfin hdense α f hcompat hf
    (approximate_af_projection F hF hfin hdense)
