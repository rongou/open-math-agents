import OMAStatements.S_mo_422122

/-
Crux (Weyl complete reducibility and Schur's lemma).
For every n : ℕ and k : LieSubalgebra ℝ (Mat n) with
LieAlgebra.IsSemisimple ℝ k, the ranges of U from all triples
(m : ℕ, U : Matrix (Fin n) (Fin m) ℂ, V : Matrix (Fin m) (Fin n) ℂ)
satisfying the following conditions span Fin n → ℂ:

  V * U = 1;
  ∀ X : Mat n, X ∈ k → Xℂ * U = U * (V * Xℂ * U);
  ∀ D : Matrix (Fin m) (Fin m) ℂ,
    (∀ X : Mat n, X ∈ k → Commute D (V * Xℂ * U)) → ∃ c : ℂ, D = c • 1.

Here Xℂ is the entrywise complexification of X.
-/

open OMA.S_mo_422122 NormedSpace
open scoped Matrix Matrix.Norms.Operator Topology

noncomputable section


private def expUnit {n : ℕ} (X : Mat n) : GLn n where
  val := exp X
  inv := exp (-X)
  val_inv := by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  inv_val := by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel, exp_zero]

private theorem continuous_expUnit {n : ℕ} : Continuous (expUnit (n := n)) :=
  Units.continuous_iff.mpr ⟨exp_continuous, exp_continuous.comp continuous_neg⟩

private def generated {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) : Subgroup (GLn n) :=
  Subgroup.closure (Set.range fun x : k => expUnit (x : Mat n))

private theorem generated_contains {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) (x : k) :
    expUnit (x : Mat n) ∈ generated k :=
  Subgroup.subset_closure ⟨x, rfl⟩

private theorem connected_generated {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) :
    IsConnected (generated k : Set (GLn n)) := by
  let H := generated k
  let f : k → H := fun x => ⟨expUnit (x : Mat n), generated_contains k x⟩
  let C := Subgroup.connectedComponentOfOne H
  have hC : ∀ x : k, f x ∈ C := by
    intro x
    let γ : ℝ → H := fun t => f (t • x)
    have hγ : Continuous γ := by
      change Continuous (fun t : ℝ => (⟨expUnit ((t • x : k) : Mat n), _⟩ : H))
      apply Continuous.subtype_mk
      change Continuous (fun t : ℝ => expUnit (t • (x : Mat n)))
      exact continuous_expUnit.comp (continuous_id.smul continuous_const)
    apply (isConnected_range hγ).subset_connectedComponent
    · refine ⟨0, ?_⟩
      apply Subtype.ext
      apply Units.ext
      change exp ((0 : ℝ) • (x : Mat n)) = 1
      simp
    · exact ⟨1, by simp [γ]⟩
  have hle : H ≤ C.map H.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, hC x, rfl⟩
  have heq : (H : Set (GLn n)) = H.subtype '' (C : Set H) := by
    apply Set.Subset.antisymm hle
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  rw [heq]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

private theorem generated_lower {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) :
    (k : Set (Mat n)) ⊆ lieAlgebra (generated k).topologicalClosure := by
  intro X hX t
  exact ⟨expUnit (t • X), (generated k).le_topologicalClosure
    (generated_contains k ⟨t • X, k.smul_mem t hX⟩), rfl⟩

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private def leftMul : A →+* (A →L[ℝ] A) where
  toFun := ContinuousLinearMap.mul ℝ A
  map_one' := by apply ContinuousLinearMap.ext; intro Z; exact one_mul Z
  map_zero' := by apply ContinuousLinearMap.ext; intro Z; exact zero_mul Z
  map_add' X Y := by apply ContinuousLinearMap.ext; intro Z; exact add_mul X Y Z
  map_mul' X Y := by apply ContinuousLinearMap.ext; intro Z; exact mul_assoc X Y Z

private def rightMul : Aᵐᵒᵖ →+* (A →L[ℝ] A) where
  toFun X := (ContinuousLinearMap.mul ℝ A).flip X.unop
  map_one' := by apply ContinuousLinearMap.ext; intro Z; exact mul_one Z
  map_zero' := by apply ContinuousLinearMap.ext; intro Z; exact mul_zero Z
  map_add' X Y := by apply ContinuousLinearMap.ext; intro Z; exact mul_add Z X.unop Y.unop
  map_mul' X Y := by apply ContinuousLinearMap.ext; intro Z; exact (mul_assoc Z Y.unop X.unop).symm

private theorem conjugate_exp_mem_aux (S : Submodule ℝ A) (hS : IsClosed (S : Set A))
    {X Y : A} (hX : ∀ Z ∈ S, X * Z - Z * X ∈ S) (hY : Y ∈ S) :
    exp X * Y * exp (-X) ∈ S := by
  let L := leftMul X
  let R := rightMul (MulOpposite.op (-X))
  have hc : Commute L R := by
    apply ContinuousLinearMap.ext
    intro Z
    exact (mul_assoc X Z (-X)).symm
  have hL : Continuous (leftMul (A := A)) := (ContinuousLinearMap.mul ℝ A).continuous
  have hR : Continuous (rightMul (A := A)) :=
    (ContinuousLinearMap.mul ℝ A).flip.continuous.comp MulOpposite.continuous_unop
  have h (Z : A) (hZ : Z ∈ S) : (L + R) Z ∈ S := by
    change X * Z + Z * (-X) ∈ S
    rw [mul_neg, ← sub_eq_add_neg]
    exact hX Z hZ
  have he : (exp (L + R)) Y ∈ S := by
    change (ContinuousLinearMap.apply ℝ A Y) (exp (L + R)) ∈ S
    rw [exp_eq_tsum ℝ, (ContinuousLinearMap.apply ℝ A Y).map_tsum
      (expSeries_summable' (L + R))]
    apply tsum_mem hS
    intro j
    change ((Nat.factorial j : ℝ)⁻¹) • ((L + R) ^ j) Y ∈ S
    apply S.smul_mem
    induction j with
    | zero => simpa using hY
    | succ j ih =>
      rw [pow_succ']
      exact h _ ih
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  letI : NormedAlgebra ℚ Aᵐᵒᵖ := NormedAlgebra.restrictScalars ℚ ℝ Aᵐᵒᵖ
  letI : NormedAlgebra ℚ (A →L[ℝ] A) := NormedAlgebra.restrictScalars ℚ ℝ _
  have ha : exp (L + R) = exp L * exp R := exp_add_of_commute hc
  have hl : exp L = leftMul (exp X) := (map_exp leftMul hL X).symm
  have hro : exp (MulOpposite.op (-X)) = MulOpposite.op (exp (-X)) := exp_op (-X)
  have hr : exp R = rightMul (MulOpposite.op (exp (-X))) := by
    have hh := (map_exp rightMul hR (MulOpposite.op (-X))).symm
    rw [hro] at hh
    exact hh
  rw [ha] at he
  rw [hl, hr] at he
  change exp X * (Y * exp (-X)) ∈ S at he
  rwa [mul_assoc]
end

private theorem conjugate_exp_mem {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) {X Y : Mat n}
    (hX : X ∈ k) (hY : Y ∈ k) : exp X * Y * exp (-X) ∈ k :=
  conjugate_exp_mem_aux k.toSubmodule k.toSubmodule.closed_of_finiteDimensional
    (fun Z hZ => k.lie_mem hX hZ) hY

private def normalizing {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) : Subgroup (GLn n) where
  carrier := {g | (∀ Y ∈ k, (g : Mat n) * Y * (↑g⁻¹ : Mat n) ∈ k) ∧
    (∀ Y ∈ k, (↑g⁻¹ : Mat n) * Y * (g : Mat n) ∈ k)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change (∀ Y ∈ k, _ * Y * _ ∈ k) ∧ (∀ Y ∈ k, _ * Y * _ ∈ k)
    obtain ⟨hg, hgi⟩ := hg
    obtain ⟨hh, hhi⟩ := hh
    constructor
    · intro Y hY
      simpa only [Units.val_mul, mul_inv_rev, mul_assoc] using hg _ (hh Y hY)
    · intro Y hY
      simpa only [Units.val_mul, mul_inv_rev, mul_assoc] using hhi _ (hgi Y hY)
  inv_mem' := by
    intro g hg
    exact ⟨hg.2, hg.1⟩

private theorem closed_normalizing {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) :
    IsClosed (normalizing k : Set (GLn n)) := by
  have hk : IsClosed (k : Set (Mat n)) := k.toSubmodule.closed_of_finiteDimensional
  rw [show (normalizing k : Set (GLn n)) = ((⋂ Y : k, (fun g : GLn n => (g : Mat n) * (Y : Mat n) *
    (↑g⁻¹ : Mat n)) ⁻¹' (k : Set (Mat n))) ∩
    (⋂ Y : k, (fun g : GLn n => (↑g⁻¹ : Mat n) * (Y : Mat n) *
      (g : Mat n)) ⁻¹' (k : Set (Mat n)))) by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
      change (_ ∧ _) ↔ (_ ∧ _)
      exact and_congr
        ⟨fun h Y => h Y Y.property, fun h Y hY => h ⟨Y, hY⟩⟩
        ⟨fun h Y => h Y Y.property, fun h Y hY => h ⟨Y, hY⟩⟩]
  exact (isClosed_iInter fun Y =>
    hk.preimage ((Units.continuous_val.mul continuous_const).mul Units.continuous_coe_inv)).inter
    (isClosed_iInter fun Y =>
      hk.preimage ((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val))

private theorem generated_normalizes {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) :
    (generated k).topologicalClosure ≤ normalizing k := by
  apply Subgroup.topologicalClosure_minimal _ _ (closed_normalizing k)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨X, rfl⟩
  constructor
  · exact fun Y hY => conjugate_exp_mem k X.property hY
  · intro Y hY
    change exp (-(X : Mat n)) * Y * exp (X : Mat n) ∈ k
    simpa only [neg_neg] using conjugate_exp_mem k (k.neg_mem X.property) hY

private theorem deriv_mem_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) {f : ℝ → E} {v : E}
    (hf : HasDerivAt f v 0) (h : ∀ t, f t ∈ S) : v ∈ S := by
  apply hS.mem_of_tendsto hf.tendsto_slope
  exact Filter.Eventually.of_forall fun t => by
    change (t - 0)⁻¹ • (f t - f 0) ∈ S
    exact S.smul_mem _ (S.sub_mem (h _) (h _))

private theorem tangent_normalizes {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) {X : Mat n}
    (hX : X ∈ lieAlgebra (generated k).topologicalClosure) :
    ∀ Y ∈ k, ⁅X, Y⁆ ∈ k := by
  intro Y hY
  have hcurve (t : ℝ) : exp (t • X) * Y * exp (t • (-X)) ∈ k := by
    obtain ⟨g, hg, he⟩ := hX t
    have heq : g = expUnit (t • X) := Units.ext he
    subst g
    have hn : (∀ W ∈ k, exp (t • X) * W * exp (-(t • X)) ∈ k) ∧ _ :=
      generated_normalizes k hg
    simpa only [smul_neg] using hn.1 Y hY
  have h₁ : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    have hh := hasDerivAt_exp_smul_const X (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at hh
    exact hh
  have h₂ : HasDerivAt (fun t : ℝ => exp (t • (-X))) (-X) 0 := by
    have hh := hasDerivAt_exp_smul_const (-X) (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at hh
    exact hh
  have hd : HasDerivAt (fun t : ℝ => exp (t • X) * Y * exp (t • (-X))) ⁅X, Y⁆ 0 := by
    have hh := (h₁.mul_const Y).mul h₂
    simp only [zero_smul, exp_zero, one_mul, mul_one, mul_neg] at hh
    change HasDerivAt _ (X * Y - Y * X) 0
    rw [sub_eq_add_neg]
    exact hh
  exact deriv_mem_submodule k.toSubmodule k.toSubmodule.closed_of_finiteDimensional hd hcurve

private theorem normalizer_inner {n : ℕ} (k : LieSubalgebra ℝ (Mat n))
    [LieAlgebra.IsSemisimple ℝ k] {X : Mat n} (hX : ∀ Y ∈ k, ⁅X, Y⁆ ∈ k) :
    ∃ Y ∈ k, ∀ Z ∈ k, ⁅X - Y, Z⁆ = 0 := by
  letI : LieAlgebra.IsKilling ℝ k :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling ℝ k).mp inferInstance
  let D : LieDerivation ℝ k k :=
    { toFun := fun Z => ⟨⁅X, (Z : Mat n)⁆, hX _ Z.property⟩
      map_add' := fun Z W => Subtype.ext (lie_add X (Z : Mat n) (W : Mat n))
      map_smul' := fun t Z => Subtype.ext (lie_smul t X (Z : Mat n))
      leibniz' := by
        intro Z W
        apply Subtype.ext
        change ⁅X, ⁅(Z : Mat n), (W : Mat n)⁆⁆ =
          ⁅(Z : Mat n), ⁅X, (W : Mat n)⁆⁆ - ⁅(W : Mat n), ⁅X, (Z : Mat n)⁆⁆
        rw [sub_eq_add_neg, lie_skew, add_comm]
        exact leibniz_lie X _ _ }
  obtain ⟨Y, hY⟩ := LieDerivation.IsKilling.exists_eq_ad D
  refine ⟨Y, Y.property, fun Z hZ => ?_⟩
  have he := congrArg (fun f : LieDerivation ℝ k k => (f ⟨Z, hZ⟩ : Mat n)) hY
  have he' : ⁅(Y : Mat n), Z⁆ = ⁅X, Z⁆ := by
    change (↑(((LieDerivation.ad ℝ k) Y).toLinearMap ⟨Z, hZ⟩) : Mat n) = _ at he
    rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply] at he
    exact he
  rw [sub_lie, he', sub_self]

private theorem derivative_det_exp_at_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    HasDerivAt (fun t : ℂ => (exp (t • A)).det) A.trace 0 := by
  let p := (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • A.map Polynomial.C)).divX.divX
  have hp : HasDerivAt (fun t : ℂ => p.eval t * t ^ 2) 0 0 := by
    have hh := (p.hasDerivAt 0).mul ((hasDerivAt_id (0 : ℂ)).fun_pow 2)
    change HasDerivAt (fun t : ℂ => p.eval t * t ^ 2)
      (p.derivative.eval 0 * (0 : ℂ) ^ 2 + p.eval 0 * (2 * 0 ^ (2 - 1) * 1)) 0 at hh
    norm_num at hh
    exact hh
  have hl : HasDerivAt (fun t : ℂ => (1 : ℂ) + A.trace * t + p.eval t * t ^ 2) A.trace 0 := by
    have hh := (((hasDerivAt_id (0 : ℂ)).const_mul A.trace).const_add 1).add hp
    simp only [mul_one, add_zero] at hh
    exact hh
  have hline : HasDerivAt (fun t : ℂ => (1 + t • A).det) A.trace 0 := by
    have he : (fun t : ℂ => (1 + t • A).det) =
        (fun t : ℂ => 1 + A.trace * t + p.eval t * t ^ 2) := by
      funext t
      exact Matrix.det_one_add_smul t A
    rw [he]
    exact hl
  have hd : DifferentiableAt ℂ (Matrix.det : Matrix (Fin m) (Fin m) ℂ → ℂ) 1 := by
    change DifferentiableAt ℂ (fun M : Matrix (Fin m) (Fin m) ℂ => M.det) 1
    simp only [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    let f (i : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
      ⟨Matrix.entryLinearMap ℂ ℂ (σ i) i, continuous_apply_apply _ _⟩
    exact (HasFDerivAt.finsetProd (fun i _ => (f i).hasFDerivAt)).differentiableAt
  have hA : HasDerivAt (fun t : ℂ => exp (t • A)) A 0 := by
    have h := hasDerivAt_exp_smul_const A (0 : ℂ)
    rw [zero_smul, exp_zero, one_mul] at h
    exact h
  have hB : HasDerivAt (fun t : ℂ => 1 + t • A) A 0 := by
    have hh := ((hasDerivAt_id (0 : ℂ)).smul_const A).const_add 1
    rw [one_smul] at hh
    exact hh
  have hD (f : ℂ → Matrix (Fin m) (Fin m) ℂ)
      (hf : HasDerivAt f A 0) (h0 : f 0 = 1) :
      HasDerivAt (fun t => (f t).det) (fderiv ℂ Matrix.det 1 A) 0 := by
    have hd' : HasFDerivAt Matrix.det (fderiv ℂ Matrix.det 1) (f 0) := by
      rw [h0]
      exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt 0 hf
  have he := (hD _ hB (by simp)).unique hline
  rw [← he]
  exact hD _ hA (by simp)

private theorem det_exp_trace_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.trace = 0) : (exp A).det = 1 := by
  let f (t : ℂ) := (exp (t • A)).det
  have h0 : HasDerivAt f 0 0 := hA ▸ derivative_det_exp_at_zero A
  have hadd (s t : ℂ) : f (s+t) = f s * f t := by
    change (exp ((s+t) • A)).det = _
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t), Matrix.det_mul]
  have hf (t : ℂ) : HasDerivAt f 0 t := by
    have hshift : HasDerivAt (fun s : ℂ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h0' : HasDerivAt f 0 ((fun s : ℂ => s - t) t) := by
      change HasDerivAt f 0 (t - t)
      rw [sub_self]
      exact h0
    have h := (HasDerivAt.comp (h := fun s : ℂ => s - t) t h0' hshift).const_mul (f t)
    simp only [zero_mul, mul_zero] at h
    have he : (fun s : ℂ => f t * f (s - t)) = f := by
      funext s
      rw [← hadd, add_comm t, sub_add_cancel]
    change HasDerivAt (fun s : ℂ => f t * f (s - t)) 0 t at h
    rwa [he] at h
  have he := is_const_of_deriv_eq_zero
    (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 1 0
  simpa [f] using he

private theorem perfect_of_semisimple {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsSemisimple R L] : LieAlgebra.derivedSeries R L 1 = ⊤ := by
  rw [eq_top_iff, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top]
  apply sSup_le
  intro I hI
  have hAtom : IsAtom I := hI
  have hnon : (⁅I, I⁆ : LieIdeal R L) ≠ ⊥ := by
    intro h
    apply LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hAtom
    exact (LieAlgebra.abelian_iff_derived_one_eq_bot I).2 (by
      simpa [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero] using h)
  have he : (⁅I, I⁆ : LieIdeal R L) = I :=
    (hAtom.le_iff_eq hnon).mp (LieSubmodule.lie_le_left I I)
  rw [← he]
  exact LieSubmodule.mono_lie le_top le_top


private abbrev CM (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ

private def complexMat (n : ℕ) : Mat n →ₐ[ℝ] CM n n :=
  (Algebra.ofId ℝ ℂ).mapMatrix

private theorem continuous_complexMat (n : ℕ) : Continuous (complexMat n) :=
  continuous_id.matrix_map Complex.continuous_ofReal

private theorem complexMat_injective (n : ℕ) : Function.Injective (complexMat n) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

private def restrictBlock {n m : ℕ} (U : CM n m) (V : CM m n) (X : Mat n) : CM m m :=
  V * complexMat n X * U

private def blockPreservers {n m : ℕ} (U : CM n m) (V : CM m n) : Submodule ℝ (Mat n) where
  carrier := {X | complexMat n X * U = U * restrictBlock U V X}
  zero_mem' := by simp [restrictBlock]
  add_mem' := by
    intro X Y hX hY
    change complexMat n X * U = _ at hX
    change complexMat n Y * U = _ at hY
    change complexMat n (X + Y) * U = _
    simp only [restrictBlock, map_add, Matrix.add_mul, Matrix.mul_add] at *
    rw [hX, hY]
  smul_mem' := by
    intro t X hX
    change complexMat n X * U = _ at hX
    change complexMat n (t • X) * U = _
    simp only [restrictBlock, map_smul, Matrix.smul_mul, Matrix.mul_smul] at *
    rw [hX]

private theorem continuous_restrictBlock {n m : ℕ} (U : CM n m) (V : CM m n) :
    Continuous (restrictBlock U V) :=
  (continuous_const.matrix_mul (continuous_complexMat n)).matrix_mul continuous_const

private theorem restrict_one {n m : ℕ} {U : CM n m} {V : CM m n} (hVU : V * U = 1) :
    restrictBlock U V 1 = 1 := by
  simpa [restrictBlock] using hVU

private theorem restrict_mul {n m : ℕ} {U : CM n m} {V : CM m n}
    (X Y : Mat n) (hY : Y ∈ blockPreservers U V) :
    restrictBlock U V (X * Y) = restrictBlock U V X * restrictBlock U V Y := by
  change complexMat n Y * U = _ at hY
  calc
    restrictBlock U V (X * Y) = V * (complexMat n X * (complexMat n Y * U)) := by
      simp only [restrictBlock, map_mul, Matrix.mul_assoc]
    _ = V * (complexMat n X * (U * restrictBlock U V Y)) :=
      congrArg (fun Z => V * (complexMat n X * Z)) hY
    _ = restrictBlock U V X * restrictBlock U V Y := by
      unfold restrictBlock
      simp only [Matrix.mul_assoc]

private theorem trace_restrict_bracket {n m : ℕ} (k : LieSubalgebra ℝ (Mat n))
    {U : CM n m} {V : CM m n} (hUV : ∀ X ∈ k, X ∈ blockPreservers U V) (X Y : k) :
    (restrictBlock U V (↑⁅X, Y⁆ : Mat n)).trace = 0 := by
  change (restrictBlock U V ((X : Mat n) * Y - (Y : Mat n) * X)).trace = 0
  have hsub (A B : Mat n) : restrictBlock U V (A - B) =
      restrictBlock U V A - restrictBlock U V B := by
    simp only [restrictBlock, map_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, restrict_mul _ _ (hUV _ Y.property), restrict_mul _ _ (hUV _ X.property),
    Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private def intertwiningAlgebra {n m : ℕ} (U : CM n m) :
    Subalgebra ℚ (CM n n × CM m m) where
  carrier := {p | p.1 * U = U * p.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change p.1 * U = U * p.2 at hp
    change q.1 * U = U * q.2 at hq
    change (p.1 + q.1) * U = U * (p.2 + q.2)
    rw [Matrix.add_mul, Matrix.mul_add, hp, hq]
  mul_mem' := by
    intro p q hp hq
    change p.1 * U = U * p.2 at hp
    change q.1 * U = U * q.2 at hq
    change (p.1 * q.1) * U = U * (p.2 * q.2)
    rw [Matrix.mul_assoc, hq, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]
  algebraMap_mem' t := by
    rw [Algebra.algebraMap_eq_smul_one]
    change (t • (1 : CM n n)) * U = U * (t • (1 : CM m m))
    simp [Matrix.smul_mul, Matrix.mul_smul]

private theorem exp_intertwines {n m : ℕ} {U : CM n m} {A : CM n n} {B : CM m m}
    (h : A * U = U * B) : exp A * U = U * exp B := by
  have hc : IsClosed (intertwiningAlgebra U : Set (CM n n × CM m m)) :=
    isClosed_eq (continuous_fst.matrix_mul continuous_const) (continuous_const.matrix_mul continuous_snd)
  have he := exp_mem (R := ℚ) (s := intertwiningAlgebra U) hc (show (A, B) ∈ intertwiningAlgebra U from h)
  change (exp (A, B)).1 * U = U * (exp (A, B)).2 at he
  have h₁ : (exp (A, B)).1 = exp A := Prod.fst_exp _
  have h₂ : (exp (A, B)).2 = exp B := Prod.snd_exp _
  rwa [h₁, h₂] at he

private theorem restrict_exp {n m : ℕ} {U : CM n m} {V : CM m n}
    (hVU : V * U = 1) {X : Mat n} (hX : X ∈ blockPreservers U V) :
    exp X ∈ blockPreservers U V ∧ restrictBlock U V (exp X) = exp (restrictBlock U V X) := by
  have he := exp_intertwines (U := U) (A := complexMat n X) (B := restrictBlock U V X) hX
  have hm : complexMat n (exp X) = exp (complexMat n X) :=
    map_exp (complexMat n) (continuous_complexMat n) X
  rw [← hm] at he
  have hr : restrictBlock U V (exp X) = exp (restrictBlock U V X) := by
    change V * complexMat n (exp X) * U = _
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  refine ⟨?_, hr⟩
  change complexMat n (exp X) * U = _
  rwa [hr]

private def blockGroup {n m : ℕ} {U : CM n m} {V : CM m n} (hVU : V * U = 1) :
    Subgroup (GLn n) where
  carrier := {g | let P := fun X : Mat n => X ∈ blockPreservers U V ∧
                    (restrictBlock U V X).det = 1
                  P g ∧ P ↑g⁻¹}
  one_mem' := by
    change (1 ∈ blockPreservers U V ∧ (restrictBlock U V 1).det = 1) ∧
      (1 ∈ blockPreservers U V ∧ (restrictBlock U V 1).det = 1)
    have ho : (1 : Mat n) ∈ blockPreservers U V := by
      change complexMat n 1 * U = U * restrictBlock U V 1
      rw [map_one, restrict_one hVU, Matrix.one_mul, Matrix.mul_one]
    exact ⟨⟨ho, by rw [restrict_one hVU, Matrix.det_one]⟩,
      ⟨ho, by rw [restrict_one hVU, Matrix.det_one]⟩⟩
  mul_mem' := by
    have combine (X Y : Mat n) (hx : X ∈ blockPreservers U V ∧
        (restrictBlock U V X).det = 1) (hy : Y ∈ blockPreservers U V ∧
        (restrictBlock U V Y).det = 1) :
        X * Y ∈ blockPreservers U V ∧ (restrictBlock U V (X * Y)).det = 1 := by
      have hX : complexMat n X * U = _ := hx.1
      have hY : complexMat n Y * U = _ := hy.1
      rw [restrict_mul _ _ hy.1, Matrix.det_mul, hx.2, hy.2, mul_one]
      refine ⟨?_, rfl⟩
      change complexMat n (X * Y) * U = _
      rw [map_mul, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc,
        restrict_mul _ _ hy.1]
    intro g h hg hh
    exact ⟨combine g h hg.1 hh.1, combine ↑h⁻¹ ↑g⁻¹ hh.2 hg.2⟩
  inv_mem' := fun hg => ⟨hg.2, hg.1⟩

private theorem closed_blockGroup {n m : ℕ} {U : CM n m} {V : CM m n} (hVU : V * U = 1) :
    IsClosed (blockGroup hVU : Set (GLn n)) := by
  have hc : IsClosed {X : Mat n | X ∈ blockPreservers U V ∧
      (restrictBlock U V X).det = 1} :=
    (blockPreservers U V).closed_of_finiteDimensional.inter
      (isClosed_eq (continuous_restrictBlock U V).matrix_det continuous_const)
  exact (hc.preimage Units.continuous_val).inter (hc.preimage Units.continuous_coe_inv)


private theorem trace_restrict_zero {n m : ℕ} (k : LieSubalgebra ℝ (Mat n))
    [LieAlgebra.IsSemisimple ℝ k] {U : CM n m} {V : CM m n}
    (hUV : ∀ X ∈ k, X ∈ blockPreservers U V) (X : Mat n) (hX : X ∈ k) :
    (restrictBlock U V X).trace = 0 := by
  let f : k →ₗ[ℝ] ℂ :=
    { toFun := fun Y => (restrictBlock U V Y).trace
      map_add' := by
        intro A B
        change (restrictBlock U V ((A : Mat n) + B)).trace = _
        simp only [restrictBlock, map_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := by
        intro t A
        change (restrictBlock U V (t • (A : Mat n))).trace = _
        simp only [restrictBlock, map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
        rfl }
  have hf : (LieAlgebra.derivedSeries ℝ k 1 : Submodule ℝ k) ≤ LinearMap.ker f := by
    rw [LieAlgebra.coe_derivedSeries_one_eq ℝ k]
    apply Submodule.span_le.mpr
    rintro _ ⟨A, B, rfl⟩
    exact trace_restrict_bracket k hUV A B
  have hm : (⟨X, hX⟩ : k) ∈ LieAlgebra.derivedSeries ℝ k 1 := by
    rw [perfect_of_semisimple]
    exact LieSubmodule.mem_top _
  exact (LinearMap.mem_ker.mp (hf hm) : f ⟨X, hX⟩ = 0)

private theorem generated_in_blockGroup {n m : ℕ} (k : LieSubalgebra ℝ (Mat n))
    [LieAlgebra.IsSemisimple ℝ k] {U : CM n m} {V : CM m n}
    (hVU : V * U = 1) (hUV : ∀ X ∈ k, X ∈ blockPreservers U V) :
    (generated k).topologicalClosure ≤ blockGroup hVU := by
  apply Subgroup.topologicalClosure_minimal _ _ (closed_blockGroup hVU)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨X, rfl⟩
  have aux (Y : Mat n) (hY : Y ∈ k) :
      exp Y ∈ blockPreservers U V ∧ (restrictBlock U V (exp Y)).det = 1 := by
    obtain ⟨he, hr⟩ := restrict_exp hVU (hUV _ hY)
    refine ⟨he, ?_⟩
    rw [hr]
    exact det_exp_trace_zero _ (trace_restrict_zero k hUV Y hY)
  refine ⟨aux (X : Mat n) X.property, ?_⟩
  change exp (-(X : Mat n)) ∈ blockPreservers U V ∧ _
  exact aux (-(X : Mat n)) (k.neg_mem X.property)

private theorem expUnit_mem {n : ℕ} {K : Subgroup (GLn n)} {X : Mat n}
    (hX : X ∈ lieAlgebra K) (t : ℝ) : expUnit (t • X) ∈ K := by
  obtain ⟨g, hg, he⟩ := hX t
  exact (show g = expUnit (t • X) from Units.ext he) ▸ hg

private theorem sub_tangent_of_commute {n : ℕ} {K : Subgroup (GLn n)} {X Y : Mat n}
    (hX : X ∈ lieAlgebra K) (hY : Y ∈ lieAlgebra K) (hc : Commute X Y) :
    X - Y ∈ lieAlgebra K := by
  intro t
  refine ⟨expUnit (t • (X - Y)), ?_, rfl⟩
  have he : expUnit (t • (X - Y)) = expUnit (t • X) * expUnit ((-t) • Y) := by
    apply Units.ext
    change exp (t • (X - Y)) = exp (t • X) * exp ((-t) • Y)
    rw [smul_sub, sub_eq_add_neg, ← neg_smul]
    exact Matrix.exp_add_of_commute _ _ ((hc.smul_left t).smul_right (-t))
  rw [he]
  exact K.mul_mem (expUnit_mem hX t) (expUnit_mem hY (-t))

private theorem exp_tangent_preserves {n m : ℕ} {K : Subgroup (GLn n)} {Z : Mat n}
    (hZ : Z ∈ lieAlgebra K) {U : CM n m} {V : CM m n}
    (hK : ∀ g ∈ K, (g : Mat n) ∈ blockPreservers U V) :
    Z ∈ blockPreservers U V := by
  have hd : HasDerivAt (fun t : ℝ => exp (t • Z)) Z 0 := by
    have hh := hasDerivAt_exp_smul_const Z (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at hh
    exact hh
  exact deriv_mem_submodule _ (blockPreservers U V).closed_of_finiteDimensional hd
    (fun t => hK _ (expUnit_mem hZ t))

private theorem restrict_smul {n m : ℕ} (U : CM n m) (V : CM m n) (t : ℝ) (X : Mat n) :
    restrictBlock U V (t • X) = t • restrictBlock U V X := by
  simp only [restrictBlock, map_smul, Matrix.mul_smul, Matrix.smul_mul]

private theorem scalar_block_zero {m : ℕ} (c : ℂ)
    (h : ∀ t : ℝ, (exp ((t • c) • (1 : CM m m))).det = 1) :
    c • (1 : CM m m) = 0 := by
  cases m with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    have he (t : ℝ) : exp (t • c) ^ (m + 1) = 1 := by
      have ht := h t
      have hmap : algebraMap ℂ (CM (m + 1) (m + 1)) (exp (t • c)) =
          exp (algebraMap ℂ (CM (m + 1) (m + 1)) (t • c)) :=
        algebraMap_exp_comm (t • c)
      rw [← Algebra.algebraMap_eq_smul_one, ← hmap, Algebra.algebraMap_eq_smul_one,
        Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at ht
      exact ht
    have hd := (hasDerivAt_exp_smul_const c (0 : ℝ)).pow (m + 1)
    simp only [zero_smul, exp_zero, one_pow, one_mul] at hd
    have hh : HasDerivAt (fun _ : ℝ => (1 : ℂ)) _ 0 := hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (he t).symm)
    have hz := hh.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
    have hmc : ((↑(m + 1) : ℂ) * c) = 0 := by rwa [mul_one] at hz
    have hc : c = 0 := (mul_eq_zero.mp hmc).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
    simp [hc]

section

open Module LieAlgebra

section
variable {R L M : Type*} [Field R] [CharZero R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [FiniteDimensional R L] [FiniteDimensional R M]

private theorem lie_nilpotent_of_faithful
    (hf : Function.Injective (LieModule.toEnd R L M))
    (h : LieModule.IsNilpotent L M) : LieRing.IsNilpotent L := by
  letI : LieRing (End R M) := LieRing.ofAssociativeRing
  rw [LieAlgebra.isNilpotent_iff_forall (R := R)]
  let ρ := LieModule.toEnd R L M
  intro x
  have hn : IsNilpotent (ρ x) := (LieModule.isNilpotent_iff_forall' (R := R)).mp h x
  obtain ⟨m, hm⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := R) hn
  use m
  have hc : (LieAlgebra.ad R (End R M) (ρ x)).comp ρ.toLinearMap =
      ρ.toLinearMap.comp (LieAlgebra.ad R L x) := by
    apply LinearMap.ext
    intro z
    exact (ρ.map_lie x z).symm
  have hh := Module.End.commute_pow_left_of_commute hc (k := m)
  rw [hm, LinearMap.zero_comp] at hh
  ext z
  apply hf
  change ρ.toLinearMap (((LieAlgebra.ad R L x) ^ m) z) = ρ.toLinearMap 0
  rw [map_zero]
  exact DFunLike.congr_fun hh.symm z

private theorem trace_nondegenerate_of_faithful
    [LieAlgebra.IsSemisimple R L]
    (hf : Function.Injective (LieModule.toEnd R L M)) :
    (LieModule.traceForm R L M).Nondegenerate := by
  let B := LieModule.traceForm R L M
  let I : LieIdeal R L :=
    { LinearMap.ker B with
      lie_mem := by
        intro x y hy
        change B y = 0 at hy
        change B ⁅x, y⁆ = 0
        ext z
        change LieModule.traceForm R L M ⁅x, y⁆ z = 0
        rw [LieModule.traceForm_apply_lie_apply']
        exact neg_eq_zero.mpr (DFunLike.congr_fun hy ⁅x, z⁆) }
  have hi : LieModule.traceForm R I M = 0 := by
    ext x y
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) (y : L)
  let J := LieAlgebra.derivedSeries R I 1
  have hn : LieModule.IsNilpotent J M :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hi
  have hfJ : Function.Injective (LieModule.toEnd R J M) :=
    hf.comp (I.incl_injective.comp J.incl_injective)
  letI : LieRing.IsNilpotent J := lie_nilpotent_of_faithful hfJ hn
  obtain ⟨m, hm⟩ := IsSolvable.solvable R J
  have hI : IsSolvable I := by
    apply IsSolvable.mk (R := R) (k := m + 1)
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]
    exact (J.derivedSeries_eq_bot_iff m).mp hm
  letI : IsSolvable I := hI
  have hbot : I = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable I
  have hker : LinearMap.ker B = ⊥ := congrArg LieSubmodule.toSubmodule hbot
  have hleft := LinearMap.separatingLeft_iff_ker_eq_bot.mpr hker
  exact ⟨hleft, (LieModule.traceForm_flip R L M).symm ▸ hleft⟩
end

open Module

section
variable {R L M : Type*} [Field R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [FiniteDimensional R L] [FiniteDimensional R M]

private theorem casimir_exists
    (h : (LieModule.traceForm R L M).Nondegenerate) :
    ∃ C : End R M, (∀ x : L, Commute (LieModule.toEnd R L M x) C) ∧
      LinearMap.trace R M C = (finrank R L : R) ∧
      ∀ (P : Submodule R M), (∀ (x : L) (v : M), ⁅x, v⁆ ∈ P) →
        ∀ v : M, C v ∈ P := by
  classical
  letI : LieRing (End R M) := LieRing.ofAssociativeRing
  let ρ := LieModule.toEnd R L M
  let B := LieModule.traceForm R L M
  let b := Module.finBasis R L
  let d := B.dualBasis h b
  let C : End R M := ∑ i, ρ (b i) * ρ (d i)
  have hskew (x : L) (i j : Fin (finrank R L)) :
      d.repr ⁅x, d i⁆ j = -b.repr ⁅x, b j⁆ i := by
    have hflip (y : L) : b.repr y i = B (d i) y := by
      have hf : B.flip.dualBasis h.flip d = b := LinearMap.BilinForm.dualBasis_flip_dualBasis h b
      have hg := LinearMap.BilinForm.dualBasis_repr_apply h.flip d y i
      change (B.flip.dualBasis h.flip d).repr y i = B (d i) y at hg
      rwa [hf] at hg
    have he : d.repr ⁅x, d i⁆ j = B ⁅x, d i⁆ (b j) :=
      LinearMap.BilinForm.dualBasis_repr_apply h b _ _
    rw [he]
    change LieModule.traceForm R L M ⁅x, d i⁆ (b j) = _
    rw [LieModule.traceForm_apply_lie_apply']
    exact congrArg Neg.neg (hflip _).symm
  have hmul (x y z : End R M) : ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
    simp only [Ring.lie_def, sub_mul, mul_sub]
    noncomm_ring
  have hzero (x : L) : ⁅ρ x, C⁆ = 0 := by
    change ⁅ρ x, ∑ i, ρ (b i) * ρ (d i)⁆ = 0
    have he : ⁅ρ x, ∑ i, ρ (b i) * ρ (d i)⁆ =
        ∑ i, ⁅ρ x, ρ (b i) * ρ (d i)⁆ := by
      simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [he]
    have hbr (y : L) : ⁅ρ x, ρ y⁆ = ρ ⁅x, y⁆ := (ρ.map_lie x y).symm
    simp only [hmul, hbr, Finset.sum_add_distrib]
    have h₁ (i : Fin (finrank R L)) :
        ρ ⁅x, b i⁆ * ρ (d i) = ∑ j, b.repr ⁅x, b i⁆ j • (ρ (b j) * ρ (d i)) := by
      calc
        ρ ⁅x, b i⁆ * ρ (d i) = ρ (∑ j, b.repr ⁅x, b i⁆ j • b j) * ρ (d i) :=
          congrArg (fun y => ρ y * ρ (d i)) (b.sum_repr _).symm
        _ = _ := by
          change ρ.toLinearMap (∑ j, b.repr ⁅x, b i⁆ j • b j) * ρ (d i) = _
          rw [map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul, smul_mul_assoc]
          rfl
    have h₂ (i : Fin (finrank R L)) :
        ρ (b i) * ρ ⁅x, d i⁆ = ∑ j, -(b.repr ⁅x, b j⁆ i • (ρ (b i) * ρ (d j))) := by
      conv_lhs => rw [← d.sum_repr ⁅x, d i⁆]
      simp [Finset.mul_sum, mul_smul_comm, hskew x]
    simp_rw [h₁, h₂, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun i j => b.repr ⁅x, b i⁆ j • (ρ (b j) * ρ (d i))),
      add_neg_cancel]
  refine ⟨C, fun x => sub_eq_zero.mp (hzero x), ?_, ?_⟩
  · dsimp only [C]
    simp only [map_sum, Module.End.mul_eq_comp, ← LieModule.traceForm_apply_apply]
    change (∑ i, B (b i) (d i)) = _
    have he (i : Fin (finrank R L)) : B (b i) (d i) = 1 := by
      have hh := LinearMap.BilinForm.apply_dualBasis_left h b i i
      rw [if_pos rfl] at hh
      exact (LieModule.traceForm_comm R L M _ _).trans hh
    simp [he]
  · intro P hP v
    change (∑ i, ρ (b i) * ρ (d i)) v ∈ P
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => hP (b i) (ρ (d i) v)
end

open Module LieAlgebra

section
variable {R L : Type*} [Field R] [CharZero R] [LieRing L] [LieAlgebra R L]
  [FiniteDimensional R L] [LieAlgebra.IsSemisimple R L]

private theorem semisimple_ideal (I : LieIdeal R L) : LieAlgebra.IsSemisimple R I := by
  letI : LieAlgebra.IsKilling R L :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling R L).mp inferInstance
  letI : LieAlgebra.IsKilling R I := by
    constructor
    rw [eq_bot_iff]
    intro x hx
    have h : (x : L) ∈ I.killingCompl := by
      apply I.mem_killingCompl.mpr
      intro y hy
      have he := ((LieIdeal.mem_killingCompl (R := R) (L := I) (I := ⊤)).mp hx) ⟨y, hy⟩ (LieSubmodule.mem_top _)
      rw [I.killingForm_eq] at he
      exact he
    have hn := (I.isCompl_killingCompl).disjoint.le_bot
      (show (x : L) ∈ I ⊓ I.killingCompl from ⟨x.property, h⟩)
    exact (LieSubmodule.mem_bot (R := R) (L := I) _).mpr (Subtype.ext ((LieSubmodule.mem_bot (R := R) (L := L) _).mp hn))
  infer_instance
end

open Module

section
variable {R L M : Type*} [Field R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [FiniteDimensional R M]

private theorem split_trivial_of_casimir (N : LieSubmodule R L M)
    (hN : ∀ P : LieSubmodule R L M, P ≤ N → P = ⊥ ∨ P = N)
    (hact : ∀ (x : L) (v : M), ⁅x, v⁆ ∈ N)
    (C : End R M) (hC : ∀ x : L, Commute (LieModule.toEnd R L M x) C)
    (hrange : ∀ v, C v ∈ N) (htrace : LinearMap.trace R M C ≠ 0)
    (m : M) :
    ∃ m' : M, m - m' ∈ N ∧ ∀ x : L, ⁅x, m'⁆ = 0 := by
  let K : LieSubmodule R L M :=
    { (LinearMap.ker C) ⊓ N.toSubmodule with
      lie_mem := by
        intro x v hv
        have hker : C v = 0 := LinearMap.mem_ker.mp hv.1
        refine ⟨LinearMap.mem_ker.mpr ?_, hact x v⟩
        change C (LieModule.toEnd R L M x v) = 0
        change (C * LieModule.toEnd R L M x) v = 0
        rw [← DFunLike.congr_fun (hC x).eq v]
        change (LieModule.toEnd R L M x) (C v) = 0
        rw [hker, map_zero] }
  have hKN : K ≤ N := fun v hv => hv.2
  have hK : K = ⊥ := by
    rcases hN K hKN with h | h
    · exact h
    · exfalso
      have hzero : C.restrict (p := N.toSubmodule) (fun v _ => hrange v) = 0 := by
        ext v
        have hv : (v : M) ∈ K := h.symm ▸ v.property
        exact LinearMap.mem_ker.mp hv.1
      have he := C.trace_restrict_eq_of_forall_mem N.toSubmodule hrange
      rw [hzero, map_zero] at he
      exact htrace he.symm
  let C' : End R N := C.restrict (fun v _ => hrange v)
  have hCin : Function.Injective C' := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro n hn
    have hn' : (n : M) ∈ K :=
      ⟨LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hn)), n.property⟩
    rw [hK] at hn'
    exact Subtype.ext hn'
  have hCsurj : Function.Surjective C' :=
    LinearMap.surjective_of_injective hCin
  obtain ⟨n, hn⟩ := hCsurj ⟨C m, hrange m⟩
  have hcancel : C (m - n) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hn).symm
  refine ⟨m - n, ?_, fun x => ?_⟩
  · simpa using n.property
  have hz : ⁅x, m - (n : M)⁆ ∈ K := by
    refine ⟨LinearMap.mem_ker.mpr ?_, hact x _⟩
    change C (LieModule.toEnd R L M x (m - n)) = 0
    change (C * LieModule.toEnd R L M x) (m - n) = 0
    rw [← DFunLike.congr_fun (hC x).eq (m - n)]
    change (LieModule.toEnd R L M x) (C (m - n)) = 0
    rw [hcancel, map_zero]
  rwa [hK] at hz
end
section
variable {R L M : Type*} [Field R] [CharZero R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [FiniteDimensional R L] [FiniteDimensional R M] [LieAlgebra.IsSemisimple R L]

private theorem split_trivial_irreducible (N : LieSubmodule R L M)
    (hN : ∀ P : LieSubmodule R L M, P ≤ N → P = ⊥ ∨ P = N)
    (hact : ∀ (x : L) (v : M), ⁅x, v⁆ ∈ N) (m : M) :
    ∃ m' : M, m - m' ∈ N ∧ ∀ x : L, ⁅x, m'⁆ = 0 := by
  letI : LieRing (End R N) := LieRing.ofAssociativeRing
  letI : LieRing (End R M) := LieRing.ofAssociativeRing
  letI : LieAlgebra.IsKilling R L :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling R L).mp inferInstance
  let I := (LieModule.toEnd R L N).ker
  let J := I.killingCompl
  have hIJ : IsCompl I J := I.isCompl_killingCompl
  letI : LieAlgebra.IsSemisimple R I := semisimple_ideal I
  letI : LieAlgebra.IsSemisimple R J := semisimple_ideal J
  have hkill (a : I) (v : N) : ⁅(a : L), (v : M)⁆ = 0 := by
    have h := LieHom.mem_ker.mp a.property
    exact congrArg Subtype.val (DFunLike.congr_fun h v)
  have hI (a : I) (v : M) : ⁅(a : L), v⁆ = 0 := by
    have ha : a ∈ Submodule.span R {⁅x, y⁆ | (x : I) (y : I)} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq, perfect_of_semisimple]
      exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨x, y, rfl⟩ := hc
      change ⁅⁅(x : L), (y : L)⁆, v⁆ = 0
      rw [lie_lie, hkill x ⟨_, hact y v⟩, hkill y ⟨_, hact x v⟩, sub_self]
    | zero => simp
    | add x y _ _ hx hy => exact (add_lie (x : L) (y : L) v).trans (by rw [hx, hy, add_zero])
    | smul t x _ hx => exact (smul_lie t (x : L) v).trans (by rw [hx, smul_zero])
  have hdecomp (x : L) : ∃ (a : I) (b : J), (a : L) + (b : L) = x := by
    obtain ⟨a, ha, b, hb, hx⟩ := (LieSubmodule.mem_sup I J x).mp
      (hIJ.sup_eq_top ▸ LieSubmodule.mem_top x)
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hx⟩
  by_cases hJ : J = ⊥
  · refine ⟨m, by simp, ?_⟩
    intro x
    obtain ⟨a, b, rfl⟩ := hdecomp x
    have hb : (b : L) = 0 := by
      exact (LieSubmodule.mem_bot (R := R) (L := L) _).mp (hJ.le b.property)
    rw [hb, add_zero, hI]
  have hinj : Function.Injective (LieModule.toEnd R J N) := by
    apply (LieHom.ker_eq_bot (LieModule.toEnd R J N)).mp
    rw [eq_bot_iff]
    intro j hj
    have h : (j : L) ∈ I := LieHom.mem_ker.mpr (LieHom.mem_ker.mp hj)
    have hz := hIJ.disjoint.le_bot (show (j : L) ∈ I ⊓ J from ⟨h, j.property⟩)
    exact (LieSubmodule.mem_bot (R := R) (L := J) _).mpr (Subtype.ext ((LieSubmodule.mem_bot (R := R) (L := L) _).mp hz))
  have htr := trace_nondegenerate_of_faithful hinj
  have ht : LieModule.traceForm R J N = (LieModule.traceForm R L M).restrict J :=
    N.traceForm_eq_of_le_idealizer J (fun x _ => hact x)
  have ht' : LieModule.traceForm R J N = LieModule.traceForm R J M := ht
  rw [ht'] at htr
  obtain ⟨C, hC, htrace, hrange⟩ := casimir_exists htr
  have hC' (x : L) : Commute (LieModule.toEnd R L M x) C := by
    obtain ⟨a, b, rfl⟩ := hdecomp x
    rw [map_add]
    have ha : LieModule.toEnd R L M (a : L) = 0 := LinearMap.ext (hI a)
    rw [ha, zero_add]
    exact hC b
  have hne : LinearMap.trace R M C ≠ 0 := by
    rw [htrace, Nat.cast_ne_zero]
    intro hz
    apply hJ
    apply LieSubmodule.toSubmodule_injective
    exact Submodule.finrank_eq_zero.mp hz
  exact split_trivial_of_casimir N hN hact C hC' (hrange N.toSubmodule (fun x v => hact x v)) hne m
end

universe weylU

section
variable {R L : Type*} [Field R] [CharZero R] [LieRing L] [LieAlgebra R L]
  [FiniteDimensional R L] [LieAlgebra.IsSemisimple R L]

private theorem lift_fixed_of_atom {M : Type weylU}
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [FiniteDimensional R M] (A : LieSubmodule R L M) (hA : IsAtom A)
    (m : M) (hm : ∀ x : L, ⁅x, m⁆ ∈ A) :
    ∃ m' : M, m - m' ∈ A ∧ ∀ x : L, ⁅x, m'⁆ = 0 := by
  let q := LieSubmodule.Quotient.mk' A
  let P := (LieModule.maxTrivSubmodule R L (M ⧸ A)).comap q
  let B := A.comap P.incl
  have hmP : m ∈ P := by
    change q m ∈ LieModule.maxTrivSubmodule R L (M ⧸ A)
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    rw [← q.map_lie]
    exact (LieSubmodule.Quotient.mk_eq_zero A).mpr (hm x)
  have hAP : A ≤ P := by
    intro a ha
    change q a ∈ LieModule.maxTrivSubmodule R L (M ⧸ A)
    have hz : q a = 0 := (LieSubmodule.Quotient.mk_eq_zero A).mpr ha
    rw [hz]
    exact LieSubmodule.zero_mem _
  have hB (D : LieSubmodule R L P) (hD : D ≤ B) : D = ⊥ ∨ D = B := by
    have hmap : B.map P.incl = A := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hx
        exact ⟨⟨x, hAP hx⟩, hx, rfl⟩
    have hin := LieSubmodule.map_injective_of_injective (f := P.incl) Subtype.val_injective
    have hDA : D.map P.incl ≤ A := by
      rintro _ ⟨x, hx, rfl⟩
      exact hD hx
    by_cases he : D.map P.incl = A
    · exact Or.inr (hin (he.trans hmap.symm))
    · have h := hA.2 _ (lt_of_le_of_ne hDA he)
      exact Or.inl (hin (h.trans LieSubmodule.map_bot.symm))
  have hact (x : L) (v : P) : ⁅x, v⁆ ∈ B := by
    change ⁅x, (v : M)⁆ ∈ A
    apply (LieSubmodule.Quotient.mk_eq_zero A).mp
    rw [q.map_lie]
    exact (LieModule.mem_maxTrivSubmodule R L (M ⧸ A) (q v)).mp v.property x
  obtain ⟨v, hv, hfix⟩ := split_trivial_irreducible B hB hact ⟨m, hmP⟩
  exact ⟨v, hv, fun x => congrArg Subtype.val (hfix x)⟩

private theorem lift_fixed (d : ℕ) (M : Type weylU)
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [FiniteDimensional R M] (hd : finrank R M = d)
    (N : LieSubmodule R L M) (m : M) (hm : ∀ x : L, ⁅x, m⁆ ∈ N) :
    ∃ m' : M, m - m' ∈ N ∧ ∀ x : L, ⁅x, m'⁆ = 0 := by
  induction d using Nat.strong_induction_on generalizing M with
  | h d ih =>
    rcases eq_bot_or_exists_atom_le N with hN | ⟨A, hA, hAN⟩
    · exact ⟨m, by simp, fun x => (LieSubmodule.mem_bot _).mp (hN ▸ hm x)⟩
    let q := LieSubmodule.Quotient.mk' A
    have hd' : finrank R (M ⧸ A) < d := by
      have hsum := A.toSubmodule.finrank_quotient_add_finrank
      have hpos : 0 < finrank R A :=
        Nat.pos_of_ne_zero (by
          intro hz
          apply hA.ne_bot
          exact LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp hz))
      change finrank R (M ⧸ A) + finrank R A = finrank R M at hsum
      omega
    have hmq (x : L) : ⁅x, q m⁆ ∈ N.map q := ⟨⁅x, m⁆, hm x, q.map_lie x m⟩
    obtain ⟨v, hv, hfix⟩ := ih _ hd' (M ⧸ A) rfl (N.map q) (q m) hmq
    obtain ⟨w, rfl⟩ := LieSubmodule.Quotient.surjective_mk' A v
    have hw (x : L) : ⁅x, w⁆ ∈ A := by
      apply (LieSubmodule.Quotient.mk_eq_zero A).mp
      exact (q.map_lie x w).trans (hfix x)
    obtain ⟨w', hw', hfix'⟩ := lift_fixed_of_atom A hA w hw
    refine ⟨w', ?_, hfix'⟩
    obtain ⟨a, ha, he⟩ := hv
    change q a = q m - q w at he
    have hkey : (m - w) - a ∈ A := by
      apply (LieSubmodule.Quotient.mk_eq_zero A).mp
      change q ((m - w) - a) = 0
      rw [map_sub, map_sub, he, sub_self]
    have he' : m - w' = ((m - w) - a) + a + (w - w') := by abel
    rw [he']
    exact N.add_mem (N.add_mem (hAN hkey) ha) (hAN hw')
end

section
variable {R L M : Type*} [Field R] [CharZero R] [LieRing L] [LieAlgebra R L]
  [FiniteDimensional R L] [LieAlgebra.IsSemisimple R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [FiniteDimensional R M]

private theorem invariant_projection (W : LieSubmodule R L M) :
    ∃ f : M →ₗ⁅R,L⁆ W, ∀ w : W, f w = w := by
  let N : LieSubmodule R L (M →ₗ[R] W) :=
    { carrier := {f | ∀ w : W, f w = 0}
      add_mem' := by intro f g hf hg w; simp [hf w, hg w]
      zero_mem' := by simp
      smul_mem' := by intro a f hf w; simp [hf w]
      lie_mem := by
        intro x f hf w
        rw [LieHom.lie_apply, hf w, lie_zero]
        change 0 - f (↑(⁅x, w⁆ : W) : M) = 0
        rw [hf _, sub_zero] }
  obtain ⟨p₀, hp⟩ := W.toSubmodule.subtype.exists_leftInverse_of_injective
    W.toSubmodule.ker_subtype
  let p : M →ₗ[R] W := p₀
  have hp' (w : W) : p w = w := DFunLike.congr_fun hp w
  have hact (x : L) : ⁅x, p⁆ ∈ N := by
    intro w
    rw [LieHom.lie_apply, hp' w]
    change ⁅x, w⁆ - p (↑(⁅x, w⁆ : W) : M) = 0
    rw [hp', sub_self]
  obtain ⟨f, hf, hfix⟩ := lift_fixed _ (M →ₗ[R] W) rfl N p hact
  refine ⟨{ f with map_lie' := ?_ }, ?_⟩
  · intro x m
    have he := DFunLike.congr_fun (hfix x) m
    rw [LieHom.lie_apply, LinearMap.zero_apply] at he
    exact (sub_eq_zero.mp he).symm
  · intro w
    have he : p w - f w = 0 := hf w
    exact (sub_eq_zero.mp he).symm.trans (hp' w)

private theorem invariant_complement (W : LieSubmodule R L M) :
    ∃ W' : LieSubmodule R L M, IsCompl W W' := by
  obtain ⟨f, hf⟩ := invariant_projection W
  refine ⟨f.ker, ?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro v hv
    have hz := LieModuleHom.mem_ker.mp hv.2
    have he := hf ⟨v, hv.1⟩
    rw [hz] at he
    exact (LieSubmodule.mem_bot _).mpr (congrArg Subtype.val he.symm)
  · rw [codisjoint_iff_le_sup]
    intro v _
    apply (LieSubmodule.mem_sup _ _ v).2
    refine ⟨f v, (f v).property, v - (f v : M), LieModuleHom.mem_ker.mpr ?_, ?_⟩
    · rw [map_sub, hf, sub_self]
    · abel
end

open Module LieAlgebra
open scoped TensorProduct

private theorem complexification_semisimple (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] :
    LieAlgebra.IsSemisimple ℂ (ℂ ⊗[ℝ] L) := by
  classical
  letI : LieRing ℂ := LieRing.ofAssociativeRing
  letI : LieAlgebra.IsKilling ℝ L :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling ℝ L).mp inferInstance
  set B := killingForm ℝ L
  have hB : B.Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate ℝ L
  let b := Module.finBasis ℝ L
  let d := B.dualBasis hB b
  let bC := b.baseChange ℂ
  have hkill : killingForm ℂ (ℂ ⊗[ℝ] L) = B.baseChange ℂ :=
    LieModule.traceForm_baseChange ℝ L L ℂ
  have hker : LinearMap.ker (killingForm ℂ (ℂ ⊗[ℝ] L)) = ⊥ := by
    apply LinearMap.separatingLeft_iff_ker_eq_bot.mp
    intro v hv
    apply bC.repr.injective
    ext i
    have hz := hv (1 ⊗ₜ[ℝ] d i)
    rw [hkill] at hz
    have hp (j : Fin (finrank ℝ L)) :
        B.baseChange ℂ (bC j) (1 ⊗ₜ[ℝ] d i) = if j = i then 1 else 0 := by
      change B.baseChange ℂ (b.baseChange ℂ j) (1 ⊗ₜ[ℝ] d i) = _
      rw [Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul]
      have h := LinearMap.BilinForm.apply_dualBasis_left hB b i j
      have hcomm : B (b j) (d i) = B (d i) (b j) :=
        LieModule.traceForm_comm ℝ L L _ _
      rw [hcomm, h]
      split <;> simp_all
    conv at hz => lhs; arg 1; rw [← bC.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hp,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at hz
    simpa using hz
  letI : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L) :=
    ⟨LieSubmodule.toSubmodule_injective (by
      change (LieIdeal.killingCompl ℂ (ℂ ⊗[ℝ] L) ⊤).toLieSubalgebra.toSubmodule = ⊥
      rw [LieIdeal.coe_killingCompl_top, hker])⟩
  infer_instance


open Module

private theorem schur_endomorphism {F V ι : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (A : ι → End F V)
    (hirr : ∀ P : Submodule F V, (∀ i v, v ∈ P → A i v ∈ P) → P = ⊥ ∨ P = ⊤)
    (D : End F V) (hD : ∀ i, Commute (A i) D) :
    ∃ c : F, D = c • 1 := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨c, hc⟩ := D.exists_eigenvalue
    have hinv (i : ι) (v : V) (hv : v ∈ D.eigenspace c) :
        A i v ∈ D.eigenspace c := by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have he : A i (D v) = D (A i v) := DFunLike.congr_fun (hD i).eq v
      rw [← he, hv, map_smul]
    rcases hirr _ hinv with hb | ht
    · exact False.elim (hc hb)
    · refine ⟨c, ?_⟩
      ext v
      have hv : v ∈ D.eigenspace c := by simp [ht]
      exact Module.End.mem_eigenspace_iff.mp hv


private theorem atom_span_top {R L M : Type*} [Field R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [FiniteDimensional R M]
    (h : ∀ W : LieSubmodule R L M, ∃ W' : LieSubmodule R L M, IsCompl W W') :
    sSup {W : LieSubmodule R L M | IsAtom W} = ⊤ := by
  let S := sSup {W : LieSubmodule R L M | IsAtom W}
  obtain ⟨T, hT⟩ := h S
  suffices T = ⊥ by simpa [this] using hT.sup_eq_top
  rcases eq_bot_or_exists_atom_le T with ht | ⟨A, hA, hAT⟩
  · exact ht
  · exact False.elim (hA.ne_bot (eq_bot_iff.mpr (le_trans
      (le_inf (le_sSup hA) hAT) hT.disjoint.le_bot)))
section
open Module LieAlgebra
open scoped TensorProduct

private instance complexEndLieRing (n : ℕ) : LieRing (End ℂ (Fin n → ℂ)) :=
  LieRing.ofAssociativeRing

private def complex_representation {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) :
    ℂ ⊗[ℝ] k →ₗ⁅ℂ⁆ End ℂ (Fin n → ℂ) := by
  letI : LieRing (CM n n) := LieRing.ofAssociativeRing
  let f : k →ₗ[ℝ] CM n n := (complexMat n).toLinearMap.comp k.toSubmodule.subtype
  let g : ℂ ⊗[ℝ] k →ₗ⁅ℂ⁆ CM n n :=
    { f.liftBaseChange ℂ with
      map_lie' := by
        intro x y
        change f.liftBaseChange ℂ ⁅x, y⁆ = ⁅f.liftBaseChange ℂ x, f.liftBaseChange ℂ y⁆
        have hp (x y : k) : f ⁅x, y⁆ = ⁅f x, f y⁆ := by
          change complexMat n ((x : Mat n) * y - y * x) =
            complexMat n x * complexMat n y - complexMat n y * complexMat n x
          simp only [map_sub, map_mul]
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a x =>
          induction y using TensorProduct.induction_on with
          | zero =>
            have he : ⁅a ⊗ₜ[ℝ] x, (0 : ℂ ⊗[ℝ] k)⁆ = 0 := by
              simpa only [TensorProduct.zero_tmul, mul_zero] using
                (LieAlgebra.ExtendScalars.bracket_tmul ℝ ℂ k k a (0 : ℂ) x (0 : k))
            simp only [he, map_zero, lie_zero]
          | tmul b y =>
            rw [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.liftBaseChange_tmul,
              LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, smul_lie, lie_smul,
              smul_smul, hp]
          | add y z hy hz => simp only [LieRing.lie_add, map_add, hy, hz]
        | add x z hx hz => simp only [add_lie, map_add, hx, hz] }
  exact Matrix.toLinAlgEquiv'.toAlgHom.toLieHom.comp g

private theorem complex_representation_real {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) (x : k) :
    complex_representation k (1 ⊗ₜ[ℝ] x) = Matrix.toLin' (complexMat n x) := by
  change Matrix.toLin' ((1 : ℂ) • complexMat n x) = _
  rw [one_smul]

private structure RepresentationBlock {n : ℕ} (k : LieSubalgebra ℝ (Mat n)) where
  size : ℕ
  inclusion : CM n size
  projection : CM size n
  leftInverse : projection * inclusion = 1
  invariant : ∀ X ∈ k, X ∈ blockPreservers inclusion projection
  scalarCommutes : ∀ D : CM size size,
    (∀ X ∈ k, Commute D (restrictBlock inclusion projection X)) → ∃ c : ℂ, D = c • 1

private theorem representation_blocks {n : ℕ} (k : LieSubalgebra ℝ (Mat n))
    [LieAlgebra.IsSemisimple ℝ k] :
    (⨆ B : RepresentationBlock k, LinearMap.range (Matrix.toLin' B.inclusion)) = ⊤ := by
  classical
  let L := ℂ ⊗[ℝ] k
  let M := Fin n → ℂ
  let ρ : L →ₗ⁅ℂ⁆ End ℂ M := complex_representation k
  letI : LieRingModule L M := LieRingModule.compLieHom M ρ
  letI : LieModule ℂ L M := LieModule.compLieHom M ρ
  letI : LieAlgebra.IsSemisimple ℂ L := complexification_semisimple k
  have hact (a : L) (v : M) : ⁅a, v⁆ = ρ a v := rfl
  have hreal (x : k) : ρ (1 ⊗ₜ[ℝ] x) = Matrix.toLin' (complexMat n x) :=
    complex_representation_real k x
  have hspan : sSup {W : LieSubmodule ℂ L M | IsAtom W} = ⊤ :=
    atom_span_top invariant_complement
  let S := ⨆ B : RepresentationBlock k, LinearMap.range (Matrix.toLin' B.inclusion)
  suffices h : ∀ W : LieSubmodule ℂ L M, IsAtom W → W.toSubmodule ≤ S by
    have hs := congrArg LieSubmodule.toSubmodule hspan
    rw [LieSubmodule.sSup_toSubmodule_eq_iSup, LieSubmodule.top_toSubmodule] at hs
    exact top_unique (hs ▸ iSup_le fun W => iSup_le fun hW => h W hW)
  intro W hW
  let m := finrank ℂ W
  let e : (Fin m → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let u : (Fin m → ℂ) →ₗ[ℂ] M := W.toSubmodule.subtype.comp e.toLinearMap
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  have hur : LinearMap.range u = W.toSubmodule := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact (e w).property
    · intro hv
      exact ⟨e.symm ⟨v, hv⟩, by simp [u]⟩
  obtain ⟨p, hp⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  have hpu (v : Fin m → ℂ) : p (u v) = v := DFunLike.congr_fun hp v
  let U := LinearMap.toMatrix' u
  let V := LinearMap.toMatrix' p
  have hUV : V * U = 1 := by
    rw [← LinearMap.toMatrix'_comp, hp, LinearMap.toMatrix'_id]
  let T (x : k) : End ℂ (Fin m → ℂ) := (p.comp ((ρ (1 ⊗ₜ[ℝ] x)).comp u))
  have hT (x : k) : Matrix.toLin' (restrictBlock U V x) = T x := by
    simp only [restrictBlock, Matrix.toLin'_mul, U, V, Matrix.toLin'_toMatrix', T, hreal]
    rfl
  have hinn (x : k) (v : Fin m → ℂ) : ρ (1 ⊗ₜ[ℝ] x) (u v) = u (T x v) := by
    have hm : ρ (1 ⊗ₜ[ℝ] x) (u v) ∈ W := by
      rw [← hact]
      exact W.lie_mem (e v).property
    obtain ⟨w, hw⟩ : ρ (1 ⊗ₜ[ℝ] x) (u v) ∈ LinearMap.range u := hur.symm ▸ hm
    change ρ (1 ⊗ₜ[ℝ] x) (u v) = u (p (ρ (1 ⊗ₜ[ℝ] x) (u v)))
    rw [← hw, hpu]
  have hinv (X : Mat n) (hX : X ∈ k) : X ∈ blockPreservers U V := by
    change complexMat n X * U = U * restrictBlock U V X
    have hT' : Matrix.toLin' (restrictBlock U V X) = T ⟨X, hX⟩ := hT ⟨X, hX⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, hT', ← hreal ⟨X, hX⟩]
    simp only [U, Matrix.toLin'_toMatrix']
    exact LinearMap.ext (hinn ⟨X, hX⟩)
  have hirr (P : Submodule ℂ (Fin m → ℂ))
      (hP : ∀ (x : k) v, v ∈ P → T x v ∈ P) : P = ⊥ ∨ P = ⊤ := by
    let Q : LieSubmodule ℂ L M :=
      { P.map u with
        lie_mem := by
          intro a v hv
          rw [hact]
          induction a using TensorProduct.induction_on with
          | zero =>
            change (ρ 0) v ∈ P.map u
            rw [map_zero, LinearMap.zero_apply]
            exact (P.map u).zero_mem
          | tmul c x =>
            have he : c ⊗ₜ[ℝ] x = c • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [he, map_smul, LinearMap.smul_apply]
            apply (P.map u).smul_mem
            obtain ⟨w, hw, rfl⟩ := hv
            exact ⟨T x w, hP x w hw, (hinn x w).symm⟩
          | add x y hx hy =>
            rw [map_add, LinearMap.add_apply]
            exact (P.map u).add_mem hx hy }
    have hQ : Q ≤ W := by
      intro z hz
      have hz' : z ∈ LinearMap.range u := by
        obtain ⟨v, _, rfl⟩ := hz
        exact LinearMap.mem_range_self u v
      change z ∈ W.toSubmodule
      rwa [← hur]
    by_cases he : Q = W
    · right
      apply (Submodule.map_injective_of_injective hu)
      change Q.toSubmodule = (⊤ : Submodule ℂ _).map u
      rw [he, Submodule.map_top, hur]
    · left
      have hb : Q = ⊥ := hW.2 _ (lt_of_le_of_ne hQ he)
      apply (Submodule.map_injective_of_injective hu)
      change Q.toSubmodule = (⊥ : Submodule ℂ _).map u
      rw [hb, Submodule.map_bot]
      rfl
  have hscalar (D : CM m m)
      (hD : ∀ X ∈ k, Commute D (restrictBlock U V X)) : ∃ c : ℂ, D = c • 1 := by
    obtain ⟨c, hc⟩ := schur_endomorphism T hirr (Matrix.toLin' D) (by
      intro x
      rw [← hT x]
      have hd := (hD x x.property).symm
      change (Matrix.toLin' (restrictBlock U V x)).comp (Matrix.toLin' D) =
        (Matrix.toLin' D).comp (Matrix.toLin' (restrictBlock U V x))
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hd.eq])
    refine ⟨c, Matrix.toLin'.injective ?_⟩
    rw [map_smul, Matrix.toLin'_one]
    exact hc
  let B : RepresentationBlock k := ⟨m, U, V, hUV, hinv, hscalar⟩
  have hB : LinearMap.range (Matrix.toLin' B.inclusion) = W.toSubmodule := by
    change LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' u)) = _
    rw [Matrix.toLin'_toMatrix', hur]
  exact hB ▸ le_iSup (fun B : RepresentationBlock k => LinearMap.range (Matrix.toLin' B.inclusion)) B
end

end

private theorem central_tangent_zero {n : ℕ} (k : LieSubalgebra ℝ (Mat n))
    [LieAlgebra.IsSemisimple ℝ k] {Z : Mat n}
    (hZ : Z ∈ lieAlgebra (generated k).topologicalClosure)
    (hc : ∀ X ∈ k, ⁅Z, X⁆ = 0) : Z = 0 := by
  have hz (B : RepresentationBlock k) : complexMat n Z * B.inclusion = 0 := by
    let U := B.inclusion
    let V := B.projection
    have hVU : V * U = 1 := B.leftInverse
    have hi : ∀ X ∈ k, X ∈ blockPreservers U V := B.invariant
    have hK := generated_in_blockGroup k hVU hi
    have hzP : Z ∈ blockPreservers U V :=
      exp_tangent_preserves hZ (fun _ hg => (hK hg).1.1)
    obtain ⟨c, hscalar⟩ := B.scalarCommutes (restrictBlock U V Z) (by
      intro X hX
      change restrictBlock U V Z * restrictBlock U V X =
        restrictBlock U V X * restrictBlock U V Z
      rw [← restrict_mul _ _ (hi _ hX), ← restrict_mul _ _ hzP]
      have he : Z * X = X * Z := sub_eq_zero.mp (hc X hX)
      rw [he])
    have hdet (t : ℝ) : (exp ((t • c) • (1 : CM B.size B.size))).det = 1 := by
      have hh := (hK (expUnit_mem hZ t)).1.2
      change (restrictBlock U V (exp (t • Z))).det = 1 at hh
      rw [(restrict_exp hVU ((blockPreservers U V).smul_mem t hzP)).2,
        restrict_smul, hscalar, ← smul_assoc] at hh
      exact hh
    have hzero := scalar_block_zero c hdet
    have he : complexMat n Z * U = U * restrictBlock U V Z := hzP
    rw [hscalar, hzero, Matrix.mul_zero] at he
    exact he
  have hker : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.ker (Matrix.toLin' (complexMat n Z)) := by
    rw [← representation_blocks k]
    apply iSup_le
    intro B v hv
    obtain ⟨w, rfl⟩ := hv
    apply LinearMap.mem_ker.mpr
    rw [← Matrix.toLin'_mul_apply, hz, map_zero, LinearMap.zero_apply]
  apply complexMat_injective n
  apply Matrix.toLin'.injective
  simpa only [map_zero] using LinearMap.ker_eq_top.mp (top_le_iff.mp hker)

theorem OMA.solution : type_of% @OMA.S_mo_422122.main := by
  intro n k hk
  letI := hk
  refine ⟨(generated k).topologicalClosure, ?_, (generated k).isClosed_topologicalClosure,
    Set.Subset.antisymm ?_ (generated_lower k)⟩
  · exact (connected_generated k).closure
  · intro X hX
    obtain ⟨Y, hY, hc⟩ := normalizer_inner k (tangent_normalizes k hX)
    have hXY : Commute X Y := by
      have hz := hc Y hY
      rw [sub_lie, lie_self, sub_zero] at hz
      exact sub_eq_zero.mp hz
    have hz := central_tangent_zero k (sub_tangent_of_commute hX (generated_lower k hY) hXY) hc
    rwa [sub_eq_zero.mp hz]
