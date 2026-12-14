import OMAStatements.S_mo_249816

open scoped TensorProduct OMA.S_mo_249816

noncomputable section

namespace OMA.S_mo_249816

section
variable {V : Type*} [LieRing V] [LieAlgebra F V]

local instance : IsScalarTower O F V := IsScalarTower.restrictScalars O F V

private def scalarMultiplication (S : LieSubalgebra O V) : F →ₗ[F] S →ₗ[O] V where
  toFun a :=
    { toFun := fun x => a • (x : V)
      map_add' := fun x y => smul_add a (x : V) (y : V)
      map_smul' := fun r x => by
        change a • (algebraMap O F r • (x : V)) = algebraMap O F r • (a • (x : V))
        rw [smul_smul, smul_smul, mul_comm] }
  map_add' a b := LinearMap.ext fun x => add_smul a b (x : V)
  map_smul' a b := LinearMap.ext fun x => mul_smul a b (x : V)

private def evalLinear (S : LieSubalgebra O V) : F ⊗[O] S →ₗ[F] V :=
  TensorProduct.AlgebraTensorModule.lift (scalarMultiplication S)

@[simp] private theorem evalLinear_tmul (S : LieSubalgebra O V) (a : F) (x : S) :
    evalLinear S (a ⊗ₜ[O] x) = a • (x : V) := rfl

private def evalLie (S : LieSubalgebra O V) : F ⊗[O] S →ₗ⁅F⁆ V where
  toLinearMap := evalLinear S
  map_lie' {u v} := by
    change evalLinear S ⁅u, v⁆ = ⁅evalLinear S u, evalLinear S v⁆
    have zeroLeft (v : F ⊗[O] S) : ⁅(0 : F ⊗[O] S), v⁆ = 0 :=
      @zero_lie (F ⊗[O] S) (F ⊗[O] S) _ _ lieRingSelfModule v
    have zeroRight (u : F ⊗[O] S) : ⁅u, (0 : F ⊗[O] S)⁆ = 0 :=
      @lie_zero (F ⊗[O] S) (F ⊗[O] S) _ _ lieRingSelfModule u
    have addLeft (u w v : F ⊗[O] S) : ⁅u + w, v⁆ = ⁅u, v⁆ + ⁅w, v⁆ :=
      @add_lie (F ⊗[O] S) (F ⊗[O] S) _ _ lieRingSelfModule u w v
    have addRight (u v w : F ⊗[O] S) : ⁅u, v + w⁆ = ⁅u, v⁆ + ⁅u, w⁆ :=
      @lie_add (F ⊗[O] S) (F ⊗[O] S) _ _ lieRingSelfModule u v w
    induction u using TensorProduct.induction_on with
    | zero => simp only [zeroLeft, map_zero, zero_lie]
    | tmul a x =>
        induction v using TensorProduct.induction_on with
        | zero => simp only [zeroRight, map_zero, lie_zero]
        | tmul b y =>
            simp [LieAlgebra.ExtendScalars.bracket_tmul, smul_lie, lie_smul, smul_smul, mul_comm]
        | add v w hv hw => simp only [addRight, map_add, hv, hw, lie_add]
    | add u w hu hw => simp only [addLeft, map_add, hu, hw, add_lie]

private theorem evalLie_tmul (S : LieSubalgebra O V) (a : F) (x : S) :
    evalLie S (a ⊗ₜ[O] x) = a • (x : V) := rfl

private theorem scalar_range (S : LieSubalgebra O V) :
    (evalLie S).range.toSubmodule = Submodule.span F (S : Set V) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨z, hz⟩ := (evalLie S).mem_range v |>.mp hv
    clear hv
    subst v
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
        rw [evalLie_tmul]
        exact Submodule.smul_mem _ a (Submodule.subset_span x.property)
    | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  · refine Submodule.span_le.mpr fun x hx => ?_
    exact ((evalLie S).mem_range x).mpr ⟨1 ⊗ₜ[O] ⟨x, hx⟩, by rw [evalLie_tmul, one_smul]⟩

private theorem range_eq_fieldSpan (S : LieSubalgebra O V) :
    (evalLie S).range = fieldSpan S := by
  apply le_antisymm
  · change (evalLie S).range.toSubmodule ≤ (fieldSpan S).toSubmodule
    rw [scalar_range]
    exact Submodule.span_le.mpr fun _ hx => LieSubalgebra.subset_lieSpan hx
  · exact LieSubalgebra.lieSpan_le.mpr fun x hx =>
      ((evalLie S).mem_range x).mpr ⟨1 ⊗ₜ[O] ⟨x, hx⟩, by rw [evalLie_tmul, one_smul]⟩

private def restrict (T : LieSubalgebra F V) : LieSubalgebra O V where
  toSubmodule := T.toSubmodule.restrictScalars O
  lie_mem' := T.lie_mem

private theorem le_restrict_fieldSpan (S : LieSubalgebra O V) : S ≤ restrict (fieldSpan S) :=
  fun _ hx => LieSubalgebra.subset_lieSpan hx

private theorem fieldSpan_solvable (S : LieSubalgebra O V) :
    LieAlgebra.IsSolvable (fieldSpan S) ↔ LieAlgebra.IsSolvable S := by
  constructor
  · intro h
    have : LieAlgebra.IsSolvable (restrict (fieldSpan S)) := h
    exact (LieSubalgebra.inclusion_injective (le_restrict_fieldSpan S)).lieAlgebra_isSolvable
  · intro h
    have : LieAlgebra.IsSolvable S := h
    rw [← range_eq_fieldSpan]
    infer_instance

private theorem maximal_iff_field_extensions (S : LieSubalgebra O V) :
    Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S ↔
      LieAlgebra.IsSolvable S ∧
        ∀ T : LieSubalgebra F V, LieAlgebra.IsSolvable T →
          (S : Set V) ⊆ T → (T : Set V) ⊆ S := by
  constructor
  · intro h
    exact ⟨h.1, fun T hT hST => h.2 (show LieAlgebra.IsSolvable (restrict T) from hT) hST⟩
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun T hT hST x hx => ?_⟩
    exact h (fieldSpan T) ((fieldSpan_solvable T).mpr hT)
      (fun _ hy => LieSubalgebra.subset_lieSpan (hST hy))
      (LieSubalgebra.subset_lieSpan hx)

private theorem uniformizer_ne_zero : algebraMap O F PowerSeries.X ≠ 0 :=
  fun h => PowerSeries.X_ne_zero ((IsFractionRing.injective O F) (h.trans (map_zero _).symm))

private theorem uniformizer_mem_jacobson : (PowerSeries.X : O) ∈ Ideal.jacobson (⊥ : Ideal O) := by
  rw [Ideal.mem_jacobson_bot]
  intro y
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

private theorem maximal_finite (S : LieSubalgebra O V) [Module.Finite O S] :
    Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S ↔ Subsingleton V := by
  constructor
  · intro hmax
    have hspan : restrict (fieldSpan S) ≤ S :=
      hmax.2 (show LieAlgebra.IsSolvable (restrict (fieldSpan S)) from
        (fieldSpan_solvable S).mpr hmax.1) (le_restrict_fieldSpan S)
    have htop : (⊤ : Submodule O S) ≤ Ideal.span {(PowerSeries.X : O)} • ⊤ := by
      intro x _
      let a : F := algebraMap O F PowerSeries.X
      have hy : a⁻¹ • (x : V) ∈ S :=
        hspan ((fieldSpan S).smul_mem a⁻¹ (LieSubalgebra.subset_lieSpan x.property))
      let y : S := ⟨a⁻¹ • (x : V), hy⟩
      have heq : (PowerSeries.X : O) • y = x := by
        apply Subtype.ext
        change a • (a⁻¹ • (x : V)) = (x : V)
        rw [smul_smul, mul_inv_cancel₀ uniformizer_ne_zero, one_smul]
      rw [← heq]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
    have hbot : (⊤ : Submodule O S) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top htop
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr uniformizer_mem_jacobson))
    have hS : S = ⊥ := by
      refine le_antisymm (fun x hx => (LieSubalgebra.mem_bot x).mpr ?_) bot_le
      have hz : (⟨x, hx⟩ : S) ∈ (⊥ : Submodule O S) := hbot ▸ Submodule.mem_top
      exact congrArg Subtype.val ((Submodule.mem_bot O).mp hz)
    have hz (x : V) : x = 0 := by
      let T : LieSubalgebra F V := LieSubalgebra.lieSpan F V {x}
      have : IsLieAbelian T := (LieSubalgebra.isLieAbelian_lieSpan_iff).mpr (by
        simp)
      have hle : restrict T ≤ S := hmax.2 (show LieAlgebra.IsSolvable (restrict T) from
        (inferInstance : LieAlgebra.IsSolvable T)) (hS ▸ bot_le)
      exact (LieSubalgebra.mem_bot x).mp (hS ▸ hle (LieSubalgebra.subset_lieSpan (Set.mem_singleton x)))
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro h
    have : Subsingleton V := h
    have : IsLieAbelian S := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    refine ⟨inferInstance, fun _ _ _ x _ => ?_⟩
    rw [Subsingleton.elim x 0]
    exact S.zero_mem

end

private theorem full_span_of_uniformizer (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (I : LieSubalgebra O (Loop 𝔤))
    (hI : ∀ x : 𝔤, (algebraMap O F PowerSeries.X ⊗ₜ[ℂ] x : Loop 𝔤) ∈ I) :
    fieldSpan I = ⊤ := by
  refine eq_top_iff.mpr fun z hz => ?_
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact (fieldSpan I).zero_mem
  | tmul a x =>
      have ht := LieSubalgebra.subset_lieSpan (R := F) (hI x)
      let t : F := algebraMap O F PowerSeries.X
      have hm := (fieldSpan I).smul_mem (a * t⁻¹) ht
      rw [TensorProduct.smul_tmul', smul_eq_mul] at hm
      change ((a * t⁻¹) * t) ⊗ₜ[ℂ] x ∈ fieldSpan I at hm
      rw [mul_assoc, inv_mul_cancel₀ uniformizer_ne_zero, mul_one] at hm
      exact hm
  | add x y hx hy => exact (fieldSpan I).add_mem hx hy

end OMA.S_mo_249816

open OMA.S_mo_249816

theorem OMA.solution : type_of% @OMA.S_mo_249816.main := by
  intro 𝔤 _ _
  refine ⟨?_, ?_⟩
  · intro S
    refine ⟨?_, fieldSpan_solvable S, maximal_iff_field_extensions S, fun h => ?_⟩
    · rw [← range_eq_fieldSpan, scalar_range]
    · have : Module.Finite O S := h
      have hcriterion := maximal_finite S
      refine ⟨hcriterion, fun hmax T => ?_⟩
      have hV := hcriterion.mp hmax
      ext x
      rw [hV.elim x 0]
      exact iff_of_true S.zero_mem T.zero_mem
  · intro I hI
    have hsol := fieldSpan_solvable I
    rw [full_span_of_uniformizer 𝔤 I hI] at hsol
    exact hsol.symm.trans (LieAlgebra.solvable_iff_equiv_solvable LieSubalgebra.topEquiv)

end
