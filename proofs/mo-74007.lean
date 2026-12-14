import OMAStatements.S_mo_74007

/- Crux. For every index type Γ, every index type ι and every orthonormal family
   b : ι → HilbertL2 Γ, let U (i, j) be the element of injectiveTensor Γ
   represented by rankOne ℝ (b i) (b j). For every continuous real linear
   functional f on injectiveTensor Γ and every finite set s of pairs in ι × ι,
   the sum over (i, j) in s of (f (U (i, j)))² is at most ‖f‖². -/

open OMA.S_mo_74007
open scoped BigOperators InnerProductSpace
open Filter

universe u v

private noncomputable def tensorRankOne {Γ : Type u} (x y : HilbertL2 Γ) :
    injectiveTensor Γ :=
  ⟨InnerProductSpace.rankOne ℝ x y,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(y, x), rfl⟩)⟩

private theorem norm_sum_rankOne {Γ : Type u} {ι : Type v}
    {b : ι → HilbertL2 Γ} (hb : Orthonormal ℝ b)
    (s : Finset (ι × ι)) (c : ι × ι → ℝ) :
    ‖∑ p ∈ s, c p • InnerProductSpace.rankOne ℝ (b p.1) (b p.2)‖ ≤
      Real.sqrt (∑ p ∈ s, c p ^ 2) := by
  classical
  let A : HilbertL2 Γ →L[ℝ] HilbertL2 Γ :=
    ∑ p ∈ s, c p • InnerProductSpace.rankOne ℝ (b p.1) (b p.2)
  let C := Real.sqrt (∑ p ∈ s, c p ^ 2)
  change ‖A‖ ≤ C
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine A.opNorm_le_bound hC fun x => ?_
  have hinner (y : HilbertL2 Γ) : |inner ℝ (A x) y| ≤ C * (‖y‖ * ‖x‖) := by
    let a (p : ι × ι) := inner ℝ (b p.1) y * inner ℝ (b p.2) x
    have hrect : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hsum : (∑ p ∈ s, a p ^ 2) ≤ ‖y‖ ^ 2 * ‖x‖ ^ 2 := calc
      _ ≤ ∑ p ∈ (s.image Prod.fst) ×ˢ (s.image Prod.snd), a p ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hrect (fun p _ _ => sq_nonneg (a p))
      _ = (∑ i ∈ s.image Prod.fst, ‖inner ℝ (b i) y‖ ^ 2) *
          (∑ j ∈ s.image Prod.snd, ‖inner ℝ (b j) x‖ ^ 2) := by
        rw [Finset.sum_product, Finset.sum_mul]
        simp only [Finset.mul_sum, a, mul_pow, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := mul_le_mul (hb.sum_inner_products_le y) (hb.sum_inner_products_le x)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have hsqrt : Real.sqrt (∑ p ∈ s, a p ^ 2) ≤ ‖y‖ * ‖x‖ := by
      rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg y) (norm_nonneg x)), mul_pow]
      exact Real.sqrt_le_sqrt hsum
    calc
      |inner ℝ (A x) y| = |∑ p ∈ s, c p * a p| := by
        congr 1
        simp only [A, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
          InnerProductSpace.rankOne_apply, sum_inner, real_inner_smul_left]
        apply Finset.sum_congr rfl
        intro p hp
        simp only [a]
        ring
      _ ≤ ∑ p ∈ s, |c p| * |a p| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun p => c p * a p) s
      _ ≤ C * Real.sqrt (∑ p ∈ s, a p ^ 2) := by
        simpa only [sq_abs, C] using
          Real.sum_mul_le_sqrt_mul_sqrt s (fun p => |c p|) (fun p => |a p|)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt hC
  have hself := hinner (A x)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hself
  by_contra! h
  have hpos : 0 < ‖A x‖ := lt_of_le_of_lt (mul_nonneg hC (norm_nonneg x)) h
  have hmul : ‖A x‖ * ‖A x‖ ≤ ‖A x‖ * (C * ‖x‖) := by
    rw [← pow_two, mul_left_comm ‖A x‖]
    exact hself
  exact (not_le_of_gt h) ((mul_le_mul_iff_right₀ hpos).mp hmul)

set_option maxHeartbeats 800000 in
private theorem matrixUnit_square_sum {Γ : Type u} {ι : Type v}
    {b : ι → HilbertL2 Γ} (hb : Orthonormal ℝ b)
    (f : StrongDual ℝ (injectiveTensor Γ)) (s : Finset (ι × ι)) :
    (∑ p ∈ s, f (tensorRankOne (b p.1) (b p.2)) ^ 2) ≤
      (ContinuousLinearMap.opNorm (E := ↥(injectiveTensor Γ)) (F := ℝ)
        (σ₁₂ := RingHom.id ℝ) f) ^ 2 := by
  let c (p : ι × ι) := f (tensorRankOne (b p.1) (b p.2))
  let A : injectiveTensor Γ := ∑ p ∈ s, c p • tensorRankOne (b p.1) (b p.2)
  let S := ∑ p ∈ s, c p ^ 2
  let M := ContinuousLinearMap.opNorm (E := ↥(injectiveTensor Γ)) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ) f
  change S ≤ M ^ 2
  have hM : 0 ≤ M := ContinuousLinearMap.opNorm_nonneg
    (E := ↥(injectiveTensor Γ)) (F := ℝ) (σ₁₂ := RingHom.id ℝ) f
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : ‖A‖ ≤ Real.sqrt S := by
    change ‖(injectiveTensor Γ).subtypeL A‖ ≤ Real.sqrt S
    simpa only [A, S, map_sum, map_smul, Submodule.coe_subtypeL, Submodule.coe_subtype,
      tensorRankOne] using norm_sum_rankOne hb s c
  have hfA : f A = S := by
    change f (∑ p ∈ s, c p • tensorRankOne (b p.1) (b p.2)) = ∑ p ∈ s, c p ^ 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc
      f (c p • tensorRankOne (b p.1) (b p.2)) = c p * c p :=
        ContinuousLinearMap.map_smulₛₗ (M₁ := ↥(injectiveTensor Γ)) (M₂ := ℝ)
          (σ₁₂ := RingHom.id ℝ) f (c p) (tensorRankOne (b p.1) (b p.2))
      _ = c p ^ 2 := (pow_two (c p)).symm
  have hbound : S ≤ M * Real.sqrt S := calc
    S = ‖f A‖ := by rw [hfA, Real.norm_eq_abs, abs_of_nonneg hS]
    _ ≤ M * ‖A‖ := ContinuousLinearMap.le_opNorm
      (E := ↥(injectiveTensor Γ)) (F := ℝ) (σ₁₂ := RingHom.id ℝ) f A
    _ ≤ M * Real.sqrt S := mul_le_mul_of_nonneg_left hA hM
  have hroot : Real.sqrt S ≤ M := by
    by_contra! h
    have hpos : 0 < Real.sqrt S := lt_of_le_of_lt hM h
    have hmul : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * M := by
      rw [Real.mul_self_sqrt hS, mul_comm]
      exact hbound
    exact (not_le_of_gt h) ((mul_le_mul_iff_right₀ hpos).mp hmul)
  rw [← Real.sq_sqrt hS]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2

private theorem matrixUnit_tendsto {Γ : Type u} {ι : Type v}
    {b : ι → HilbertL2 Γ} (hb : Orthonormal ℝ b) :
    Tendsto (fun p : ι × ι => toWeakSpace ℝ _ (tensorRankOne (b p.1) (b p.2)))
      cofinite (nhds (0 : WeakSpace ℝ (injectiveTensor Γ))) := by
  let B := (topDualPairing ℝ (injectiveTensor Γ)).flip
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto B
    (separatingDual_iff_injective.mp inferInstance)).mpr
  intro f
  change Tendsto (fun p : ι × ι => f (tensorRankOne (b p.1) (b p.2)))
    cofinite (nhds (f 0))
  rw [map_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hs : Summable (fun p : ι × ι => f (tensorRankOne (b p.1) (b p.2)) ^ 2) :=
    summable_of_sum_le (fun p => sq_nonneg _) (matrixUnit_square_sum hb f)
  have ht : Tendsto (fun p : ι × ι => Real.sqrt (f (tensorRankOne (b p.1) (b p.2)) ^ 2))
      cofinite (nhds (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hs.tendsto_cofinite_zero
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using ht

private theorem rankOne_mem_of_basis {Γ : Type u} {ι : Type v}
    (b : HilbertBasis ι ℝ (HilbertL2 Γ))
    {D : Submodule ℝ (HilbertL2 Γ →L[ℝ] HilbertL2 Γ)}
    (hD : IsClosed (D : Set (HilbertL2 Γ →L[ℝ] HilbertL2 Γ)))
    (hunit : ∀ i j, InnerProductSpace.rankOne ℝ (b i) (b j) ∈ D)
    (x y : HilbertL2 Γ) : InnerProductSpace.rankOne ℝ x y ∈ D := by
  have extend {σ : ℝ →+* ℝ} (L : HilbertL2 Γ →SL[σ] (HilbertL2 Γ →L[ℝ] HilbertL2 Γ))
      (hL : ∀ i, L (b i) ∈ D) (z : HilbertL2 Γ) : L z ∈ D := by
    have hspan : Submodule.span ℝ (Set.range b) ≤ D.comap L.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hL i)
    have hclosed : IsClosed (D.comap L.toLinearMap : Set (HilbertL2 Γ)) :=
      hD.preimage L.continuous
    have htop := Submodule.topologicalClosure_minimal _ hspan hclosed
    rw [b.dense_span] at htop
    exact htop (Submodule.mem_top : z ∈ ⊤)
  exact extend (InnerProductSpace.rankOne ℝ x)
    (fun j => extend ((InnerProductSpace.rankOne ℝ).flip (b j)) (fun i => hunit i j) x) y

theorem OMA.solution : type_of% @OMA.S_mo_74007.main := by
  intro Γ _
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ (HilbertL2 Γ)
  letI : TopologicalSpace (ι × ι) := ⊥
  letI : DiscreteTopology (ι × ι) := ⟨rfl⟩
  let U (p : ι × ι) := tensorRankOne (b p.1) (b p.2)
  let F : OnePoint (ι × ι) → injectiveTensor Γ := fun t => t.elim 0 U
  refine ⟨Set.range F, ?_, ?_⟩
  · rw [← Set.range_comp]
    apply isCompact_range
    apply (OnePoint.continuous_iff _).mpr
    constructor
    · rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
      exact matrixUnit_tendsto b.orthonormal
    · exact continuous_of_discreteTopology
  · let P := Submodule.span ℝ (Set.range F)
    let D := (P.map (injectiveTensor Γ).subtype).topologicalClosure
    have hunit (i j : ι) : InnerProductSpace.rankOne ℝ (b i) (b j) ∈ D := by
      apply Submodule.le_topologicalClosure
      exact ⟨U (i, j), Submodule.subset_span ⟨↑(i, j), rfl⟩, rfl⟩
    have hD : IsClosed (D : Set (HilbertL2 Γ →L[ℝ] HilbertL2 Γ)) :=
      Submodule.isClosed_topologicalClosure _
    have hle : injectiveTensor Γ ≤ D := by
      unfold injectiveTensor
      apply Submodule.topologicalClosure_minimal _ _ hD
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact rankOne_mem_of_basis b hD hunit y x
    intro z
    rw [closure_subtype]
    exact hle z.property
