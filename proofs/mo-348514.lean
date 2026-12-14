import OMAStatements.S_mo_348514

open Filter Topology Set Module
open scoped InnerProductSpace ComplexConjugate

namespace OMA.S_mo_348514

variable {𝕜 H K E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private def q0 (A : H →L[𝕜] K) (k : ℕ) : Set ℝ :=
  {r | ∃ B : H →L[𝕜] K, RankAtMost B k ∧ ‖A - B‖ = r}

private theorem q1 (k : ℕ) : RankAtMost (0 : H →L[𝕜] K) k := by
  have h : (0 : H →L[𝕜] K).range = ⊥ := LinearMap.range_zero
  unfold RankAtMost
  rw [h, finrank_bot]
  exact ⟨inferInstance, Nat.zero_le _⟩

private theorem RankAtMost.sub {A B : H →L[𝕜] K} {i j : ℕ}
    (hA : RankAtMost A i) (hB : RankAtMost B j) : RankAtMost (A - B) (i + j) := by
  let := hA.1
  let := hB.1
  have h : (A - B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x, rfl⟩
    exact sub_mem (Submodule.mem_sup_left (A.mem_range_self x))
      (Submodule.mem_sup_right (B.mem_range_self x))
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add hA.2 hB.2))⟩

private theorem q2 {A : H →L[𝕜] K} {k : ℕ}
    (hA : RankAtMost A k) (B : E →L[𝕜] H) : RankAtMost (A.comp B) k := by
  let := hA.1
  have h : (A.comp B).range ≤ A.range := by
    rintro _ ⟨x, rfl⟩
    exact A.mem_range_self (B x)
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans hA.2⟩

private theorem q3 (A : H →L[𝕜] K) {B : E →L[𝕜] H} {k : ℕ}
    (hB : RankAtMost B k) : RankAtMost (A.comp B) k := by
  let := hB.1
  have h : (A.comp B).range = B.range.map (A : H →ₗ[𝕜] K) := LinearMap.range_comp _ _
  change FiniteDimensional 𝕜 (A.comp B).range ∧ finrank 𝕜 (A.comp B).range ≤ k
  rw [h]
  exact ⟨inferInstance, (Submodule.finrank_map_le _ _).trans hB.2⟩

private theorem q4 (A : H →L[𝕜] K) (k : ℕ) : (q0 A k).Nonempty :=
  ⟨‖A - 0‖, 0, q1 k, rfl⟩

private theorem q5 (A : H →L[𝕜] K) (k : ℕ) : BddBelow (q0 A k) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨B, _, rfl⟩
  exact norm_nonneg _

private theorem q6 (A : H →L[𝕜] K) (k : ℕ) : 0 ≤ singular A k :=
  le_csInf (q4 A k) (by rintro _ ⟨B, _, rfl⟩; exact norm_nonneg _)

private theorem q7 {A B : H →L[𝕜] K} {k : ℕ}
    (hB : RankAtMost B k) : singular A k ≤ ‖A - B‖ :=
  csInf_le (q5 A k) ⟨B, hB, rfl⟩

private theorem q8 {A : H →L[𝕜] K} {k : ℕ} {r : ℝ}
    (h : ∀ B : H →L[𝕜] K, RankAtMost B k → r ≤ ‖A - B‖) : r ≤ singular A k :=
  le_csInf (q4 A k) (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)

private theorem q9 (A : H →L[𝕜] K) (k : ℕ) {r : ℝ} (h : singular A k < r) :
    ∃ B : H →L[𝕜] K, RankAtMost B k ∧ ‖A - B‖ < r := by
  by_contra! hn
  exact (not_lt_of_ge (q8 hn)) h

private theorem q10 (A : H →L[𝕜] K) : Antitone (singular A) := by
  intro i j hij
  exact q8 fun B hB ↦ q7 ⟨hB.1, hB.2.trans hij⟩

private theorem q11 (A : H →L[𝕜] K) (k : ℕ) : singular A k ≤ ‖A‖ := by
  simpa using (q7 (A := A) (q1 k))

private theorem q12 (A : H →L[𝕜] K) : singular A 0 = ‖A‖ := by
  refine le_antisymm (q11 _ _) (q8 fun B hB ↦ ?_)
  let := hB.1
  have hb : B.range = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hB.2)
  have hz : B = 0 := by
    ext x
    have hx := B.mem_range_self x
    rwa [hb, Submodule.mem_bot] at hx
  simp [hz]

private theorem q13 (A : H →L[𝕜] K) (k : ℕ) : singular (-A) k = singular A k := by
  have h (T : H →L[𝕜] K) : singular (-T) k ≤ singular T k := by
    refine q8 fun B hB ↦ ?_
    have hb : (-B).range = B.range := by
      ext y
      change (∃ x, -B x = y) ↔ ∃ x, B x = y
      constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨-x, by simpa using hx⟩
    have hneg : RankAtMost (-B) k := by
      change FiniteDimensional 𝕜 (-B).range ∧ finrank 𝕜 (-B).range ≤ k
      rwa [hb]
    have heq : -T - (-B) = -(T - B) := by abel
    simpa only [heq, norm_neg] using (q7 (A := -T) hneg)
  exact le_antisymm (h A) (by simpa using h (-A))

private theorem q14 (A B : H →L[𝕜] K) (k : ℕ) :
    singular A k ≤ singular B k + ‖A - B‖ := by
  rw [← sub_le_iff_le_add]
  refine q8 fun R hR ↦ ?_
  have h := q7 (A := A) hR
  have ht : A - R = (A - B) + (B - R) := by abel
  rw [ht] at h
  linarith [norm_add_le (A - B) (B - R)]

private theorem q15 (A B : H →L[𝕜] K) (i j : ℕ) :
    singular (A - B) (i + j) ≤ singular A i + singular B j := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨X, hX, hx⟩ := q9 A i (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨Y, hY, hy⟩ := q9 B j (lt_add_of_pos_right _ (half_pos hε))
  have h := q7 (A := A - B) (hX.sub hY)
  have hid : A - B - (X - Y) = (A - X) - (B - Y) := by abel
  rw [hid] at h
  linarith [norm_sub_le (A - X) (B - Y)]

private theorem q16 (A : H →L[𝕜] K) (B : E →L[𝕜] H) (hB : ‖B‖ ≤ 1)
    (k : ℕ) : singular (A.comp B) k ≤ singular A k := by
  refine q8 fun R hR ↦ (q7 (A := A.comp B) (q2 hR B)).trans ?_
  rw [← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (A - R)])

private theorem q17 (A : H →L[𝕜] K) (V : Submodule 𝕜 H) (k : ℕ) :
    singular (A.comp V.subtypeL) k ≤ singular A k :=
  q16 _ _ V.norm_subtypeL_le _

private theorem q18 [FiniteDimensional 𝕜 E] (A : E →L[𝕜] K) :
    RankAtMost A (finrank 𝕜 E) := by
  change FiniteDimensional 𝕜 (A : E →ₗ[𝕜] K).range ∧ _
  exact ⟨inferInstance, (A : E →ₗ[𝕜] K).finrank_range_le⟩

private theorem q19 (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] :
    RankAtMost V.starProjection (finrank 𝕜 V) := by
  change FiniteDimensional 𝕜 V.starProjection.range ∧ finrank 𝕜 V.starProjection.range ≤ _
  rw [V.range_starProjection]
  exact ⟨inferInstance, le_rfl⟩

/-- A compact operator is uniformly approximated by restriction to a finite-dimensional domain. -/
private theorem q20 [CompleteSpace H] [CompleteSpace K]
    (A : H →L[𝕜] K) (hA : IsCompactOperator A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Submodule 𝕜 H) (hV : FiniteDimensional 𝕜 V),
      let := hV
      ‖A - A.comp V.starProjection‖ < ε := by
  obtain ⟨C, hC, hAC⟩ := hA.image_closedBall_subset_compact 1
  obtain ⟨s, -, hs, hCs⟩ := hC.finite_cover_balls (half_pos hε)
  let U := Submodule.span 𝕜 s
  let : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 hs
  let R := U.starProjection.comp A
  have hR : ‖A - R‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hxC : A x ∈ C := hAC ⟨x, by simp [Metric.mem_closedBall, hx], rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hCs hxC)
    change ‖A x - U.starProjection (A x)‖ ≤ ε / 2
    rw [U.starProjection_minimal]
    have hy' : y ∈ U := Submodule.subset_span hy
    have hbd : BddBelow (range (fun z : U ↦ ‖A x - (z : K)‖)) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    exact (ciInf_le hbd (⟨y, hy'⟩ : U)).trans hxy.le
  let V := R.adjoint.range
  have hV : FiniteDimensional 𝕜 V := by
    have he : R.adjoint = A.adjoint.comp U.starProjection := by
      dsimp [R]
      rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection U).adjoint_eq]
    have hr : V = (A.adjoint.comp U.starProjection).range :=
      congrArg (fun f : K →L[𝕜] H ↦ f.range) he
    exact hr.symm ▸ (q3 A.adjoint (q19 U)).1
  let := hV
  refine ⟨V, hV, ?_⟩
  have hker : Vᗮ = R.ker := by
    dsimp [V]
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
  have hP : A - A.comp V.starProjection = (A - R).comp Vᗮ.starProjection := by
    ext x
    have hw : R (Vᗮ.starProjection x) = 0 :=
      LinearMap.mem_ker.mp (hker ▸ Vᗮ.starProjection_apply_mem x)
    have hx := V.starProjection_add_starProjection_orthogonal x
    change A x - A (V.starProjection x) = A (Vᗮ.starProjection x) - R (Vᗮ.starProjection x)
    rw [hw, sub_zero, sub_eq_iff_eq_add, ← map_add, add_comm (Vᗮ.starProjection x), hx]
  change ‖A - A.comp V.starProjection‖ < ε
  rw [hP]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    nlinarith [Vᗮ.starProjection_norm_le, norm_nonneg (A - R)])).trans_lt (half_lt_self hε)

private theorem q21 (A : H →L[𝕜] K) (V : Submodule 𝕜 H)
    [V.HasOrthogonalProjection] (k : ℕ) :
    singular A k ≤ singular (A.comp V.subtypeL) k + ‖A - A.comp V.starProjection‖ := by
  refine (q14 A (A.comp V.starProjection) k).trans (add_le_add_left ?_ _)
  have h : A.comp V.starProjection = (A.comp V.subtypeL).comp V.orthogonalProjectionOnto := by
    ext x
    rfl
  rw [h]
  exact q16 _ _ V.orthogonalProjectionOnto_norm_le _

private theorem q22 [FiniteDimensional 𝕜 E]
    {A : ℕ → E →L[𝕜] K} {Z : E →L[𝕜] K}
    (h : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x))) : Tendsto A atTop (𝓝 Z) := by
  let b := stdOrthonormalBasis 𝕜 E
  have hb (T : E →L[𝕜] K) : ‖T‖ ≤ ∑ i, ‖T (b i)‖ := by
    refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
    calc
      ‖T x‖ = ‖∑ i, inner 𝕜 (b i) x • T (b i)‖ := by
        have hb := congrArg (fun y ↦ ‖T y‖) (b.sum_repr' x).symm
        simpa only [map_sum, map_smul] using hb
      _ ≤ ∑ i, ‖inner 𝕜 (b i) x • T (b i)‖ := norm_sum_le _ _
      _ ≤ (∑ i, ‖T (b i)‖) * ‖x‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, mul_comm ‖T (b i)‖]
        exact mul_le_mul_of_nonneg_right (by simpa using norm_inner_le_norm (b i) x)
          (norm_nonneg _)
  have hsum : Tendsto (fun n ↦ ∑ i, ‖(A n - Z) (b i)‖) atTop (𝓝 0) := by
    have hi (i : Fin (finrank 𝕜 E)) : Tendsto (fun n ↦ ‖(A n - Z) (b i)‖) atTop (𝓝 0) := by
      simpa using ((h (b i)).sub (tendsto_const_nhds (x := Z (b i)))).norm
    simpa using (tendsto_finsetSum Finset.univ fun i _ ↦ hi i)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hb (A n - Z)) hsum

private theorem q23 [CompleteSpace H] [CompleteSpace K]
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} (hZ : IsCompactOperator Z)
    (hA : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x)))
    (k : ℕ) {r : ℝ} (hr : r < singular Z k) : ∀ᶠ n in atTop, r < singular (A n) k := by
  obtain ⟨V, hV, hclose⟩ := q20 Z hZ (sub_pos.mpr hr)
  let := hV
  have hVlower := q21 Z V k
  have hr' : r < singular (Z.comp V.subtypeL) k := by linarith
  have hconv : Tendsto (fun n ↦ (A n).comp V.subtypeL) atTop (𝓝 (Z.comp V.subtypeL)) :=
    q22 fun x ↦ hA x
  have hdist := (Metric.tendsto_nhds.mp hconv) _ (sub_pos.mpr hr')
  filter_upwards [hdist] with n hn
  have h := q14 (Z.comp V.subtypeL) ((A n).comp V.subtypeL) k
  rw [dist_eq_norm, norm_sub_rev] at hn
  exact (show r < singular ((A n).comp V.subtypeL) k by linarith).trans_le
    (q17 _ _ _)

private abbrev q24 {ι : Type*} (u : ι → E) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (range u)

private theorem q25 {ι : Type*} (u : ι → E) (i : ι) : u i ∈ q24 (𝕜 := 𝕜) u :=
  Submodule.subset_span (mem_range_self i)

private noncomputable def q26 {ι : Type*} [Fintype ι] {u : ι → E}
    (hu : Orthonormal 𝕜 u) : OrthonormalBasis ι 𝕜 (q24 (𝕜 := 𝕜) u) :=
  (Basis.span hu.linearIndependent).toOrthonormalBasis (by
    have he : (⇑(Basis.span hu.linearIndependent) : ι → q24 (𝕜 := 𝕜) u) =
        fun i ↦ ⟨u i, q25 u i⟩ := funext (Basis.span_apply hu.linearIndependent)
    rw [he]
    exact orthonormal_span hu)

private theorem q27 {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u)
    (i : ι) : (q26 hu i : E) = u i := by
  simp only [q26, Basis.coe_toOrthonormalBasis, Basis.coe_span_apply]

private theorem q28 {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u) :
    finrank 𝕜 (q24 (𝕜 := 𝕜) u) = Fintype.card ι :=
  finrank_eq_card_basis (q26 hu).toBasis

private theorem q29 {ι : Type*} {u : ι → E} {x y : E}
    (hx : x ∈ q24 (𝕜 := 𝕜) u) (hy : ∀ i, inner 𝕜 y (u i) = 0) : inner 𝕜 y x = 0 := by
  have h : q24 (𝕜 := 𝕜) u ≤ (innerSL 𝕜 y).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (hy i)
  exact LinearMap.mem_ker.mp (h hx)

section FiniteSpectral

variable [CompleteSpace E] [CompleteSpace K]

private noncomputable def q30 (A : E →L[𝕜] K) : E →L[𝕜] E := A.adjoint.comp A

private theorem q31 (A : E →L[𝕜] K) : (q30 A : E →ₗ[𝕜] E).IsSymmetric := by
  intro x y
  change inner 𝕜 (A.adjoint (A x)) y = inner 𝕜 x (A.adjoint (A y))
  rw [A.adjoint_inner_left, A.adjoint_inner_right]

variable [FiniteDimensional 𝕜 E]

private noncomputable def q32 (A : E →L[𝕜] K) : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E :=
  (q31 A).eigenvectorBasis rfl

private noncomputable def q33 (A : E →L[𝕜] K) : Fin (finrank 𝕜 E) → ℝ :=
  (q31 A).eigenvalues rfl

private theorem q34 (A : E →L[𝕜] K) (i : Fin (finrank 𝕜 E)) :
    0 ≤ q33 A i := by
  apply eigenvalue_nonneg_of_nonneg ((q31 A).hasEigenvalue_eigenvalues rfl i)
  intro x
  change 0 ≤ RCLike.re (inner 𝕜 x ((A.adjoint.comp A) x))
  rw [← A.apply_norm_sq_eq_inner_adjoint_right]
  positivity

private theorem q35 (A : E →L[𝕜] K) : Antitone (q33 A) :=
  (q31 A).eigenvalues_antitone rfl

private theorem q36 (A : E →L[𝕜] K) (i : Fin (finrank 𝕜 E)) :
    q30 A (q32 A i) = (q33 A i : 𝕜) • q32 A i :=
  (q31 A).apply_eigenvectorBasis rfl i

private theorem q37 (A : E →L[𝕜] K) (x : E) :
    ‖A x‖ ^ 2 = ∑ i, q33 A i * ‖inner 𝕜 (q32 A i) x‖ ^ 2 := by
  rw [A.apply_norm_sq_eq_inner_adjoint_right]
  change RCLike.re (inner 𝕜 x (q30 A x)) = _
  rw [← (q32 A).sum_inner_mul_inner x (q30 A x), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym := (q31 A) (q32 A i) x
  change inner 𝕜 (q30 A (q32 A i)) x = inner 𝕜 (q32 A i) (q30 A x) at hsym
  rw [← hsym, q36, inner_smul_left, RCLike.conj_ofReal, mul_left_comm,
    RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm x (q32 A i),
    pow_two]

private theorem q38 (A : E →L[𝕜] K) (i : Fin (finrank 𝕜 E)) :
    ‖A (q32 A i)‖ ^ 2 = q33 A i := by
  rw [A.apply_norm_sq_eq_inner_adjoint_right]
  change RCLike.re (inner 𝕜 (q32 A i) (q30 A (q32 A i))) = _
  rw [q36, inner_smul_right, (q32 A).inner_eq_one, mul_one, RCLike.ofReal_re]

private theorem q39 (A : E →L[𝕜] K) (i : Fin (finrank 𝕜 E)) :
    singular A i ^ 2 = q33 A i := by
  classical
  let b := q32 A
  let mu := q33 A i
  have hmu : 0 ≤ mu := q34 A i
  suffices he : singular A i = Real.sqrt mu by rw [he, Real.sq_sqrt hmu]
  apply le_antisymm
  · let u : Fin i.val → E := fun j ↦ b (Fin.castLE (Nat.le_of_lt i.isLt) j)
    have hu : Orthonormal 𝕜 u := b.orthonormal.comp _ (Fin.castLE_injective _)
    let V : Submodule 𝕜 E := q24 u
    let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
    have hrank : RankAtMost V.starProjection i := by
      have hr := q19 V
      rwa [q28 hu, Fintype.card_fin] at hr
    refine (q7 (q3 A hrank)).trans ?_
    have hsub : A - A.comp V.starProjection = A.comp Vᗮ.starProjection := by
      ext x
      change A x - A (V.starProjection x) = A (Vᗮ.starProjection x)
      rw [← map_sub]
      congr 1
      have h := V.starProjection_add_starProjection_orthogonal x
      rw [sub_eq_iff_eq_add, add_comm]
      exact h.symm
    rw [hsub]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro x hx
    have hn := Vᗮ.norm_starProjection_apply_le x
    rw [hx] at hn
    let y := Vᗮ.starProjection x
    change ‖A y‖ ≤ Real.sqrt mu
    have hy : y ∈ Vᗮ := Vᗮ.starProjection_apply_mem x
    have hbound : ‖A y‖ ^ 2 ≤ mu := by
      calc
        ‖A y‖ ^ 2 = ∑ j, q33 A j * ‖inner 𝕜 (b j) y‖ ^ 2 := q37 A y
        _ ≤ ∑ j, mu * ‖inner 𝕜 (b j) y‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j.val < i.val
          · have hm : b j ∈ V := q25 u ⟨j.val, hj⟩
            rw [Submodule.inner_right_of_mem_orthogonal hm hy]
            simp
          · exact mul_le_mul_of_nonneg_right (q35 A (show i ≤ j by omega)) (sq_nonneg _)
        _ = mu * ‖y‖ ^ 2 := by rw [← Finset.mul_sum, b.sum_sq_norm_inner_right]
        _ ≤ mu := by
          have hn' : ‖y‖ ≤ 1 := hn
          nlinarith [mul_le_mul_of_nonneg_left (show ‖y‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg y]) hmu]
    exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hmu]) (Real.sqrt_nonneg _)
  · refine q8 fun R hR ↦ ?_
    let u : Fin (i.val + 1) → E := fun j ↦ b (Fin.castLE i.isLt j)
    have hu : Orthonormal 𝕜 u := b.orthonormal.comp _ (Fin.castLE_injective _)
    let V : Submodule 𝕜 E := q24 u
    let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
    let S := R.comp V.subtypeL
    have hS := q2 hR V.subtypeL
    have hdim : finrank 𝕜 V = i.val + 1 := by rw [q28 hu, Fintype.card_fin]
    have hker : (S : V →ₗ[𝕜] K).ker ≠ ⊥ := by
      intro hz
      have hd := (S : V →ₗ[𝕜] K).finrank_range_add_finrank_ker
      rw [hz, finrank_bot, add_zero, hdim] at hd
      have hle := hS.2
      change finrank 𝕜 (S : V →ₗ[𝕜] K).range ≤ i.val at hle
      omega
    obtain ⟨x, hx, hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hRx : R (x : E) = 0 := LinearMap.mem_ker.mp hx
    have hxpos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr (by simpa using hxn)
    have hbound : mu * ‖(x : E)‖ ^ 2 ≤ ‖A (x : E)‖ ^ 2 := by
      calc
        mu * ‖(x : E)‖ ^ 2 = ∑ j, mu * ‖inner 𝕜 (b j) (x : E)‖ ^ 2 := by
          rw [← b.sum_sq_norm_inner_right (x : E), Finset.mul_sum]
        _ ≤ ∑ j, q33 A j * ‖inner 𝕜 (b j) (x : E)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j ≤ i
          · exact mul_le_mul_of_nonneg_right (q35 A hj) (sq_nonneg _)
          · have hz : inner 𝕜 (b j) (x : E) = 0 := q29 x.property fun k ↦
              b.inner_eq_zero (by intro he; have := congrArg Fin.val he; simp at this; omega)
            simp [hz]
        _ = ‖A (x : E)‖ ^ 2 := (q37 A (x : E)).symm
    have hlower : Real.sqrt mu * ‖(x : E)‖ ≤ ‖A (x : E)‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rwa [mul_pow, Real.sq_sqrt hmu]
    have hupp := (A - R).le_opNorm (x : E)
    change ‖A (x : E) - R (x : E)‖ ≤ _ at hupp
    rw [hRx, sub_zero] at hupp
    exact le_of_mul_le_mul_right (hlower.trans hupp) hxpos

private theorem q40 {m : ℕ} (A : E →L[𝕜] K) (b : OrthonormalBasis (Fin m) 𝕜 E) :
    ∑ i, ‖A (b i)‖ ^ 2 = ∑ k ∈ Finset.range m, singular A k ^ 2 := by
  have hm : finrank 𝕜 E = m := by simpa using finrank_eq_card_basis b.toBasis
  subst m
  simp_rw [q37]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun k ↦ singular A k ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, b.sum_sq_norm_inner_left, (q32 A).norm_eq_one, one_pow,
    mul_one, q39]

end FiniteSpectral

private theorem q41 [CompleteSpace K] {m : ℕ} (A : H →L[𝕜] K)
    {u : Fin m → H} (hu : Orthonormal 𝕜 u) :
    ∑ i, ‖A (u i)‖ ^ 2 ≤ ∑ k ∈ Finset.range m, singular A k ^ 2 := by
  let V := q24 (𝕜 := 𝕜) u
  let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let B := A.comp V.subtypeL
  calc
    ∑ i, ‖A (u i)‖ ^ 2 = ∑ i, ‖B (q26 hu i)‖ ^ 2 := by
      simp [B, q27 hu]
    _ = ∑ k ∈ Finset.range m, singular B k ^ 2 := q40 B (q26 hu)
    _ ≤ ∑ k ∈ Finset.range m, singular A k ^ 2 := Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (q6 _ _) (q17 _ _ _) _

private theorem q42 {f : ℕ → ℝ} {x p : ℝ} (hp : 0 < p)
    (hf0 : ∀ n, 0 ≤ f n) (hx : 0 ≤ x) (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n ↦ f n ^ p) atTop (𝓝 (x ^ p)) := by
  have hr (r : ℝ) (hr0 : 0 ≤ r) : (r ^ p⁻¹) ^ p = r := Real.rpow_inv_rpow hr0 hp.ne'
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r h
    by_cases hr0 : 0 ≤ r
    · have hroot := Real.rpow_nonneg hr0 p⁻¹
      have hlt : r ^ p⁻¹ < x := (Real.rpow_lt_rpow_iff hroot hx hp).mp (by rwa [hr r hr0])
      filter_upwards [(tendsto_order.1 hf).1 _ hlt] with n hn
      simpa only [hr r hr0] using Real.rpow_lt_rpow hroot hn hp
    · exact Eventually.of_forall fun n ↦ (lt_of_not_ge hr0).trans_le (Real.rpow_nonneg (hf0 n) p)
  · intro r h
    have hr0 : 0 ≤ r := (Real.rpow_nonneg hx p).trans h.le
    have hroot := Real.rpow_nonneg hr0 p⁻¹
    have hlt : x < r ^ p⁻¹ := (Real.rpow_lt_rpow_iff hx hroot hp).mp (by rwa [hr r hr0])
    filter_upwards [(tendsto_order.1 hf).2 _ hlt] with n hn
    simpa only [hr r hr0] using Real.rpow_lt_rpow (hf0 n) hn hp

private theorem q43 {a : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (ha : ∀ n i, 0 ≤ a n i) (has : ∀ n, Summable (a n)) (hzs : Summable z)
    (hlower : ∀ i r, r < z i → ∀ᶠ n in atTop, r < a n i)
    (htotal : Tendsto (fun n ↦ ∑' i, a n i) atTop (𝓝 (∑' i, z i))) (i : ℕ) :
    Tendsto (fun n ↦ a n i) atTop (𝓝 (z i)) := by
  classical
  refine tendsto_order.2 ⟨hlower i, ?_⟩
  intro r hr
  let d := (r - z i) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  have he := (tendsto_order.1 hzs.hasSum.tendsto_sum_nat).1 _ (sub_lt_self _ hd)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let m := max N (i + 1)
  have hm₁ : i ∈ Finset.range m := Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hm₂ := hN m (le_max_left _ _)
  let S := (Finset.range m).erase i
  let t := d / ((S.card : ℝ) + 1)
  have ht : 0 < t := div_pos hd (by positivity)
  have ht' : (S.card : ℝ) * t ≤ d := by
    dsimp [t]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (S.card : ℝ) + 1)).2 (by nlinarith)
  have hS : ∀ᶠ n in atTop, ∀ j ∈ S, z j - t < a n j :=
    S.eventually_all.2 fun j _ ↦ hlower j _ (sub_lt_self _ ht)
  have htot := (tendsto_order.1 htotal).2 _ (lt_add_of_pos_right _ hd)
  filter_upwards [hS, htot] with n hn hnt
  have hsum : (∑ j ∈ S, z j) - (S.card : ℝ) * t ≤ ∑ j ∈ S, a n j := by
    calc
      _ = ∑ j ∈ S, (z j - t) := by simp [Finset.sum_sub_distrib]
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ (hn j hj).le
  have hpart := (has n).sum_le_tsum (Finset.range m) (fun j _ ↦ ha n j)
  have hzsplit : (∑ j ∈ S, z j) + z i = ∑ j ∈ Finset.range m, z j :=
    Finset.sum_erase_add _ _ hm₁
  have hasplit : (∑ j ∈ S, a n j) + a n i = ∑ j ∈ Finset.range m, a n j :=
    Finset.sum_erase_add _ _ hm₁
  rw [← hzsplit] at hm₂
  rw [← hasplit] at hpart
  linarith [show 3 * d = r - z i by dsimp [d]; ring]

private noncomputable def q44 (p : ℝ) (A : H →L[𝕜] K) (i : ℕ) : ℝ := singular A i ^ p

private theorem q45 (p : ℝ) (A : H →L[𝕜] K) (i : ℕ) : 0 ≤ q44 p A i :=
  Real.rpow_nonneg (q6 _ _) _

private theorem q46 {p : ℝ} (hp : 0 < p)
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K}
    (h : Tendsto (fun n ↦ schattenNorm p (A n)) atTop (𝓝 (schattenNorm p Z))) :
    Tendsto (fun n ↦ ∑' i, q44 p (A n) i) atTop (𝓝 (∑' i, q44 p Z i)) := by
  have he (T : H →L[𝕜] K) : schattenNorm p T ^ p = ∑' i, q44 p T i := by
    change ((∑' i, q44 p T i) ^ (1 / p)) ^ p = _
    rw [one_div, Real.rpow_inv_rpow (tsum_nonneg (q45 _ _)) hp.ne']
  have hnonneg (T : H →L[𝕜] K) : 0 ≤ schattenNorm p T :=
    Real.rpow_nonneg (tsum_nonneg (q45 _ _)) _
  simpa only [he] using q42 hp (fun n ↦ hnonneg (A n)) (hnonneg Z) h

private theorem q47 [CompleteSpace H] [CompleteSpace K] {p : ℝ} (hp : 0 < p)
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} (hA : ∀ n, InSchatten p (A n))
    (hZ : InSchatten p Z) (hstrong : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x)))
    (htotal : Tendsto (fun n ↦ ∑' i, q44 p (A n) i) atTop (𝓝 (∑' i, q44 p Z i))) :
    ∀ i, Tendsto (fun n ↦ q44 p (A n) i) atTop (𝓝 (q44 p Z i)) := by
  apply q43 (fun n ↦ q45 p (A n)) (fun n ↦ (hA n).2) hZ.2 _ htotal
  intro i r hr
  by_cases hn : r < 0
  · exact Eventually.of_forall fun n ↦ hn.trans_le (q45 _ _ _)
  have hr0 : 0 ≤ r := le_of_not_gt hn
  have hr' : r ^ p⁻¹ < singular Z i := by
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hr0 _) (q6 _ _) hp,
      Real.rpow_inv_rpow hr0 hp.ne']
    exact hr
  filter_upwards [q23 hZ.1 hstrong i hr'] with n hlt
  have ht := Real.rpow_lt_rpow (Real.rpow_nonneg hr0 _) hlt hp
  rwa [Real.rpow_inv_rpow hr0 hp.ne'] at ht

private theorem q48 {p : ℝ} (hp : 0 < p)
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} {i : ℕ}
    (h : Tendsto (fun n ↦ q44 p (A n) i) atTop (𝓝 (q44 p Z i))) :
    Tendsto (fun n ↦ singular (A n) i) atTop (𝓝 (singular Z i)) := by
  have he (T : H →L[𝕜] K) : q44 p T i ^ p⁻¹ = singular T i :=
    Real.rpow_rpow_inv (q6 _ _) hp.ne'
  simpa only [he] using q42 (inv_pos.mpr hp)
    (fun n ↦ q45 p (A n) i) (q45 p Z i) h

private noncomputable def q49 {m : ℕ} (u : Fin m → H) (A : H →L[𝕜] K) : ℝ :=
  (∑ j ∈ Finset.range (m + 1), singular A j ^ 2) - ∑ i, ‖A (u i)‖ ^ 2

private theorem q50 [CompleteSpace H] [CompleteSpace K] {m : ℕ}
    {u : Fin m → H} (hu : Orthonormal 𝕜 u) (A : H →L[𝕜] K) {d : ℝ} (hd : 0 ≤ d)
    (hdef : q49 u A ≤ d ^ 2) :
    let V := q24 (𝕜 := 𝕜) u
    ‖A.comp Vᗮ.starProjection‖ ≤ d := by
  dsimp only
  let V := q24 (𝕜 := 𝕜) u
  have hg : ‖A.comp Vᗮ.subtypeL‖ ≤ d := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hd
    intro x hx
    have huv : Orthonormal 𝕜 (Matrix.vecCons (x : H) u) :=
      orthonormal_vecCons_iff.2 ⟨hx, fun i ↦ Submodule.inner_left_of_mem_orthogonal (q25 u i) x.2, hu⟩
    have h := q41 A huv
    rw [Fin.sum_univ_succ] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at h
    change ‖A (x : H)‖ ≤ d
    apply le_of_sq_le_sq _ hd
    unfold q49 at hdef
    linarith
  have he : A.comp Vᗮ.starProjection = (A.comp Vᗮ.subtypeL).comp Vᗮ.orthogonalProjectionOnto := by
    ext x
    rfl
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left Vᗮ.orthogonalProjectionOnto_norm_le (norm_nonneg _)).trans
    (by simpa using hg)

/-- Saturating the finite sum of leading squared singular values controls the complementary domain. -/
private theorem q51 [CompleteSpace H] [CompleteSpace K] {p : ℝ} (hp : 0 < p)
    (Z : H →L[𝕜] K) (hZ : InSchatten p Z) {d : ℝ} (hd : 0 < d) :
    ∃ (r : ℕ) (u : Fin r → H), Orthonormal 𝕜 u ∧ q49 u Z < d ^ 2 := by
  have hzero : Tendsto (singular Z) atTop (𝓝 0) := by
    have hw : Tendsto (q44 p Z) atTop (𝓝 0) := hZ.2.tendsto_atTop_zero
    have he (i : ℕ) : q44 p Z i ^ p⁻¹ = singular Z i :=
      Real.rpow_rpow_inv (q6 _ _) hp.ne'
    simpa only [he, Real.zero_rpow (inv_ne_zero hp.ne')] using
      q42 (inv_pos.mpr hp) (q45 p Z) le_rfl hw
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hzero).2 (d / 2) (half_pos hd)).exists
  let c : ℝ := 2 * ‖Z‖
  let q : ℝ := (m : ℝ) * c + 1
  have hq : 0 < q := by dsimp [q, c]; positivity
  let η := min (d / 2) (d ^ 2 / (4 * q))
  have hη : 0 < η := lt_min (half_pos hd) (div_pos (by positivity) (by positivity))
  have hη₁ : η ≤ d / 2 := min_le_left _ _
  have hη₂ : q * η ≤ d ^ 2 / 4 := by
    have h := min_le_right (d / 2) (d ^ 2 / (4 * q))
    have h' := (le_div_iff₀ (show 0 < 4 * q by positivity)).1 h
    change η * (4 * q) ≤ d ^ 2 at h'
    linarith [show η * (4 * q) = 4 * (q * η) by ring]
  obtain ⟨V, hV, happrox⟩ := q20 Z hZ.1 hη
  let := hV
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let T := Z.comp V.subtypeL
  let r := min m (finrank 𝕜 V)
  let u : Fin r → H := fun i ↦ (q32 T (Fin.castLE (min_le_right _ _) i) : V)
  have hu : Orthonormal 𝕜 u := by
    have h := (q32 T).orthonormal.comp (Fin.castLE (min_le_right m (finrank 𝕜 V)))
      (Fin.castLE_injective _)
    exact V.subtypeₗᵢ.orthonormal_comp_iff.mpr h
  refine ⟨r, u, hu, ?_⟩
  have hr : singular Z r < d / 2 := by
    rcases le_total m (finrank 𝕜 V) with h | h
    · simpa [r, min_eq_left h] using hm
    · have hr' : r = finrank 𝕜 V := min_eq_right h
      rw [hr']
      have h0 : singular T (finrank 𝕜 V) = 0 := by
        refine le_antisymm ?_ (q6 _ _)
        simpa using (q7 (A := T) (q18 T))
      have h := q21 Z V (finrank 𝕜 V)
      change singular Z (finrank 𝕜 V) ≤ singular T (finrank 𝕜 V) + _ at h
      rw [h0, zero_add] at h
      exact h.trans_lt (happrox.trans_le hη₁)
  have hu_norm (i : Fin r) : ‖Z (u i)‖ ^ 2 = singular T i.val ^ 2 := by
    let j : Fin (finrank 𝕜 V) := Fin.castLE (min_le_right m (finrank 𝕜 V)) i
    change ‖T (q32 T j)‖ ^ 2 = singular T j.val ^ 2
    rw [q38, q39]
  have hgap (i : Fin r) : singular Z i.val ^ 2 - singular T i.val ^ 2 ≤ c * η := by
    have hs := q17 Z V i.val
    change singular T i.val ≤ singular Z i.val at hs
    have h := q21 Z V i.val
    change singular Z i.val ≤ singular T i.val + _ at h
    have h₁ : singular Z i.val - singular T i.val ≤ η := by linarith
    have h₂ : singular Z i.val + singular T i.val ≤ c := by
      dsimp [c]
      linarith [q11 Z i.val]
    calc
      _ = (singular Z i.val - singular T i.val) * (singular Z i.val + singular T i.val) := by ring
      _ ≤ c * η := by
        rw [mul_comm]
        exact mul_le_mul h₂ h₁ (sub_nonneg.2 hs) (by dsimp [c]; positivity)
  have hsum : (∑ i : Fin r, (singular Z i.val ^ 2 - singular T i.val ^ 2)) ≤ d ^ 2 / 4 := by
    calc
      _ ≤ ∑ _ : Fin r, c * η := Finset.sum_le_sum fun i _ ↦ hgap i
      _ = (r : ℝ) * c * η := by simp; ring
      _ ≤ q * η := by
        have hrm : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (min_le_left m (finrank 𝕜 V))
        exact mul_le_mul_of_nonneg_right (by dsimp [q]; nlinarith [show 0 ≤ c by dsimp [c]; positivity]) hη.le
      _ ≤ _ := hη₂
  rw [Finset.sum_sub_distrib] at hsum
  unfold q49
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun j ↦ singular Z j ^ 2)]
  simp_rw [hu_norm]
  have hr' : singular Z r ^ 2 ≤ d ^ 2 / 4 := by
    nlinarith [q6 Z r]
  linarith [sq_pos_of_pos hd]

private theorem q52 [CompleteSpace H] [CompleteSpace K]
    {p : ℝ} (hp : 0 < p) {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} (hZ : InSchatten p Z)
    (hstrong : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x)))
    (hs : ∀ i, Tendsto (fun n ↦ singular (A n) i) atTop (𝓝 (singular Z i))) :
    Tendsto (fun n ↦ ‖A n - Z‖) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun r hr ↦ Eventually.of_forall fun n ↦ hr.trans_le (norm_nonneg _), ?_⟩
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨r, u, hu, hdef⟩ := q51 hp Z hZ hd
  let V := q24 (𝕜 := 𝕜) u
  let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (finite_range u)
  have hlimit : Tendsto (fun n ↦ q49 u (A n)) atTop (𝓝 (q49 u Z)) := by
    unfold q49
    exact (tendsto_finsetSum _ fun j _ ↦ (hs j).pow 2).sub
      (tendsto_finsetSum _ fun i _ ↦ (hstrong (u i)).norm.pow 2)
  have he := (tendsto_order.1 hlimit).2 _ hdef
  have hrstr : Tendsto (fun n ↦ (A n).comp V.subtypeL) atTop (𝓝 (Z.comp V.subtypeL)) :=
    q22 fun x ↦ hstrong x
  have hsmall := (Metric.tendsto_nhds.mp hrstr) d hd
  have hZc := q50 hu Z hd.le hdef.le
  filter_upwards [he, hsmall] with n hn hn'
  have hAc := q50 hu (A n) hd.le hn.le
  have hVsmall : ‖(A n - Z).comp V.starProjection‖ ≤ d := by
    have hh : (A n - Z).comp V.starProjection =
        ((A n).comp V.subtypeL - Z.comp V.subtypeL).comp V.orthogonalProjectionOnto := by
      ext x
      rfl
    rw [dist_eq_norm] at hn'
    rw [hh]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left V.orthogonalProjectionOnto_norm_le (norm_nonneg _)).trans
        (by simpa using hn'.le))
  have heq : A n - Z = (A n - Z).comp V.starProjection +
      ((A n).comp Vᗮ.starProjection - Z.comp Vᗮ.starProjection) := by
    ext x
    have hx := V.starProjection_add_starProjection_orthogonal x
    change A n x - Z x =
      (A n (V.starProjection x) - Z (V.starProjection x)) +
        (A n (Vᗮ.starProjection x) - Z (Vᗮ.starProjection x))
    rw [show A n x = A n (V.starProjection x) + A n (Vᗮ.starProjection x) by rw [← map_add, hx],
      show Z x = Z (V.starProjection x) + Z (Vᗮ.starProjection x) by rw [← map_add, hx]]
    abel
  calc
    ‖A n - Z‖ ≤ ‖(A n - Z).comp V.starProjection‖ +
        (‖(A n).comp Vᗮ.starProjection‖ + ‖Z.comp Vᗮ.starProjection‖) := by
      conv_lhs => rw [heq]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ d + (d + d) := add_le_add hVsmall (add_le_add hAc hZc)
    _ < ε := by dsimp [d]; linarith

private theorem q53 {p : ℝ} (hp : 0 < p) (A B : H →L[𝕜] K) (i : ℕ) :
    q44 p (A - B) (2 * i) ≤ (2 : ℝ) ^ p * (q44 p A i + q44 p B i) := by
  have hab : singular (A - B) (2 * i) ≤ singular A i + singular B i := by
    rw [two_mul]
    exact q15 A B i i
  let m := max (singular A i) (singular B i)
  have hma : singular A i ≤ m := le_max_left _ _
  have hmb : singular B i ≤ m := le_max_right _ _
  have hm0 : 0 ≤ m := (q6 _ _).trans hma
  have hmax : m ^ p ≤ q44 p A i + q44 p B i := by
    rcases le_total (singular A i) (singular B i) with h | h
    · change (max _ _) ^ p ≤ _
      rw [max_eq_right h]
      exact le_add_of_nonneg_left (q45 p A i)
    · change (max _ _) ^ p ≤ _
      rw [max_eq_left h]
      exact le_add_of_nonneg_right (q45 p B i)
  calc
    _ ≤ (2 * m) ^ p := Real.rpow_le_rpow (q6 _ _) (by linarith) hp.le
    _ = (2 : ℝ) ^ p * m ^ p := Real.mul_rpow (by norm_num) hm0
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

private theorem q54 {p : ℝ} (hp : 0 < p) (A B : H →L[𝕜] K) (i : ℕ) :
    q44 p (A - B) (2 * i + 1) ≤ (2 : ℝ) ^ p * (q44 p A i + q44 p B i) :=
  (Real.rpow_le_rpow (q6 _ _) (q10 _ (Nat.le_succ _)) hp.le).trans
    (q53 hp A B i)

private noncomputable def q55 (p : ℝ) (A : H →L[𝕜] K) (m : ℕ) : ℝ :=
  ∑' k, q44 p A (k + m)

private theorem q56 {p : ℝ} {A : H →L[𝕜] K} (hA : InSchatten p A) (m : ℕ) :
    Summable (fun k ↦ q44 p A (k + m)) :=
  (summable_nat_add_iff m).2 hA.2

set_option maxHeartbeats 600000 in
private theorem q57 {p : ℝ} (hp : 0 < p) {A B : H →L[𝕜] K}
    (hA : InSchatten p A) (hB : InSchatten p B) (m : ℕ) :
    Summable (fun k ↦ q44 p (A - B) (k + 2 * m)) ∧
      q55 p (A - B) (2 * m) ≤ 2 * (2 : ℝ) ^ p * (q55 p A m + q55 p B m) := by
  let f := fun k ↦ q44 p (A - B) (k + 2 * m)
  let g := fun k ↦ (2 : ℝ) ^ p * (q44 p A (k + m) + q44 p B (k + m))
  have hg : Summable g := ((q56 hA m).add (q56 hB m)).mul_left _
  have he (k : ℕ) : f (2 * k) ≤ g k := by
    change q44 p (A - B) (2 * k + 2 * m) ≤ g k
    rw [← Nat.mul_add]
    exact q53 hp A B (k + m)
  have ho (k : ℕ) : f (2 * k + 1) ≤ g k := by
    change q44 p (A - B) (2 * k + 1 + 2 * m) ≤ g k
    rw [show 2 * k + 1 + 2 * m = 2 * (k + m) + 1 by omega]
    exact q54 hp A B (k + m)
  have hes : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hg.of_nonneg_of_le (fun k ↦ q45 p (A - B) (2 * k + 2 * m)) he
  have hos : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hg.of_nonneg_of_le (fun k ↦ q45 p (A - B) (2 * k + 1 + 2 * m)) ho
  refine ⟨Summable.even_add_odd (f := f) hes hos, ?_⟩
  change ∑' k, f k ≤ _
  rw [(HasSum.even_add_odd (f := f) hes.hasSum hos.hasSum).tsum_eq]
  have hsum := add_le_add (hes.tsum_le_tsum he hg) (hos.tsum_le_tsum ho hg)
  have hg' : ∑' k, g k = (2 : ℝ) ^ p * (q55 p A m + q55 p B m) := by
    dsimp [g, q55]
    rw [tsum_mul_left, (q56 hA m).tsum_add (q56 hB m)]
  rw [hg'] at hsum
  linarith

private theorem InSchatten.sub {p : ℝ} (hp : 0 < p) {A B : H →L[𝕜] K}
    (hA : InSchatten p A) (hB : InSchatten p B) : InSchatten p (A - B) := by
  refine ⟨hA.1.sub hB.1, ?_⟩
  simpa only [q44, Nat.mul_zero, Nat.add_zero] using (q57 hp hA hB 0).1

private theorem q58 {p : ℝ} {A : H →L[𝕜] K} (hA : InSchatten p A) (m : ℕ) :
    (∑ i ∈ Finset.range m, q44 p A i) + q55 p A m = ∑' i, q44 p A i :=
  (show Summable (q44 p A) from hA.2).sum_add_tsum_nat_add m

private theorem q59 {p : ℝ} {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K}
    (hA : ∀ n, InSchatten p (A n)) (hZ : InSchatten p Z)
    (htotal : Tendsto (fun n ↦ ∑' i, q44 p (A n) i) atTop (𝓝 (∑' i, q44 p Z i)))
    (hcoord : ∀ i, Tendsto (fun n ↦ q44 p (A n) i) atTop (𝓝 (q44 p Z i))) (m : ℕ) :
    Tendsto (fun n ↦ q55 p (A n) m) atTop (𝓝 (q55 p Z m)) := by
  have he (T : H →L[𝕜] K) (hT : InSchatten p T) :
      (∑' i, q44 p T i) - (∑ i ∈ Finset.range m, q44 p T i) = q55 p T m := by
    linarith only [q58 hT m]
  simpa only [he _ hZ, fun n ↦ he (A n) (hA n)] using
    htotal.sub (tendsto_finsetSum (Finset.range m) fun i _ ↦ hcoord i)

private theorem q60 {p : ℝ} (hp : 0 < p)
    {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K} (hA : ∀ n, InSchatten p (A n))
    (hZ : InSchatten p Z)
    (htotal : Tendsto (fun n ↦ ∑' i, q44 p (A n) i) atTop (𝓝 (∑' i, q44 p Z i)))
    (hcoord : ∀ i, Tendsto (fun n ↦ q44 p (A n) i) atTop (𝓝 (q44 p Z i)))
    (hop : Tendsto (fun n ↦ ‖A n - Z‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ schattenNorm p (A n - Z)) atTop (𝓝 0) := by
  have hzero (i : ℕ) : Tendsto (fun n ↦ q44 p (A n - Z) i) atTop (𝓝 0) := by
    have hs := squeeze_zero (fun n ↦ q6 (A n - Z) i)
      (fun n ↦ q11 (A n - Z) i) hop
    simpa only [q44, Real.zero_rpow hp.ne'] using
      q42 hp (fun n ↦ q6 (A n - Z) i) le_rfl hs
  have hsum : Tendsto (fun n ↦ ∑' i, q44 p (A n - Z) i) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun r hr ↦ Eventually.of_forall fun n ↦ hr.trans_le (tsum_nonneg (q45 _ _)), ?_⟩
    intro ε hε
    let C := 2 * (2 : ℝ) ^ p
    have hC : 0 < C := by dsimp [C]; positivity
    let δ := ε / (4 * C)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hz0 : Tendsto (fun m ↦ q55 p Z m) atTop (𝓝 0) := by
      have hzsum := (show Summable (q44 p Z) from hZ.2).hasSum.tendsto_sum_nat
      have he (m : ℕ) : (∑' i, q44 p Z i) - (∑ i ∈ Finset.range m, q44 p Z i) = q55 p Z m :=
        by linarith only [q58 hZ m]
      simpa only [he, sub_self] using (tendsto_const_nhds (x := ∑' i, q44 p Z i)).sub hzsum
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hz0).2 δ hδ).exists
    have hsmall := (tendsto_order.1 (q59 hA hZ htotal hcoord m)).2 δ hm
    have hfin : Tendsto (fun n ↦ ∑ i ∈ Finset.range (2 * m), q44 p (A n - Z) i)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (2 * m)) (fun i _ ↦ hzero i)
    have he := (tendsto_order.1 hfin).2 (ε / 2) (half_pos hε)
    filter_upwards [hsmall, he] with n hn hpref
    have ht := (q57 hp (hA n) hZ m).2
    change q55 p (A n - Z) (2 * m) ≤ C * (q55 p (A n) m + q55 p Z m) at ht
    have hmul : C * (q55 p (A n) m + q55 p Z m) < C * (δ + δ) :=
      mul_lt_mul_of_pos_left (add_lt_add hn hm) hC
    have hEq : C * (δ + δ) = ε / 2 := by
      dsimp [δ]
      field_simp
      <;> ring
    rw [hEq] at hmul
    rw [← q58 ((hA n).sub hp hZ) (2 * m)]
    linarith
  have hpow : 0 < 1 / p := one_div_pos.mpr hp
  simpa only [schattenNorm, q44, Real.zero_rpow hpow.ne'] using
    q42 hpow (fun n ↦ tsum_nonneg (q45 p (A n - Z))) le_rfl hsum

private theorem q61 {p : ℝ} (hp : 0 < p) {A : H →L[𝕜] K}
    (hA : InSchatten p A) : ‖A‖ ≤ schattenNorm p A := by
  have h := (show Summable (q44 p A) from hA.2).le_tsum 0 (fun i _ ↦ q45 p A i)
  change singular A 0 ^ p ≤ ∑' i, q44 p A i at h
  rw [q12] at h
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg A) p) h (inv_nonneg.mpr hp.le)
  rw [Real.rpow_rpow_inv (norm_nonneg A) hp.ne'] at h'
  simpa only [schattenNorm, q44, one_div] using h'

private theorem q62 {p : ℝ} (hp : 0 < p) {A : ℕ → H →L[𝕜] K} {Z : H →L[𝕜] K}
    (hA : ∀ n, InSchatten p (A n)) (hZ : InSchatten p Z) (hne : Z ≠ 0) :
    ∃ B : ℕ → H →L[𝕜] K, (∀ n, InSchatten p (B n)) ∧
      (∀ n k, singular (B n) k = singular (A n) k) ∧
      (∀ n, InSchatten p (B n - Z)) ∧
      ¬ Tendsto (fun n ↦ schattenNorm p (B n - Z)) atTop (𝓝 0) := by
  let B := fun n ↦ if ‖Z‖ ≤ ‖A n - Z‖ then A n else -A n
  have hsing (n k : ℕ) : singular (B n) k = singular (A n) k := by
    dsimp only [B]
    split_ifs
    · rfl
    · exact q13 _ _
  have hb (n : ℕ) : InSchatten p (B n) := by
    refine ⟨?_, ?_⟩
    · dsimp only [B]
      split_ifs
      · exact (hA n).1
      · exact (hA n).1.neg
    · simp_rw [hsing n]
      exact (hA n).2
  have hdiff (n : ℕ) : InSchatten p (B n - Z) := (hb n).sub hp hZ
  have hlarge (n : ℕ) : ‖Z‖ ≤ ‖B n - Z‖ := by
    dsimp only [B]
    split_ifs with h
    · exact h
    · have hadd := norm_add_le (A n - Z) (-A n - Z)
      have hsum : A n - Z + (-A n - Z) = -(Z + Z) := by abel
      rw [hsum, norm_neg, ← two_smul 𝕜 Z, norm_smul] at hadd
      rw [RCLike.norm_two] at hadd
      linarith [lt_of_not_ge h]
  refine ⟨B, hb, hsing, hdiff, ?_⟩
  intro hlim
  have hpos : 0 < ‖Z‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 _ hpos).exists
  exact (not_lt_of_ge ((hlarge n).trans (q61 hp (hdiff n)))) hn

end OMA.S_mo_348514

open OMA.S_mo_348514 in
theorem OMA.solution : type_of% @OMA.S_mo_348514.main := by
  intro 𝕜 H K _ _ _ _ _ _ _ _ _ p hp A Z hA hZ hNorm
  constructor
  · intro hstrong
    have htotal := q46 hp hNorm
    have hweights := q47 hp hA hZ hstrong htotal
    have hsing : ∀ i, Tendsto (fun n ↦ singular (A n) i) atTop (𝓝 (singular Z i)) :=
      fun i ↦ q48 hp (hweights i)
    have hop := q52 hp hZ hstrong hsing
    exact ⟨fun n ↦ (hA n).sub hp hZ, q60 hp hA hZ htotal hweights hop⟩
  · constructor
    · intro hz B _ hspec
      subst Z
      have hn (n : ℕ) : schattenNorm p (B n) = schattenNorm p (A n) := by
        unfold schattenNorm
        simp_rw [hspec n]
      have hs0 (k : ℕ) : singular (0 : H →L[𝕜] K) k = 0 :=
        le_antisymm (by simpa using q11 (0 : H →L[𝕜] K) k) (q6 _ _)
      have h0 : schattenNorm p (0 : H →L[𝕜] K) = 0 := by
        unfold schattenNorm
        simp only [hs0, Real.zero_rpow hp.ne', tsum_zero, Real.zero_rpow (one_div_pos.mpr hp).ne']
      simpa only [sub_zero, hn, h0] using hNorm
    · intro h
      by_contra hz
      obtain ⟨B, hB, hspec, _, hbad⟩ := q62 hp hA hZ hz
      exact hbad (h B hB hspec)
