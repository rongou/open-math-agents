import OMAStatements.S_mo_242599

/-
Crux. For every 𝕜 : Type with RCLike 𝕜 and every strictly singular
T : C(unitInterval, 𝕜) →L[𝕜] C(unitInterval, 𝕜), there is a finite Borel
measure μ on unitInterval such that for every ε : ℝ with ε > 0 there
is δ : ℝ with δ > 0 such that for every f : C(unitInterval, 𝕜),
if ‖f‖ ≤ 1 and ∫ x, ‖f x‖ ∂μ < δ, then ‖T f‖ ≤ ε.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open OMA.S_mo_242599

noncomputable section

section General

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private def WeakNull (u : ℕ → E) : Prop :=
  ∀ l : StrongDual 𝕜 E, Tendsto (fun n => l (u n)) atTop (𝓝 0)

private lemma WeakNull.map {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u : ℕ → E} (hu : WeakNull (𝕜 := 𝕜) u)
    (A : E →L[𝕜] F) : WeakNull (𝕜 := 𝕜) (A ∘ u) :=
  fun l => hu (l.comp A)

private lemma WeakNull.subseq {u : ℕ → E} (hu : WeakNull (𝕜 := 𝕜) u)
    {f : ℕ → ℕ} (hf : StrictMono f) : WeakNull (𝕜 := 𝕜) (u ∘ f) :=
  fun l => (hu l).comp hf.tendsto_atTop

private def WeakCauchyImage (T : E →L[𝕜] E) : Prop :=
  ∀ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) →
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ l : StrongDual 𝕜 E, CauchySeq (fun n => l (T (u (f n))))

private lemma compact_of_totallyBounded [CompleteSpace E] (T : E →L[𝕜] E)
    (h : TotallyBounded (T '' Metric.closedBall 0 1)) : IsCompactOperator (T : E → E) := by
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
    zero_lt_one).2 (h.closure.isCompact_of_isClosed isClosed_closure)

private lemma separated_unit_sequence [CompleteSpace E] {T : E →L[𝕜] E}
    (h : ¬IsCompactOperator (T : E → E)) :
    ∃ (ε : ℝ) (u : ℕ → E), 0 < ε ∧ (∀ n, ‖u n‖ ≤ 1) ∧
      ∀ i j, i < j → ε ≤ dist (T (u i)) (T (u j)) := by
  classical
  have htb : ¬TotallyBounded (T '' Metric.closedBall 0 1) :=
    fun h' => h (compact_of_totallyBounded T h')
  rw [Metric.totallyBounded_iff] at htb
  push_neg at htb
  obtain ⟨ε, hε, hcover⟩ := htb
  have hstep (s : Finset E) : ∃ x : E, ‖x‖ ≤ 1 ∧
      ∀ y ∈ s, ε ≤ dist (T y) (T x) := by
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := Set.not_subset.mp (hcover (T '' (s : Set E)) (s.finite_toSet.image T))
    refine ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, ?_⟩
    intro y hy
    by_contra! hd
    exact hz (mem_iUnion₂.mpr ⟨T y, mem_image_of_mem T hy, by simpa [Metric.mem_ball, dist_comm] using hd⟩)
  obtain ⟨u, hu, hsep⟩ := exists_seq_of_forall_finset_exists (fun x : E => ‖x‖ ≤ 1)
    (fun y x : E => ε ≤ dist (T y) (T x)) (fun s _ => hstep s)
  exact ⟨ε, u, hε, hu, fun i j hij => hsep i j hij⟩

private lemma weak_null_witness [CompleteSpace E] {S T : E →L[𝕜] E}
    (hT : WeakCauchyImage T) (hST : ¬IsCompactOperator (S.comp T : E → E)) :
    ∃ (u : ℕ → E) (c C : ℝ), WeakNull (𝕜 := 𝕜) u ∧
      0 < c ∧ (∀ n, ‖u n‖ ≤ C) ∧ ∀ n, c ≤ ‖S (u n)‖ := by
  obtain ⟨c, x, hc, hx, hsep⟩ := separated_unit_sequence hST
  obtain ⟨f, hf, hC⟩ := hT x hx
  let u (n : ℕ) := T (x (f (2*n))) - T (x (f (2*n+1)))
  refine ⟨u, c, ‖T‖ + ‖T‖, ?_, hc, ?_, ?_⟩
  · intro l
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hC l) ε hε
    refine ⟨N, fun n hn => ?_⟩
    simpa [u, dist_eq_norm] using hN (2*n) (by omega) (2*n+1) (by omega)
  · intro n
    have hnorm (k : ℕ) : ‖T (x k)‖ ≤ ‖T‖ := calc
      ‖T (x k)‖ ≤ ‖T‖ * ‖x k‖ := T.le_opNorm _
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)
      _ = ‖T‖ := mul_one _
    exact (norm_sub_le _ _).trans (add_le_add (hnorm _) (hnorm _))
  · intro n
    simpa [u, dist_eq_norm] using hsep _ _ (hf (Nat.lt_succ_self (2*n)))

private def coeffNorm (q : ℝ) (s : Finset ℕ) (a : ℕ → 𝕜) : ℝ :=
  (∑ i ∈ s, ‖a i‖ ^ q) ^ q⁻¹

private def IsEquivalentToLpBasis (q : ℝ) (u : ℕ → E) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * coeffNorm q s a ≤ ‖∑ i ∈ s, a i • u i‖ ∧
      ‖∑ i ∈ s, a i • u i‖ ≤ C * coeffNorm q s a

private lemma IsEquivalentToLpBasis.subseq {q : ℝ} {u : ℕ → E}
    (h : IsEquivalentToLpBasis (𝕜 := 𝕜) q u) {f : ℕ → ℕ} (hf : Function.Injective f) :
    IsEquivalentToLpBasis (𝕜 := 𝕜) q (u ∘ f) := by
  obtain ⟨c, C, hc, hC, hu⟩ := h
  refine ⟨c, C, hc, hC, fun s a => ?_⟩
  have h' := hu (s.map ⟨f, hf⟩) (Function.extend f a 0)
  simpa only [coeffNorm, Finset.sum_map, Function.Embedding.coeFn_mk, hf.extend_apply,
    Function.comp_apply] using h'

private lemma IsEquivalentToLpBasis.independent {q : ℝ} {u : ℕ → E}
    (h : IsEquivalentToLpBasis (𝕜 := 𝕜) q u) (hq : 0 < q) : LinearIndependent 𝕜 u := by
  obtain ⟨c, C, hc, hC, hu⟩ := h
  refine linearIndependent_iff'.mpr fun s a hs i hi => ?_
  by_contra hne
  have hp : 0 < ‖a i‖ ^ q := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
  have hsum : 0 < ∑ j ∈ s, ‖a j‖ ^ q :=
    hp.trans_le (Finset.single_le_sum (f := fun j => ‖a j‖ ^ q) (fun j _ =>
      Real.rpow_nonneg (norm_nonneg _) _) hi)
  have hpos : 0 < c * coeffNorm q s a := mul_pos hc (Real.rpow_pos_of_pos hsum _)
  simpa [hs, hpos.not_ge] using (hu s a).1

private lemma not_singular_of_lower_bound_on_span {u : ℕ → E} (h : LinearIndependent 𝕜 u)
    {A : E →L[𝕜] E} {d : ℝ} (hd : 0 < d)
    (hlower : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      d * ‖∑ i ∈ s, a i • u i‖ ≤ ‖A (∑ i ∈ s, a i • u i)‖) :
    ¬IsStrictlySingular A := by
  let M := Submodule.span 𝕜 (range u)
  let N := M.topologicalClosure
  have hspan (x : E) (hx : x ∈ M) : d * ‖x‖ ≤ ‖A x‖ := by
    change x ∈ Submodule.span 𝕜 (range u) at hx
    rw [← Finsupp.range_linearCombination] at hx
    obtain ⟨a, rfl⟩ := hx
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hlower a.support a
  have hN : ¬FiniteDimensional 𝕜 N := by
    intro hfin
    letI := hfin
    let v (i : ℕ) : N :=
      ⟨u i, M.le_topologicalClosure (Submodule.subset_span (mem_range_self i))⟩
    have hv : LinearIndependent 𝕜 v := LinearIndependent.of_comp N.subtype h
    letI : Finite ℕ := hv.finite
    exact not_finite ℕ
  intro hSS
  refine hSS N M.isClosed_topologicalClosure hN ⟨d, hd, fun x => ?_⟩
  have hx := x.property
  change (x : E) ∈ M.topologicalClosure at hx
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  exact closure_minimal (fun z hz => hspan z hz)
    (isClosed_le (continuous_const.mul continuous_norm) (A.continuous.norm)) hx

private lemma not_singular_of_same_power {q : ℝ} {u : ℕ → E}
    {A : E →L[𝕜] E} (hq : 0 < q) (hu : IsEquivalentToLpBasis (𝕜 := 𝕜) q u)
    (hAu : IsEquivalentToLpBasis (𝕜 := 𝕜) q (A ∘ u)) : ¬IsStrictlySingular A := by
  have hi := hu.independent hq
  obtain ⟨c, C, hc, hC, h⟩ := hu
  obtain ⟨c', C', hc', hC', h'⟩ := hAu
  refine not_singular_of_lower_bound_on_span hi (div_pos hc' hC) fun s a => ?_
  calc
    (c' / C) * ‖∑ i ∈ s, a i • u i‖ ≤ (c' / C) * (C * coeffNorm q s a) :=
      mul_le_mul_of_nonneg_left (h s a).2 (div_pos hc' hC).le
    _ = c' * coeffNorm q s a := by field_simp
    _ ≤ ‖A (∑ i ∈ s, a i • u i)‖ := by
      simpa [map_sum, map_smul] using (h' s a).1

private lemma power_le_of_map {q r : ℝ} {u : ℕ → E}
    {A : E →L[𝕜] E} (hq : 0 < q) (hr : 0 < r)
    (hu : IsEquivalentToLpBasis (𝕜 := 𝕜) q u) (hAu : IsEquivalentToLpBasis (𝕜 := 𝕜) r (A ∘ u)) : q ≤ r := by
  obtain ⟨c, C, _, hC, h⟩ := hu
  obtain ⟨c', C', hc', _, h'⟩ := hAu
  by_contra! hrq
  have hexp : 0 < r⁻¹ - q⁻¹ := sub_pos.mpr ((inv_lt_inv₀ hq hr).2 hrq)
  have hb (n : ℕ) : c' * (n : ℝ) ^ r⁻¹ ≤ (‖A‖ * C) * (n : ℝ) ^ q⁻¹ := by
    have hupper := (h (Finset.range n) (fun _ => 1)).2
    have hlower := (h' (Finset.range n) (fun _ => 1)).1
    simp only [coeffNorm, norm_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul,
      Finset.card_range, mul_one, one_smul, Function.comp_apply] at hupper hlower
    calc
      _ ≤ ‖∑ i ∈ Finset.range n, A (u i)‖ := hlower
      _ ≤ ‖A‖ * ‖∑ i ∈ Finset.range n, u i‖ := by simpa [map_sum] using A.le_opNorm (∑ i ∈ Finset.range n, u i)
      _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hupper (norm_nonneg A)
  let b := (‖A‖ * C) / c'
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (b ^ (r⁻¹ - q⁻¹)⁻¹))
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hn.le)
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (norm_nonneg _) hC.le) hc'.le
  have hgrowth : b < (n : ℝ) ^ (r⁻¹ - q⁻¹) := by
    have ht := Real.rpow_lt_rpow (Real.rpow_nonneg hb0 _)
      ((le_max_right 1 _).trans_lt hn) hexp
    rwa [← Real.rpow_mul hb0, inv_mul_cancel₀ hexp.ne', Real.rpow_one] at ht
  have heq : r⁻¹ = (r⁻¹ - q⁻¹) + q⁻¹ := by ring
  have hbound := hb n
  rw [heq, Real.rpow_add hn0] at hbound
  have hbound' : c' * (n : ℝ) ^ (r⁻¹ - q⁻¹) ≤ ‖A‖ * C :=
    le_of_mul_le_mul_right (by simpa [mul_assoc] using hbound) (Real.rpow_pos_of_pos hn0 _)
  exact hgrowth.not_ge ((le_div_iff₀ hc').mpr (by simpa [mul_comm] using hbound'))

end General

section Hilbert

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

open scoped InnerProductSpace

private lemma hilbert_large_on_orthogonal {T : E →L[𝕜] E} {ε : ℝ}
    (hε : 0 < ε) (hT : ∀ A : E →L[𝕜] E, IsCompactOperator (A : E → E) → ε ≤ ‖T - A‖)
    (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] :
    ∃ x : E, x ∈ Mᗮ ∧ ‖x‖ = 1 ∧ ε / 2 ≤ ‖T x‖ := by
  by_contra! h
  have hcompact : IsCompactOperator ((T.comp M.starProjection) : E → E) :=
    (isCompactOperator_of_locallyCompactSpace_dom M.orthogonalProjectionOnto).continuous_comp
      (T.continuous.comp M.subtypeL.continuous)
  have hbound := hT (T.comp M.starProjection) hcompact
  suffices ‖T - T.comp M.starProjection‖ ≤ ε/2 by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := Mᗮ.starProjection x
  have hyM : y ∈ Mᗮ := Mᗮ.starProjection_apply_mem x
  have hyx : ‖y‖ ≤ ‖x‖ := Mᗮ.norm_starProjection_apply_le x
  have heq : (T - T.comp M.starProjection) x = T y := by
    simp [y, Submodule.starProjection_orthogonal, map_sub]
  rw [heq]
  by_cases hy : y = 0
  · simp [hy]
    positivity
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let z := (↑(‖y‖⁻¹) : 𝕜) • y
  have hz : ‖z‖ = 1 := by
    rw [show ‖z‖ = ‖(↑(‖y‖⁻¹) : 𝕜)‖ * ‖y‖ from norm_smul _ _,
      RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hzT := h z (Mᗮ.smul_mem _ hyM) hz
  have hnorm : ‖T z‖ = ‖T y‖ / ‖y‖ := by
    simp [z, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hp.le), div_eq_inv_mul]
  rw [hnorm] at hzT
  exact ((div_lt_iff₀ hp).mp hzT).le.trans (mul_le_mul_of_nonneg_left hyx (by positivity))

private lemma norm_sq_sum_orthogonal (u : ℕ → E)
    (hu : Pairwise fun i j => ⟪u i, u j⟫_𝕜 = 0) (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ s, a i • u i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 * ‖u i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hinner : ⟪a i • u i, ∑ j ∈ s, a j • u j⟫_𝕜 = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [inner_smul_left, inner_smul_right, hu (show i ≠ j from fun h => hi (h.symm ▸ hj)), mul_zero, mul_zero]
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      show _ ^ 2 = ‖a i • u i‖ ^ 2 + ‖∑ j ∈ s, a j • u j‖ ^ 2 by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner,
      ih, norm_smul, mul_pow]

private lemma hilbert_compact_of_singular (T : E →L[𝕜] E)
    (hT : IsStrictlySingular T) : IsCompactOperator (T : E → E) := by
  classical
  by_contra hcompact
  have ho : IsOpen {A : E →L[𝕜] E | ¬ IsCompactOperator (A : E → E)} :=
    isClosed_setOf_isCompactOperator.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho T hcompact
  have hsep (A : E →L[𝕜] E) (hA : IsCompactOperator (A : E → E)) : ε ≤ ‖T - A‖ := by
    by_contra! hlt
    apply hball _ hA
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
  let P := fun x : E => ‖x‖ = 1 ∧ ε / 2 ≤ ‖T x‖
  let R := fun x y : E => ⟪x, y⟫_𝕜 = 0 ∧ ⟪T x, T y⟫_𝕜 = 0
  letI : Std.Symm R := ⟨fun x y ⟨hxy, hTxy⟩ =>
    ⟨inner_eq_zero_symm.mp hxy, inner_eq_zero_symm.mp hTxy⟩⟩
  have hstep (s : Finset E) (_ : ∀ x ∈ s, P x) : ∃ y, P y ∧ ∀ x ∈ s, R x y := by
    let t := s ∪ s.image (fun x => T.adjoint (T x))
    let M := Submodule.span 𝕜 (t : Set E)
    letI : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 t.finite_toSet
    obtain ⟨y, hy, hyn, hyT⟩ := hilbert_large_on_orthogonal hε hsep M
    refine ⟨y, ⟨hyn, hyT⟩, fun x hx => ⟨?_, ?_⟩⟩
    · exact (M.mem_orthogonal y).mp hy x (Submodule.subset_span (Finset.mem_union_left _ hx))
    · rw [← T.adjoint_inner_left]
      exact (M.mem_orthogonal y).mp hy _ (Submodule.subset_span
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨u, hu, hr⟩ := exists_seq_of_forall_finset_exists' P R hstep
  have huO : Orthonormal 𝕜 u := ⟨fun i => (hu i).1, fun _ _ h => (hr h).1⟩
  apply not_singular_of_lower_bound_on_span huO.linearIndependent (show 0 < ε/2 by positivity) _ hT
  intro s a
  have hinput : ‖∑ i ∈ s, a i • u i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
    simpa only [(hu _).1, one_pow, mul_one] using
      norm_sq_sum_orthogonal u huO.2 s a
  have houtput : ‖T (∑ i ∈ s, a i • u i)‖ ^ 2 =
      ∑ i ∈ s, ‖a i‖ ^ 2 * ‖T (u i)‖ ^ 2 := by
    simpa only [Function.comp_apply, map_sum, map_smul] using
      norm_sq_sum_orthogonal (T ∘ u) (fun _ _ h => (hr h).2) s a
  have hsq : (ε / 2 * ‖∑ i ∈ s, a i • u i‖) ^ 2 ≤ ‖T (∑ i ∈ s, a i • u i)‖ ^ 2 := by
    rw [mul_pow, hinput, houtput, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm ((ε / 2) ^ 2)]
      exact mul_le_mul_of_nonneg_left (by gcongr; exact (hu i).2) (sq_nonneg _)
  nlinarith [norm_nonneg (T (∑ i ∈ s, a i • u i)),
    show 0 ≤ ε / 2 * ‖∑ i ∈ s, a i • u i‖ by positivity]

private lemma compactProducts_hilbert : CompactProducts 𝕜 E :=
  fun S T hS _ => (hilbert_compact_of_singular S hS).comp_clm T

end Hilbert

private lemma select_subsequence (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ i j a, ∀ᶠ b : ℕ in atTop, R i j a b) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j i, j < i → R i j (f j) (f i) := by
  classical
  have step (i : ℕ) (v : Fin i → ℕ) : ∃ k, ∀ j : Fin i, v j < k ∧ R i j (v j) k := by
    suffices ∀ᶠ k : ℕ in atTop, ∀ j : Fin i, v j < k ∧ R i j (v j) k from this.exists
    rw [Filter.eventually_all]
    intro j
    exact (eventually_gt_atTop (v j)).and (hR i j (v j))
  let F (i : ℕ) (prev : ∀ j, j < i → ℕ) := Classical.choose (step i (fun j => prev j j.isLt))
  let f : ℕ → ℕ := Nat.strongRec F
  have hf (i : ℕ) (j : Fin i) : f j < f i ∧ R i j (f j) (f i) := by
    have heq : f i = Classical.choose (step i (fun j => f j)) := by
      unfold f
      rw [Nat.strongRec_eq]
    have hr := Classical.choose_spec (step i (fun j => f j)) j
    exact heq ▸ hr
  exact ⟨f, fun i j hij => (hf j ⟨i, hij⟩).1, fun j i hji => (hf i ⟨j, hji⟩).2⟩

section Disjointization

variable {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
variable {μ : Measure α} [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma disjointApproximation (hp : p ≠ ⊤) (u : ℕ → Lp E p μ)
    (hu : TendstoInMeasure μ (fun n x => u n x) atTop 0)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ B : ℕ → Set α, (∀ i, MeasurableSet (B i)) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, eLpNorm (fun x => u (f i) x - (B i).indicator (u (f i)) x) p μ
          ≤ ENNReal.ofReal (2 * ε i) := by
  classical
  borelize E
  have hsmall (i k : ℕ) := (Lp.memLp (u k)).eLpNorm_indicator_le
    (Fact.out : 1 ≤ p) hp (hε i)
  choose δ hδ hδnorm using hsmall
  let A (i k : ℕ) := {x : α | ε i ≤ ‖u k x‖}
  have hA (i k : ℕ) : MeasurableSet (A i k) :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable (u k)).measurable.norm
  let w (n : ℕ) : ℝ≥0∞ := 2 ^ (-1 - n : ℤ)
  have hw (n : ℕ) : w n ≠ 0 := (ENNReal.zpow_pos (by norm_num) (by norm_num) _).ne'
  have hsumn : ∑' n, w n = 1 := ENNReal.tsum_two_zpow_neg_add_one
  have hlim (i : ℕ) : Tendsto (fun k => μ (A i k)) atTop (𝓝 0) := by
    simpa [A] using tendstoInMeasure_iff_norm.mp hu (ε i) (hε i)
  let R (i j a b : ℕ) := μ (A i b) ≤ w (i - (j + 1)) * ENNReal.ofReal (δ j a)
  have hR (i j a : ℕ) : ∀ᶠ b : ℕ in atTop, R i j a b := by
    exact ((hlim i).eventually_lt_const (pos_iff_ne_zero.mpr
      (mul_ne_zero (hw _) (ENNReal.ofReal_ne_zero_iff.mpr (hδ _ _))))).mono fun _ hk => hk.le
  obtain ⟨f, hf, hstep⟩ := select_subsequence R hR
  let U (i : ℕ) := ⋃ n : ℕ, A (i + 1 + n) (f (i + 1 + n))
  have hU (i : ℕ) : MeasurableSet (U i) := MeasurableSet.iUnion fun n => hA _ _
  have hUμ (i : ℕ) : μ (U i) ≤ ENNReal.ofReal (δ i (f i)) := by
    calc
      _ ≤ ∑' n : ℕ, μ (A (i + 1 + n) (f (i + 1 + n))) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, w n * ENNReal.ofReal (δ i (f i)) := by
        apply ENNReal.tsum_le_tsum
        intro n
        have hb := hstep i (i + 1 + n) (by omega)
        simpa [R] using hb
      _ = _ := by rw [ENNReal.tsum_mul_right, hsumn, one_mul]
  let B (i : ℕ) := A i (f i) \ U i
  have hB : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    have hlt (i j : ℕ) (hij : i < j) : Disjoint (B i) (B j) := by
      refine Set.disjoint_left.mpr fun x hx hy => hx.2 ?_
      exact Set.mem_iUnion.mpr ⟨j - (i+1), by
        have heq : i + 1 + (j - (i+1)) = j := by omega
        simpa only [heq] using hy.1⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  refine ⟨f, hf, B, fun i => (hA _ _).diff (hU i), hB, ?_⟩
  intro i
  let g : α → E := u (f i)
  let D := (A i (f i))ᶜ
  let H := A i (f i) ∩ U i
  have hD : MeasurableSet D := (hA _ _).compl
  have hH : MeasurableSet H := (hA _ _).inter (hU i)
  have hDn : eLpNorm (D.indicator g) p μ ≤ ENNReal.ofReal (ε i) := by
    have hpoint (x : α) : ‖D.indicator g x‖ ≤ ε i := by
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx]
        change ¬ ε i ≤ ‖u (f i) x‖ at hx
        exact (lt_of_not_ge hx).le
      · simpa [indicator_of_notMem hx] using (hε i).le
    simpa using eLpNorm_le_of_ae_bound (ae_of_all μ hpoint) (p := p)
  have hHn : eLpNorm (H.indicator g) p μ ≤ ENNReal.ofReal (ε i) :=
    hδnorm _ _ H hH ((measure_mono inter_subset_right).trans (hUμ i))
  have hpoint : (fun x => g x - (B i).indicator g x) =
      D.indicator g + H.indicator g := by
    funext x
    by_cases ha : x ∈ A i (f i) <;> by_cases hb : x ∈ U i <;>
      simp [B, D, H, ha, hb]
  rw [hpoint]
  calc
    _ ≤ eLpNorm (D.indicator g) p μ + eLpNorm (H.indicator g) p μ :=
      eLpNorm_add_le ((Lp.aestronglyMeasurable _).indicator hD)
        ((Lp.aestronglyMeasurable _).indicator hH) (Fact.out : 1 ≤ p)
    _ ≤ ENNReal.ofReal (ε i) + ENNReal.ofReal (ε i) := add_le_add hDn hHn
    _ = _ := by rw [← ENNReal.ofReal_add (hε i).le (hε i).le, two_mul]

end Disjointization

section DisjointBasis

variable {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
variable {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma norm_rpow_eq_integral (hp : p ≠ ⊤) (u : Lp 𝕜 p μ) :
    ‖u‖ ^ p.toReal = ∫ x, ‖u x‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpR := ENNReal.toReal_pos hp0 hp
  rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable u),
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp (Lp.aestronglyMeasurable u),
    ← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hpR.ne', Real.rpow_one]

private lemma disjoint_sum_norm (hp : p ≠ ⊤) {v : ℕ → Lp 𝕜 p μ}
    (g : ℕ → α → 𝕜) (hg : ∀ i, ⇑(v i) =ᵐ[μ] g i)
    {B : ℕ → Set α} (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hzg : ∀ i x, x ∉ B i → g i x = 0) (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ s, a i • v i‖ ^ p.toReal = ∑ i ∈ s, (‖a i‖ * ‖v i‖) ^ p.toReal := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpR := ENNReal.toReal_pos hp0 hp
  let w (i : ℕ) := a i • v i
  have hw := fun i => (Lp.coeFn_smul (a i) (v i)).trans ((hg i).const_smul (a i))
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ s, w i x = a i • g i x :=
    (eventually_all_finset s).mpr fun i _ => hw i
  change ‖∑ i ∈ s, w i‖ ^ p.toReal = _
  simp_rw [← norm_smul, ← show ∀ i, a i • v i = w i from fun _ => rfl,
    norm_rpow_eq_integral hp]
  rw [← integral_finsetSum s
    (fun i _ => (Lp.memLp (w i)).integrable_norm_rpow hp0 hp)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_fun_finsetSum s w, hall] with x hx ha
  rw [hx]
  by_cases h : ∃ j ∈ s, x ∈ B j
  · obtain ⟨j, hjs, hxj⟩ := h
    have hzero (i : ℕ) (his : i ∈ s) (hij : i ≠ j) : w i x = 0 := by
      have hxni : x ∉ B i := fun hxi => Set.disjoint_left.mp (hB hij) hxi hxj
      rw [ha i his, hzg i x hxni, smul_zero]
    have hs₁ : (∑ i ∈ s, w i x) = w j x :=
      Finset.sum_eq_single_of_mem j hjs hzero
    have hs₂ : (∑ i ∈ s, ‖w i x‖ ^ p.toReal) = ‖w j x‖ ^ p.toReal := by
      refine Finset.sum_eq_single_of_mem j hjs fun i hi hij => ?_
      simp [hzero i hi hij, Real.zero_rpow hpR.ne']
    rw [hs₁, hs₂]
  · have hz (i : ℕ) (his : i ∈ s) : w i x = 0 := by
      rw [ha i his, hzg i x (fun hx => h ⟨i, his, hx⟩), smul_zero]
    rw [Finset.sum_eq_zero hz, norm_zero, Real.zero_rpow hpR.ne']
    exact (Finset.sum_eq_zero fun i hi => by simp [hz i hi, Real.zero_rpow hpR.ne']).symm

private lemma disjoint_basis (hp : p ≠ ⊤) {v : ℕ → Lp 𝕜 p μ}
    (g : ℕ → α → 𝕜) (hg : ∀ i, ⇑(v i) =ᵐ[μ] g i)
    {B : ℕ → Set α} (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hzg : ∀ i x, x ∉ B i → g i x = 0)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hb : ∀ i, c ≤ ‖v i‖ ∧ ‖v i‖ ≤ C) :
    ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * coeffNorm p.toReal s a ≤ ‖∑ i ∈ s, a i • v i‖ ∧
      ‖∑ i ∈ s, a i • v i‖ ≤ C * coeffNorm p.toReal s a := by
  intro s a
  have hpR := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hsum := disjoint_sum_norm hp g hg hB hzg s a
  have hside (b : ℝ) (hb : 0 ≤ b) :
      (b * coeffNorm p.toReal s a) ^ p.toReal = ∑ i ∈ s, (‖a i‖ * b) ^ p.toReal := by
    rw [coeffNorm, Real.mul_rpow hb (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity), inv_mul_cancel₀ hpR.ne',
      Real.rpow_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm ‖a i‖ b, Real.mul_rpow hb (norm_nonneg _)]
  have hnon : 0 ≤ coeffNorm p.toReal s a := by unfold coeffNorm; positivity
  constructor
  · apply (Real.rpow_le_rpow_iff (mul_nonneg hc.le hnon) (norm_nonneg _) hpR).mp
    rw [hside c hc.le, hsum]
    exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (hb i).1 (norm_nonneg _)) hpR.le
  · apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC.le hnon) hpR).mp
    rw [hside C hC.le, hsum]
    exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (hb i).2 (norm_nonneg _)) hpR.le

end DisjointBasis

section Perturbation

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_le_coeffNorm {q : ℝ} (hq : 0 < q)
    {s : Finset ℕ} {a : ℕ → 𝕜} {j : ℕ} (hj : j ∈ s) : ‖a j‖ ≤ coeffNorm q s a := by
  have hsingle : ‖a j‖ ^ q ≤ ∑ i ∈ s, ‖a i‖ ^ q :=
    Finset.single_le_sum (f := fun j => ‖a j‖ ^ q) (fun _ _ => by positivity) hj
  unfold coeffNorm
  calc
    ‖a j‖ = (‖a j‖ ^ q) ^ q⁻¹ := by rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hq.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsingle (inv_nonneg.mpr hq.le)

private lemma sum_perturbation {q : ℝ} (hq : 0 < q) (u v : ℕ → E)
    (ε : ℕ → ℝ) (hε : Summable ε) {η : ℝ} (hη : ∑' i, ε i ≤ η)
    (hd : ∀ i, ‖u i - v i‖ ≤ ε i) (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖(∑ i ∈ s, a i • u i) - (∑ i ∈ s, a i • v i)‖ ≤ η * coeffNorm q s a := by
  have hnon : 0 ≤ coeffNorm q s a := by unfold coeffNorm; positivity
  have hε₀ i := (norm_nonneg _).trans (hd i)
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ i ∈ s, ‖a i • (u i - v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ε i * coeffNorm q s a := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, mul_comm (ε i)]
      exact mul_le_mul (norm_le_coeffNorm hq hi) (hd i) (norm_nonneg _) hnon
    _ = (∑ i ∈ s, ε i) * coeffNorm q s a := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hε.sum_le_tsum s fun i _ => hε₀ i).trans hη) hnon

end Perturbation

private lemma lp_basis_of_tendstoInMeasure {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : ℕ → Lp 𝕜 p μ) (hu : TendstoInMeasure μ (fun n x => u n x) atTop 0)
    {c C : ℝ} (hc : 0 < c) (hb : ∀ n, c ≤ ‖u n‖ ∧ ‖u n‖ ≤ C) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ IsEquivalentToLpBasis (𝕜 := 𝕜) p.toReal (u ∘ f) := by
  classical
  let ε (i : ℕ) := c / 8 / 2 ^ i
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  obtain ⟨f, hf, B, hB, hdj, herr⟩ := disjointApproximation hp u hu ε hε
  let g (i : ℕ) := (B i).indicator (u (f i))
  have hg (i : ℕ) : MemLp (g i) p μ := (Lp.memLp _).indicator (hB i)
  let v (i : ℕ) := (hg i).toLp (g i)
  have hv (i : ℕ) : ⇑(v i) =ᵐ[μ] g i := (hg i).coeFn_toLp
  let e (i : ℕ) := c / 4 / 2 ^ i
  have heq (i : ℕ) : 2 * ε i = e i := by dsimp [ε, e]; ring
  have he (i : ℕ) : ‖u (f i) - v i‖ ≤ e i := by
    have hfun : (⇑(u (f i)) - ⇑(v i)) =ᵐ[μ] (fun x => u (f i) x - g i x) :=
      EventuallyEq.rfl.sub (hv i)
    rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae hfun]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (herr i)).trans_eq
      ((ENNReal.toReal_ofReal (by positivity)).trans (heq i))
  have hle (i : ℕ) : e i ≤ c / 4 := by
    unfold e
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hnorms (i : ℕ) : 3 * c / 4 ≤ ‖v i‖ ∧ ‖v i‖ ≤ C + c / 4 := by
    have h₁ := norm_le_insert (u (f i)) (v i)
    have h₂ := norm_le_insert (v i) (u (f i))
    have h₂' : ‖v i - u (f i)‖ ≤ c / 4 := by
      rw [norm_sub_rev]
      exact (he i).trans (hle i)
    constructor <;> linarith [(hb (f i)).1, (hb (f i)).2, (he i).trans (hle i)]
  have hC : 0 < C := hc.trans_le ((hb 0).1.trans (hb 0).2)
  have h₀ := disjoint_basis hp g hv hdj (fun i x hx => indicator_of_notMem hx _)
    (by positivity : 0 < 3 * c / 4) (by positivity : 0 < C + c / 4) hnorms
  have hs : HasSum e (c / 2) := by
    convert hasSum_geometric_two' (c / 2) using 1
    funext i
    dsimp [e]
    ring
  have hpR := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  refine ⟨f, hf, c / 4, C + 3 * c / 4, by positivity, by positivity, fun s a => ?_⟩
  let X := ∑ i ∈ s, a i • u (f i)
  let Y := ∑ i ∈ s, a i • v i
  have hd' : ‖X - Y‖ ≤ (c / 2) * coeffNorm p.toReal s a :=
    sum_perturbation hpR (u ∘ f) v e hs.summable hs.tsum_eq.le he s a
  have h₁ : ‖X‖ ≤ ‖Y‖ + ‖X - Y‖ := norm_le_insert' X Y
  have h₂ : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := norm_le_insert X Y
  have hY := h₀ s a
  change _ ≤ ‖Y‖ ∧ ‖Y‖ ≤ _ at hY
  change _ ≤ ‖X‖ ∧ ‖X‖ ≤ _
  exact ⟨by linarith [hY.1], by linarith [hY.2]⟩

section L2Embedding

variable {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
variable {μ : Measure α} [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def lpToL2Linear (hp : 2 ≤ p) : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun u := ((Lp.memLp u).mono_exponent hp).toLp u
  map_add' u v := by
    apply Lp.ext
    refine (((Lp.memLp (u + v)).mono_exponent hp).coeFn_toLp.trans (Lp.coeFn_add u v)).trans ?_
    exact (((Lp.coeFn_add _ _).trans
      (((Lp.memLp u).mono_exponent hp).coeFn_toLp.add ((Lp.memLp v).mono_exponent hp).coeFn_toLp))).symm
  map_smul' a u := by
    apply Lp.ext
    refine (((Lp.memLp (a • u)).mono_exponent hp).coeFn_toLp.trans (Lp.coeFn_smul a u)).trans ?_
    exact ((Lp.coeFn_smul _ _).trans (((Lp.memLp u).mono_exponent hp).coeFn_toLp.const_smul a)).symm

private lemma lpToL2Linear_bound (hp : 2 ≤ p) (u : Lp 𝕜 p μ) :
    ‖lpToL2Linear hp u‖ ≤ ‖u‖ := by
  change ‖((Lp.memLp u).mono_exponent hp).toLp u‖ ≤ ‖u‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_le_eLpNorm_of_exponent_le hp (Lp.aestronglyMeasurable u))

private def lpToL2 (hp : 2 ≤ p) : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 2 μ :=
  (lpToL2Linear hp).mkContinuous 1 (by simpa using lpToL2Linear_bound (𝕜 := 𝕜) (μ := μ) hp)

private lemma coe_lpToL2 (hp : 2 ≤ p) (u : Lp 𝕜 p μ) :
    ⇑(lpToL2 hp u) =ᵐ[μ] ⇑u :=
  ((Lp.memLp u).mono_exponent hp).coeFn_toLp

private lemma norm_lpToL2_le (hp : 2 ≤ p) (u : Lp 𝕜 p μ) : ‖lpToL2 hp u‖ ≤ ‖u‖ :=
  lpToL2Linear_bound hp u

private lemma tendstoInMeasure_of_lpToL2 (hp : 2 ≤ p) (u : ℕ → Lp 𝕜 p μ)
    (hu : Tendsto (lpToL2 hp ∘ u) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n x => u n x) atTop 0 := by
  have h : TendstoInMeasure μ
      (fun n => ⇑(lpToL2 hp (u n))) atTop (⇑(0 : Lp 𝕜 2 μ)) :=
    tendstoInMeasure_of_tendsto_Lp hu
  exact h.congr (fun n => coe_lpToL2 hp (u n)) (Lp.coeFn_zero 𝕜 2 μ)

end L2Embedding

section HilbertLower

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
open scoped InnerProductSpace

private lemma coeffNorm_two_sq (s : Finset ℕ) (a : ℕ → 𝕜) :
    coeffNorm 2 s a ^ 2 = ∑ j ∈ s, ‖a j‖ ^ 2 := by
  simp only [coeffNorm, Real.rpow_two]
  let x := ∑ j ∈ s, ‖a j‖ ^ 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  change (x ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = x
  rw [← Real.rpow_two, ← Real.rpow_mul hx]
  norm_num

private lemma hilbert_basis_lower (u : ℕ → E) (hu : WeakNull (𝕜 := 𝕜) u)
    {d : ℝ} (hd : 0 < d) (hb : ∀ i, d ≤ ‖u i‖) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ (s : Finset ℕ) (a : ℕ → 𝕜), (d / 2) * coeffNorm 2 s a ≤ ‖∑ i ∈ s, a i • u (f i)‖ := by
  classical
  let w (i : ℕ) := (1 : ℝ) / 2 / 2 ^ i
  have hw (i : ℕ) : 0 < w i := by dsimp [w]; positivity
  have hsum : HasSum w 1 := hasSum_geometric_two' 1
  let R (i j a b : ℕ) := ‖⟪u a, u b⟫_𝕜‖ ≤ (d ^ 2 / 2) * w i * w j
  have hR (i j a : ℕ) : ∀ᶠ b : ℕ in atTop, R i j a b := by
    have hl := (hu (innerSL 𝕜 (u a))).norm
    rw [norm_zero] at hl
    exact (hl.eventually_lt_const (by dsimp [w]; positivity : 0 < (d ^ 2 / 2) * w i * w j)).mono
      fun _ h => h.le
  obtain ⟨f, hf, h⟩ := select_subsequence R hR
  have hcross (i j : ℕ) (hij : i ≠ j) :
      ‖⟪u (f i), u (f j)⟫_𝕜‖ ≤ (d ^ 2 / 2) * w i * w j := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hh : R j i (f i) (f j) := h _ _ hij
      simpa [R, mul_right_comm] using hh
    · rw [norm_inner_symm]
      exact h _ _ hji
  refine ⟨f, hf, fun s a => ?_⟩
  let r := coeffNorm 2 s a
  have hr : 0 ≤ r := by dsimp [r, coeffNorm]; positivity
  have hr2 : r ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := coeffNorm_two_sq s a
  let v (i : ℕ) := a i • u (f i)
  have hdia (i : ℕ) :
      d ^ 2 * ‖a i‖ ^ 2 ≤ RCLike.re ⟪v i, v i⟫_𝕜 := by
    rw [← norm_sq_eq_re_inner, show ‖v i‖ = ‖a i‖ * ‖u (f i)‖ from norm_smul _ _, mul_pow, mul_comm (d ^ 2)]
    gcongr
    exact hb (f i)
  let K := (d ^ 2 / 2) * r ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) :
      (if i = j then d ^ 2 * ‖a i‖ ^ 2 else 0) - K * w i * w j ≤ RCLike.re ⟪v i, v j⟫_𝕜 := by
    split_ifs with hij
    · subst j
      exact (sub_le_self _ (by positivity)).trans (hdia i)
    · have hni := norm_le_coeffNorm (by norm_num : 0 < (2 : ℝ)) hi (a := a)
      have hnj := norm_le_coeffNorm (by norm_num : 0 < (2 : ℝ)) hj (a := a)
      have hnorm : ‖⟪v i, v j⟫_𝕜‖ ≤ K * w i * w j := by
        calc
          _ = (‖a i‖ * ‖a j‖) * ‖⟪u (f i), u (f j)⟫_𝕜‖ := by
            simp only [v, inner_smul_left, inner_smul_right, norm_mul, RCLike.norm_conj]
            ac_rfl
          _ ≤ (r * r) * ((d ^ 2 / 2) * w i * w j) :=
            mul_le_mul (mul_le_mul hni hnj (norm_nonneg _) hr)
              (hcross i j hij) (norm_nonneg _) (by positivity)
          _ = _ := by unfold K; ring
      have habs := RCLike.abs_re_le_norm (⟪v i, v j⟫_𝕜)
      linarith [(abs_le.mp habs).1]
  have hW : (∑ i ∈ s, w i) ≤ 1 :=
    (hsum.summable.sum_le_tsum s fun i _ => (hw i).le).trans_eq hsum.tsum_eq
  have hW0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i _ => (hw i).le
  have herror : (∑ i ∈ s, ∑ j ∈ s, K * w i * w j) ≤ K := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    nlinarith [mul_nonneg hK (mul_nonneg (sub_nonneg.mpr hW) hW0),
      mul_nonneg hK (sub_nonneg.mpr hW)]
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, if i = j then d ^ 2 * ‖a i‖ ^ 2 else 0) = d ^ 2 * r ^ 2 := by
    rw [hr2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi, eq_comm]
  have htotal :
      d ^ 2 * r ^ 2 - K ≤ ‖∑ i ∈ s, v i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner, map_sum]
    simp_rw [inner_sum, map_sum]
    have hbound := Finset.sum_le_sum (s := s) fun i hi =>
      Finset.sum_le_sum (s := s) fun j hj => hpoint i j hi hj
    simp_rw [Finset.sum_sub_distrib] at hbound
    rw [hdiag] at hbound
    linarith
  change (d / 2) * r ≤ ‖∑ i ∈ s, v i‖
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _)
  have hsq : 0 ≤ d ^ 2 * r ^ 2 := by positivity
  dsimp [K] at htotal
  rw [mul_pow]
  nlinarith

end HilbertLower

section Smoothness

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_sq_le_of_norm_le_add {a b δ R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haR : a ≤ R) (hbR : b ≤ R) (hab : a ≤ b + δ) (hδ : 0 ≤ δ) :
    a ^ 2 ≤ b ^ 2 + 2 * R * δ := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb)
  have h₂ := mul_nonneg hδ (show 0 ≤ 2 * R - (a + b) by linarith)
  nlinarith

private lemma supporting_quadratic_bound {K : ℝ}
    (hK : ∀ x y : E, (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 + K / 2 * ‖y‖ ^ 2)
    (x : E) (l : StrongDual 𝕜 E) (hl : ‖l‖ ≤ 1) (hlx : l x = ‖x‖) (y : E) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + K * ‖y‖ ^ 2 + 2 * ‖x‖ * RCLike.re (l y) := by
  have hr : ‖x‖ - RCLike.re (l y) ≤ ‖x - y‖ := calc
    _ = RCLike.re (l (x - y)) := by simp [hlx]
    _ ≤ ‖l (x - y)‖ := RCLike.re_le_norm _
    _ ≤ ‖l‖ * ‖x - y‖ := l.le_opNorm _
    _ ≤ ‖x - y‖ := by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg (x-y))
  have hlo : ‖x‖ ^ 2 - 2 * ‖x‖ * RCLike.re (l y) ≤ ‖x - y‖ ^ 2 := by
    have h' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * ‖x‖ by positivity)
    nlinarith [sq_nonneg (‖x - y‖ - ‖x‖)]
  linarith [hK x y]

private lemma eventually_quadratic_step {K C R δ : ℝ}
    (hK : ∀ x y : E, (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 + K / 2 * ‖y‖ ^ 2)
    (hKn : 0 ≤ K) (hC : 0 ≤ C) (hR : 0 ≤ R) (hδ : 0 < δ)
    (u : ℕ → E) (hu : WeakNull (𝕜 := 𝕜) u) (hb : ∀ i, ‖u i‖ ≤ C)
    (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] :
    ∀ᶠ i : ℕ in atTop, ∀ x ∈ M, ‖x‖ ≤ R → ∀ a : 𝕜, ‖a‖ ≤ 1 →
      ‖x + a • u i‖ ^ 2 ≤ ‖x‖ ^ 2 + K * C ^ 2 * ‖a‖ ^ 2 + δ := by
  classical
  let X := M.subtypeL '' Metric.closedBall 0 R
  have hX : IsCompact X := (isCompact_closedBall _ _).image M.subtypeL.continuous
  have hXmem (x : E) (hx : x ∈ M) (hn : ‖x‖ ≤ R) : x ∈ X :=
    ⟨⟨x, hx⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hn, rfl⟩
  have hXnorm {x : E} (hx : x ∈ X) : ‖x‖ ≤ R := by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  let τ := δ / (8 * (R + C + 1))
  let η := δ / (4 * (R + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨t, hsub, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded hX.totallyBounded τ hτ
  letI : Fintype t := hfin.fintype
  have hl (z : t) : ∃ l : StrongDual 𝕜 E, ‖l‖ ≤ 1 ∧ l (z : E) = ‖(z : E)‖ := exists_dual_vector'' 𝕜 (z : E)
  choose l hln hle using hl
  have hsmall : ∀ᶠ i : ℕ in atTop, ∀ z : t, ‖l z (u i)‖ < η := by
    rw [Filter.eventually_all]
    intro z
    have hz := (hu (l z)).norm
    rw [norm_zero] at hz
    exact hz.eventually_lt_const hη
  filter_upwards [hsmall] with i hsmall
  intro x hx hxn a ha
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcov (hXmem x hx hxn))
  have hzn := hXnorm (hsub hz)
  have hdiff : ‖x - z‖ ≤ τ := by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hxz).le
  let y := a • u i
  have hy : ‖y‖ ≤ C := by
    rw [show ‖y‖ = ‖a‖ * ‖u i‖ from norm_smul _ _]
    simpa using mul_le_mul ha (hb i) (norm_nonneg _) zero_le_one
  have hy' : ‖y‖ ^ 2 ≤ C ^ 2 * ‖a‖ ^ 2 := by
    rw [show ‖y‖ = ‖a‖ * ‖u i‖ from norm_smul _ _, mul_pow, mul_comm (C ^ 2)]
    gcongr
    exact hb i
  have hb₁ : ‖x + y‖ ≤ R + C := (norm_add_le _ _).trans (add_le_add hxn hy)
  have hb₂ : ‖z + y‖ ≤ R + C := (norm_add_le _ _).trans (add_le_add hzn hy)
  have hab₁ : ‖x + y‖ ≤ ‖z + y‖ + τ := by
    have h := norm_le_insert' (x+y) (z+y)
    rw [add_sub_add_right_eq_sub] at h
    linarith
  have hab₂ : ‖z‖ ≤ ‖x‖ + τ := by
    have h := norm_le_insert x z
    linarith
  have hbnd₁ := norm_sq_le_of_norm_le_add (norm_nonneg _) (norm_nonneg _) hb₁ hb₂ hab₁ hτ.le
  have hbnd₂ := norm_sq_le_of_norm_le_add (norm_nonneg _) (norm_nonneg _) hzn hxn hab₂ hτ.le
  have hf : RCLike.re (l ⟨z,hz⟩ y) ≤ η := calc
    _ ≤ ‖l ⟨z,hz⟩ y‖ := RCLike.re_le_norm _
    _ = ‖a‖ * ‖l ⟨z,hz⟩ (u i)‖ := by simp [y, norm_smul]
    _ ≤ η := by simpa using mul_le_mul ha (hsmall ⟨z,hz⟩).le (norm_nonneg _) zero_le_one
  have hbnd₃ := supporting_quadratic_bound hK z (l ⟨z,hz⟩) (hln _) (hle _) y
  have hbnd₄ := mul_le_mul_of_nonneg_left hy' hKn
  have hbnd₅ : 2 * ‖z‖ * RCLike.re (l ⟨z,hz⟩ y) ≤ 2 * R * η :=
    (mul_le_mul_of_nonneg_left hf (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hη.le)
  have hτeq : 8 * (R + C + 1) * τ = δ := by
    dsimp [τ]
    field_simp [show R + C + 1 ≠ 0 by positivity, show R + 1 ≠ 0 by positivity] <;> ring
  have hηeq : 4 * (R + 1) * η = δ := by
    dsimp [η]
    field_simp [show R + C + 1 ≠ 0 by positivity, show R + 1 ≠ 0 by positivity] <;> ring
  have hτsmall : 2 * (R + C) * τ + 2 * R * τ ≤ δ / 2 := by
    nlinarith [mul_nonneg hC hτ.le]
  have hηsmall : 2 * R * η ≤ δ / 2 := by nlinarith
  change ‖x + y‖ ^ 2 ≤ _
  linarith

end Smoothness

section SmoothUpper

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma upper_two_of_quadratic_smoothness {K C : ℝ}
    (hK : ∀ x y : E, (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 + K / 2 * ‖y‖ ^ 2)
    (hKn : 0 ≤ K) (u : ℕ → E) (hu : WeakNull (𝕜 := 𝕜) u) (hb : ∀ i, ‖u i‖ ≤ C) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ D : ℝ, 0 < D ∧
      ∀ (s : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ s, a i • u (f i)‖ ≤ D * coeffNorm 2 s a := by
  classical
  have hC := (norm_nonneg _).trans (hb 0)
  let R := K * C ^ 2 + 1
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [mul_nonneg hKn (sq_nonneg C)]
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let e (i : ℕ) := (1 : ℝ) / 2 / 2 ^ i
  have he (i : ℕ) : 0 < e i := by dsimp [e]; positivity
  have hs : HasSum e 1 := hasSum_geometric_two' 1
  have hes (s : Finset ℕ) : (∑ i ∈ s, e i) ≤ 1 :=
    (hs.summable.sum_le_tsum s fun i _ => (he i).le).trans_eq hs.tsum_eq
  let M (i : ℕ) (v : Fin i → ℕ) := Submodule.span 𝕜 (Set.range (u ∘ v))
  let P (i : ℕ) (v : Fin i → ℕ) (k : ℕ) :=
    ∀ x ∈ M i v, ‖x‖ ≤ R → ∀ a : 𝕜, ‖a‖ ≤ 1 →
      ‖x + a • u k‖ ^ 2 ≤ ‖x‖ ^ 2 + K * C ^ 2 * ‖a‖ ^ 2 + e i
  have step (i : ℕ) (v : Fin i → ℕ) : ∃ k, (∀ j : Fin i, v j < k) ∧ P i v k := by
    letI : FiniteDimensional 𝕜 (M i v) := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
    have hp : ∀ᶠ k in atTop, P i v k :=
      eventually_quadratic_step hK hKn hC hRp.le (he i) u hu hb (M i v)
    have hf : ∀ᶠ k in atTop, ∀ j : Fin i, v j < k := by
      rw [Filter.eventually_all]
      exact fun j => eventually_gt_atTop (v j)
    exact (hf.and hp).exists
  let F (i : ℕ) (prev : ∀ j, j < i → ℕ) := Classical.choose (step i (fun j => prev j j.isLt))
  let f : ℕ → ℕ := Nat.strongRec F
  have hf (i : ℕ) : (∀ j : Fin i, f j < f i) ∧ P i (fun j => f j) (f i) := by
    have heq : f i = Classical.choose (step i (fun j => f j)) := by
      unfold f
      rw [Nat.strongRec_eq]
    exact heq ▸ Classical.choose_spec (step i (fun j => f j))
  refine ⟨f, fun i j hij => (hf j).1 ⟨i, hij⟩, R, hRp, fun s a => ?_⟩
  let r := coeffNorm 2 s a
  have hr : 0 ≤ r := by dsimp [r, coeffNorm]; positivity
  have hr2 : r ^ 2 = ∑ j ∈ s, ‖a j‖ ^ 2 := coeffNorm_two_sq s a
  change ‖∑ i ∈ s, a i • u (f i)‖ ≤ R * r
  by_cases hr0 : r = 0
  · have hz (i : ℕ) (hi : i ∈ s) : a i = 0 := by
      have h := norm_le_coeffNorm (by norm_num : 0 < (2 : ℝ)) hi (a := a)
      exact norm_eq_zero.mp (le_antisymm (h.trans_eq hr0) (norm_nonneg _))
    have hsum : (∑ i ∈ s, a i • u (f i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hz i hi, zero_smul]
    simp [hr0, hsum]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let b (i : ℕ) : 𝕜 := if i ∈ s then (↑(r⁻¹) : 𝕜) * a i else 0
  have hb₁ (i : ℕ) : ‖b i‖ ≤ 1 := by
    by_cases hi : i ∈ s
    · simp only [b, if_pos hi, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hr)]
      exact (mul_le_mul_of_nonneg_left (norm_le_coeffNorm (by norm_num : 0 < (2 : ℝ)) hi (a := a)) (inv_nonneg.mpr hr)).trans_eq
        (inv_mul_cancel₀ hr0)
    · simp [b, hi]
  have hbs : (∑ i ∈ s, ‖b i‖ ^ 2) = 1 := by
    have hh (i : ℕ) (hi : i ∈ s) :
        ‖b i‖ ^ 2 = r⁻¹ ^ 2 * ‖a i‖ ^ 2 := by
      simp [b, hi, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hr), mul_pow]
    rw [Finset.sum_congr rfl hh, ← Finset.mul_sum, ← hr2, ← mul_pow, inv_mul_cancel₀ hr0, one_pow]
  have hbr (i : ℕ) : (∑ j ∈ Finset.range i, ‖b j‖ ^ 2) ≤ 1 := by
    calc
      _ = ∑ j ∈ (Finset.range i).filter (· ∈ s), ‖b j‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj hjs
        have hnot : j ∉ s := fun hs => hjs (Finset.mem_filter.mpr ⟨hj, hs⟩)
        simp [b, hnot]
      _ ≤ ∑ j ∈ s, ‖b j‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => (Finset.mem_filter.mp hj).2) (fun _ _ _ => by positivity)
      _ = 1 := hbs
  let X (i : ℕ) := ∑ j ∈ Finset.range i, b j • u (f j)
  have hsucc i : X (i+1) = X i + b i • u (f i) := Finset.sum_range_succ _ _
  have hinv (i : ℕ) :
      ‖X i‖ ^ 2 ≤ K * C ^ 2 * (∑ j ∈ Finset.range i, ‖b j‖ ^ 2) + ∑ j ∈ Finset.range i, e j := by
    induction i with
    | zero => simp [X]
    | succ i ih =>
      have hmem : X i ∈ M i (fun j => f j) := by
        apply (M i (fun j => f j)).sum_mem
        intro j hj
        exact (M i (fun j => f j)).smul_mem _
          (Submodule.subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩)
      have hqi : ‖X i‖ ^ 2 ≤ R := ih.trans (by
        dsimp [R]
        exact add_le_add ((mul_le_mul_of_nonneg_left (hbr i) (by positivity)).trans_eq (mul_one _)) (hes _))
      have hiR : ‖X i‖ ≤ R := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hRp.le
        exact hqi.trans (by nlinarith [mul_nonneg hRp.le (sub_nonneg.mpr hR)])
      have hstep := (hf i).2 (X i) hmem hiR (b i) (hb₁ i)
      rw [hsucc, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  let n := s.sup id + 1
  have hsn : s ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hXn : X n = (↑(r⁻¹) : 𝕜) • (∑ i ∈ s, a i • u (f i)) := by
    unfold X
    rw [Finset.smul_sum]
    calc
      _ = ∑ j ∈ s, b j • u (f j) := by
        symm
        apply Finset.sum_subset hsn
        intro j _ hj
        simp [b, hj]
      _ = _ := Finset.sum_congr rfl fun i hi => by simp [b, hi, mul_smul]
  have hBound : ‖X n‖ ≤ R := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hRp.le
    have h₁ := hinv n
    have h₂ := mul_le_mul_of_nonneg_left (hbr n) (by positivity : 0 ≤ K * C ^ 2)
    have h₃ := hes (Finset.range n)
    dsimp [R] at *
    nlinarith [mul_nonneg hKn (sq_nonneg C)]
  rw [hXn, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hr), ← div_eq_inv_mul] at hBound
  exact (div_le_iff₀ hrp).mp hBound

end SmoothUpper

section Route

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

private def HasDichotomy (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (q : ℝ) : Prop :=
  ∀ u : ℕ → E, WeakNull (𝕜 := 𝕜) u →
    (∃ c C : ℝ, 0 < c ∧ ∀ n, c ≤ ‖u n‖ ∧ ‖u n‖ ≤ C) →
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ r : ℝ, (r = 2 ∨ r = q) ∧
      IsEquivalentToLpBasis (𝕜 := 𝕜) r (u ∘ f)

private lemma inherits_norm_bounds {u : ℕ → E} {A : E →L[𝕜] E}
    (hu : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) {c : ℝ} (hc : 0 < c) (hAu : ∀ n, c ≤ ‖A (u n)‖) :
    ∃ d C : ℝ, 0 < d ∧ ∀ n, d ≤ ‖u n‖ ∧ ‖u n‖ ≤ C := by
  obtain ⟨C, hC⟩ := hu
  have hpos : 0 < ‖A‖ + 1 := by positivity
  refine ⟨c / (‖A‖ + 1), C, div_pos hc hpos, fun n => ⟨?_, hC n⟩⟩
  apply (div_le_iff₀ hpos).2
  calc
    c ≤ ‖A (u n)‖ := hAu n
    _ ≤ ‖A‖ * ‖u n‖ := A.le_opNorm _
    _ ≤ ‖u n‖ * (‖A‖ + 1) := by
      rw [mul_comm ‖A‖]
      gcongr
      linarith

private lemma compactProducts_of_dichotomy {q : ℝ} (hq : 2 < q)
    (hD : HasDichotomy 𝕜 E q) (hW : WeakCauchyImage (ContinuousLinearMap.id 𝕜 E)) :
    CompactProducts 𝕜 E := by
  intro S T hS hT
  by_contra h
  have h' : ¬IsCompactOperator (((S.comp T).comp (ContinuousLinearMap.id 𝕜 E)) : E → E) := by
    simpa using h
  obtain ⟨u, c, C, hw, hc, hC, hu⟩ := weak_null_witness hW h'
  have hb₀ := inherits_norm_bounds ⟨C, hC⟩ hc hu
  have hb₁ := inherits_norm_bounds (A := S)
    (u := T ∘ u) ⟨‖T‖ * C, fun n => (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))⟩ hc hu
  have hb₂ : ∃ d D : ℝ, 0 < d ∧ ∀ n, d ≤ ‖(S.comp T) (u n)‖ ∧ ‖(S.comp T) (u n)‖ ≤ D :=
    ⟨c, ‖S.comp T‖ * C, hc, fun n => ⟨hu n, ((S.comp T).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))⟩⟩
  obtain ⟨f, hf, r₀, hr₀, h₀⟩ := hD u hw hb₀
  obtain ⟨g, hg, r₁, hr₁, h₁⟩ := hD (T ∘ u ∘ f) ((hw.subseq hf).map T)
    (by obtain ⟨d, D, hd, hD⟩ := hb₁; exact ⟨d, D, hd, fun n => hD (f n)⟩)
  obtain ⟨k, hk, r₂, hr₂, h₂⟩ := hD (S ∘ (T ∘ u ∘ f) ∘ g)
    ((((hw.subseq hf).map T).subseq hg).map S)
    (by obtain ⟨d, D, hd, hD⟩ := hb₂; exact ⟨d, D, hd, fun n => hD (f (g n))⟩)
  let v := u ∘ f ∘ g ∘ k
  have hv₀ : IsEquivalentToLpBasis (𝕜 := 𝕜) r₀ v :=
    (h₀.subseq hg.injective).subseq hk.injective
  have hv₁ : IsEquivalentToLpBasis (𝕜 := 𝕜) r₁ (T ∘ v) := h₁.subseq hk.injective
  have hv₂ : IsEquivalentToLpBasis (𝕜 := 𝕜) r₂ (S ∘ T ∘ v) := h₂
  have hpos (r : ℝ) (hr : r = 2 ∨ r = q) : 0 < r := by rcases hr with rfl | rfl <;> linarith
  have hlt₀ : r₀ < r₁ := lt_of_le_of_ne (power_le_of_map (hpos _ hr₀) (hpos _ hr₁) hv₀ hv₁)
    (fun he => not_singular_of_same_power (hpos _ hr₀) hv₀ (he ▸ hv₁) hT)
  have hlt₁ : r₁ < r₂ := lt_of_le_of_ne (power_le_of_map (hpos _ hr₁) (hpos _ hr₂) hv₁ hv₂)
    (fun he => not_singular_of_same_power (hpos _ hr₁) hv₁ (he ▸ hv₂) hS)
  rcases hr₀ with h₀ | h₀ <;> rcases hr₁ with h₁ | h₁ <;> rcases hr₂ with h₂ | h₂ <;> linarith

private lemma compactProducts_of_weakly_compact_and_dunfordPettis
    (hweak : ∀ T : E →L[𝕜] E, IsStrictlySingular T → WeakCauchyImage T)
    (hdp : ∀ (T : E →L[𝕜] E), IsStrictlySingular T →
      ∀ u : ℕ → E, WeakNull (𝕜 := 𝕜) u → Tendsto (T ∘ u) atTop (𝓝 0)) :
    CompactProducts 𝕜 E := by
  intro S T hS hT
  by_contra h
  obtain ⟨u, c, C, hu, hc, _, hbound⟩ := weak_null_witness (hweak T hT) h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hdp S hS u hu) c hc
  have hd := hN N le_rfl
  rw [Function.comp_apply, dist_zero_right] at hd
  exact (hbound N).not_gt hd

end Route

private abbrev IntervalLp (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) :=
  Lp 𝕜 p (volume.restrict unitInterval)

private lemma interval_probability : IsProbabilityMeasure (volume.restrict unitInterval) :=
  ⟨by simp [Measure.restrict_apply_univ, unitInterval, Real.volume_Icc]⟩

private lemma rpow_midpoint_quadratic (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 / 2 →
      ((1 + t) ^ r + (1 - t) ^ r) / 2 ≤ 1 + C * t ^ 2 := by
  let I := Icc (1 / 2 : ℝ) (3 / 2)
  have hpos {x : ℝ} (hx : x ∈ I) : 0 < x :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
  have hcont : ContinuousOn (fun x : ℝ => r * (r - 1) * x ^ (r - 2)) I :=
    continuousOn_const.mul (fun x hx =>
      (Real.continuousAt_rpow_const x (r - 2) (Or.inl (hpos hx).ne')).continuousWithinAt)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun t ht => ?_⟩
  let F (x : ℝ) := C * x ^ 2 - x ^ r
  let D (x : ℝ) := 2 * C * x - r * x ^ (r - 1)
  have hF (x : ℝ) (hx : x ∈ I) : HasDerivAt F (D x) x := by
    have h₁ := ((hasDerivAt_id x).pow 2).const_mul C
    have h₂ := Real.hasDerivAt_rpow_const (p := r) (Or.inl (hpos hx).ne')
    convert h₁.sub h₂ using 1 <;> try rfl
    simp [D]
    ring
  have hD (x : ℝ) (hx : x ∈ I) :
      HasDerivAt D (2 * C - r * (r - 1) * x ^ (r - 2)) x := by
    have h₁ := (hasDerivAt_id x).const_mul (2 * C)
    have h₂ := (Real.hasDerivAt_rpow_const (p := r - 1)
      (Or.inl (hpos hx).ne')).const_mul r
    convert h₁.sub h₂ using 1 <;> try rfl
    simp [D]
    ring_nf
  have hd : EqOn (deriv F) D I := fun x hx => (hF x hx).deriv
  have hdd (x : ℝ) (hx : x ∈ interior I) : deriv (deriv F) x = deriv D x :=
    Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) hd)
  have hv : ConvexOn ℝ I F := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact fun x hx => (hF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt.congr
        (fun z hz => hd (interior_subset hz)) (hd (interior_subset hx))
    · intro x hx
      change 0 ≤ deriv (deriv F) x
      rw [hdd x hx, (hD x (interior_subset hx)).deriv]
      have hb := hM (mem_image_of_mem (fun x : ℝ => r * (r - 1) * x ^ (r - 2))
        (interior_subset hx))
      exact sub_nonneg.mpr (hb.trans ((le_max_left _ _).trans (by linarith)))
  have ht' := abs_le.mp ht
  have hplus : 1 + t ∈ I := ⟨by linarith, by linarith⟩
  have hminus : 1 - t ∈ I := ⟨by linarith, by linarith⟩
  have hm : F ((1 / 2 : ℝ) • (1 + t) + (1 / 2 : ℝ) • (1 - t)) ≤
      (1 / 2 : ℝ) • F (1 + t) + (1 / 2 : ℝ) • F (1 - t) :=
    hv.2 hplus hminus (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * (1 + t) + 1 / 2 * (1 - t) = 1 by ring,
    F, one_pow, Real.one_rpow] at hm
  nlinarith

private lemma hilbert_rpow_midpoint {𝕜 H : Type} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (r : ℝ) (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : H,
      ((‖x + y‖ ^ 2) ^ r + (‖x - y‖ ^ 2) ^ r) / 2 ≤
        (‖x‖ ^ 2 + K * ‖y‖ ^ 2) ^ r := by
  obtain ⟨C, hC, hmid⟩ := rpow_midpoint_quadratic r
  let K := 1 + max (4 * C) 16
  have hK : 0 ≤ K := by
    have := le_max_right (4*C) (16 : ℝ)
    dsimp [K]
    linarith
  refine ⟨K, hK, fun x y => ?_⟩
  let A := ‖x‖ ^ 2 + ‖y‖ ^ 2
  let B := ‖x + y‖ ^ 2 - A
  have hp : ‖x + y‖ ^ 2 = A + B := by dsimp [B]; ring
  have hm : ‖x - y‖ ^ 2 = A - B := by
    have h := parallelogram_law_with_norm 𝕜 x y
    dsimp [A, B]
    linarith
  have hB : |B| ≤ 2 * ‖x‖ * ‖y‖ := by
    have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
    rw [hp] at ha
    rw [hm] at hs
    exact abs_le.mpr ⟨by dsimp [A] at hs; linarith, by dsimp [A] at ha; linarith⟩
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rcases hA.eq_or_lt with hzero | hpos
  · have hx : x = 0 := norm_eq_zero.mp (by dsimp [A] at hzero; nlinarith)
    have hy : y = 0 := norm_eq_zero.mp (by dsimp [A] at hzero; nlinarith)
    simp [hx, hy, Real.zero_rpow (by linarith : r ≠ 0)]
  let t := B / A
  have ht : A * t = B := by dsimp [t]; field_simp
  have ht2 : A * t ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
    have hb := pow_le_pow_left₀ (abs_nonneg B) hB 2
    rw [sq_abs, ← ht] at hb
    apply le_of_mul_le_mul_left _ hpos
    calc
      A * (A * t ^ 2) = (A * t) ^ 2 := by ring
      _ ≤ (2 * ‖x‖ * ‖y‖) ^ 2 := hb
      _ ≤ A * (4 * ‖y‖ ^ 2) := by
        dsimp [A]
        nlinarith [sq_nonneg (‖y‖ ^ 2)]
  have hbase (k : ℝ) : A * (1 + k * ‖y‖ ^ 2 / A) = A + k * ‖y‖ ^ 2 := by
    field_simp
    <;> ring
  have hr0 : 0 ≤ r := by linarith
  by_cases hsmall : |t| ≤ 1 / 2
  · have htt := abs_le.mp hsmall
    have h₁ : ‖x + y‖ ^ 2 = A * (1 + t) := by rw [hp]; linarith
    have h₂ : ‖x - y‖ ^ 2 = A * (1 - t) := by rw [hm]; linarith
    have hcoef : C * t ^ 2 ≤ 4 * C * ‖y‖ ^ 2 / A := by
      apply (le_div_iff₀ hpos).2
      calc
        _ = C * (A * t ^ 2) := by ring
        _ ≤ C * (4 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left ht2 hC
        _ = _ := by ring
    let s := 4 * C * ‖y‖ ^ 2 / A
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hbern := one_add_mul_self_le_rpow_one_add (s := s) (by linarith) hr
    rw [h₁, h₂, Real.mul_rpow hA (by linarith : 0 ≤ 1 + t),
      Real.mul_rpow hA (by linarith : 0 ≤ 1 - t)]
    calc
      _ = A ^ r * (((1+t) ^ r + (1-t) ^ r) / 2) := by ring
      _ ≤ A ^ r * (1 + C * t ^ 2) :=
        mul_le_mul_of_nonneg_left (hmid t hsmall) (Real.rpow_nonneg hA _)
      _ ≤ A ^ r * (1 + r * s) := mul_le_mul_of_nonneg_left
        (by change C * t ^ 2 ≤ s at hcoef
            linarith [mul_nonneg (sub_nonneg.mpr hr) hs]) (Real.rpow_nonneg hA _)
      _ ≤ A ^ r * (1 + s) ^ r := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hA _)
      _ = (A + (4 * C) * ‖y‖ ^ 2) ^ r := by
        rw [← Real.mul_rpow hA (by linarith : 0 ≤ 1 + s)]
        congr 1
        exact hbase (4*C)
      _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ hr0
        dsimp [A, K]
        nlinarith [mul_le_mul_of_nonneg_right (le_max_left (4*C) (16 : ℝ))
          (sq_nonneg ‖y‖)]
  · have htlarge : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (by norm_num) (le_of_not_ge hsmall) 2
    have hAy : A ≤ 16 * ‖y‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left htlarge hA]
    have htwice : 2 * A ≤ ‖x‖ ^ 2 + K * ‖y‖ ^ 2 := by
      have hk := mul_le_mul_of_nonneg_right (le_max_right (4*C) (16 : ℝ)) (sq_nonneg ‖y‖)
      dsimp [A] at hAy ⊢
      dsimp [K]
      nlinarith
    have hp' : ‖x + y‖ ^ 2 ≤ 2 * A := by rw [hp]; linarith [sq_nonneg ‖x - y‖, hm]
    have hm' : ‖x - y‖ ^ 2 ≤ 2 * A := by rw [hm]; linarith [sq_nonneg ‖x + y‖, hp]
    have h₁ := Real.rpow_le_rpow (sq_nonneg ‖x + y‖) (hp'.trans htwice) hr0
    have h₂ := Real.rpow_le_rpow (sq_nonneg ‖x - y‖) (hm'.trans htwice) hr0
    linarith

private lemma lp_quadratic_smoothness {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (h₂ : 2 < p) (hfin : p < ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Lp 𝕜 p μ,
      (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 + K * ‖y‖ ^ 2 := by
  let q := p / 2
  have hqp : q * 2 = p := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have hqfin : q ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_mul (by norm_num)] at hqp
    exact hfin.ne hqp.symm
  have hq : 1 ≤ q := by
    apply (ENNReal.le_div_iff_mul_le (b := 2) (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
    simpa using h₂.le
  letI : Fact (1 ≤ q) := ⟨hq⟩
  let r := q.toReal
  have hr : 1 ≤ r := by
    simpa [r] using ENNReal.toReal_mono hqfin hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpr : 2 * r = p.toReal := by
    have hh := congrArg ENNReal.toReal hqp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hh
    linarith
  have hp0 : p ≠ 0 := (show (0 : ℝ≥0∞) < 2 by norm_num).trans h₂ |>.ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  obtain ⟨K, hK, hscalar⟩ := hilbert_rpow_midpoint (𝕜 := 𝕜) (H := 𝕜) r hr
  refine ⟨K, hK, fun x y => ?_⟩
  have hs (v : Lp 𝕜 p μ) : MemLp (fun t => ‖v t‖ ^ 2) q μ := by
    simpa only [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast] using (Lp.memLp v).norm_rpow_div 2
  let sqLp (v : Lp 𝕜 p μ) : Lp ℝ q μ := (hs v).toLp _
  have hn (v : Lp 𝕜 p μ) : ‖sqLp v‖ = ‖v‖ ^ 2 := by
    change ‖(hs v).toLp _‖ = _
    rw [Lp.norm_toLp, Lp.norm_def]
    have he := eLpNorm_norm_rpow (p := q) (μ := μ) (⇑v) (by norm_num : (0 : ℝ) < 2)
    have hnum : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, hqp] at he
    simpa only [← ENNReal.toReal_rpow, ← hnum, Real.rpow_natCast] using
      congrArg ENNReal.toReal he
  let z := sqLp x + K • sqLp y
  have hz : ⇑z =ᵐ[μ] fun t => ‖x t‖ ^ 2 + K * ‖y t‖ ^ 2 := by
    filter_upwards [Lp.coeFn_add (sqLp x) (K • sqLp y), Lp.coeFn_smul K (sqLp y),
      (hs x).coeFn_toLp, (hs y).coeFn_toLp] with t h₁ h₂ h₃ h₄
    change z t = _
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
    rw [show sqLp x t = ‖x t‖ ^ 2 from h₃, show sqLp y t = ‖y t‖ ^ 2 from h₄]
  have hc : ∀ᵐ t ∂μ,
      (‖(x + y) t‖ ^ p.toReal + ‖(x - y) t‖ ^ p.toReal) / 2 ≤ ‖z t‖ ^ r := by
    filter_upwards [Lp.coeFn_add x y, Lp.coeFn_sub x y, hz] with t h₁ h₂ h₃
    rw [h₁, h₂, Pi.add_apply, Pi.sub_apply, h₃, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, hpr] using
      hscalar (x t) (y t)
  have hi₁ := (Lp.memLp (x + y)).integrable_norm_rpow hp0 hfin.ne
  have hi₂ := (Lp.memLp (x - y)).integrable_norm_rpow hp0 hfin.ne
  have hiz := (Lp.memLp z).integrable_norm_rpow hq0 hqfin
  have hi := integral_mono_ae ((hi₁.add hi₂).div_const 2) hiz hc
  change (∫ t, (‖(x + y) t‖ ^ p.toReal + ‖(x - y) t‖ ^ p.toReal) / 2 ∂μ) ≤
    (∫ t, ‖z t‖ ^ q.toReal ∂μ) at hi
  rw [integral_div, integral_add hi₁ hi₂, ← norm_rpow_eq_integral hfin.ne,
    ← norm_rpow_eq_integral hfin.ne, ← norm_rpow_eq_integral hqfin] at hi
  have hm : ((‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2) ^ r ≤
      (‖(x + y : Lp 𝕜 p μ)‖ ^ p.toReal + ‖(x - y : Lp 𝕜 p μ)‖ ^ p.toReal) / 2 := by
    have hmid : (((1 / 2 : ℝ) • ‖x + y‖ ^ 2 + (1 / 2 : ℝ) • ‖x - y‖ ^ 2)) ^ r ≤
        (1 / 2 : ℝ) • ((‖x + y‖ ^ 2) ^ r) + (1 / 2 : ℝ) • ((‖x - y‖ ^ 2) ^ r) :=
      (convexOn_rpow hr).2 (sq_nonneg ‖x + y‖) (sq_nonneg ‖x - y‖)
        (by norm_num) (by norm_num) (by norm_num)
    have hpw (a : ℝ) (ha : 0 ≤ a) : (a ^ (2 : ℕ)) ^ r = a ^ p.toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha, Nat.cast_ofNat, hpr]
    have harg : (1 / 2 : ℝ) • ‖x + y‖ ^ 2 + (1 / 2 : ℝ) • ‖x - y‖ ^ 2 =
        (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by simp only [smul_eq_mul]; ring
    rw [harg, hpw _ (norm_nonneg _), hpw _ (norm_nonneg _)] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  calc
    _ ≤ ‖z‖ := (Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hr0).mp (hm.trans hi)
    _ ≤ ‖sqLp x‖ + ‖K • sqLp y‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK, hn, hn]

private lemma lp_upper_two (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h₂ : 2 < p) (hfin : p < ⊤)
    (u : ℕ → IntervalLp 𝕜 p) (hu : WeakNull (𝕜 := 𝕜) u)
    {C : ℝ} (hb : ∀ i, ‖u i‖ ≤ C) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ D : ℝ, 0 < D ∧
      ∀ (s : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ s, a i • u (f i)‖ ≤ D * coeffNorm 2 s a := by
  obtain ⟨K, hK, hs⟩ := lp_quadratic_smoothness (𝕜 := 𝕜)
    (μ := volume.restrict unitInterval) h₂ hfin
  apply upper_two_of_quadratic_smoothness (K := 2 * K) _ (by positivity) u hu hb
  intro x y
  simpa only [show 2 * K / 2 = K by ring] using hs x y

private lemma kadec_pelczynski (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h₂ : 2 < p) (hfin : p < ⊤) :
    HasDichotomy 𝕜 (IntervalLp 𝕜 p) p.toReal := by
  letI := interval_probability
  intro u hu hb
  obtain ⟨c, C, hc, hb⟩ := hb
  let A : IntervalLp 𝕜 p →L[𝕜] IntervalLp 𝕜 2 := lpToL2 h₂.le
  by_cases hnull : Tendsto (A ∘ u) atTop (𝓝 0)
  · obtain ⟨f, hf, hf'⟩ := lp_basis_of_tendstoInMeasure hfin.ne u
      (tendstoInMeasure_of_lpToL2 h₂.le u hnull) hc hb
    exact ⟨f, hf, p.toReal, Or.inr rfl, hf'⟩
  · have hnf : ∃ d : ℝ, 0 < d ∧ ∃ᶠ i in atTop, d ≤ ‖A (u i)‖ := by
      rw [Metric.tendsto_atTop] at hnull
      push_neg at hnull
      obtain ⟨d, hd, hq⟩ := hnull
      refine ⟨d, hd, frequently_atTop'.mpr fun N => ?_⟩
      obtain ⟨k, hk, hkd⟩ := hq (N + 1)
      exact ⟨k, by omega, by simpa [Function.comp_apply, dist_zero_right] using hkd⟩
    obtain ⟨d, hd, hfreq⟩ := hnf
    obtain ⟨f, hf, hfb⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨g, hg, D, hD, hupper⟩ := lp_upper_two 𝕜 p h₂ hfin (u ∘ f) (hu.subseq hf)
      (fun n => (hb (f n)).2)
    obtain ⟨j, hj, hlower⟩ := hilbert_basis_lower (A ∘ (u ∘ f) ∘ g)
      (((hu.subseq hf).subseq hg).map A) hd (fun n => hfb (g n))
    let k := f ∘ g ∘ j
    have hUp : IsEquivalentToLpBasis (𝕜 := 𝕜) 2 (u ∘ k) := by
      refine ⟨d / 2, D, by positivity, hD, fun s a => ⟨?_, ?_⟩⟩
      · calc
          _ ≤ ‖∑ i ∈ s, a i • A (u (k i))‖ := hlower s a
          _ ≤ _ := by
            have hnorm := norm_lpToL2_le h₂.le (∑ i ∈ s, a i • u (k i))
            simpa only [← show A = lpToL2 h₂.le from rfl, map_sum, map_smul,
              Function.comp_apply] using hnorm
      · simpa only [k, Finset.sum_map, Function.Embedding.coeFn_mk, hj.injective.extend_apply,
          Function.comp_apply, coeffNorm] using
          hupper (s.map ⟨j, hj.injective⟩) (Function.extend j a 0)
    exact ⟨k, (hf.comp hg).comp hj, 2, Or.inl rfl, hUp⟩

private lemma exists_phase_aligned {𝕜 E : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : StrongDual 𝕜 E) (x : E) :
    ∃ y : E, ‖y‖ = ‖x‖ ∧ f y = (‖f x‖ : 𝕜) := by
  by_cases hx : f x = 0
  · exact ⟨x, rfl, by simp [hx]⟩
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let c : 𝕜 := (starRingEnd 𝕜) (f x) * ((‖f x‖ : ℝ) : 𝕜)⁻¹
  have hc : ‖c‖ = 1 := by
    simp [c, norm_mul, norm_inv, RCLike.norm_conj, RCLike.norm_ofReal, mul_inv_cancel₀ hn]
  refine ⟨c • x, by simp [norm_smul, hc], ?_⟩
  rw [map_smul, smul_eq_mul]
  change ((starRingEnd 𝕜) (f x) * ((‖f x‖ : ℝ) : 𝕜)⁻¹) * f x = _
  rw [mul_right_comm, RCLike.conj_mul]
  have hc' : (↑‖f x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hn
  change (↑‖f x‖ : 𝕜) ^ 2 * (↑‖f x‖ : 𝕜)⁻¹ = _
  rw [pow_two, mul_assoc, mul_inv_cancel₀ hc', mul_one]

private lemma norm_sub_of_nearly_norming {𝕜 E : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {K : ℝ}
    (hK : ∀ x y : E, (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 + K / 2 * ‖y‖ ^ 2)
    (hKn : 0 ≤ K) {x : E} (hx : ‖x‖ = 1) (f g : StrongDual 𝕜 E)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (hgx : g x = ‖x‖)
    {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 < t) (hfx : 1 - δ ≤ RCLike.re (f x)) :
    ‖f - g‖ ≤ K * t / 2 + δ / t := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  obtain ⟨z, hz, hval⟩ := exists_phase_aligned (f - g) y
  rw [hy] at hz
  have hupper := supporting_quadratic_bound hK x g hg hgx ((t : 𝕜) • z)
  have ht' : ‖(t : 𝕜) • z‖ = t := by simp [norm_smul, hz, abs_of_pos ht]
  have hbound : RCLike.re (f (x + (t : 𝕜) • z)) ≤ ‖x + (t : 𝕜) • z‖ := calc
    _ ≤ ‖f (x + (t : 𝕜) • z)‖ := RCLike.re_le_norm _
    _ ≤ ‖f‖ * ‖x + (t : 𝕜) • z‖ := f.le_opNorm _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg _)
  have hval' : RCLike.re (f z) - RCLike.re (g z) = ‖(f - g) y‖ := by
    simpa using congrArg RCLike.re hval
  simp only [map_add, map_smul, smul_eq_mul, RCLike.re_ofReal_mul] at hbound hupper
  rw [hx, one_pow, ht'] at hupper
  have h : 2 * t * ‖(f - g) y‖ ≤ K * t ^ 2 + 2 * δ := by
    have hl : 2 * (RCLike.re (f x) + t * RCLike.re (f z)) ≤
        ‖x + (t : 𝕜) • z‖ ^ 2 + 1 := by
      nlinarith [sq_nonneg (‖x + (t : 𝕜) • z‖ - 1)]
    nlinarith
  have hb : ‖(f - g) y‖ ≤ (K * t ^ 2 + 2 * δ) / (2 * t) :=
    (le_div_iff₀ (show 0 < 2 * t by positivity)).2 (by linarith)
  convert hb using 1
  field_simp
  <;> ring

private lemma separable_dual_of_quadratic_smoothness {𝕜 E : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] {K : ℝ}
    (hK : ∀ x y : E, (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 + K / 2 * ‖y‖ ^ 2)
    (hKn : 0 ≤ K) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · letI := hE
    haveI : Subsingleton (StrongDual 𝕜 E) := ⟨fun f g =>
      ContinuousLinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    infer_instance
  letI := hE
  haveI : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let S := Metric.sphere (0 : E) 1
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  letI : Nonempty S := ⟨⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, by
    simp [S, Metric.mem_sphere, dist_zero_right, norm_smul, norm_ne_zero_iff.mpr hx]⟩⟩
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq S
  have hvn (n : ℕ) : ‖(v n : E)‖ = 1 := by
    simpa [S, Metric.mem_sphere, dist_zero_right] using (v n).property
  choose g hgn hgv using fun n => exists_dual_vector 𝕜 (v n : E) (by rw [hvn]; norm_num)
  have happrox {f : StrongDual 𝕜 E} (hf : ‖f‖ = 1) {e : ℝ} (he : 0 < e) :
      ∃ n, ‖f - g n‖ < e := by
    let t := min 1 (e / (K + 1))
    have ht : 0 < t := lt_min zero_lt_one (by positivity)
    let δ := min (1 / 2) (e * t / 4)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ' : δ ≤ 1 / 2 := min_le_left _ _
    have hmax : ∃ w : E, ‖w‖ = 1 ∧ 1 - δ / 2 < ‖f w‖ := by
      by_contra! h
      have h' : ‖f‖ ≤ 1 - δ / 2 :=
        ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) h
      linarith
    obtain ⟨w, hw, hw'⟩ := hmax
    obtain ⟨z, hz, hze⟩ := exists_phase_aligned f w
    have hz' : z ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right, hw] using hz
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hv ⟨z, hz'⟩ (δ / 2) (by positivity)
    have hdiff : ‖f (z - v n)‖ < δ / 2 := by
      change dist z (v n : E) < _ at hn
      rw [dist_eq_norm] at hn
      exact (f.le_opNorm _).trans_lt (by simpa [hf] using hn)
    have hfx : 1 - δ ≤ RCLike.re (f (v n : E)) := by
      have hh : ‖f w‖ - RCLike.re (f (v n : E)) ≤ ‖f (z - v n)‖ := by
        simpa [map_sub, hze, RCLike.ofReal_re] using RCLike.re_le_norm (f (z - v n))
      linarith only [hh, hdiff, hw']
    refine ⟨n, (norm_sub_of_nearly_norming hK hKn (hvn n) f (g n)
      hf.le (hgn n).le (hgv n) hδ.le ht hfx).trans_lt ?_⟩
    have htK : K * t ≤ e := by
      have hh : t ≤ e / (K + 1) := min_le_right _ _
      have hh' := (le_div_iff₀ (show 0 < K + 1 by positivity)).1 hh
      nlinarith
    have hd : δ / t ≤ e / 4 := by
      apply (div_le_iff₀ ht).2
      have hdd : δ ≤ e * t / 4 := min_le_right _ _
      linarith
    linarith
  let v' (a : ℕ × ℝ) : StrongDual 𝕜 E := (a.2 : 𝕜) • g a.1
  have hv' : DenseRange v' := by
    apply Metric.denseRange_iff.mpr
    intro f ε hε
    by_cases hf : ‖f‖ = 0
    · refine ⟨(0, 0), ?_⟩
      have hzero : f = 0 := norm_eq_zero.mp hf
      have hz : v' (0, 0) = 0 := by
        change ((0 : ℝ) : 𝕜) • g 0 = 0
        rw [RCLike.ofReal_zero]
        exact zero_smul 𝕜 (g 0)
      rwa [hzero, hz, dist_self]
    have hfpos : 0 < ‖f‖ := (norm_nonneg _).lt_of_ne' hf
    let l := ((‖f‖⁻¹ : ℝ) : 𝕜) • f
    have hln : ‖l‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), inv_mul_cancel₀ hf]
    have hfl : ((‖f‖ : ℝ) : 𝕜) • l = f := by
      have hn : (‖f‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hf
      change (‖f‖ : 𝕜) • (((‖f‖⁻¹ : ℝ) : 𝕜) • f) = _
      rw [RCLike.ofReal_inv, smul_smul, mul_inv_cancel₀ hn, one_smul]
    obtain ⟨n, hn⟩ := happrox hln (show 0 < ε / ‖f‖ by positivity)
    refine ⟨(n, ‖f‖), ?_⟩
    rw [dist_eq_norm]
    change ‖f - (‖f‖ : 𝕜) • g n‖ < ε
    rw [show f - (‖f‖ : 𝕜) • g n = (‖f‖ : 𝕜) • (l - g n) by rw [smul_sub, hfl],
      norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f)]
    linarith [(lt_div_iff₀ hfpos).1 hn]
  have ha : Continuous (fun a : ℕ × ℝ => (a.2 : 𝕜)) :=
    (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).continuous.comp continuous_snd
  have hb : Continuous (fun a : ℕ × ℝ => g a.1) :=
    (continuous_of_discreteTopology : Continuous g).comp continuous_fst
  exact hv'.separableSpace (ha.smul hb)


section SeparableDual

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma weakCauchyImage_id_of_separable_dual
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)] :
    WeakCauchyImage (ContinuousLinearMap.id 𝕜 E) := by
  intro u hu
  let z (n : ℕ) : WeakDual 𝕜 (StrongDual 𝕜 E) :=
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 E (u n))
  let b : Set (StrongDual 𝕜 E) := {l | ‖l‖ < 1}
  have hb0 : b ∈ 𝓝 (0 : StrongDual 𝕜 E) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [b])
  have hb : IsSeqCompact (WeakDual.polar 𝕜 b) :=
    WeakDual.isSeqCompact_polar 𝕜 (StrongDual 𝕜 E) hb0
  have hz (n : ℕ) : z n ∈ WeakDual.polar 𝕜 b := by
    rw [WeakDual.polar_def]
    intro l hl
    have hl' : ‖l‖ ≤ 1 := (show ‖l‖ < 1 from hl).le
    change ‖l (u n)‖ ≤ 1
    exact (l.le_opNorm _).trans (by
      simpa using mul_le_mul hl' (hu n) (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1))
  obtain ⟨w, _, f, hf, hw⟩ := hb hz
  refine ⟨f, hf, fun l => ?_⟩
  exact ((WeakDual.eval_continuous l).tendsto w |>.comp hw).cauchySeq

end SeparableDual

private lemma interval_lp_weak_cauchy (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h₂ : 2 < p) (hfin : p < ⊤) :
    WeakCauchyImage (ContinuousLinearMap.id 𝕜 (IntervalLp 𝕜 p)) := by
  letI : Fact (p ≠ ⊤) := ⟨hfin.ne⟩
  obtain ⟨K, hK, hs⟩ := lp_quadratic_smoothness
    (𝕜 := 𝕜) (μ := volume.restrict unitInterval) h₂ hfin
  haveI : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (IntervalLp 𝕜 p)) :=
    separable_dual_of_quadratic_smoothness (K := 2 * K)
      (fun x y => by simpa only [show 2 * K / 2 = K by ring] using hs x y)
      (by positivity)
  exact weakCauchyImage_id_of_separable_dual

section HolderPairing

variable {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
  {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [ENNReal.HolderConjugate p q]

private def holderPairing : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ) :=
  (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ p q

private lemma holderPairing_eval (x : Lp 𝕜 p μ) (y : Lp 𝕜 q μ) :
    holderPairing x y = ∫ a, x a * y a ∂μ := by
  exact (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing_eq_integral x y

private lemma holderPairing_comm (x : Lp 𝕜 p μ) (y : Lp 𝕜 q μ) :
    holderPairing x y = holderPairing y x := by
  simp_rw [holderPairing_eval, mul_comm (x _) (y _)]

private lemma holderPairing_bound (x : Lp 𝕜 p μ) : ‖holderPairing (q := q) x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  let m := (ContinuousLinearMap.mul 𝕜 𝕜).holder (p := p) (q := q) (μ := μ) 1 x y
  have h : holderPairing x y = L1.integral m := by
    simp [holderPairing, ContinuousLinearMap.lpPairing, m, ← L1.integral_eq']
  rw [h]
  refine (L1.norm_integral_le _).trans ?_
  simpa [m, ContinuousLinearMap.opNorm_mul] using
    (ContinuousLinearMap.mul 𝕜 𝕜).norm_holder_apply_apply_le (r := 1) x y

private lemma holderPairing_norming_vector (hp : 1 < p.toReal) (hq : q ≠ ⊤)
    (x : Lp 𝕜 p μ) (hx : ‖x‖ = 1) :
    ∃ y : Lp 𝕜 q μ, ‖y‖ = 1 ∧ holderPairing x y = 1 := by
  have hc := (ENNReal.HolderConjugate.toReal_iff hp).mpr
    (inferInstance : ENNReal.HolderConjugate p q)
  have hr : 0 < p.toReal - 1 := sub_pos.mpr hp
  have hpfin : p ≠ ⊤ := by intro h; norm_num [h] at hp
  have hq0 := ENNReal.HolderConjugate.ne_zero q p
  have hpexp : q * ENNReal.ofReal (p.toReal - 1) = p := by
    rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      mul_comm, hc.sub_one_mul_conj, ENNReal.ofReal_toReal hpfin]
  let v (a : α) : 𝕜 :=
    ((‖x a‖ ^ (p.toReal - 1) : ℝ) : 𝕜) * ((starRingEnd 𝕜) (x a) / (‖x a‖ : 𝕜))
  have hvmeas : AEStronglyMeasurable v μ := by
    refine (RCLike.ofRealCLM.continuous.comp_aestronglyMeasurable ?_).mul ?_
    · exact ((Lp.aestronglyMeasurable x).norm.aemeasurable.pow_const _).aestronglyMeasurable
    · simp only [div_eq_mul_inv]
      exact (Lp.aestronglyMeasurable x).star.mul
        ((RCLike.ofRealCLM.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable x).norm).aemeasurable.inv.aestronglyMeasurable)
  have hvnorm (a : α) : ‖v a‖ = ‖x a‖ ^ (p.toReal - 1) := by
    by_cases ha : x a = 0
    · simp [v, ha, Real.zero_rpow hr.ne']
    · have hna : ‖x a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      simp only [v, norm_mul, norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), div_self hna, mul_one]
  have hvpair (a : α) : x a * v a = (‖x a‖ ^ p.toReal : ℝ) := by
    by_cases ha : x a = 0
    · simp [v, ha, Real.zero_rpow (show p.toReal ≠ 0 by linarith)]
    · have hna : ‖x a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      have hcast : (‖x a‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hna
      dsimp [v]
      rw [mul_left_comm, ← mul_div_assoc, RCLike.mul_conj, pow_two,
        mul_div_cancel_right₀ _ hcast, ← RCLike.ofReal_mul, ← Real.rpow_add_one hna]
      congr 2
      ring
  have hve : eLpNorm v q μ = (eLpNorm (⇑x) p μ) ^ (p.toReal - 1) := by
    rw [eLpNorm_congr_norm_ae (g := fun a => ‖x a‖ ^ (p.toReal - 1))
      (Eventually.of_forall fun a => by rw [hvnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]),
      eLpNorm_norm_rpow _ hr, hpexp]
  have hv : MemLp v q μ :=
    ⟨hvmeas, hve ▸ ENNReal.rpow_lt_top_of_nonneg hr.le (Lp.memLp x).2.ne⟩
  let y := hv.toLp v
  have hy : ‖y‖ = 1 := by
    rw [Lp.norm_toLp, hve, ← ENNReal.toReal_rpow, ← Lp.norm_def, hx, Real.one_rpow]
  refine ⟨y, hy, ?_⟩
  rw [holderPairing_eval]
  have heq : (fun a => x a * y a) =ᵐ[μ] fun a => ((‖x a‖ ^ p.toReal : ℝ) : 𝕜) := by
    filter_upwards [hv.coeFn_toLp] with a ha
    exact (congrArg (x a * ·) ha).trans (hvpair a)
  rw [integral_congr_ae heq]
  change (∫ a, RCLike.ofRealCLM (‖x a‖ ^ p.toReal) ∂μ) = _
  have hcomp := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integral_comp_comm (φ := fun a => ‖x a‖ ^ p.toReal)
    ((Lp.memLp x).integrable_norm_rpow (ENNReal.HolderConjugate.ne_zero p q) hpfin)
  rw [hcomp, ← norm_rpow_eq_integral hpfin, hx]
  simp

private lemma holderPairing_norm (hp : 1 < p.toReal) (hq : 1 < q.toReal) (x : Lp 𝕜 p μ) :
    ‖holderPairing (q := q) x‖ = ‖x‖ := by
  apply le_antisymm (holderPairing_bound x)
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  have hpfin : p ≠ ⊤ := by intro h; norm_num [h] at hp
  let u : Lp 𝕜 p μ := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), inv_mul_cancel₀ hx]
  have hqfin : q ≠ ⊤ := by intro h; norm_num [h] at hq
  obtain ⟨v, hv, hvu⟩ := holderPairing_norming_vector hp hqfin u hu
  have hvx : holderPairing x v = (‖x‖ : 𝕜) := by
    have hxu : x = (‖x‖ : 𝕜) • u := by
      dsimp [u]
      rw [RCLike.ofReal_inv, smul_smul,
        mul_inv_cancel₀ (show (‖x‖ : 𝕜) ≠ 0 from RCLike.ofReal_ne_zero.mpr hx), one_smul]
    calc
      _ = holderPairing ((‖x‖ : 𝕜) • u) v := congrArg (fun z => holderPairing z v) hxu
      _ = _ := by rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hvu, mul_one]
  have h := (holderPairing x).le_opNorm v
  simpa [hvx, hv, abs_of_nonneg (norm_nonneg x)] using h

end HolderPairing

private lemma lp_small_power_smoothness {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p.toReal)
    (hp₂ : p.toReal ≤ 2) (hfin : p ≠ ⊤) (x y : Lp 𝕜 p μ) :
    (‖x + y‖ ^ p.toReal + ‖x - y‖ ^ p.toReal) / 2 ≤ ‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal := by
  let r := p.toReal / 2
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpow (a : ℝ) (ha : 0 ≤ a) : (a ^ (2 : ℕ)) ^ r = a ^ p.toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    congr 1
    dsimp [r]; ring
  have hm (a b : 𝕜) : (‖a + b‖ ^ p.toReal + ‖a - b‖ ^ p.toReal) / 2 ≤
      ‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal := by
    have hpar := parallelogram_law_with_norm 𝕜 a b
    have hmid : (1 / 2 : ℝ) • (‖a + b‖ ^ (2 : ℕ)) ^ r +
        (1 / 2 : ℝ) • (‖a - b‖ ^ (2 : ℕ)) ^ r ≤
        ((1 / 2 : ℝ) • ‖a + b‖ ^ 2 + (1 / 2 : ℝ) • ‖a - b‖ ^ 2) ^ r :=
      (Real.concaveOn_rpow hr₀ hr₁).2
        (Set.mem_Ici.mpr (sq_nonneg ‖a + b‖))
        (Set.mem_Ici.mpr (sq_nonneg ‖a - b‖))
        (by norm_num) (by norm_num) (by norm_num)
    have he : (1 / 2 : ℝ) • ‖a + b‖ ^ 2 + (1 / 2 : ℝ) • ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      simp only [smul_eq_mul]
      linarith
    rw [he, hpow _ (norm_nonneg _), hpow _ (norm_nonneg _)] at hmid
    have hadd := Real.rpow_add_le_add_rpow (sq_nonneg ‖a‖) (sq_nonneg ‖b‖) hr₀ hr₁
    rw [hpow _ (norm_nonneg _), hpow _ (norm_nonneg _)] at hadd
    simp only [smul_eq_mul] at hmid
    linarith
  have hAE : ∀ᵐ t ∂μ, (‖(x + y) t‖ ^ p.toReal + ‖(x - y) t‖ ^ p.toReal) / 2 ≤
      ‖x t‖ ^ p.toReal + ‖y t‖ ^ p.toReal := by
    filter_upwards [Lp.coeFn_add x y, Lp.coeFn_sub x y] with t h₁ h₂
    simpa only [h₁, h₂, Pi.add_apply, Pi.sub_apply] using hm (x t) (y t)
  have hi (u : Lp 𝕜 p μ) := (Lp.memLp u).integrable_norm_rpow hp₀ hfin
  have H := integral_mono_ae (((hi (x + y)).add (hi (x - y))).div_const 2)
    ((hi x).add (hi y)) hAE
  change (∫ t, (‖(x + y) t‖ ^ p.toReal + ‖(x - y) t‖ ^ p.toReal) / 2 ∂μ) ≤
    (∫ t, ‖x t‖ ^ p.toReal + ‖y t‖ ^ p.toReal ∂μ) at H
  rw [integral_div, integral_add (hi _) (hi _), integral_add (hi _) (hi _)] at H
  simpa only [norm_rpow_eq_integral hfin] using H

section DualModulus

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_re_gt_of_lt_norm (l : StrongDual 𝕜 E) {a : ℝ}
    (ha : 0 ≤ a) (hal : a < ‖l‖) :
    ∃ x : E, ‖x‖ = 1 ∧ a < RCLike.re (l x) := by
  have h : ∃ x : E, ‖x‖ = 1 ∧ a < ‖l x‖ := by
    by_contra! hn
    exact hal.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm ha hn)
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨y, hy, hy'⟩ := exists_phase_aligned l x
  exact ⟨y, hy.trans hx, by simpa [hy'] using hx'⟩

private def HasMidpointModulus (𝕜 E : Type) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → 1 - δ ≤ ‖((1 / 2 : ℝ) : 𝕜) • (x + y)‖ →
      ‖x - y‖ ≤ ε

private lemma dual_midpoint_modulus {s C : ℝ} (hs : 1 < s) (hC : 0 ≤ C)
    (h : ∀ x y : E, (‖x + y‖ ^ s + ‖x - y‖ ^ s) / 2 ≤ ‖x‖ ^ s + C * ‖y‖ ^ s) :
    HasMidpointModulus 𝕜 (StrongDual 𝕜 E) := by
  intro ε hε
  let t := (ε * s / (4 * (C + 1))) ^ (s - 1)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ^ (s - 1) = ε * s / (4 * (C + 1)) := by
    rw [← Real.rpow_mul (by positivity : 0 ≤ ε * s / (4 * (C + 1))),
      inv_mul_cancel₀ (sub_ne_zero.mpr hs.ne'), Real.rpow_one]
  have htC : 2 * C * t ^ s ≤ ε * s * t / 2 := by
    rw [show t ^ s = (t ^ (s - 1)) * t by
      rw [← Real.rpow_add_one ht.ne']; congr 1 <;> ring, ht']
    have hpos : 0 < 4 * (C + 1) := by positivity
    have heq : 2 * C * (ε * s / (4 * (C + 1)) * t) =
        (ε * s * t / 2) * (C / (C + 1)) := by field_simp; ring
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  let δ := min (1/4) (ε * t / 16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ, fun f g hf hg hfg => ?_⟩
  let m := ((1 / 2 : ℝ) : 𝕜) • (f + g)
  have hδ₁ : δ ≤ 1/4 := min_le_left _ _
  have hδ₂ : δ ≤ ε * t / 16 := min_le_right _ _
  obtain ⟨x, hx, hxm⟩ := exists_re_gt_of_lt_norm m (show 0 ≤ 1 - 2 * δ by linarith)
    (show 1 - 2 * δ < ‖m‖ from (by linarith : 1 - 2 * δ < 1 - δ).trans_le hfg)
  have hxm' : 1 - 2 * δ < (RCLike.re (f x) + RCLike.re (g x)) / 2 := by
    simp only [m, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      smul_eq_mul, RCLike.re_ofReal_mul, map_add] at hxm
    linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
  intro y hy
  obtain ⟨z, hz, hzy⟩ := exists_phase_aligned (f - g) y
  rw [hy] at hz
  have hz' : ‖((t : ℝ) : 𝕜) • z‖ = t := by simp [norm_smul, hz, abs_of_pos ht]
  have hzy' : RCLike.re (f z) - RCLike.re (g z) = ‖(f - g) y‖ := by
    simpa using congrArg RCLike.re hzy
  have htangent (l : StrongDual 𝕜 E) (hl : ‖l‖ ≤ 1) (w : E) :
      1 + s * (RCLike.re (l w) - 1) ≤ ‖w‖ ^ s := by
    have hn := (RCLike.re_le_norm (l w)).trans ((l.le_opNorm w).trans (by
      simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg w)))
    have hb := one_add_mul_self_le_rpow_one_add (s := ‖w‖ - 1)
      (by linarith [norm_nonneg w]) hs.le
    rw [show 1 + (‖w‖ - 1) = ‖w‖ by ring] at hb
    exact (by gcongr : 1 + s * (RCLike.re (l w) - 1) ≤ 1 + s * (‖w‖ - 1)).trans hb
  have hp := htangent f hf (x + (t : 𝕜) • z)
  have hm := htangent g hg (x - (t : 𝕜) • z)
  simp only [map_add, map_sub, map_smul, smul_eq_mul, RCLike.re_ofReal_mul] at hp hm
  have hsmooth := h x ((t : 𝕜) • z)
  rw [hx, Real.one_rpow, hz'] at hsmooth
  have hmain : s * t * ‖(f - g) y‖ ≤ 2 * C * t ^ s + 4 * s * δ := by
    have hxbound := mul_le_mul_of_nonneg_left hxm'.le (show 0 ≤ s by positivity)
    have hzbound := congrArg (fun a => s * t * a) hzy'
    linarith [show s * ((RCLike.re (f x) + RCLike.re (g x)) / 2) =
        (s * RCLike.re (f x) + s * RCLike.re (g x)) / 2 by ring, hp, hm, hsmooth]
  have hd := mul_le_mul_of_nonneg_left hδ₂ (show 0 ≤ 4 * s by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < s * t by positivity)
  linarith [show 0 ≤ ε * s * t by positivity]

private lemma HasMidpointModulus.of_linearIsometry {F : Type} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (e : F →ₗᵢ[𝕜] E)
    (h : HasMidpointModulus 𝕜 E) : HasMidpointModulus 𝕜 F := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  exact ⟨δ, hδ, fun x y hx hy hxy => by
    simpa only [← map_sub, e.norm_map] using h (e x) (e y)
      (by simpa using hx) (by simpa using hy) (by simpa only [← map_add, ← map_smul, e.norm_map]
        using hxy)⟩

private lemma attains_of_midpoint_modulus [CompleteSpace E] (h : HasMidpointModulus 𝕜 E)
    (l : StrongDual 𝕜 E) (hl : ‖l‖ = 1) :
    ∃ x : E, ‖x‖ = 1 ∧ l x = 1 := by
  let a (n : ℕ) : ℝ := 1 - ((n : ℝ) + 1)⁻¹
  have ha (n : ℕ) : 0 ≤ a n ∧ a n < 1 := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    exact ⟨sub_nonneg.mpr ((inv_le_one₀ hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])), by dsimp [a]; linarith [inv_pos.mpr hn]⟩
  choose u hu hval using fun n => exists_re_gt_of_lt_norm l (ha n).1 (by rw [hl]; exact (ha n).2)
  have ha' : Tendsto a atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa [a] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hn)
  have hseq : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := h (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha'.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith)))
    refine ⟨N, fun i hi j hj => ?_⟩
    have h₁ := (hN i hi).trans (hval i)
    have h₂ := (hN j hj).trans (hval j)
    have hn : 1 - δ ≤ ‖((1 / 2 : ℝ) : 𝕜) • (u i + u j)‖ := by
      let w := ((1 / 2 : ℝ) : 𝕜) • (u i + u j)
      have hr := (RCLike.re_le_norm (l w)).trans ((l.le_opNorm w).trans (by rw [hl, one_mul]))
      simp only [w, map_smul, map_add, smul_eq_mul, RCLike.re_ofReal_mul] at hr
      exact (by linarith : 1 - δ ≤ (1 / 2) * (RCLike.re (l (u i)) + RCLike.re (l (u j)))).trans hr
    rw [dist_eq_norm]
    exact (hd _ _ (hu i).le (hu j).le hn).trans_lt (by linarith)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hseq
  have hxn : ‖x‖ = 1 := tendsto_nhds_unique hx.norm (by simpa only [hu] using tendsto_const_nhds)
  have hrx : 1 ≤ RCLike.re (l x) :=
    le_of_tendsto_of_tendsto' ha'
      ((RCLike.continuous_re.comp l.continuous).continuousAt.tendsto.comp hx)
      (fun n => (hval n).le)
  have hlx : ‖l x‖ ≤ 1 := (l.le_opNorm x).trans (by rw [hl, hxn, one_mul])
  have hR : RCLike.re (l x) = 1 := le_antisymm ((RCLike.re_le_norm _).trans hlx) hrx
  have hI : RCLike.im (l x) = 0 := by
    have hsq := (RCLike.norm_sq_eq_def (z := l x))
    rw [hR] at hsq
    nlinarith [norm_nonneg (l x), sq_nonneg (RCLike.im (l x))]
  exact ⟨x, hxn, RCLike.ext (by simpa using hR) (by simpa using hI)⟩

end DualModulus

section IdentifyLpDual

variable {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
  {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [ENNReal.HolderConjugate p q]

private def holderPairingLi (hp : 1 < p.toReal) (hq : 1 < q.toReal) :
    Lp 𝕜 p μ →ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ) where
  toLinearMap := holderPairing.toLinearMap
  norm_map' := holderPairing_norm hp hq

private lemma holderPairing_surjective (hp : 1 < p.toReal) (hq : 1 < q.toReal)
    (hEp : HasMidpointModulus 𝕜 (StrongDual 𝕜 (Lp 𝕜 p μ)))
    (hEq : HasMidpointModulus 𝕜 (StrongDual 𝕜 (Lp 𝕜 q μ))) :
    Function.Surjective (holderPairing (𝕜 := 𝕜) (μ := μ) (p := p) (q := q)) := by
  intro l
  by_cases hl : ‖l‖ = 0
  · exact ⟨0, (map_zero _).trans (norm_eq_zero.mp hl).symm⟩
  have hpos : 0 < ‖l‖ := (norm_nonneg _).lt_of_ne' hl
  let g := ((‖l‖⁻¹ : ℝ) : 𝕜) • l
  have hg : ‖g‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hl]
  have hgl : (‖l‖ : 𝕜) • g = l := by
    dsimp [g]
    rw [RCLike.ofReal_inv, smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hl), one_smul]
  obtain ⟨x, hx, hxg⟩ := attains_of_midpoint_modulus
    (HasMidpointModulus.of_linearIsometry (holderPairingLi (p := q) (q := p) hq hp) hEp) g hg
  have hpfin : p ≠ ⊤ := by intro h; norm_num [h] at hp
  obtain ⟨y, hy, hxy⟩ := holderPairing_norming_vector hq hpfin x hx
  have hyx : holderPairing y x = 1 := (holderPairing_comm y x).trans hxy
  have hn : ‖holderPairing y‖ = 1 := (holderPairing_norm hp hq y).trans hy
  have hm : 1 ≤ ‖((1 / 2 : ℝ) : 𝕜) • (holderPairing y + g)‖ := by
    have H := (((1 / 2 : ℝ) : 𝕜) • (holderPairing y + g)).le_opNorm x
    have hh : ((((1 / 2 : ℝ) : 𝕜) • (holderPairing y + g)) :
        StrongDual 𝕜 (Lp 𝕜 q μ)) x = 1 := by
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, hyx, hxg, smul_eq_mul]
      calc
        _ = (((1 / 2) * (1 + 1) : ℝ) : 𝕜) := by
          simp only [RCLike.ofReal_mul, RCLike.ofReal_add, RCLike.ofReal_one]
        _ = 1 := by
          rw [show (1 / 2) * (1 + 1) = (1 : ℝ) by norm_num, RCLike.ofReal_one]
    rw [hh, norm_one, hx, mul_one] at H
    exact H
  have hg' : holderPairing y = g := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hEq ε hε
    simpa using h (holderPairing y) g hn.le hg.le ((by linarith : 1 - δ ≤ 1).trans hm)
  exact ⟨(‖l‖ : 𝕜) • y, by rw [map_smul, hg', hgl]⟩

private lemma interval_lp_conjugate_dual (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h₁ : 1 < p) (h₂ : p < 2) :
    ∃ (q : ℝ≥0∞) (hq : Fact (1 ≤ q)), 2 < q ∧ q < ⊤ ∧
      letI := hq
      Nonempty (StrongDual 𝕜 (IntervalLp 𝕜 p) ≃L[𝕜] IntervalLp 𝕜 q) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDualLi (E := IntervalLp 𝕜 p) 𝕜) := by
  let q := ENNReal.conjExponent p
  have hpf : p < ⊤ := h₂.trans (by norm_num)
  have hqf : q < ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 h₁
  have hq₁ : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hpf
  letI : Fact (1 ≤ q) := ⟨hq₁.le⟩
  have hpR : 1 < p.toReal := (ENNReal.toReal_lt_toReal (by norm_num) hpf.ne).2 h₁
  have hqR : 1 < q.toReal := (ENNReal.toReal_lt_toReal (by norm_num) hqf.ne).2 hq₁
  have hpR₂ : p.toReal < 2 := (ENNReal.toReal_lt_toReal hpf.ne (by norm_num)).2 h₂
  have hc : p.toReal.HolderConjugate q.toReal :=
    (ENNReal.HolderConjugate.toReal_iff hpR).2 (inferInstance : p.HolderConjugate q)
  have hqR₂ : 2 < q.toReal := by
    rw [hc.conjugate_eq, lt_div_iff₀ (sub_pos.mpr hpR)]
    linarith
  have hq₂ : 2 < q := (ENNReal.toReal_lt_toReal (by norm_num) hqf.ne).1 hqR₂
  obtain ⟨K, hK, hs⟩ := lp_quadratic_smoothness
    (𝕜 := 𝕜) (μ := volume.restrict unitInterval) hq₂ hqf
  have hP : HasMidpointModulus 𝕜 (StrongDual 𝕜 (IntervalLp 𝕜 p)) :=
    dual_midpoint_modulus (C := 1) hpR zero_le_one (fun x y => by
      simpa only [one_mul] using lp_small_power_smoothness hpR hpR₂.le hpf.ne x y)
  have hQ : HasMidpointModulus 𝕜 (StrongDual 𝕜 (IntervalLp 𝕜 q)) :=
    dual_midpoint_modulus (s := 2) (by norm_num) hK
      (fun x y => by simpa only [Real.rpow_two] using hs x y)
  let eP : IntervalLp 𝕜 p ≃ₗᵢ[𝕜] StrongDual 𝕜 (IntervalLp 𝕜 q) :=
    LinearIsometryEquiv.ofSurjective (holderPairingLi hpR hqR)
      (holderPairing_surjective hpR hqR hP hQ)
  let eQ : IntervalLp 𝕜 q ≃ₗᵢ[𝕜] StrongDual 𝕜 (IntervalLp 𝕜 p) :=
    LinearIsometryEquiv.ofSurjective (holderPairingLi hqR hpR)
      (holderPairing_surjective hqR hpR hQ hP)
  refine ⟨q, inferInstance, hq₂, hqf, ⟨eQ.symm.toContinuousLinearEquiv⟩, ?_⟩
  intro F
  obtain ⟨x, hx⟩ := eP.surjective (F.comp eQ.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨x, ?_⟩
  ext l
  obtain ⟨y, rfl⟩ := eQ.surjective l
  change holderPairing y x = F (eQ y)
  rw [holderPairing_comm]
  exact congrArg (fun g : StrongDual 𝕜 (IntervalLp 𝕜 q) => g y) hx

end IdentifyLpDual


section DualFactor

variable {𝕜 E G : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private lemma not_strictlySingular_of_adjoint_factor
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜))
    (hG : ¬FiniteDimensional 𝕜 (StrongDual 𝕜 G)) (T : E →L[𝕜] E)
    (J : G →L[𝕜] StrongDual 𝕜 E) (P : StrongDual 𝕜 E →L[𝕜] G)
    (h : ∀ g : G, P ((ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] _) (J g)) = g) :
    ¬IsStrictlySingular T := by
  let e : E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    LinearIsometryEquiv.ofSurjective _ hrefl
  let U : StrongDual 𝕜 G →L[𝕜] E :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.precomp 𝕜 P)
  let V : E →L[𝕜] StrongDual 𝕜 G :=
    (ContinuousLinearMap.precomp 𝕜 J).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hVTU (g : StrongDual 𝕜 G) : V (T (U g)) = g := by
    ext x
    have hx (l : StrongDual 𝕜 E) : e (U g) l = g (P l) := by
      change e (e.symm (g.comp P)) l = g (P l)
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    change (e (T (U g))) (J x) = g x
    rw [show (e (T (U g))) (J x) = (e (U g)) ((ContinuousLinearMap.precomp 𝕜 T :
      StrongDual 𝕜 E →L[𝕜] _) (J x)) from rfl, hx, h]
  have hL (g : StrongDual 𝕜 G) : ‖g‖ ≤ (‖V‖ * ‖T‖) * ‖U g‖ := calc
    ‖g‖ = ‖V (T (U g))‖ := by rw [hVTU]
    _ ≤ ‖V‖ * ‖T (U g)‖ := V.le_opNorm _
    _ ≤ ‖V‖ * (‖T‖ * ‖U g‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg V)
    _ = _ := by ring
  let K : NNReal := ‖V‖₊ * ‖T‖₊
  have hanti : AntilipschitzWith K U := U.antilipschitz_of_bound fun g => by
    simpa [K] using hL g
  let M := LinearMap.range U.toLinearMap
  have hM : IsClosed (M : Set E) := hanti.isClosed_range U.uniformContinuous
  have hMdim : ¬FiniteDimensional 𝕜 M := by
    intro hf
    letI := hf
    exact hG (FiniteDimensional.of_injective U.toLinearMap.rangeRestrict
      (fun a b hab => hanti.injective (congrArg Subtype.val hab)))
  intro hSS
  apply hSS M hM hMdim
  refine ⟨(‖V‖ * ‖U‖ + 1)⁻¹, by positivity, fun x => ?_⟩
  obtain ⟨g, hg⟩ := x.property
  change U g = (x : E) at hg
  rw [← hg, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  calc
    ‖U g‖ ≤ ‖U‖ * ‖g‖ := U.le_opNorm _
    _ = ‖U‖ * ‖V (T (U g))‖ := by rw [hVTU]
    _ ≤ ‖U‖ * (‖V‖ * ‖T (U g)‖) :=
      mul_le_mul_of_nonneg_left (V.le_opNorm _) (norm_nonneg U)
    _ ≤ ‖T (U g)‖ * (‖V‖ * ‖U‖ + 1) := by
      nlinarith [norm_nonneg (T (U g))]

end DualFactor

section TransferStrictSingularity

variable {𝕜 E F : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

private lemma strictlySingular_adjoint_of_complemented_subspaces
    (e : StrongDual 𝕜 E ≃L[𝕜] F)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜))
    (hcomp : ∀ N : Submodule 𝕜 F, IsClosed (N : Set F) → ¬FiniteDimensional 𝕜 N →
      ∃ W : Submodule 𝕜 F, W ≤ N ∧ IsClosed (W : Set F) ∧ ¬FiniteDimensional 𝕜 W ∧
        ∃ P : F →L[𝕜] W, ∀ w : W, P w = w)
    (T : E →L[𝕜] E) (hT : IsStrictlySingular T) :
    IsStrictlySingular (e.toContinuousLinearMap.comp
      ((ContinuousLinearMap.precomp 𝕜 T).comp e.symm.toContinuousLinearMap)) := by
  let A : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 T
  let B := e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)
  change IsStrictlySingular B
  intro M hM hMdim
  rintro ⟨c, hc, hb⟩
  letI : CompleteSpace M := hM.completeSpace_coe
  let R := B.comp M.subtypeL
  let K : NNReal := ⟨c⁻¹, by positivity⟩
  have hR : AntilipschitzWith K R :=
    R.antilipschitz_of_bound fun x => by
      change ‖x‖ ≤ c⁻¹ * ‖B x‖
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact hb x
  have hclosed : IsClosed (R.range : Set F) := hR.isClosed_range R.uniformContinuous
  let i := R.equivRange hR.injective hclosed
  have hinf : ¬FiniteDimensional 𝕜 R.range := by
    intro h
    letI := h
    exact hMdim (FiniteDimensional.of_injective i.toLinearMap i.injective)
  obtain ⟨W, hWsub, hW, hWd, P, hP⟩ := hcomp R.range hclosed hinf
  let toRange : W →L[𝕜] R.range :=
    (Submodule.inclusion hWsub).mkContinuous 1 (fun w => by
      change ‖w‖ ≤ 1 * ‖w‖
      rw [one_mul])
  let J : W →L[𝕜] StrongDual 𝕜 E := e.symm.toContinuousLinearMap.comp
    (M.subtypeL.comp (i.symm.toContinuousLinearMap.comp toRange))
  let Q := P.comp e.toContinuousLinearMap
  have hfactor (w : W) : Q (A (J w)) = w := by
    change P (B ((i.symm (toRange w) : M) : F)) = w
    have hieq : (i (i.symm (toRange w)) : F) = B ((i.symm (toRange w) : M) : F) := rfl
    rw [← hieq]
    rw [i.apply_symm_apply]
    exact hP w
  have hdual : ¬FiniteDimensional 𝕜 (StrongDual 𝕜 W) := by
    intro hf
    letI := hf
    haveI : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 W)) :=
      FiniteDimensional.of_injective (ContinuousLinearMap.coeLM 𝕜 :
        StrongDual 𝕜 (StrongDual 𝕜 W) →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 W))
        ContinuousLinearMap.coe_injective
    let U : W →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 W) :=
      (NormedSpace.inclusionInDoubleDualLi (E := W) 𝕜).toLinearMap
    have hU : Function.Injective U :=
      (NormedSpace.inclusionInDoubleDualLi (E := W) 𝕜).injective
    apply hWd
    exact FiniteDimensional.of_injective (K := 𝕜) (V := ↥W)
      (V₂ := StrongDual 𝕜 (StrongDual 𝕜 W)) U hU
  exact not_strictlySingular_of_adjoint_factor hrefl hdual T J Q hfactor hT

end TransferStrictSingularity


section HilbertComplement

variable {𝕜 E H : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma has_projection_of_bounded_below_to_hilbert
    (A : E →L[𝕜] H) (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    {c : ℝ} (hc : 0 < c) (h : ∀ x : M, c * ‖x‖ ≤ ‖A x‖) :
    ∃ P : E →L[𝕜] M, ∀ x : M, P x = x := by
  letI : CompleteSpace M := hM.completeSpace_coe
  let B := A.comp M.subtypeL
  let K : NNReal := ⟨c⁻¹, by positivity⟩
  have hb : AntilipschitzWith K B := B.antilipschitz_of_bound fun x => by
    change ‖x‖ ≤ c⁻¹ * ‖A x‖
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact h x
  have hN : IsClosed (B.range : Set H) := hb.isClosed_range B.uniformContinuous
  letI : CompleteSpace B.range := hN.completeSpace_coe
  let e := B.equivRange hb.injective hN
  refine ⟨e.symm.toContinuousLinearMap.comp
    (B.range.orthogonalProjectionOnto.comp A), fun x => ?_⟩
  change e.symm (B.range.orthogonalProjectionOnto (e x : H)) = x
  rw [B.range.orthogonalProjectionOnto_mem_subspace_eq_self, e.symm_apply_apply]

end HilbertComplement

section ComplementedSubspaces

variable {𝕜 E H : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma exists_normalized_weakNull_in_submodule
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)]
    (N : Submodule 𝕜 E) (hN : ¬FiniteDimensional 𝕜 N) :
    ∃ u : ℕ → E, WeakNull (𝕜 := 𝕜) u ∧ (∀ n, u n ∈ N) ∧ ∀ n, ‖u n‖ = 1 := by
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 E)
  have hu (n : ℕ) : ∃ x : N, ‖x‖ = 1 ∧ ∀ i : Fin n, g i x = 0 := by
    let B : N →ₗ[𝕜] (Fin n → 𝕜) := LinearMap.pi fun i => (g i).toLinearMap.comp N.subtype
    have hB : ¬Function.Injective B := fun hb => hN (FiniteDimensional.of_injective B hb)
    have hker : ∃ x : N, x ≠ 0 ∧ B x = 0 := by
      by_contra! h
      exact hB (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.2 fun x hx => by
        by_contra hne
        exact h x hne hx))
    obtain ⟨x, hx, hbx⟩ := hker
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, ?_, fun i => ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]
    · have hi : g i x = 0 := congrFun hbx i
      simp [hi]
  choose u hun huz using hu
  refine ⟨fun n => (u n : E), fun l => ?_, fun n => (u n).property, hun⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hg l ε hε
  refine ⟨i + 1, fun n hn => ?_⟩
  have hh : g i (u n) = 0 := huz n ⟨i, by omega⟩
  have hbound := (l - g i).le_opNorm (u n : E)
  simp only [ContinuousLinearMap.sub_apply, hh, sub_zero] at hbound
  change dist (l (u n)) 0 < ε
  rw [dist_zero_right]
  rw [dist_eq_norm] at hi
  exact hbound.trans_lt (by simpa only [show ‖(u n : E)‖ = 1 from hun n, mul_one] using hi)

private lemma exists_complemented_of_hilbert_lower [CompleteSpace E]
    (N : Submodule 𝕜 E) (hN : IsClosed (N : Set E))
    (A : E →L[𝕜] H) (u : ℕ → E) (hu : ∀ n, u n ∈ N)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * coeffNorm 2 s a ≤ ‖∑ i ∈ s, a i • A (u i)‖)
    (hhi : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ i ∈ s, a i • u i‖ ≤ C * coeffNorm 2 s a) :
    ∃ W : Submodule 𝕜 E, W ≤ N ∧ IsClosed (W : Set E) ∧ ¬FiniteDimensional 𝕜 W ∧
      ∃ P : E →L[𝕜] W, ∀ w : W, P w = w := by
  let M := Submodule.span 𝕜 (range u)
  let W := M.topologicalClosure
  have hW : IsClosed (W : Set E) := M.isClosed_topologicalClosure
  have hlow (z : E) (hz : z ∈ M) : (c / C) * ‖z‖ ≤ ‖A z‖ := by
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
    simp only [Finsupp.sum, map_sum, map_smul]
    calc
      _ ≤ (c / C) * (C * coeffNorm 2 a.support a) :=
        mul_le_mul_of_nonneg_left (hhi a.support a) (by positivity)
      _ = c * coeffNorm 2 a.support a := by field_simp
      _ ≤ _ := hlo _ _
  have hWlo (w : W) : c / C * ‖(w : E)‖ ≤ ‖A w‖ := by
    have hw : (w : E) ∈ closure (M : Set E) := by
      rw [← Submodule.topologicalClosure_coe]
      exact w.property
    exact closure_minimal (fun z hz => hlow z hz)
      (isClosed_le (continuous_const.mul continuous_norm) A.continuous.norm) hw
  have hind : LinearIndependent 𝕜 u := by
    apply linearIndependent_iff'.2
    intro s a ha i hi
    have hz := hlo s a
    simp only [← map_smul, ← map_sum, ha, map_zero, norm_zero] at hz
    have hh : coeffNorm 2 s a ≤ 0 := le_of_mul_le_mul_left (by simpa only [mul_zero] using hz) hc
    exact norm_eq_zero.mp ((norm_le_coeffNorm (by norm_num : (0 : ℝ) < 2) hi).trans hh
      |>.antisymm (norm_nonneg _))
  have hdim : ¬FiniteDimensional 𝕜 W := by
    intro hf
    letI := hf
    let v (n : ℕ) : W := ⟨u n, M.le_topologicalClosure (Submodule.subset_span (mem_range_self n))⟩
    have hv : LinearIndependent 𝕜 v := LinearIndependent.of_comp W.subtype hind
    letI : Finite ℕ := hv.finite
    exact not_finite ℕ
  refine ⟨W, ?_, hW, hdim, has_projection_of_bounded_below_to_hilbert A W hW
    (div_pos hc hC) hWlo⟩
  change (W : Set E) ⊆ (N : Set E)
  rw [show (W : Set E) = closure (M : Set E) from Submodule.topologicalClosure_coe M]
  exact closure_minimal (Submodule.span_le.2 (range_subset_iff.2 hu)) hN

end ComplementedSubspaces

section DisjointProjection

variable {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def lpRestrict {B : Set α} (hB : MeasurableSet B) : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  let f (x : Lp 𝕜 p μ) := ((Lp.memLp x).indicator hB).toLp (B.indicator x)
  have hf (x : Lp 𝕜 p μ) : ⇑(f x) =ᵐ[μ] B.indicator x := ((Lp.memLp x).indicator hB).coeFn_toLp
  let F : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 p μ :=
    { toFun := f
      map_add' := fun x y => Lp.ext (by
        filter_upwards [hf (x + y), Lp.coeFn_add (f x) (f y), hf x, hf y, Lp.coeFn_add x y]
          with a h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₂, Pi.add_apply, h₃, h₄]
        by_cases ha : a ∈ B
        · rw [indicator_of_mem ha, indicator_of_mem ha, indicator_of_mem ha, h₅, Pi.add_apply]
        · rw [indicator_of_notMem ha, indicator_of_notMem ha, indicator_of_notMem ha, zero_add])
      map_smul' := fun c x => Lp.ext (by
        filter_upwards [hf (c • x), hf x, Lp.coeFn_smul c x, Lp.coeFn_smul c (f x)]
          with a h₁ h₂ h₃ h₄
        rw [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₂]
        by_cases ha : a ∈ B
        · rw [indicator_of_mem ha, indicator_of_mem ha, h₃, Pi.smul_apply]
        · rw [indicator_of_notMem ha, indicator_of_notMem ha, smul_zero]) }
  F.mkContinuous 1 fun x => by
    change ‖f x‖ ≤ 1 * ‖x‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp x).2.ne (eLpNorm_indicator_le _)

private lemma lpRestrict_ae {B : Set α} (hB : MeasurableSet B) (x : Lp 𝕜 p μ) :
    ⇑(lpRestrict hB x) =ᵐ[μ] B.indicator x :=
  ((Lp.memLp x).indicator hB).coeFn_toLp

private lemma sum_norm_pow_lpRestrict_le (hp : p ≠ ⊤) (B : ℕ → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (x : Lp 𝕜 p μ) (s : Finset ℕ) :
    ∑ i ∈ s, ‖lpRestrict (hB i) x‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
  have heq := disjoint_sum_norm hp (fun i => (B i).indicator x)
    (fun i => lpRestrict_ae (hB i) x) hd
    (fun i a ha => Set.indicator_of_notMem ha _) s (fun _ => (1 : 𝕜))
  simp only [norm_one, one_mul, one_smul] at heq
  rw [← heq]
  have hsum : ⇑(∑ i ∈ s, lpRestrict (hB i) x) =ᵐ[μ]
      fun a => ∑ i ∈ s, (B i).indicator x a := by
    have h := Lp.coeFn_fun_finsetSum s (fun i => lpRestrict (hB i) x)
    filter_upwards [h, (eventually_all_finset s).mpr (fun i _ => lpRestrict_ae (hB i) x)]
      with a ha hb
    exact ha.trans (Finset.sum_congr rfl hb)
  have hn : ‖∑ i ∈ s, lpRestrict (hB i) x‖ ≤ ‖x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hsum] with a ha
    rw [ha]
    classical
    by_cases h : ∃ i ∈ s, a ∈ B i
    · obtain ⟨i, hi, hai⟩ := h
      rw [Finset.sum_eq_single i _ (fun hni => (hni hi).elim), indicator_of_mem hai]
      intro j hj hji
      exact indicator_of_notMem (fun haj => Set.disjoint_left.mp (hd hji) haj hai) _
    · rw [Finset.sum_eq_zero (fun i hi => indicator_of_notMem (fun hai => h ⟨i, hi, hai⟩) _),
        norm_zero]
      exact norm_nonneg _
  exact Real.rpow_le_rpow (norm_nonneg _) hn (by positivity)

end DisjointProjection
section LpSynthesis

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma lp_synthesis (hp : p ≠ ⊤) (v : ℕ → E) {C : ℝ} (hC : 0 < C)
    (hv : ∀ (s : Finset ℕ) (a : ℕ → 𝕜), ‖∑ i ∈ s, a i • v i‖ ≤ C * coeffNorm p.toReal s a) :
    ∃ S : lp (fun _ : ℕ => 𝕜) p →L[𝕜] E,
      ∀ a, HasSum (fun i => a i • v i) (S a) := by
  have hpR := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hsumNorm (a : lp (fun _ : ℕ => 𝕜) p) (s : Finset ℕ) :
      ‖∑ i ∈ s, lp.single p i (a i)‖ = coeffNorm p.toReal s a := by
    unfold coeffNorm
    rw [← lp.norm_sum_single hpR (fun i => a i) s, ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ hpR.ne', Real.rpow_one]
  have hlp (a : lp (fun _ : ℕ => 𝕜) p) : Summable (fun i => lp.single p i (a i)) :=
    (lp.hasSum_single hp a).summable
  have hs (a : lp (fun _ : ℕ => 𝕜) p) : Summable (fun i => a i • v i) := by
    refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (hlp a) (ε / C) (div_pos hε hC)
    refine ⟨s, fun t ht => (hv t a).trans_lt ?_⟩
    rw [← hsumNorm]
    exact (lt_div_iff₀' hC).mp (hs t ht)
  let F : lp (fun _ : ℕ => 𝕜) p →ₗ[𝕜] E :=
    { toFun := fun a => ∑' i, a i • v i
      map_add' := fun a b => by
        change (∑' i, (a + b) i • v i) = _
        simp only [lp.coeFn_add, Pi.add_apply, add_smul, ← (hs a).tsum_add (hs b)]
      map_smul' := fun c a => by
        change (∑' i, (c • a) i • v i) = c • ∑' i, a i • v i
        simpa only [lp.coeFn_smul, Pi.smul_apply, mul_smul, smul_eq_mul]
          using (hs a).tsum_const_smul c }
  let S := F.mkContinuous C fun a => by
    have hlim := (hs a).hasSum
    change ‖∑' i, a i • v i‖ ≤ C * ‖a‖
    apply le_of_tendsto' hlim.norm
    intro s
    refine (hv s a).trans ?_
    rw [← hsumNorm]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpR).mp
      ((lp.norm_sum_single hpR (fun i => a i) s).le.trans (lp.sum_rpow_le_norm_rpow hpR a s))
  exact ⟨S, fun a => (hs a).hasSum⟩

end LpSynthesis
section LpAnalysis

variable {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma lpRestrict_indicator {B C : Set α} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (x : Lp 𝕜 p μ) :
    ⇑(lpRestrict hB (lpRestrict hC x)) =ᵐ[μ] B.indicator (C.indicator x) := by
  filter_upwards [lpRestrict_ae hB (lpRestrict hC x), lpRestrict_ae hC x] with a ha hc
  by_cases h : a ∈ B
  · simpa only [indicator_of_mem h] using ha.trans ((indicator_of_mem h _).trans hc)
  · simpa only [indicator_of_notMem h] using ha

private lemma lp_analysis (hp : p ≠ ⊤) (B : ℕ → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) (v : ℕ → Lp 𝕜 p μ)
    (hv : ∀ i, (1 : ℝ) / 2 ≤ ‖lpRestrict (hB i) (v i)‖) :
    ∃ A : Lp 𝕜 p μ →L[𝕜] lp (fun _ : ℕ => 𝕜) p, ‖A‖ ≤ 2 ∧
      ∀ i j, A (lpRestrict (hB i) (v i)) j = if j = i then 1 else 0 := by
  classical
  let r (i : ℕ) : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ := lpRestrict (hB i)
  have hpR := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  choose l hl hlv using fun i => exists_dual_vector'' 𝕜 (r i (v i))
  let m (i : ℕ) : StrongDual 𝕜 (Lp 𝕜 p μ) := ((‖r i (v i)‖⁻¹ : ℝ) : 𝕜) • (l i).comp (r i)
  have hm (i : ℕ) (x : Lp 𝕜 p μ) : ‖m i x‖ ≤ 2 * ‖r i x‖ := by
    have hpos : 0 < ‖r i (v i)‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hv i)
    have hInv : ‖r i (v i)‖⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      linarith [hv i]
    simp only [m, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    refine (mul_le_mul_of_nonneg_left ((l i).le_opNorm (r i x)) (inv_nonneg.mpr hpos.le)).trans ?_
    exact (mul_le_mul hInv (mul_le_of_le_one_left (norm_nonneg _) (hl i))
      (by positivity) (by norm_num))
  have hsum (x : Lp 𝕜 p μ) (s : Finset ℕ) :
      ∑ i ∈ s, ‖m i x‖ ^ p.toReal ≤ (2 * ‖x‖) ^ p.toReal := by
    calc
      _ ≤ ∑ i ∈ s, (2 * ‖r i x‖) ^ p.toReal :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (hm i x) hpR.le
      _ = (2 : ℝ) ^ p.toReal * ∑ i ∈ s, ‖r i x‖ ^ p.toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          Real.mul_rpow (by norm_num) (norm_nonneg (r i x))
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg x)]
        exact mul_le_mul_of_nonneg_left (sum_norm_pow_lpRestrict_le hp B hB hd x s) (by positivity)
  let F : Lp 𝕜 p μ →ₗ[𝕜] lp (fun _ : ℕ => 𝕜) p :=
    { toFun := fun x => ⟨fun i => m i x, memℓp_gen' (hsum x)⟩
      map_add' := fun x y => Subtype.ext (funext fun i => (m i).map_add x y)
      map_smul' := fun a x => Subtype.ext (funext fun i => (m i).map_smul a x) }
  let A := F.mkContinuous 2 fun x =>
    lp.norm_le_of_forall_sum_le hpR (by positivity) (hsum x)
  refine ⟨A, LinearMap.mkContinuous_norm_le _ (by norm_num) _, fun i j => ?_⟩
  change m j (r i (v i)) = _
  have hr : r j (r i (v i)) = if j = i then r i (v i) else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [if_true]
      apply Lp.ext
      filter_upwards [lpRestrict_indicator (hB i) (hB i) (v i),
        lpRestrict_ae (hB i) (v i)] with a ha hb
      rw [ha, hb]
      by_cases h : a ∈ B i <;> simp [h, indicator_of_mem, indicator_of_notMem]
    · simp only [if_neg hj]
      apply Lp.ext
      filter_upwards [lpRestrict_indicator (hB j) (hB i) (v i),
        Lp.coeFn_zero 𝕜 p μ] with a ha hb
      rw [ha, hb, Pi.zero_apply]
      by_cases h : a ∈ B j
      · rw [indicator_of_mem h, indicator_of_notMem (fun h' => Set.disjoint_left.mp (hd hj) h h')]
      · rw [indicator_of_notMem h]
  change ((‖r j (v j)‖⁻¹ : ℝ) : 𝕜) • l j (r j (r i (v i))) = _
  by_cases hj : j = i
  · subst j
    rw [hr, if_pos rfl, hlv, smul_eq_mul, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (by linarith [hv i] : ‖r i (v i)‖ ≠ 0), RCLike.ofReal_one]
    simp
  · simp only [hr, if_neg hj, map_zero, smul_zero]

end LpAnalysis
set_option maxHeartbeats 600000 in
private lemma interval_lp_complemented_disjoint_case (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hfin : p < ⊤)
    (N : Submodule 𝕜 (IntervalLp 𝕜 p)) (hN : IsClosed (N : Set (IntervalLp 𝕜 p)))
    (u : ℕ → IntervalLp 𝕜 p) (hu : ∀ n, u n ∈ N) (hun : ∀ n, ‖u n‖ = 1)
    (hnull : TendstoInMeasure (volume.restrict unitInterval) (fun n x => u n x) atTop 0) :
    ∃ W : Submodule 𝕜 (IntervalLp 𝕜 p), W ≤ N ∧ IsClosed (W : Set (IntervalLp 𝕜 p)) ∧
      ¬FiniteDimensional 𝕜 W ∧ ∃ P : IntervalLp 𝕜 p →L[𝕜] W, ∀ w : W, P w = w := by
  classical
  letI := interval_probability
  let X := IntervalLp 𝕜 p
  let Y := lp (fun _ : ℕ => 𝕜) p
  have hpR := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hfin.ne
  let e (i : ℕ) : ℝ := (1 / 8) / 2 ^ i
  obtain ⟨f, hf, B, hB, hd, herr⟩ := disjointApproximation hfin.ne u hnull
    (fun i => e i / 2) (fun i => by dsimp [e]; positivity)
  let w (i : ℕ) : X := u (f i)
  let v (i : ℕ) : X := lpRestrict (hB i) (w i)
  let g (i : ℕ) := (B i).indicator (w i)
  have hvg (i : ℕ) : ⇑(v i) =ᵐ[volume.restrict unitInterval] g i :=
    lpRestrict_ae _ _
  have heb (i : ℕ) : ‖w i - v i‖ ≤ e i := by
    have hfun : (⇑(w i) - ⇑(v i)) =ᵐ[volume.restrict unitInterval]
        (fun x => w i x - g i x) := EventuallyEq.rfl.sub (hvg i)
    rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae hfun]
    have h := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (herr i))
    rw [ENNReal.toReal_ofReal (by dsimp [e]; positivity)] at h
    convert h using 1
    ring
  have heb' (i : ℕ) : ‖w i - v i‖ ≤ 1 / 8 :=
    (heb i).trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hnv (i : ℕ) : (1 : ℝ) / 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2 := by
    have hw : ‖w i‖ = 1 := hun (f i)
    have h₁ := norm_le_insert' (w i) (v i)
    have h₂ := norm_le_insert (w i) (v i)
    constructor <;> linarith [heb' i]
  have hV (s : Finset ℕ) (a : ℕ → 𝕜) :
      ‖∑ i ∈ s, a i • v i‖ ≤ 2 * coeffNorm p.toReal s a :=
    (disjoint_basis hfin.ne g hvg hd (fun _ _ hx => indicator_of_notMem hx _)
      (by norm_num) (by norm_num) hnv s a).2
  have he_sum : HasSum e (1 / 4) := by
    convert hasSum_geometric_two' (1 / 4 : ℝ) using 1
    funext i
    dsimp [e]
    ring
  have hdiff (s : Finset ℕ) (a : ℕ → 𝕜) :
      ‖(∑ i ∈ s, a i • w i) - (∑ i ∈ s, a i • v i)‖ ≤ (1 / 4) * coeffNorm p.toReal s a :=
    sum_perturbation hpR w v e he_sum.summable he_sum.tsum_eq.le heb s a
  have hW (s : Finset ℕ) (a : ℕ → 𝕜) :
      ‖∑ i ∈ s, a i • w i‖ ≤ (9 / 4) * coeffNorm p.toReal s a := by
    have h := norm_le_insert' (∑ i ∈ s, a i • w i) (∑ i ∈ s, a i • v i)
    linarith [hdiff s a, hV s a]
  obtain ⟨A, hA, hAc⟩ := lp_analysis hfin.ne B hB hd w (fun i => (hnv i).1)
  obtain ⟨V, hVs⟩ := lp_synthesis hfin.ne v (by norm_num) hV
  obtain ⟨U, hUs⟩ := lp_synthesis hfin.ne w (by norm_num) hW
  have hAV (a : Y) : A (V a) = a := by
    ext j
    let l := (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p j).comp A
    change l (V a) = a j
    rw [← (hVs a).tsum_eq, l.map_tsum (hVs a).summable, tsum_eq_single j]
    · change (A (a j • v j)) j = _
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply]
      simp [hAc, v]
    · intro i hij
      change (A (a i • v i)) j = 0
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply]
      simp [hAc, v, Ne.symm hij]
  have hUV (a : Y) : ‖U a - V a‖ ≤ (1 / 4) * ‖a‖ := by
    apply le_of_tendsto' ((hUs a).sub (hVs a)).norm
    intro s
    change ‖∑ i ∈ s, (a i • w i - a i • v i)‖ ≤ _
    rw [Finset.sum_sub_distrib]
    refine (hdiff s a).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold coeffNorm
    calc
      _ ≤ (‖a‖ ^ p.toReal) ^ p.toReal⁻¹ :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
          (lp.sum_rpow_le_norm_rpow hpR a s) (inv_nonneg.mpr hpR.le)
      _ = ‖a‖ := by rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpR.ne', Real.rpow_one]
  let D : Y →L[𝕜] Y := 1 - A.comp U
  have hD : ‖D‖ ≤ 1 / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro a
    change ‖a - A (U a)‖ ≤ _
    calc
      ‖a - A (U a)‖ = ‖A (U a - V a)‖ := by rw [map_sub, hAV, norm_sub_rev]
      _ ≤ ‖A‖ * ‖U a - V a‖ := A.le_opNorm _
      _ ≤ 2 * ((1 / 4) * ‖a‖) := mul_le_mul hA (hUV a) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hDlt : ‖D‖ < 1 := hD.trans_lt (by norm_num)
  let F := ContinuousLinearEquiv.ofUnit (Units.oneSub D hDlt)
  have hF (a : Y) : F a = A (U a) := by
    change ((↑(Units.oneSub D hDlt) : Y →L[𝕜] Y) a) = _
    rw [Units.val_oneSub]
    change a - (a - A (U a)) = _
    abel
  let L := F.symm.toContinuousLinearMap.comp A
  have hL (a : Y) : L (U a) = a := by
    change F.symm (A (U a)) = a
    rw [← hF, F.symm_apply_apply]
  have hinj : Function.Injective U := Function.LeftInverse.injective hL
  let W := U.range
  have hWN : W ≤ N := by
    rintro - ⟨a, rfl⟩
    exact hN.mem_of_tendsto (hUs a)
      (Eventually.of_forall fun s => N.sum_mem fun i _ => N.smul_mem _ (hu (f i)))
  have hWclosed : IsClosed (W : Set X) := by
    have heq : W = (ContinuousLinearMap.id 𝕜 X - U.comp L).ker := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        change U a - U (L (U a)) = 0
        rw [hL, sub_self]
      · intro hx
        change x - U (L x) = 0 at hx
        exact ⟨L x, (sub_eq_zero.mp hx).symm⟩
    rw [heq]
    exact ContinuousLinearMap.isClosed_ker _
  let J : Y →L[𝕜] W := U.codRestrict W fun a => ⟨a, rfl⟩
  have hdim : ¬FiniteDimensional 𝕜 W := by
    intro hdim
    letI := hdim
    have hli : LinearIndependent 𝕜 (fun i : ℕ => (lp.single p i (1 : 𝕜) : Y)) := by
      apply linearIndependent_iff'.mpr
      intro s a ha j hj
      let l : Y →L[𝕜] 𝕜 := lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p j
      have h := congrArg l ha
      simp only [map_sum, map_smul, map_zero] at h
      change (∑ i ∈ s, a i • (lp.single p i (1 : 𝕜) : Y) j) = 0 at h
      rw [Finset.sum_eq_single_of_mem j hj] at h
      · simpa using h
      · intro i hi hij
        rw [lp.single_apply_ne p i 1 (Ne.symm hij), smul_zero]
    have hind := hli.map' J.toLinearMap (LinearMap.ker_eq_bot.mpr
      (fun a b h => hinj (congrArg Subtype.val h)))
    letI : Finite ℕ := hind.finite
    exact not_finite ℕ
  refine ⟨W, hWN, hWclosed, hdim, J.comp L, ?_⟩
  rintro ⟨x, a, rfl⟩
  apply Subtype.ext
  exact congrArg U (hL a)

private lemma interval_lp_complemented_subspaces (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h₂ : 2 < p) (hfin : p < ⊤)
    (N : Submodule 𝕜 (IntervalLp 𝕜 p)) (hN : IsClosed (N : Set (IntervalLp 𝕜 p)))
    (hinf : ¬FiniteDimensional 𝕜 N) :
    ∃ W : Submodule 𝕜 (IntervalLp 𝕜 p), W ≤ N ∧ IsClosed (W : Set (IntervalLp 𝕜 p)) ∧
      ¬FiniteDimensional 𝕜 W ∧ ∃ P : IntervalLp 𝕜 p →L[𝕜] W, ∀ w : W, P w = w := by
  letI := interval_probability
  letI : Fact (p ≠ ⊤) := ⟨hfin.ne⟩
  obtain ⟨K, hK, hs⟩ := lp_quadratic_smoothness
    (𝕜 := 𝕜) (μ := volume.restrict unitInterval) h₂ hfin
  haveI : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (IntervalLp 𝕜 p)) :=
    separable_dual_of_quadratic_smoothness (K := 2 * K)
      (fun x y => by simpa only [show 2 * K / 2 = K by ring] using hs x y)
      (by positivity)
  obtain ⟨u, huw, hu, hun⟩ := exists_normalized_weakNull_in_submodule N hinf
  let A : IntervalLp 𝕜 p →L[𝕜] IntervalLp 𝕜 2 := lpToL2 h₂.le
  by_cases hnull : Tendsto (A ∘ u) atTop (𝓝 0)
  · exact interval_lp_complemented_disjoint_case 𝕜 p hfin N hN u hu hun
      (tendstoInMeasure_of_lpToL2 h₂.le u hnull)
  have hnf : ∃ d : ℝ, 0 < d ∧ ∃ᶠ i in atTop, d ≤ ‖A (u i)‖ := by
    rw [Metric.tendsto_atTop] at hnull
    push_neg at hnull
    obtain ⟨d, hd, hq⟩ := hnull
    refine ⟨d, hd, frequently_atTop'.mpr fun N => ?_⟩
    obtain ⟨k, hk, hkd⟩ := hq (N + 1)
    exact ⟨k, by omega, by simpa [Function.comp_apply, dist_zero_right] using hkd⟩
  obtain ⟨d, hd, hfreq⟩ := hnf
  obtain ⟨f, hf, hfb⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨g, hg, D, hD, hupper⟩ := lp_upper_two 𝕜 p h₂ hfin (u ∘ f) (huw.subseq hf)
    (fun n => (hun (f n)).le)
  obtain ⟨j, hj, hlower⟩ := hilbert_basis_lower (A ∘ (u ∘ f) ∘ g)
    (((huw.subseq hf).subseq hg).map A) hd (fun n => hfb (g n))
  let k := f ∘ g ∘ j
  apply exists_complemented_of_hilbert_lower N hN A (u ∘ k)
    (fun n => hu (k n)) (by positivity : 0 < d / 2) hD
  · exact hlower
  · intro s a
    simpa only [k, Finset.sum_map, Function.Embedding.coeFn_mk, hj.injective.extend_apply,
      Function.comp_apply, coeffNorm] using
      hupper (s.map ⟨j, hj.injective⟩) (Function.extend j a 0)

private lemma interval_lp_duality (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h₁ : 1 < p) (h₂ : p < 2) :
    ∃ (q : ℝ≥0∞) (hq : Fact (1 ≤ q)), 2 < q ∧ q < ⊤ ∧
      letI := hq
      ∃ e : StrongDual 𝕜 (IntervalLp 𝕜 p) ≃L[𝕜] IntervalLp 𝕜 q,
        ∀ T : IntervalLp 𝕜 p →L[𝕜] IntervalLp 𝕜 p,
          IsStrictlySingular T →
          IsStrictlySingular (e.toContinuousLinearMap.comp
            ((ContinuousLinearMap.precomp 𝕜 T).comp e.symm.toContinuousLinearMap)) := by
  obtain ⟨q, hq, hq₂, hqfin, ⟨e⟩, hrefl⟩ := interval_lp_conjugate_dual 𝕜 p h₁ h₂
  letI := hq
  exact ⟨q, hq, hq₂, hqfin, e, strictlySingular_adjoint_of_complemented_subspaces
    e hrefl (interval_lp_complemented_subspaces 𝕜 q hq₂ hqfin)⟩


private lemma compact_of_compact_adjoint {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (T : E →L[𝕜] E)
    (hT : IsCompactOperator (ContinuousLinearMap.precomp 𝕜 T :
      StrongDual 𝕜 E → StrongDual 𝕜 E)) : IsCompactOperator (T : E → E) := by
  classical
  by_contra h
  obtain ⟨ε, x, hε, hx, hsep⟩ := separated_unit_sequence h
  let A : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 T
  have hTb : TotallyBounded (A '' Metric.closedBall 0 1) :=
    ((isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).mp hT
      ).totallyBounded.subset subset_closure
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hTb (ε/4) (by positivity)
  letI : Fintype t := ht.fintype
  let U : Set (t → 𝕜) := Set.pi Set.univ (fun g : t => Metric.closedBall 0 ‖(g : StrongDual 𝕜 E)‖)
  let y (n : ℕ) (g : t) := g.val (x n)
  have hy (n : ℕ) : y n ∈ U := by
    intro g _
    change y n g ∈ Metric.closedBall 0 ‖g.val‖
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (g.val.le_opNorm _).trans ?_
    simpa using mul_le_mul_of_nonneg_left (hx n) (norm_nonneg g.val)
  have hU : IsCompact U := isCompact_univ_pi fun g => isCompact_closedBall _ _
  obtain ⟨z, hz, f, hf, hlim⟩ := hU.tendsto_subseq hy
  have hcoord (g : t) :
      ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ‖g.val (x (f i) - x (f j))‖ < ε / 2 := by
    have hc := Metric.cauchySeq_iff.mp
      ((tendsto_pi_nhds.mp hlim g).cauchySeq) (ε/2) (by positivity)
    simpa [y, dist_eq_norm, map_sub] using hc
  choose N hN using hcoord
  let n := Finset.univ.sup N
  let v := x (f n) - x (f (n+1))
  obtain ⟨l, hl, hlT⟩ := exists_dual_vector'' 𝕜 (T v)
  have hl' : A l ∈ A '' Metric.closedBall 0 1 :=
    mem_image_of_mem A (by simpa [Metric.mem_closedBall, dist_zero_right] using hl)
  obtain ⟨g, hg, hdist⟩ := mem_iUnion₂.mp (hcov hl')
  have hdist' : ‖A l - g‖ < ε/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hdist
  have hn : N ⟨g, hg⟩ ≤ n := Finset.le_sup (Finset.mem_univ _)
  have hsmall : ‖g v‖ < ε/2 := hN ⟨g, hg⟩ n hn (n+1) (hn.trans (Nat.le_succ _))
  have hv : ‖v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hx (f n), hx (f (n+1))])
  have heval : ‖(A l - g) v‖ ≤ ε / 2 := calc
    _ ≤ ‖A l - g‖ * ‖v‖ := (A l - g).le_opNorm _
    _ ≤ (ε / 4) * 2 := mul_le_mul hdist'.le hv (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hlarge : ε ≤ ‖T v‖ := by
    simpa [v, dist_eq_norm] using hsep _ _ (hf (Nat.lt_succ_self n))
  have heq : ‖(A l - g) v + g v‖ = ‖T v‖ := by
    simp [A, ContinuousLinearMap.precomp_apply, hlT, RCLike.norm_ofReal]
  have hsum := (norm_add_le ((A l - g) v) (g v))
  rw [heq] at hsum
  linarith

section EndpointDiagonal

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma normingRows_tendsto_zero (m : ℕ → StrongDual 𝕜 E)
    (hm : ∀ x s, ∑ i ∈ s, ‖m i x‖ ≤ ‖x‖) (x : E) :
    Tendsto (fun i => m i x) atTop (𝓝 0) := by
  have hs : Memℓp (fun i : ℕ => m i x) 1 := by
    apply memℓp_gen' (C := ‖x‖)
    simpa using hm x
  have hn : Summable (fun i : ℕ => ‖m i x‖) := by
    simpa using hs.summable (by norm_num)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn.tendsto_atTop_zero

private lemma coordinatewise_convergent_subseq (a : ℕ → ℕ → 𝕜)
    (M : ℝ) (ha : ∀ i j, ‖a i j‖ ≤ M) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ b : ℕ → 𝕜,
      ∀ j, Tendsto (fun i => a (f i) j) atTop (𝓝 (b j)) := by
  let v (n : ℕ) : ℕ → Metric.closedBall (0 : 𝕜) M :=
    fun j => ⟨a n j, by simpa [Metric.mem_closedBall, dist_zero_right] using ha n j⟩
  letI : CompactSpace (Metric.closedBall (0 : 𝕜) M) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨b, f, hf, hb⟩ := CompactSpace.tendsto_subseq v
  exact ⟨f, hf, fun j => b j, fun j =>
    (continuous_subtype_val.tendsto (b j)).comp (tendsto_pi_nhds.mp hb j)⟩

private lemma diagonal_l1_lower (m : ℕ → StrongDual 𝕜 E) (v : ℕ → E) {d : ℝ}
    (hd : 0 < d) (hm : ∀ x s, ∑ i ∈ s, ‖m i x‖ ≤ ‖x‖)
    (hv : ∀ i, d ≤ ‖m i (v i)‖)
    (hr : ∀ i, Tendsto (fun j => m i (v j)) atTop (𝓝 0))
    (hc : ∀ i, Tendsto (fun j => m j (v i)) atTop (𝓝 0)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      (d / 2) * (∑ i ∈ s, ‖a i‖) ≤ ‖∑ i ∈ s, a i • v (f i)‖ := by
  classical
  let w (i : ℕ) : ℝ := 1 / 2 / 2 ^ i
  have hw (i : ℕ) : 0 < w i := by dsimp [w]; positivity
  have hsum : HasSum w 1 := hasSum_geometric_two' 1
  have hws (s : Finset ℕ) : ∑ i ∈ s, w i ≤ 1 :=
    sum_le_hasSum s (fun i _ => (hw i).le) hsum
  have hw₁ (i : ℕ) : w i ≤ 1 := by simpa using hws {i}
  let R (i j a b : ℕ) :=
    ‖m a (v b)‖ ≤ (d / 2) * w i * w j ∧ ‖m b (v a)‖ ≤ (d / 2) * w i * w j
  have hR (i j a : ℕ) : ∀ᶠ b : ℕ in atTop, R i j a b := by
    have hp := mul_pos (mul_pos (half_pos hd) (hw i)) (hw j)
    have h₁ := (hr a).norm.eventually_lt_const (by simpa using hp)
    have h₂ := (hc a).norm.eventually_lt_const (by simpa using hp)
    filter_upwards [h₁, h₂] with b hb hc
    exact ⟨hb.le, hc.le⟩
  obtain ⟨f, hf, h⟩ := select_subsequence R hR
  have hcross (i j : ℕ) (hne : i ≠ j) : ‖m (f i) (v (f j))‖ ≤ (d / 2) * w j * w i := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (h i j hij).1
    · simpa [mul_right_comm (d / 2)] using (h j i hji).2
  refine ⟨f, hf, fun s a => ?_⟩
  let z := ∑ i ∈ s, a i • v (f i)
  let e (i j : ℕ) : ℝ := if i = j then 0 else ‖a j‖ * ((d / 2) * w j * w i)
  have hrow (i : ℕ) (hi : i ∈ s) : d * ‖a i‖ ≤ ‖m (f i) z‖ + ∑ j ∈ s, e i j := by
    have hsplit : a i • m (f i) (v (f i)) =
        m (f i) z - ∑ j ∈ s.erase i, a j • m (f i) (v (f j)) := by
      simp only [z, map_sum, map_smul]
      rw [← Finset.sum_erase_add _ _ hi]
      abel
    have herr : ‖∑ j ∈ s.erase i, a j • m (f i) (v (f j))‖ ≤ ∑ j ∈ s, e i j := by
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_erase_add _ _ hi, show e i i = 0 by simp [e], add_zero]
      refine Finset.sum_le_sum fun j hj => ?_
      have hji := Finset.ne_of_mem_erase hj
      change ‖a j • m (f i) (v (f j))‖ ≤ if i = j then 0 else _
      rw [norm_smul, if_neg hji.symm]
      exact mul_le_mul_of_nonneg_left (hcross i j hji.symm) (norm_nonneg _)
    calc
      _ ≤ ‖a i • m (f i) (v (f i))‖ := by
        rw [norm_smul, mul_comm d]
        exact mul_le_mul_of_nonneg_left (hv (f i)) (norm_nonneg _)
      _ ≤ _ := by rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add_right herr _)
  have herr : ∑ i ∈ s, ∑ j ∈ s, e i j ≤ (d / 2) * ∑ j ∈ s, ‖a j‖ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      _ ≤ ∑ i ∈ s, (d / 2 * ‖a j‖) * w j * w i := by
        refine Finset.sum_le_sum fun i _ => ?_
        change (if i = j then 0 else ‖a j‖ * (d / 2 * w j * w i)) ≤ _
        split_ifs
        · positivity
        · ring_nf
          rfl
      _ = ((d / 2 * ‖a j‖) * w j) * ∑ i ∈ s, w i := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        calc
          _ ≤ ((d / 2 * ‖a j‖) * w j) * 1 :=
            mul_le_mul_of_nonneg_left (hws s) (by positivity)
          _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_right (by positivity) (hw₁ j)
  have htotal := Finset.sum_le_sum hrow
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at htotal
  have hmeasure : ∑ i ∈ s, ‖m (f i) z‖ ≤ ‖z‖ := by
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using hm z (s.map ⟨f, hf.injective⟩)
  change _ ≤ ‖z‖
  linarith

end EndpointDiagonal

section EndpointL1Disjoint

variable {𝕜 α : Type} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}

private lemma lpRestrict_norm_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set α}
    (hA : MeasurableSet A) (x : Lp 𝕜 p μ) :
    ‖lpRestrict hA x‖ = (eLpNorm (A.indicator x) p μ).toReal :=
  by rw [Lp.norm_def, eLpNorm_congr_ae (lpRestrict_ae hA x)]

private lemma normingRows_of_not_unifIntegrable (u : ℕ → Lp 𝕜 1 μ)
    (hbad : ¬UnifIntegrable (fun i x => u i x) 1 μ) :
    ∃ d : ℝ, 0 < d ∧ ∃ f : ℕ → ℕ, ∃ m : ℕ → StrongDual 𝕜 (Lp 𝕜 1 μ),
      (∀ x s, ∑ i ∈ s, ‖m i x‖ ≤ ‖x‖) ∧ ∀ i, d ≤ ‖m i (u (f i))‖ := by
  classical
  unfold UnifIntegrable at hbad
  push_neg at hbad
  obtain ⟨ε, hε, hbad⟩ := hbad
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  choose k A hA hμ hlarge using fun n => hbad (e n) (he n)
  let v (n : ℕ) := u (k n)
  have hv (n : ℕ) : ε < ‖lpRestrict (hA n) (v n)‖ := by
    rw [lpRestrict_norm_eq]
    have hb : eLpNorm ((A n).indicator (v n)) 1 μ < ⊤ :=
      ((Lp.memLp (v n)).indicator (hA n)).2
    simpa [ENNReal.toReal_ofReal hε.le] using
      (ENNReal.toReal_strict_mono hb.ne (hlarge n))
  have ha0 : Tendsto (fun b => μ (A b)) atTop (𝓝 0) := by
    have he0 : Tendsto e atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : Tendsto (fun i => ENNReal.ofReal (e i)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp he0
    rw [ENNReal.ofReal_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hμ
  choose δ hδ hδnorm using fun a => (Lp.memLp (v a)).eLpNorm_indicator_le
    (by norm_num : (1 : ℝ≥0∞) ≤ 1) (by simp) (half_pos hε)
  let w (n : ℕ) : ℝ≥0∞ := 2 ^ (-1 - n : ℤ)
  have hw (n : ℕ) : w n ≠ 0 := (ENNReal.zpow_pos (by norm_num) (by norm_num) _).ne'
  have hs : ∑' n, w n = 1 := ENNReal.tsum_two_zpow_neg_add_one
  let R (i j a b : ℕ) := μ (A b) ≤ w (i - (j + 1)) * ENNReal.ofReal (δ a)
  have hR (i j a : ℕ) : ∀ᶠ b : ℕ in atTop, R i j a b := by
    exact (ha0.eventually_lt_const (pos_iff_ne_zero.mpr
      (mul_ne_zero (hw _) (ENNReal.ofReal_ne_zero_iff.mpr (hδ _))))).mono fun _ h => h.le
  obtain ⟨g, -, hg⟩ := select_subsequence R hR
  let U (i : ℕ) := ⋃ n : ℕ, A (g (i + 1 + n))
  have hU (i : ℕ) : MeasurableSet (U i) := MeasurableSet.iUnion fun n => hA _
  have hUμ (i : ℕ) : μ (U i) ≤ ENNReal.ofReal (δ (g i)) := by
    calc
      _ ≤ ∑' n : ℕ, μ (A (g (i + 1 + n))) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, w n * ENNReal.ofReal (δ (g i)) := by
        apply ENNReal.tsum_le_tsum
        intro n
        have hb := hg i (i + 1 + n) (by omega)
        simpa [R] using hb
      _ = _ := by rw [ENNReal.tsum_mul_right, hs, one_mul]
  let B (i : ℕ) := A (g i) \ U i
  have hB (i : ℕ) : MeasurableSet (B i) := (hA _).diff (hU i)
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    have hlt (i j : ℕ) (hij : i < j) : Disjoint (B i) (B j) := by
      refine Set.disjoint_left.mpr fun x hx hy => hx.2 ?_
      exact Set.mem_iUnion.mpr ⟨j - (i+1), by
        have heq : i + 1 + (j - (i+1)) = j := by omega
        simpa only [heq] using hy.1⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  let r (i : ℕ) : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ := lpRestrict (hB i)
  have hb (i : ℕ) : ε / 2 ≤ ‖r i (v (g i))‖ := by
    let H := A (g i) ∩ U i
    have hH : MeasurableSet H := (hA _).inter (hU i)
    let x := v (g i)
    have hsplit : lpRestrict (hA (g i)) x = r i x + lpRestrict hH x := by
      apply Lp.ext
      filter_upwards [lpRestrict_ae (hA (g i)) x, lpRestrict_ae (hB i) x,
        lpRestrict_ae hH x, Lp.coeFn_add (r i x) (lpRestrict hH x)] with a ha hb hh hz
      rw [ha, hz, Pi.add_apply, hb, hh]
      by_cases h₁ : a ∈ A (g i) <;> by_cases h₂ : a ∈ U i <;> simp [B, H, h₁, h₂]
    have hsmall : ‖lpRestrict hH x‖ ≤ ε / 2 := by
      rw [lpRestrict_norm_eq]
      have hh := hδnorm (g i) H hH ((measure_mono inter_subset_right).trans (hUμ i))
      simpa only [ENNReal.toReal_ofReal (half_pos hε).le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    have htri := norm_add_le (r i x) (lpRestrict hH x)
    rw [← hsplit] at htri
    linarith [hv (g i)]
  choose l hl hlv using fun i => exists_dual_vector'' 𝕜 (r i (v (g i)))
  let m (i : ℕ) := (l i).comp (r i)
  refine ⟨ε / 2, half_pos hε, k ∘ g, m, fun x s => ?_, fun i => ?_⟩
  · calc
      _ ≤ ∑ i ∈ s, ‖r i x‖ := by
        refine Finset.sum_le_sum fun i _ => ((l i).le_opNorm _).trans ?_
        exact mul_le_of_le_one_left (norm_nonneg _) (hl i)
      _ ≤ _ := by
        simpa using sum_norm_pow_lpRestrict_le (𝕜 := 𝕜) (p := 1) (by simp) B hB hd x s
  · change _ ≤ ‖l i (r i (v (g i)))‖
    rw [hlv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact hb i

end EndpointL1Disjoint

section EndpointL1Singular

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma l1_sum_upper (v : ℕ → E) (M : ℝ) (hv : ∀ i, ‖v i‖ ≤ M)
    (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ s, a i • v i‖ ≤ M * ∑ i ∈ s, ‖a i‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)

private lemma not_singular_of_l1_detection {T : E →L[𝕜] E}
    (u : ℕ → E) (K d : ℝ) (hK : 0 < K) (hd : 0 < d) (hu : ∀ i, ‖u i‖ ≤ K)
    (m : ℕ → StrongDual 𝕜 E) (hm : ∀ x s, ∑ i ∈ s, ‖m i x‖ ≤ ‖x‖)
    (hdiag : ∀ i, d ≤ ‖m i (T (u i))‖) :
    ¬IsStrictlySingular T := by
  have hms (x : E) (i : ℕ) : ‖m i x‖ ≤ ‖x‖ := by simpa using hm x {i}
  have hu' (i : ℕ) : ‖T (u i)‖ ≤ ‖T‖ * K :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _))
  obtain ⟨f, hf, b, hb⟩ := coordinatewise_convergent_subseq (fun i j => m j (T (u i)))
    (‖T‖ * K) (fun i j => (hms _ _).trans (hu' _))
  have hex (j : ℕ) : ∃ N : ℕ, ∀ i ≥ N, ‖m (f i) (T (u (f j)))‖ < d / 2 := by
    have h := ((normingRows_tendsto_zero m hm (T (u (f j)))).comp hf.tendsto_atTop).norm
    rw [norm_zero] at h
    exact eventually_atTop.mp (h.eventually_lt_const (half_pos hd))
  choose N hN using hex
  let g : ℕ → ℕ := Nat.rec (N 0) fun j a => max (N (j+1)) (a+1)
  have hgN (i : ℕ) : N i ≤ g i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_left _ _
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun i =>
    lt_of_lt_of_le (Nat.lt_succ_self (g i)) (le_max_right _ _)
  let q (i : ℕ) := m (f (g i))
  let w (i : ℕ) := u (f (g i)) - u (f i)
  have hw (i : ℕ) : ‖w i‖ ≤ 2 * K := by
    simpa only [two_mul] using (norm_sub_le _ _).trans (add_le_add (hu (f (g i))) (hu (f i)))
  have hq (x : E) (s : Finset ℕ) : ∑ i ∈ s, ‖q i x‖ ≤ ‖x‖ := by
    simpa only [q, Finset.sum_map, Function.Embedding.coeFn_mk, Function.comp_apply] using
      hm x (s.map ⟨f ∘ g, (hf.comp hg).injective⟩)
  have hqd (i : ℕ) : d / 2 ≤ ‖q i (T (w i))‖ := by
    have h := norm_le_insert' (m (f (g i)) (T (u (f (g i))))) (m (f (g i)) (T (u (f i))))
    have hh := hN i (g i) (hgN i)
    dsimp [q, w]
    rw [map_sub, map_sub]
    linarith [hdiag (f (g i))]
  have hqr (i : ℕ) : Tendsto (fun j => q i (T (w j))) atTop (𝓝 0) := by
    simpa only [q, w, map_sub, Function.comp_apply, sub_self] using
      (((hb (f (g i))).comp hg.tendsto_atTop).sub (hb (f (g i))))
  obtain ⟨h, hh, hl⟩ := diagonal_l1_lower q (T ∘ w) (half_pos hd) hq hqd hqr
    (fun i => normingRows_tendsto_zero q hq (T (w i)))
  let x := w ∘ h
  have hl' (s : Finset ℕ) (a : ℕ → 𝕜) :
      (d / 2 / 2) * ∑ i ∈ s, ‖a i‖ ≤ ‖T (∑ i ∈ s, a i • x i)‖ := by
    simpa only [x, Function.comp_apply, map_sum, map_smul] using hl s a
  have hE : IsEquivalentToLpBasis (𝕜 := 𝕜) 1 (T ∘ x) := by
    refine ⟨d / 2 / 2, (‖T‖ + 1) * (2 * K), by positivity, by positivity, fun s a => ?_⟩
    simp only [coeffNorm, inv_one, Real.rpow_one]
    exact ⟨by simpa only [map_sum, map_smul, Function.comp_apply] using hl' s a,
      l1_sum_upper (T ∘ x) _ (fun i => (T.le_opNorm (x i)).trans
        (mul_le_mul (by linarith) (hw (h i)) (norm_nonneg _) (by positivity))) s a⟩
  apply not_singular_of_lower_bound_on_span
    (LinearIndependent.of_comp T.toLinearMap (hE.independent (by norm_num)))
    (show 0 < (d / 2 / 2) / (2 * K) by positivity)
  intro s a
  have h := l1_sum_upper x _ (fun i => hw (h i)) s a
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d / 2 / 2) / (2*K))).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : (2 * K) ≠ 0)]
  exact hl' s a

private lemma singular_L1_image_unifIntegrable {α : Type} [MeasurableSpace α]
    {μ : Measure α} (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ) (hT : IsStrictlySingular T)
    (u : ℕ → Lp 𝕜 1 μ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    UnifIntegrable (fun i x => T (u i) x) 1 μ := by
  by_contra hbad
  obtain ⟨d, hd, f, m, hm, hdiag⟩ := normingRows_of_not_unifIntegrable _ hbad
  exact not_singular_of_l1_detection (u ∘ f) 1 d (by norm_num) hd (fun i => hu (f i)) m hm hdiag hT

end EndpointL1Singular

section L1UIWeak

open scoped InnerProductSpace

variable {𝕜 : Type} [RCLike 𝕜]
local instance : IsProbabilityMeasure (volume.restrict unitInterval) := interval_probability

private def intervalLpIncl : IntervalLp 𝕜 2 →L[𝕜] IntervalLp 𝕜 1 :=
  let F : IntervalLp 𝕜 2 →ₗ[𝕜] IntervalLp 𝕜 1 :=
    { toFun := fun x => ⟨x.1, Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  F.mkContinuous 1 fun x => by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp x).2.ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable x))

private lemma l1_truncate (u : ℕ → IntervalLp 𝕜 1) (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M)
    (hUI : UnifIntegrable (fun n x => u n x) 1 (volume.restrict unitInterval))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∃ v : ℕ → IntervalLp 𝕜 2, (∀ n, ‖v n‖ ≤ K) ∧
      ∀ n, ‖u n - intervalLpIncl (v n)‖ ≤ ε := by
  let μ := volume.restrict unitInterval
  obtain ⟨δ, hδ, hδu⟩ := hUI hε
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (hu 0)
  let K := (M + 1) / δ
  have hK : 0 < K := div_pos (by linarith) hδ
  let A (n : ℕ) := {x : ℝ | K ≤ ‖u n x‖}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable.norm
  have hμA (n : ℕ) : μ (A n) ≤ ENNReal.ofReal δ := by
    have h := mul_meas_ge_le_pow_eLpNorm' μ (p := 1) (by simp) (by simp)
      (Lp.aestronglyMeasurable (u n)) (ENNReal.ofReal K)
    have hset : {x | ENNReal.ofReal K ≤ ‖u n x‖ₑ} = A n := by
      ext x
      change ENNReal.ofReal K ≤ ‖u n x‖ₑ ↔ K ≤ ‖u n x‖
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
    simp only [hset, ENNReal.toReal_one, ENNReal.rpow_one] at h
    have hnorm : eLpNorm (u n) 1 μ ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal (Lp.memLp (u n)).2.ne, ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (hu n)
    have hprod : ENNReal.ofReal K * ENNReal.ofReal δ = ENNReal.ofReal (M + 1) := by
      rw [← ENNReal.ofReal_mul hK.le, div_mul_cancel₀ _ hδ.ne']
    apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_ne_zero_iff.mpr hK) ENNReal.ofReal_ne_top).mp
    rw [mul_comm (μ (A n)), mul_comm (ENNReal.ofReal δ), hprod]
    exact h.trans (hnorm.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  let g (n : ℕ) := (A n)ᶜ.indicator (u n)
  have hg (n : ℕ) : eLpNorm (g n) 2 μ ≤ ENNReal.ofReal K := by
    have hpt (x : ℝ) : ‖g n x‖ ≤ K := by
      change ‖(A n)ᶜ.indicator (u n) x‖ ≤ K
      by_cases hx : x ∈ (A n)ᶜ
      · rw [indicator_of_mem hx]
        change ¬ K ≤ ‖u n x‖ at hx
        exact (lt_of_not_ge hx).le
      · rw [indicator_of_notMem hx, norm_zero]
        exact hK.le
    simpa using eLpNorm_le_of_ae_bound (p := 2) (ae_of_all μ hpt)
  have hm (n : ℕ) : MemLp (g n) 2 μ :=
    ⟨(Lp.aestronglyMeasurable _).indicator (hA n).compl, (hg n).trans_lt ENNReal.ofReal_lt_top⟩
  let v (n : ℕ) := (hm n).toLp (g n)
  refine ⟨K, v, fun n => ?_, fun n => ?_⟩
  · rw [show v n = (hm n).toLp (g n) by rfl, Lp.norm_toLp]
    simpa only [ENNReal.toReal_ofReal hK.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg n)
  · have hfun : ⇑(u n) - ⇑(intervalLpIncl (v n)) =ᵐ[μ] (A n).indicator (u n) := by
      change ⇑(u n) - ⇑(v n) =ᵐ[μ] _
      filter_upwards [(hm n).coeFn_toLp] with x hx
      rw [Pi.sub_apply, hx]
      by_cases ha : x ∈ A n <;> simp [g, ha]
    rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae hfun]
    simpa only [ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hδu n _ (hA n) (hμA n))

private lemma simultaneous_weak_limits {H : Type} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (v : ℕ → ℕ → H) (K : ℕ → ℝ)
    (hK : ∀ j i, ‖v j i‖ ≤ K j) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ w : ℕ → H,
      ∀ j (l : StrongDual 𝕜 H), Tendsto (fun i => l (v j (f i))) atTop (𝓝 (l (w j))) := by
  let E (j : ℕ) : Set (WeakDual 𝕜 H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 H) (K j)
  have hE (j : ℕ) : IsCompact (E j) := WeakDual.isCompact_closedBall _ _
  letI (j : ℕ) : CompactSpace (E j) := isCompact_iff_compactSpace.mp (hE j)
  letI (j : ℕ) : TopologicalSpace.MetrizableSpace (E j) :=
    WeakDual.metrizable_of_isCompact 𝕜 H _ (hE j)
  let D := InnerProductSpace.toDual 𝕜 H
  let z (i : ℕ) : ∀ j, E j := fun j => ⟨StrongDual.toWeakDual (D (v j i)), by
    change D (v j i) ∈ Metric.closedBall (0 : StrongDual 𝕜 H) (K j)
    simpa [D, Metric.mem_closedBall, dist_zero_right] using hK j i⟩
  obtain ⟨b, f, hf, hb⟩ := CompactSpace.tendsto_subseq z
  let w (j : ℕ) := D.symm (WeakDual.toStrongDual (b j).1)
  refine ⟨f, hf, w, fun j l => ?_⟩
  let y := D.symm l
  have h₁ := (continuous_subtype_val.tendsto (b j)).comp (tendsto_pi_nhds.mp hb j)
  have h₂ := ((WeakDual.eval_continuous y).tendsto (b j).1).comp h₁
  have hy : D y = l := D.apply_symm_apply l
  have hw : D (w j) = WeakDual.toStrongDual (b j).1 := D.apply_symm_apply _
  change Tendsto (fun i => D (v j (f i)) y) atTop
    (𝓝 (WeakDual.toStrongDual (b j).1 y)) at h₂
  rw [← hw] at h₂
  have h₃ := (continuous_star.tendsto (D (w j) y)).comp h₂
  change Tendsto (fun i => star ⟪v j (f i), y⟫_𝕜) atTop (𝓝 (star ⟪w j, y⟫_𝕜)) at h₃
  simp only [← hy, D, InnerProductSpace.toDual_apply_apply]
  simpa only [RCLike.star_def, inner_conj_symm] using h₃

private lemma weak_limit_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (v : ℕ → E) (x : E) (r : ℝ) (hv : ∀ n, ‖v n‖ ≤ r)
    (hw : ∀ l : StrongDual 𝕜 E, Tendsto (fun n => l (v n)) atTop (𝓝 (l x))) :
    ‖x‖ ≤ r := by
  obtain ⟨l, hl, hlx⟩ := exists_dual_vector'' 𝕜 x
  have hh := le_of_tendsto' (hw l).norm (fun n => ((l.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg (v n)) hl).trans (hv n))))
  simpa [hlx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)] using hh

private lemma interval_l1_weak_limit_of_ui (u : ℕ → IntervalLp 𝕜 1) (M : ℝ)
    (hu : ∀ i, ‖u i‖ ≤ M)
    (hUI : UnifIntegrable (fun i x => u i x) 1 (volume.restrict unitInterval)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ x : IntervalLp 𝕜 1,
      ∀ l : StrongDual 𝕜 (IntervalLp 𝕜 1), Tendsto (fun i => l (u (f i))) atTop (𝓝 (l x)) := by
  let e (n : ℕ) : ℝ := (1 / 2) ^ n
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose K v hv heuv using fun j => l1_truncate u M hu hUI (he j)
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨f, hf, w, hw⟩ := simultaneous_weak_limits (𝕜 := 𝕜) v K hv
  let z (j : ℕ) := intervalLpIncl (w j)
  have hz (j) (l : StrongDual 𝕜 (IntervalLp 𝕜 1)) :
      Tendsto (fun i => l (intervalLpIncl (v j (f i)))) atTop (𝓝 (l (z j))) := hw j (l.comp intervalLpIncl)
  have hdist (i j : ℕ) : ‖z i - z j‖ ≤ e i + e j := by
    apply weak_limit_norm_le (𝕜 := 𝕜) (fun n => intervalLpIncl (v i (f n)) - intervalLpIncl (v j (f n)))
    · intro n
      rw [norm_sub_rev]
      have ht := norm_sub_le (u (f n) - intervalLpIncl (v i (f n)))
        (u (f n) - intervalLpIncl (v j (f n)))
      rw [sub_sub_sub_cancel_left] at ht
      exact ht.trans (add_le_add (heuv i _) (heuv j _))
    · intro l
      simpa only [map_sub] using (hz i l).sub (hz j l)
  have hzc : CauchySeq z := Metric.cauchySeq_iff.mpr fun r hr => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (he0.eventually_lt_const (half_pos hr))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have hi' := hN i hi
    have hj' := hN j hj
    linarith [hdist i j]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hzc
  refine ⟨f, hf, x, fun l => Metric.tendsto_atTop.mpr fun r hr => ?_⟩
  have heL : Tendsto (fun j => ‖l‖ * e j) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul he0 (a := ‖l‖)
  obtain ⟨j, hj, hjx⟩ : ∃ j, ‖l‖ * e j < r / 3 ∧ dist (l (z j)) (l x) < r / 3 := by
    exact ((heL.eventually_lt_const (by positivity)).and
      (Metric.tendsto_nhds.mp ((l.continuous.tendsto x).comp hx) _ (by positivity))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hz j l) (r / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h₁ : dist (l (u (f n))) (l (intervalLpIncl (v j (f n)))) ≤ ‖l‖ * e j := by
    rw [dist_eq_norm, ← map_sub]
    exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (heuv j _) (norm_nonneg _))
  have h₂ := hN n hn
  linarith [dist_triangle4 (l (u (f n))) (l (intervalLpIncl (v j (f n)))) (l (z j)) (l x)]

end L1UIWeak

section L1WeakNull

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma weakNull_norm_bounded (u : ℕ → E) (hu : WeakNull (𝕜 := 𝕜) u) :
    ∃ M : ℝ, ∀ i, ‖u i‖ ≤ M := by
  have hb := banach_steinhaus (g := fun i => NormedSpace.inclusionInDoubleDual 𝕜 E (u i)) (fun x => by
    have h := (hu x).norm
    rw [norm_zero] at h
    obtain ⟨C, hC⟩ := h.bddAbove_range
    exact ⟨C, fun i => hC (mem_range_self i)⟩)
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun i => by
    have hi := hM i
    change ‖(NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜) (u i)‖ ≤ M at hi
    rwa [LinearIsometry.norm_map] at hi⟩

private lemma not_weakNull_of_l1_lower (v : ℕ → E) (M d : ℝ)
    (hM : 0 < M) (hd : 0 < d) (hv : ∀ i, ‖v i‖ ≤ M)
    (hl : ∀ (s : Finset ℕ) (a : ℕ → 𝕜), d * ∑ i ∈ s, ‖a i‖ ≤ ‖∑ i ∈ s, a i • v i‖) :
    ¬WeakNull (𝕜 := 𝕜) v := by
  classical
  have hE : IsEquivalentToLpBasis (𝕜 := 𝕜) 1 v := by
    refine ⟨d, M, hd, hM, fun s a => ?_⟩
    simpa only [coeffNorm, inv_one, Real.rpow_one] using ⟨hl s a, l1_sum_upper v M hv s a⟩
  have hind := hE.independent (by norm_num)
  let W := Submodule.span 𝕜 (range v)
  let F : W →ₗ[𝕜] 𝕜 := (Finsupp.linearCombination 𝕜 (fun _ : ℕ => (1 : 𝕜))).comp hind.repr
  let l := F.mkContinuous d⁻¹ fun x => by
    let a := hind.repr x
    change ‖Finsupp.linearCombination 𝕜 (fun _ : ℕ => (1 : 𝕜)) a‖ ≤ d⁻¹ * ‖x‖
    have h := hl a.support a
    have heq : ∑ i ∈ a.support, a i • v i = (x : E) := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hind.linearCombination_repr x
    rw [heq] at h
    calc
      _ ≤ ∑ i ∈ a.support, ‖a i‖ := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using
          norm_sum_le a.support (fun i : ℕ => a i)
      _ ≤ _ := by
        rw [inv_mul_eq_div]
        apply (le_div_iff₀ hd).mpr
        change _ ≤ ‖(x : E)‖
        simpa only [mul_comm d] using h
  obtain ⟨l', hext, -⟩ := exists_extension_norm_eq W l
  have hl' (i : ℕ) : l' (v i) = 1 := by
    let x : W := ⟨v i, Submodule.subset_span (mem_range_self i)⟩
    change l' x = 1
    rw [hext]
    change Finsupp.linearCombination 𝕜 _ (hind.repr x) = 1
    rw [hind.repr_eq_single i x rfl, Finsupp.linearCombination_single, one_smul]
  intro h
  have hconst := h l'
  simp only [hl'] at hconst
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

private lemma weakNull_L1_unifIntegrable {α : Type} [MeasurableSpace α] {μ : Measure α}
    (u : ℕ → Lp 𝕜 1 μ) (hu : WeakNull (𝕜 := 𝕜) u) :
    UnifIntegrable (fun i x => u i x) 1 μ := by
  by_contra hbad
  obtain ⟨d, hd, f, m, hm, hdiag⟩ := normingRows_of_not_unifIntegrable u hbad
  obtain ⟨M, hM⟩ := weakNull_norm_bounded u hu
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    have hh (i : Fin N) : ∀ᶠ j : ℕ in atTop, ‖m j (u i)‖ < d := by
      have h := (normingRows_tendsto_zero m hm (u i)).norm
      rw [norm_zero] at h
      exact h.eventually_lt_const hd
    filter_upwards [(Filter.eventually_all).mpr hh] with j hj
    by_contra! h
    exact (hdiag j).not_gt (hj ⟨f j, h⟩)
  let v := u ∘ f
  have hv : WeakNull (𝕜 := 𝕜) v := fun l => (hu l).comp hf
  obtain ⟨g, hg, hl⟩ := diagonal_l1_lower m v hd hm hdiag (fun i => hv (m i))
    (fun i => normingRows_tendsto_zero m hm (v i))
  have hb : ∀ i, ‖v (g i)‖ ≤ M + 1 := fun i => (hM _).trans (by linarith)
  exact not_weakNull_of_l1_lower (v ∘ g) (M + 1) (d / 2)
    (by linarith [norm_nonneg (u 0), hM 0]) (half_pos hd) hb hl (hv.subseq hg)

end L1WeakNull

section L1DP

open scoped InnerProductSpace

variable {𝕜 : Type} [RCLike 𝕜]

local instance : IsProbabilityMeasure (volume.restrict unitInterval) := interval_probability
local instance : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩

private lemma weakStar_subseq {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] (l : ℕ → StrongDual 𝕜 E) {M : ℝ} (h : ∀ i, ‖l i‖ ≤ M) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ a : StrongDual 𝕜 E, ‖a‖ ≤ M ∧
      ∀ x, Tendsto (fun i => l (f i) x) atTop (𝓝 (a x)) := by
  have hs := WeakDual.isSeqCompact_closedBall 𝕜 E (0 : StrongDual 𝕜 E) M
  have hm (i : ℕ) : StrongDual.toWeakDual (l i) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) M := by
    simpa [Metric.mem_closedBall, dist_zero_right] using h i
  obtain ⟨a, ha, f, hf, hw⟩ := hs hm
  refine ⟨f, hf, WeakDual.toStrongDual a, ?_, fun x =>
    ((WeakDual.eval_continuous x).tendsto a).comp hw⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using ha

set_option maxHeartbeats 600000 in
private lemma l1_pullback_L2_norm_zero (S : IntervalLp 𝕜 1 →L[𝕜] IntervalLp 𝕜 1)
    (hS : IsStrictlySingular S)
    (l : ℕ → StrongDual 𝕜 (IntervalLp 𝕜 1)) (hl : ∀ i, ‖l i‖ ≤ 1)
    (a : StrongDual 𝕜 (IntervalLp 𝕜 1)) (ha : ‖a‖ ≤ 1)
    (hw : ∀ x, Tendsto (fun i => l i x) atTop (𝓝 (a x))) :
    ∃ z : ℕ → IntervalLp 𝕜 2, Tendsto (fun i => ‖z i‖) atTop (𝓝 0) ∧
      ∀ i v, (l i - a) (S (intervalLpIncl v)) = ⟪z i, v⟫_𝕜 := by
  let μ := volume.restrict unitInterval
  let m (i : ℕ) := (l i - a).comp S
  let D := InnerProductSpace.toDual 𝕜 (IntervalLp 𝕜 2)
  let z (i : ℕ) := D.symm ((m i).comp intervalLpIncl)
  have hz (i : ℕ) (v : IntervalLp 𝕜 2) : m i (intervalLpIncl v) = ⟪z i, v⟫_𝕜 := by
    change ((m i).comp intervalLpIncl) v = (D (z i)) v
    rw [D.apply_symm_apply]
  let g (x : ℝ) (i : ℕ) := z i x
  have hg : Measurable g := measurable_pi_iff.mpr fun i => (Lp.stronglyMeasurable (z i)).measurable
  let ν := Measure.map g μ
  have hsupport : ∀ᵐ x ∂μ, g x ∈ ν.support :=
    ae_of_ae_map hg.aemeasurable Measure.support_mem_ae
  have hpoint : ∀ᵐ x ∂μ, ∃ y : IntervalLp 𝕜 1, ‖y‖ ≤ ‖S‖ ∧
      ∀ i, z i x = star ((l i - a) y) := by
    filter_upwards [hsupport] with x hx
    let e (j : ℕ) : ℝ := (1 / 2) ^ j
    have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
    have he0 : Tendsto e atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    let U (j : ℕ) : Set (ℕ → 𝕜) := ⋂ i : Fin (j+1), {b | dist (b i) (z i x) < e j}
    have hU (j : ℕ) : MeasurableSet (U j) :=
      MeasurableSet.iInter fun i => ((continuous_apply (i : ℕ)).dist continuous_const).measurable measurableSet_Iio
    have hUn (j : ℕ) : U j ∈ 𝓝 (g x) := by
      rw [show U j = ⋂ i : Fin (j+1), {b : ℕ → 𝕜 | dist (b i) (z i x) < e j} by rfl, Filter.iInter_mem]
      intro i
      exact (isOpen_lt ((continuous_apply (i : ℕ)).dist continuous_const) continuous_const).mem_nhds
        (by simpa [g] using he j)
    let A (j : ℕ) := g ⁻¹' U j
    have hA (j : ℕ) : MeasurableSet (A j) := hg (hU j)
    have hpos (j : ℕ) : 0 < μ (A j) := by
      have h := (Measure.mem_support_iff_forall (g x)).mp hx _ (hUn j)
      rwa [Measure.map_apply hg (hU j)] at h
    let c (j : ℕ) := μ.real (A j)
    have hc (j : ℕ) : 0 < c j := ENNReal.toReal_pos (hpos j).ne' (measure_ne_top μ _)
    let v (j : ℕ) : IntervalLp 𝕜 2 :=
      (((c j)⁻¹ : ℝ) : 𝕜) • indicatorConstLp 2 (hA j) (measure_ne_top μ _) 1
    let u (j : ℕ) := intervalLpIncl (v j)
    have huv (j : ℕ) : ‖u j‖ = 1 := by
      have hI : intervalLpIncl (indicatorConstLp 2 (hA j) (measure_ne_top μ _) (1 : 𝕜)) =
          indicatorConstLp 1 (hA j) (measure_ne_top μ _) 1 :=
        by
          apply Lp.ext
          have h₂ : ((indicatorConstLp 2 (hA j) (measure_ne_top μ _) (1 : 𝕜) : IntervalLp 𝕜 2) : ℝ → 𝕜) =ᵐ[μ]
              (A j).indicator (fun _ => 1) := indicatorConstLp_coeFn
          exact h₂.trans indicatorConstLp_coeFn.symm
      change ‖intervalLpIncl ((((c j)⁻¹ : ℝ) : 𝕜) • indicatorConstLp 2 (hA j) (measure_ne_top μ _) 1)‖ = _
      rw [map_smul, hI, norm_smul, norm_indicatorConstLp (by simp) (by simp), RCLike.norm_ofReal]
      simp [c, abs_of_nonneg (inv_nonneg.mpr (hc j).le), (hc j).ne']
    have hAvg (i j : ℕ) (hij : i ≤ j) :
        ‖star (m i (u j)) - z i x‖ ≤ e j := by
      have heq : star (m i (u j)) = (c j)⁻¹ • ∫ t in A j, z i t ∂μ := by
        rw [show m i (u j) = _ from hz i (v j), RCLike.star_def, inner_conj_symm]
        change ⟪(((c j)⁻¹ : ℝ) : 𝕜) • indicatorConstLp 2 (hA j) (measure_ne_top μ _) 1, z i⟫_𝕜 = _
        rw [inner_smul_left, L2.inner_indicatorConstLp_one, RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul]
      have hconst : (c j)⁻¹ • ((c j) • z i x) = z i x := by
        rw [smul_smul, inv_mul_cancel₀ (hc j).ne', one_smul]
      rw [heq, ← hconst, ← smul_sub, ← setIntegral_const (s := A j) (μ := μ) (z i x),
        ← integral_sub (integrableOn_Lp_of_measure_ne_top (z i) (by norm_num) (measure_ne_top μ _))
          (integrable_const _), norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hc j).le)]
      have hpt (t : ℝ) (ht : t ∈ A j) : ‖z i t - z i x‖ ≤ e j := by
        have hh : dist (z i t) (z i x) < e j := Set.mem_iInter.mp ht ⟨i, Nat.lt_succ_of_le hij⟩
        simpa only [dist_eq_norm] using hh.le
      have hn := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (A j)) hpt
      refine (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (hc j).le)).trans_eq ?_
      change (c j)⁻¹ * (e j * c j) = _
      rw [mul_comm (e j), ← mul_assoc, inv_mul_cancel₀ (hc j).ne', one_mul]
    have hSn (j : ℕ) : ‖S (u j)‖ ≤ ‖S‖ := (S.le_opNorm _).trans (by rw [huv, mul_one])
    obtain ⟨f, hf, y, hy⟩ := interval_l1_weak_limit_of_ui (S ∘ u) ‖S‖ hSn
      (singular_L1_image_unifIntegrable S hS u fun i => (huv i).le)
    refine ⟨y, weak_limit_norm_le (𝕜 := 𝕜) (S ∘ u ∘ f) y ‖S‖ (fun j => hSn (f j)) hy, fun i => ?_⟩
    have h₁ : Tendsto (fun j => star (m i (u j))) atTop (𝓝 (z i x)) := by
      refine Metric.tendsto_atTop.mpr fun r hr => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (he0.eventually_lt_const hr)
      refine ⟨max N i, fun j hj => ?_⟩
      rw [dist_eq_norm]
      exact (hAvg i j ((le_max_right _ _).trans hj)).trans_lt
        (hN j ((le_max_left _ _).trans hj))
    have h₂ := (continuous_star.tendsto ((l i - a) y)).comp (hy (l i - a))
    exact tendsto_nhds_unique (h₁.comp hf.tendsto_atTop) h₂
  have hbound : ∀ᵐ x ∂μ, ∀ i, ‖z i x‖ ≤ 2 * ‖S‖ := by
    filter_upwards [hpoint] with x hx i
    obtain ⟨y, hy, hy'⟩ := hx
    rw [hy' i, norm_star]
    refine ((l i - a).le_opNorm y).trans (mul_le_mul ?_ hy (norm_nonneg _) (by norm_num))
    linarith [norm_sub_le (l i) a, hl i, ha]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun i => z i x) atTop (𝓝 0) := by
    filter_upwards [hpoint] with x hx
    obtain ⟨y, -, hy⟩ := hx
    have hh := ((hw y).sub (tendsto_const_nhds (x := a y)))
    have h' : Tendsto (fun i => (l i - a) y) atTop (𝓝 0) := by
      simpa only [ContinuousLinearMap.sub_apply, sub_self] using hh
    have hh' := (continuous_star.tendsto (0 : 𝕜)).comp h'
    change Tendsto (fun i => star ((l i - a) y)) atTop (𝓝 (star (0 : 𝕜))) at hh'
    simpa only [hy, star_zero] using hh' 
  have hlim₂ : Tendsto (fun i => ∫ t, ‖z i t‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ => (2 * ‖S‖) ^ 2)
      (μ := μ) (F := fun i t => ‖z i t‖ ^ 2) (f := fun _ => 0)
      (fun i => (((Lp.stronglyMeasurable (z i)).measurable.norm).pow_const 2).aestronglyMeasurable)
      (integrable_const _)
      (fun i => hbound.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖z i x‖))]
        exact pow_le_pow_left₀ (norm_nonneg (z i x)) (hx i) 2)
      (hlim.mono fun x hx => by simpa using hx.norm.pow 2)
    simpa using h
  have hsq (i : ℕ) : ‖z i‖ ^ 2 = ∫ t, ‖z i t‖ ^ 2 ∂μ := by
    simpa only [show ENNReal.toReal 2 = 2 by norm_num, Real.rpow_two] using
      norm_rpow_eq_integral (p := 2) (by simp) (z i)
  refine ⟨z, ?_, hz⟩
  have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hlim₂
  have hh : (fun i => Real.sqrt (∫ t, ‖z i t‖ ^ 2 ∂μ)) = fun i => ‖z i‖ := by
    funext i
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  change Tendsto (fun i => Real.sqrt (∫ t, ‖z i t‖ ^ 2 ∂μ)) atTop (𝓝 (Real.sqrt 0)) at h
  rwa [hh, Real.sqrt_zero] at h

end L1DP

section L1Finish

variable {𝕜 : Type} [RCLike 𝕜]

local instance : IsProbabilityMeasure (volume.restrict unitInterval) := interval_probability
local instance : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩

private lemma singular_L1_weakCauchy (T : IntervalLp 𝕜 1 →L[𝕜] IntervalLp 𝕜 1)
    (hT : IsStrictlySingular T) : WeakCauchyImage T := by
  intro u hu
  have hb (i : ℕ) : ‖T (u i)‖ ≤ ‖T‖ := (T.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hu i))
  obtain ⟨f, hf, x, hx⟩ := interval_l1_weak_limit_of_ui (T ∘ u) ‖T‖ hb
    (singular_L1_image_unifIntegrable T hT u hu)
  exact ⟨f, hf, fun l => (hx l).cauchySeq⟩

set_option maxHeartbeats 450000 in
private lemma singular_L1_dunfordPettis (S : IntervalLp 𝕜 1 →L[𝕜] IntervalLp 𝕜 1)
    (hS : IsStrictlySingular S) (u : ℕ → IntervalLp 𝕜 1) (hu : WeakNull (𝕜 := 𝕜) u) :
    Tendsto (S ∘ u) atTop (𝓝 0) := by
  by_contra hn
  rw [Metric.tendsto_atTop] at hn
  push_neg at hn
  obtain ⟨ε, hε, hlarge⟩ := hn
  have hfreq : ∃ᶠ n : ℕ in atTop, ε ≤ ‖S (u n)‖ := by
    rw [frequently_atTop]
    simpa only [Function.comp_apply, dist_zero_right] using hlarge
  obtain ⟨f, hf, hfε⟩ := extraction_of_frequently_atTop hfreq
  choose l hl hln using fun i => exists_dual_vector'' 𝕜 (S (u (f i)))
  obtain ⟨g, hg, a, ha, hga⟩ := weakStar_subseq l hl
  let w := u ∘ f ∘ g
  have hw : WeakNull (𝕜 := 𝕜) w := (hu.subseq hf).subseq hg
  have he (i : ℕ) : ε ≤ ‖l (g i) (S (w i))‖ := by
    rw [show w i = u (f (g i)) by rfl, hln,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact hfε (g i)
  obtain ⟨z, hz0, hz⟩ := l1_pullback_L2_norm_zero S hS (l ∘ g) (fun i => hl (g i)) a ha hga
  obtain ⟨M, hM⟩ := weakNull_norm_bounded w hw
  let δ := ε / (8 * (‖S‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, v, hK, hv⟩ := l1_truncate w M hM (weakNull_L1_unifIntegrable w hw) hδ
  let m (i : ℕ) := (l (g i) - a).comp S
  have hm (i : ℕ) : ‖m i‖ ≤ 2 * ‖S‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [norm_sub_le (l (g i)) a, hl (g i)]
  have hdz : 2 * ‖S‖ * δ ≤ ε / 4 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 8 * (‖S‖ + 1))]
    nlinarith
  have hest (i : ℕ) : ‖m i (w i)‖ ≤ ε / 4 + ‖z i‖ * K := by
    have hdiff := (m i).le_opNorm (w i - intervalLpIncl (v i))
    rw [map_sub] at hdiff
    have hzv := norm_inner_le_norm (𝕜 := 𝕜) (z i) (v i)
    have h := norm_le_insert' (m i (w i)) (m i (intervalLpIncl (v i)))
    rw [show m i (intervalLpIncl (v i)) = _ from hz i (v i)] at h hdiff
    linarith [(mul_le_mul (hm i) (hv i) (norm_nonneg _) (by positivity)).trans hdz,
      (mul_le_mul_of_nonneg_left (hK i) (norm_nonneg (z i)))]
  have hzK : Tendsto (fun i => ‖z i‖ * K) atTop (𝓝 0) := by
    simpa using hz0.mul (tendsto_const_nhds (x := K))
  have ha0 := (hw (a.comp S)).norm
  rw [norm_zero] at ha0
  obtain ⟨i, hi, hi'⟩ := ((hzK.eventually_lt_const (show 0 < ε / 4 by positivity)).and
    (ha0.eventually_lt_const (show 0 < ε / 4 by positivity))).exists
  have heq : l (g i) (S (w i)) = m i (w i) + a (S (w i)) := by
    change _ = l (g i) (S (w i)) - a (S (w i)) + a (S (w i))
    abel
  have ht := norm_add_le (m i (w i)) (a (S (w i)))
  rw [← heq] at ht
  change ‖a (S (w i))‖ < ε / 4 at hi'
  linarith [he i, hest i]

private lemma endpoint_L1 (𝕜 : Type) [RCLike 𝕜] :
    CompactProducts 𝕜 (IntervalLp 𝕜 1) := by
  intro S T hS hT
  by_contra h
  obtain ⟨u, c, C, hu, hc, -, hbound⟩ := weak_null_witness (singular_L1_weakCauchy T hT) h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (singular_L1_dunfordPettis S hS u hu) c hc
  have hh := hN N le_rfl
  rw [Function.comp_apply, dist_zero_right] at hh
  exact (hbound N).not_gt hh

end L1Finish

section CDisjoint

open scoped Function

variable {𝕜 : Type} [RCLike 𝕜]
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
private abbrev CE := C(K, 𝕜)

private lemma continuous_disjoint_sum_le (u : ℕ → CE (K := K) (𝕜 := 𝕜))
    (hu : ∀ i, ‖u i‖ ≤ 1) (hs : Pairwise (Disjoint on fun i => Function.support (u i)))
    (s : Finset ℕ) (a : ℕ → 𝕜) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ‖∑ i ∈ s, a i • u i‖ ≤ M := by
  classical
  refine (ContinuousMap.norm_le _ hM).2 fun x => ?_
  change ‖ContinuousMap.evalCLM 𝕜 x (∑ i ∈ s, a i • u i)‖ ≤ M
  rw [map_sum]
  simp only [map_smul, ContinuousMap.evalCLM_apply]
  by_cases hx : ∃ i ∈ s, u i x ≠ 0
  · obtain ⟨i, hi, hx⟩ := hx
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [norm_smul]
      exact (mul_le_mul (ha i hi) ((ContinuousMap.norm_coe_le_norm _ _).trans (hu i))
        (norm_nonneg _) hM).trans_eq (mul_one _)
    · intro j hj hji
      have hdis := Set.disjoint_left.mp (hs hji)
      have hjx : u j x = 0 := by
        by_contra h
        exact hdis (show x ∈ Function.support (u j) from h)
          (show x ∈ Function.support (u i) from hx)
      simp [hjx]
  · push_neg at hx
    rw [Finset.sum_eq_zero (fun i hi => by simp [hx i hi]), norm_zero]
    exact hM

private lemma continuous_disjoint_weakNull (u : ℕ → CE (K := K) (𝕜 := 𝕜))
    (hu : ∀ i, ‖u i‖ ≤ 1) (hs : Pairwise (Disjoint on fun i => Function.support (u i))) :
    WeakNull (𝕜 := 𝕜) u := by
  intro l
  let a (i : ℕ) : 𝕜 := if l (u i) = 0 then 0 else
    star (l (u i)) * ((‖l (u i)‖ : ℝ) : 𝕜)⁻¹
  have ha (i : ℕ) : ‖a i‖ ≤ 1 := by
    by_cases h : l (u i) = 0
    · simp [a, h]
    · have h' : ‖l (u i)‖ ≠ 0 := norm_ne_zero_iff.mpr h
      simp [a, h, norm_mul, norm_star, norm_inv, RCLike.norm_ofReal, mul_inv_cancel₀ h']
  have hae (i : ℕ) : a i * l (u i) = (‖l (u i)‖ : 𝕜) := by
    by_cases h : l (u i) = 0
    · simp [a, h]
    · simp only [a, if_neg h, RCLike.star_def]
      rw [mul_right_comm, RCLike.conj_mul]
      have h' : (↑‖l (u i)‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      change (↑‖l (u i)‖ : 𝕜) ^ 2 * (↑‖l (u i)‖ : 𝕜)⁻¹ = _
      rw [pow_two, mul_assoc, mul_inv_cancel₀ h', mul_one]
  have hsum (s : Finset ℕ) : ∑ i ∈ s, ‖l (u i)‖ ≤ ‖l‖ := by
    have hz : l (∑ i ∈ s, a i • u i) = ((∑ i ∈ s, ‖l (u i)‖ : ℝ) : 𝕜) := by
      simp only [map_sum, map_smul, smul_eq_mul, hae]
    have hn := l.le_opNorm (∑ i ∈ s, a i • u i)
    rw [hz, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left (continuous_disjoint_sum_le u hu hs s a
      zero_le_one (fun i _ => ha i)) (norm_nonneg _)).trans_eq (mul_one _))
  have hℓ : Memℓp (l ∘ u) 1 := by
    apply memℓp_gen' (C := ‖l‖)
    simpa using hsum
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using ((hℓ.summable (by norm_num)).tendsto_atTop_zero)

private lemma continuous_singular_disjoint [SecondCountableTopology K] [LocallyCompactSpace K]
    (T : CE (K := K) (𝕜 := 𝕜) →L[𝕜] CE (K := K) (𝕜 := 𝕜))
    (hT : IsStrictlySingular T) (u : ℕ → CE (K := K) (𝕜 := 𝕜))
    (hu : ∀ i, ‖u i‖ ≤ 1) (hs : Pairwise (Disjoint on fun i => Function.support (u i))) :
    Tendsto (T ∘ u) atTop (𝓝 0) := by
  classical
  by_contra hbad
  rw [Metric.tendsto_atTop] at hbad
  push_neg at hbad
  obtain ⟨d, hd, hlarge⟩ := hbad
  have hx (n : ℕ) : ∃ k ≥ n, d ≤ ‖T (u k)‖ := by simpa using hlarge n
  choose k hk hk' using hx
  let t : ℕ → ℕ := Nat.rec (k 0) fun _ j => k (j+1)
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (t j)).trans_le (hk (t j+1))
  have ht' (i : ℕ) : d ≤ ‖T (u (t i))‖ := by
    cases i with
    | zero => exact hk' 0
    | succ i => exact hk' (t i+1)
  have he (i : ℕ) : ∃ l : StrongDual 𝕜 (CE (K := K) (𝕜 := 𝕜)),
      ‖l‖ ≤ 1 ∧ l (T (u (t i))) = (‖T (u (t i))‖ : 𝕜) :=
    exists_dual_vector'' 𝕜 _
  choose l hl hl' using he
  obtain ⟨f, hf, a, ha, hlim⟩ := weakStar_subseq l hl
  have hweak := (continuous_disjoint_weakNull u hu hs).map T
  have hlima := ((hweak a).comp (ht.comp hf).tendsto_atTop).norm
  rw [norm_zero] at hlima
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlima.eventually_lt_const (half_pos hd))
  let g (i : ℕ) := t (f (N + i))
  have hg : StrictMono g := (ht.comp hf).comp (fun _ _ h => Nat.add_lt_add_left h N)
  let v := u ∘ g
  let m (i : ℕ) := l (f (N + i)) - a
  have hdg (i : ℕ) : d / 2 ≤ ‖m i (T (v i))‖ := by
    have h₁ := norm_le_insert' (l (f (N + i)) (T (v i))) (a (T (v i)))
    have h₂ := hN (N + i) (Nat.le_add_right N i)
    change ‖a (T (v i))‖ < d / 2 at h₂
    have heq : ‖l (f (N + i)) (T (v i))‖ = ‖T (v i)‖ := by
      rw [show l (f (N + i)) (T (v i)) = (‖T (v i)‖ : 𝕜) from hl' _,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [heq] at h₁
    have h₃ : d ≤ ‖T (v i)‖ := ht' (f (N + i))
    change d / 2 ≤ ‖l (f (N + i)) (T (v i)) - a (T (v i))‖
    linarith
  have hm (i : ℕ) : ‖m i‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by linarith [hl (f (N + i))])
  have hrow (i : ℕ) : Tendsto (fun j => m i (T (v j))) atTop (𝓝 0) :=
    (hweak (m i)).comp hg.tendsto_atTop
  have hcol (i : ℕ) : Tendsto (fun j => m j (T (v i))) atTop (𝓝 0) := by
    have h := (hlim (T (v i))).comp (strictMono_nat_of_lt_succ
      (fun j => Nat.add_lt_add_left (Nat.lt_succ_self j) N)).tendsto_atTop
    simpa [m, Function.comp_apply] using h.sub (tendsto_const_nhds (x := a (T (v i))))
  let w (i : ℕ) : ℝ := 1 / 2 / 2^i
  have hw (i : ℕ) : 0 < w i := by dsimp [w]; positivity
  have hws (s : Finset ℕ) : ∑ i ∈ s, w i ≤ 1 :=
    sum_le_hasSum s (fun i _ => (hw i).le) (hasSum_geometric_two' 1)
  let R (i j a b : ℕ) :=
    ‖m a (T (v b))‖ ≤ d / 4 * w i ∧ ‖m b (T (v a))‖ ≤ d / 4 * w j
  have hR (i j a : ℕ) : ∀ᶠ b in atTop, R i j a b := by
    have hr := (hrow a).norm
    have hc := (hcol a).norm
    rw [norm_zero] at hr hc
    filter_upwards [hr.eventually_lt_const (show 0 < d / 4 * w i by positivity),
      hc.eventually_lt_const (show 0 < d / 4 * w j by positivity)] with b hb₁ hb₂
    exact ⟨hb₁.le, hb₂.le⟩
  obtain ⟨q, hq, hsmall⟩ := select_subsequence R hR
  let z := v ∘ q
  have hz : z = u ∘ (g ∘ q) := rfl
  have hz₁ (i : ℕ) : ‖z i‖ ≤ 1 := hu _
  have hz₂ : Pairwise (Disjoint on fun i => Function.support (z i)) :=
    fun i j hij => hs (((hg.comp hq).injective.ne hij))
  have hlow (s : Finset ℕ) (c : ℕ → 𝕜) (i : ℕ) (hi : i ∈ s)
      (hmax : ∀ j ∈ s, ‖c j‖ ≤ ‖c i‖) :
      (d / 8) * ‖c i‖ ≤ ‖T (∑ j ∈ s, c j • z j)‖ := by
    let x := ∑ j ∈ s, c j • z j
    have hother : ‖∑ j ∈ s.erase i, c j • m (q i) (T (z j))‖ ≤ ‖c i‖ * (d / 4) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ s.erase i, (‖c i‖ * (d / 4)) * w j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji := Finset.ne_of_mem_erase hj
          have hm' : ‖m (q i) (T (z j))‖ ≤ d / 4 * w j := by
            rcases lt_or_gt_of_ne hji with h | h
            · exact (hsmall j i h).2
            · exact (hsmall i j h).1
          rw [norm_smul, mul_assoc]
          exact mul_le_mul (hmax j (Finset.mem_of_mem_erase hj)) hm' (norm_nonneg _)
            (norm_nonneg _)
        _ = _ * ∑ j ∈ s.erase i, w j := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (hws _)
    have hsplit : c i • m (q i) (T (z i)) =
        m (q i) (T x) - ∑ j ∈ s.erase i, c j • m (q i) (T (z j)) := by
      simp only [x, map_sum, map_smul]
      rw [← Finset.sum_erase_add _ _ hi]
      abel
    have hmain := (norm_sub_le (m (q i) (T x))
      (∑ j ∈ s.erase i, c j • m (q i) (T (z j)))).trans
      (add_le_add ((m (q i)).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hm (q i)) (norm_nonneg _))) hother)
    rw [← hsplit, norm_smul] at hmain
    change d / 8 * ‖c i‖ ≤ ‖T x‖
    have hh : d / 2 * ‖c i‖ ≤ ‖c i‖ * ‖m (q i) (T (z i))‖ := by
      rw [mul_comm (d / 2)]
      exact mul_le_mul_of_nonneg_left (hdg (q i)) (norm_nonneg (c i))
    linarith
  have hli : LinearIndependent 𝕜 z := by
    refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
    obtain ⟨j, hj, hjmax⟩ := s.exists_max_image (fun j => ‖c j‖) ⟨i, hi⟩
    have h := hlow s c j hj hjmax
    rw [hc, map_zero, norm_zero] at h
    have hjzero := nonpos_of_mul_nonpos_right h (show 0 < d / 8 by positivity)
    exact norm_le_zero_iff.mp ((hjmax i hi).trans hjzero)
  apply not_singular_of_lower_bound_on_span hli (show 0 < d / 8 by positivity) _ hT
  intro s c
  by_cases hsne : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => ‖c j‖) hsne
    exact (mul_le_mul_of_nonneg_left (continuous_disjoint_sum_le z hz₁ hz₂ s c (norm_nonneg _) hmax)
      (by positivity)).trans (hlow s c i hi hmax)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hsne]
    simp

end CDisjoint

section CDomination

open scoped CompactlySupported

variable {K 𝕜 : Type} [TopologicalSpace K] [RCLike 𝕜]

private def cNorm (f : C(K, 𝕜)) : C(K, ℝ) :=
  ⟨fun x => ‖f x‖, f.continuous.norm⟩

private lemma cNorm_apply (f : C(K, 𝕜)) (x : K) : cNorm f x = ‖f x‖ := rfl

variable [CompactSpace K] [Nonempty K]

private lemma cNorm_norm (f : C(K, 𝕜)) : ‖cNorm f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
      rw [cNorm_apply, Real.norm_of_nonneg (norm_nonneg _)]
      exact ContinuousMap.norm_coe_le_norm _ _
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
      simpa only [cNorm_apply, Real.norm_of_nonneg (norm_nonneg _)] using
        ContinuousMap.norm_coe_le_norm (cNorm f) x

private lemma c_positive_domination (l : StrongDual 𝕜 C(K, 𝕜)) {M : ℝ}
    (hM : ‖l‖ ≤ M) :
    ∃ p : StrongDual ℝ C(K, ℝ), ‖p‖ ≤ M ∧
      (∀ g : C(K, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ p g) ∧
      ∀ f, ‖l f‖ ≤ p (cNorm f) := by
  classical
  let x₀ : K := Classical.choice inferInstance
  let P : Submodule ℝ (C(K, ℝ) × C(K, 𝕜)) :=
    { carrier := {v | ∀ x, v.1 x = v.1 x₀}
      zero_mem' := fun _ => rfl
      add_mem' := by
        intro a b ha hb x
        change ∀ x : K, a.1 x = a.1 x₀ at ha
        change ∀ x : K, b.1 x = b.1 x₀ at hb
        change a.1 x + b.1 x = a.1 x₀ + b.1 x₀
        rw [ha, hb]
      smul_mem' := by
        intro t a ha x
        change ∀ x : K, a.1 x = a.1 x₀ at ha
        change t * a.1 x = t * a.1 x₀
        rw [ha] }
  let q : (C(K, ℝ) × C(K, 𝕜)) →ₗ[ℝ] ℝ :=
    { toFun := fun a => M * a.1 x₀ + RCLike.re (l a.2)
      map_add' := by
        intro a b
        change M * (a.1 x₀ + b.1 x₀) + RCLike.re (l (a.2 + b.2)) = _
        simp only [map_add]
        ring
      map_smul' := by
        intro t a
        change M * (t * a.1 x₀) + RCLike.re (l (t • a.2)) = _
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
        change _ = t * (M * a.1 x₀ + RCLike.re (l a.2))
        ring }
  let N (a : C(K, ℝ) × C(K, 𝕜)) := M * ‖cNorm a.1 + cNorm a.2‖
  have hM₀ := (norm_nonneg l).trans hM
  have hn (a : C(K, ℝ) × C(K, 𝕜)) (x : K) : ‖a.1 x‖ + ‖a.2 x‖ ≤ ‖cNorm a.1 + cNorm a.2‖ := by
    simpa only [ContinuousMap.add_apply, cNorm_apply, Real.norm_of_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ContinuousMap.norm_coe_le_norm (cNorm a.1 + cNorm a.2) x
  have hhom (t : ℝ) (ht : 0 < t) (a : C(K, ℝ) × C(K, 𝕜)) : N (t • a) = t * N a := by
    have he : cNorm (t • a).1 + cNorm (t • a).2 = t • (cNorm a.1 + cNorm a.2) := by
      ext x
      change ‖t • a.1 x‖ + ‖t • a.2 x‖ = t * (‖a.1 x‖ + ‖a.2 x‖)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_add]
    change M * ‖cNorm (t • a).1 + cNorm (t • a).2‖ = _
    rw [he, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_left_comm M t _
  have hadd (a b : C(K, ℝ) × C(K, 𝕜)) : N (a + b) ≤ N a + N b := by
    dsimp [N]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_) hM₀
    simp only [ContinuousMap.add_apply, cNorm_apply, Prod.fst_add, Prod.snd_add,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    change ‖a.1 x + b.1 x‖ + ‖a.2 x + b.2 x‖ ≤ _
    linarith [norm_add_le (a.1 x) (b.1 x), norm_add_le (a.2 x) (b.2 x), hn a x, hn b x]
  have hq (a : P) : q.toPMap P a ≤ N a := by
    have h : |a.1.1 x₀| + ‖a.1.2‖ ≤ ‖cNorm a.1.1 + cNorm a.1.2‖ := by
      rw [← le_sub_iff_add_le']
      refine (ContinuousMap.norm_le _ ?_).2 fun x => ?_
      · have hx := hn a.1 x₀
        change |a.1.1 x₀| + ‖a.1.2 x₀‖ ≤ _ at hx
        linarith [norm_nonneg (a.1.2 x₀)]
      · have hx := hn a.1 x
        change |a.1.1 x| + ‖a.1.2 x‖ ≤ _ at hx
        rw [a.2 x] at hx
        linarith
    change M * a.1.1 x₀ + RCLike.re (l a.1.2) ≤ M * _
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (a.1.1 x₀)) hM₀
    have h₂ := (RCLike.re_le_norm (l a.1.2)).trans
      ((l.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))
    linarith [mul_le_mul_of_nonneg_left h hM₀]
  obtain ⟨L, hL, hLN⟩ := exists_extension_of_le_sublinear (q.toPMap P) N hhom hadd hq
  let p₀ := L.comp (LinearMap.inl ℝ C(K, ℝ) C(K, 𝕜))
  have hp₀ (g : C(K, ℝ)) : ‖p₀ g‖ ≤ M * ‖g‖ := by
    apply abs_le.mpr
    have h₁ := hLN (g, 0)
    have h₂ := hLN (-g, 0)
    have hz : cNorm (0 : C(K, 𝕜)) = 0 := by ext; simp [cNorm_apply]
    simp only [N, hz, add_zero, cNorm_norm, norm_neg] at h₁ h₂
    change p₀ g ≤ _ at h₁
    have he : L (-g, (0 : C(K, 𝕜))) = -p₀ g := by
      rw [show (-g, (0 : C(K, 𝕜))) = -(g, (0 : C(K, 𝕜))) by simp, map_neg]
      rfl
    rw [he] at h₂
    exact ⟨by linarith, h₁⟩
  let p := p₀.mkContinuous M hp₀
  have hpone : p 1 = M := by
    have h := hL ⟨(1, 0), fun _ => rfl⟩
    change p 1 = M * (1 : C(K, ℝ)) x₀ + RCLike.re (l 0) at h
    simpa using h
  have hdom (f : C(K, 𝕜)) (hf : ‖f‖ ≤ 1) : RCLike.re (l f) ≤ p (cNorm f) := by
    have h₁ : L (1, f) = M + RCLike.re (l f) := by
      simpa [q, LinearMap.toPMap] using hL ⟨(1, f), fun _ => rfl⟩
    have h₂ : L (1 - cNorm f, f) = M + RCLike.re (l f) - p (cNorm f) := by
      have he : ((1 - cNorm f, f) : C(K, ℝ) × C(K, 𝕜)) = (1, f) - (cNorm f, 0) := by simp
      rw [he, map_sub, h₁]
      rfl
    have h₃ : ‖cNorm (1 - cNorm f) + cNorm f‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
      have hx := (ContinuousMap.norm_coe_le_norm f x).trans hf
      have hh : ‖1 - ‖f x‖‖ = 1 - ‖f x‖ := Real.norm_of_nonneg (sub_nonneg.mpr hx)
      simp [cNorm_apply, hh]
    have h₄ := (hLN (1 - cNorm f, f)).trans
      (mul_le_of_le_one_right hM₀ h₃)
    rw [h₂] at h₄
    linarith
  have hp_pos (g : C(K, ℝ)) (hg : ∀ x, 0 ≤ g x) : 0 ≤ p g := by
    let t := ‖g‖ + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have hnorm : ‖1 - t⁻¹ • g‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
      have hgx : g x ≤ t := (le_abs_self _).trans
        ((ContinuousMap.norm_coe_le_norm g x).trans (by dsimp [t]; linarith))
      have h₁ : 0 ≤ t⁻¹ * g x := mul_nonneg (inv_nonneg.mpr ht.le) (hg x)
      have h₂ : t⁻¹ * g x ≤ 1 := by
        rw [inv_mul_le_iff₀ ht]
        simpa using hgx
      change ‖1 - t⁻¹ * g x‖ ≤ 1
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    have h := (p.le_opNorm (1 - t⁻¹ • g)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hnorm)
    have hpn : ‖p‖ ≤ M := p₀.mkContinuous_norm_le hM₀ hp₀
    have hh := (le_abs_self (p (1 - t⁻¹ • g))).trans (h.trans hpn)
    rw [map_sub, hpone, map_smul, smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t⁻¹ * p g) (inv_pos.mpr ht)
  refine ⟨p, p₀.mkContinuous_norm_le hM₀ hp₀, hp_pos, fun f => ?_⟩
  by_cases hz : l f = 0
  · rw [hz, norm_zero]
    exact hp_pos _ fun x => by rw [cNorm_apply]; exact norm_nonneg _
  let t := ‖f‖ + 1
  have ht : 0 < t := by dsimp [t]; positivity
  let z := l f
  let a : 𝕜 := star z / (‖z‖ : 𝕜)
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ha : ‖a‖ = 1 := by
    simp [a, norm_div, RCLike.norm_ofReal, abs_of_nonneg hz'.le, hz'.ne']
  have haz : a * z = (‖z‖ : 𝕜) := by
    have hne : (‖z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hz'.ne'
    rw [show a * z = (star z * z) / (‖z‖ : 𝕜) by dsimp [a]; ring]
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, pow_two, RCLike.ofReal_mul, mul_div_cancel_right₀ _ hne]
  let b : 𝕜 := (t⁻¹ : ℝ)
  have hb : ‖b‖ = t⁻¹ := by simp [b, RCLike.norm_ofReal, ht.le]
  have hf : ‖(b * a) • f‖ ≤ 1 := by
    rw [norm_smul, norm_mul, ha, mul_one, hb, inv_mul_le_iff₀ ht]
    dsimp [t]
    linarith
  have hc : cNorm ((b * a) • f) = t⁻¹ • cNorm f := by
    ext x
    simp [cNorm_apply, norm_mul, ContinuousMap.smul_apply, ha, hb]
  have hh := hdom ((b * a) • f) hf
  rw [hc, map_smul, smul_eq_mul, map_smul, smul_eq_mul, mul_assoc, haz,
    RCLike.re_ofReal_mul, RCLike.ofReal_re] at hh
  exact le_of_mul_le_mul_left hh (inv_pos.mpr ht)

end CDomination

section CGlide

open scoped Function

variable {K 𝕜 : Type} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜]

private def cScale (g : C(K, ℝ)) (f : C(K, 𝕜)) : C(K, 𝕜) :=
  ⟨fun x => (g x : 𝕜) * f x, (RCLike.continuous_ofReal.comp g.continuous).mul f.continuous⟩

private lemma cScale_apply (g : C(K, ℝ)) (f : C(K, 𝕜)) (x : K) :
    cScale g f x = (g x : 𝕜) * f x := rfl

private lemma positive_mono (p : StrongDual ℝ C(K, ℝ))
    (hp : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ p f)
    {f g : C(K, ℝ)} (h : ∀ x, f x ≤ g x) : p f ≤ p g := by
  have hh := hp (g - f) fun x => sub_nonneg.mpr (h x)
  rwa [map_sub, sub_nonneg] at hh

private lemma one_sub_prod_cutoff (s : Finset ℕ) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∀ i, b i ≤ 1) :
    1 - ∏ i ∈ s, (1 - b i) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h := mul_le_of_le_one_right (hb i)
      (Finset.prod_le_one (f := fun j => 1 - b j)
        (fun j _ => sub_nonneg.mpr (hb₁ j)) (fun j _ => by linarith [hb j]) :
          (∏ j ∈ s, (1 - b j)) ≤ 1)
    nlinarith only [ih, h]

private lemma c_glide (T : C(K, 𝕜) →L[𝕜] C(K, 𝕜))
    (hdis : ∀ u : ℕ → C(K, 𝕜), (∀ i, ‖u i‖ ≤ 1) →
      Pairwise (Disjoint on fun i => Function.support (u i)) →
        Tendsto (T ∘ u) atTop (𝓝 0))
    (l : ℕ → StrongDual 𝕜 C(K, 𝕜)) (hl : ∀ n f, ‖l n f‖ ≤ ‖T f‖)
    (p : ℕ → StrongDual ℝ C(K, ℝ)) (q : StrongDual ℝ C(K, ℝ)) (M : ℝ)
    (hp : ∀ n (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → 0 ≤ p n g)
    (hq : ∀ (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → 0 ≤ q g)
    (hp₁ : ∀ n, ‖p n‖ ≤ M) (hle : ∀ n f, ‖l n f‖ ≤ p n (cNorm f))
    (hlim : ∀ g, Tendsto (fun n => p n g) atTop (𝓝 (q g)))
    (f : ℕ → C(K, 𝕜)) (hf : ∀ n, ‖f n‖ ≤ 1) (hnull : Tendsto (fun n => q (cNorm (f n))) atTop (𝓝 0))
    (d : ℝ) (hd : 0 < d) (hbad : ∀ n, d ≤ ‖l n (f n)‖) : False := by
  classical
  have hM : 0 ≤ M := (norm_nonneg (p 0)).trans (hp₁ 0)
  let r := d / (16 * (M + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  let a (i : ℕ) : C(K, ℝ) :=
    ⟨fun x => min 1 (max 0 (‖f i x‖ / r - 1)),
      continuous_const.min (continuous_const.max ((f i).continuous.norm.div_const r |>.sub continuous_const))⟩
  let b (i : ℕ) : C(K, ℝ) :=
    ⟨fun x => min 1 (‖f i x‖ / r), continuous_const.min ((f i).continuous.norm.div_const r)⟩
  have ha (i : ℕ) (x : K) : a i x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hb (i : ℕ) (x : K) : b i x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg (norm_nonneg _) hr.le), min_le_left _ _⟩
  have hab (i : ℕ) (x : K) (hi : a i x ≠ 0) : b i x = 1 := by
    have hs : 1 ≤ ‖f i x‖ / r := by
      by_contra! hh
      exact hi (by change min 1 (max 0 (‖f i x‖ / r - 1)) = 0
                   rw [max_eq_left (by linarith), min_eq_right zero_le_one])
    exact min_eq_left hs
  have hcut (i : ℕ) (x : K) : (1 - a i x) * ‖f i x‖ ≤ 2 * r := by
    by_cases hh : 2 * r ≤ ‖f i x‖
    · have hh' : 1 ≤ ‖f i x‖ / r - 1 := by
        have h := (le_div_iff₀ hr).2 hh
        linarith
      have he : a i x = 1 := min_eq_left (hh'.trans (le_max_right _ _))
      rw [he, sub_self, zero_mul]
      positivity
    · exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(ha i x).1])).trans (le_of_not_ge hh)
  have hbq : Tendsto (fun i => q (b i)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun i => r⁻¹ * q (cNorm (f i))) (fun i => hq _ fun x => (hb i x).1) (fun i => ?_) ?_
    · have h := positive_mono q hq (f := b i) (g := r⁻¹ • cNorm (f i)) fun x => by
        change min 1 (‖f i x‖ / r) ≤ r⁻¹ * ‖f i x‖
        rw [← div_eq_inv_mul]
        exact min_le_right _ _
      simpa only [map_smul, smul_eq_mul] using h
    · simpa using hnull.const_mul r⁻¹
  let R (i j a' b' : ℕ) :=
    (j = 0 → q (b b') < (d / 8) / 2 ^ i) ∧ p b' (b a') < q (b a') + (d / 8) / 2 ^ j
  have hR (i j a' : ℕ) : ∀ᶠ b' in atTop, R i j a' b' := by
    have h₁ := hbq.eventually_lt_const (show 0 < d / 8 / 2 ^ i by positivity)
    have h₂ := (hlim (b a')).eventually_lt_const
      (show q (b a') < q (b a') + (d / 8) / 2 ^ j by
        exact lt_add_of_pos_right _ (by positivity))
    filter_upwards [h₁, h₂] with n hn hn'
    exact ⟨fun _ => hn, hn'⟩
  obtain ⟨s, hs, hsel⟩ := select_subsequence R hR
  let t (i : ℕ) := s (i + 1)
  have hsmall (i j : ℕ) (hij : i < j) :
      p (t j) (b (t i)) ≤ (d / 4) / 2 ^ (i + 1) := by
    have h₁ := (hsel 0 (i + 1) (by omega)).1 rfl
    have h₂ := (hsel (i + 1) (j + 1) (by omega)).2
    change q (b (t i)) < _ at h₁
    change p (t j) (b (t i)) < q (b (t i)) + _ at h₂
    rw [show d / 4 / 2 ^ (i + 1) = d / 8 / 2 ^ (i + 1) + d / 8 / 2 ^ (i + 1) by ring]
    linarith
  let B (j : ℕ) : C(K, ℝ) := ∏ i ∈ Finset.range j, (1 - b (t i))
  let u (j : ℕ) := cScale (a (t j) * B j) (f (t j))
  have hB (j : ℕ) (x : K) : B j x = ∏ i ∈ Finset.range j, (1 - b (t i) x) := by simp [B]
  have hB₀ (j : ℕ) (x : K) : B j x ∈ Icc (0 : ℝ) 1 := by
    rw [hB]
    exact ⟨Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hb (t i) x).2,
      Finset.prod_le_one (fun i _ => sub_nonneg.mpr (hb (t i) x).2)
        (fun i _ => sub_le_self _ (hb (t i) x).1)⟩
  have hu (j : ℕ) : ‖u j‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
    rw [show u j x = ((a (t j) x * B j x : ℝ) : 𝕜) * f (t j) x by rfl, norm_mul,
      RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (ha _ _).1 (hB₀ _ _).1)]
    exact mul_le_one₀ (mul_le_one₀ (ha _ _).2 (hB₀ _ _).1 (hB₀ _ _).2)
      (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm _ _).trans (hf _))
  have hdisj : Pairwise (Disjoint on fun j => Function.support (u j)) := by
    suffices h : ∀ i j, i < j → Disjoint (Function.support (u i)) (Function.support (u j)) by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact h i j hlt
      · exact (h j i hlt).symm
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hy ?_
    have hx' : a (t i) x ≠ 0 := by
      intro h
      apply hx
      simp [u, cScale_apply, h]
    have hzero : B j x = 0 := by
      rw [hB]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hij) (by simp [hab _ _ hx'])
    simp [u, cScale_apply, hzero]
  have herr (j : ℕ) : ‖l (t j) (f (t j) - u j)‖ ≤ d / 2 := by
    let g : C(K, ℝ) := ContinuousMap.const K (2 * r) + ∑ i ∈ Finset.range j, b (t i)
    have hpt (x : K) : cNorm (f (t j) - u j) x ≤ g x := by
      have he : (f (t j) - u j) x = ((1 - a (t j) x * B j x : ℝ) : 𝕜) * f (t j) x := by
        simp [u, cScale_apply, sub_mul]
      have h₁ : a (t j) x * B j x ≤ 1 :=
        mul_le_one₀ (ha _ _).2 (hB₀ _ _).1 (hB₀ _ _).2
      have h₂ := one_sub_prod_cutoff (Finset.range j) (fun i => b (t i) x)
        (fun i => (hb _ _).1) (fun i => (hb _ _).2)
      rw [← hB] at h₂
      rw [cNorm_apply, he, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.mpr h₁)]
      change _ ≤ 2 * r + (∑ i ∈ Finset.range j, b (t i)) x
      simp only [ContinuousMap.sum_apply]
      calc
        _ = (1 - a (t j) x) * ‖f (t j) x‖ +
            (a (t j) x * ‖f (t j) x‖) * (1 - B j x) := by ring
        _ ≤ 2 * r + 1 * (1 - B j x) := by
          exact add_le_add (hcut _ _) (mul_le_mul_of_nonneg_right
            (mul_le_one₀ (ha _ _).2 (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm _ _).trans (hf _)))
            (sub_nonneg.mpr (hB₀ _ _).2))
        _ ≤ _ := by linarith
    refine (hle _ _).trans ((positive_mono _ (hp _) hpt).trans ?_)
    simp only [g, map_add, map_sum]
    have hc : p (t j) (ContinuousMap.const K (2 * r)) ≤ M * (2 * r) := by
      refine (le_abs_self _).trans (((p (t j)).le_opNorm _).trans ?_)
      have hc' : ‖ContinuousMap.const K (2 * r)‖ ≤ 2 * r :=
        (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
          change ‖2 * r‖ ≤ 2 * r
          rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (hp₁ _) hc' (norm_nonneg _) hM
    have hw : ∑ i ∈ Finset.range j, (d / 4) / 2 ^ (i + 1) ≤ d / 4 := by
      have hs : HasSum (fun i : ℕ => (d / 4) / 2 ^ (i + 1)) (d / 4) := by
        convert (hasSum_geometric_two' (d / 4)) using 1
        ext i
        rw [pow_succ]
        ring
      exact sum_le_hasSum (Finset.range j) (fun _ _ => by positivity) hs
    have he : M * (2 * r) ≤ d / 4 := by
      dsimp [r]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * (M + 1))]
      nlinarith
    linarith [hc, he, (Finset.sum_le_sum fun i hi => hsmall i j (Finset.mem_range.mp hi)).trans hw]
  have hlower (j : ℕ) : d / 2 ≤ ‖T (u j)‖ := by
    have h := norm_le_insert' (l (t j) (f (t j))) (l (t j) (u j))
    rw [← map_sub] at h
    linarith [herr j, hbad (t j), hl (t j) (u j)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hdis u hu hdisj) (d / 2) (half_pos hd)
  exact (hlower N).not_gt (by simpa using hN N le_rfl)

end CGlide

section CMeasure

open scoped CompactlySupported Function

variable {K 𝕜 : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [RCLike 𝕜]

private def cPositive (p : StrongDual ℝ C(K, ℝ))
    (hp : ∀ g : C(K, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ p g) : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  { toFun := fun g => p g.toContinuousMap
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := by
      intro t g
      change p (t • g.toContinuousMap) = t • p g.toContinuousMap
      exact map_smul p t g.toContinuousMap
    monotone' := fun _ _ h => positive_mono _ hp (fun x => h x) }

private def cRiesz (p : StrongDual ℝ C(K, ℝ))
    (hp : ∀ g : C(K, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ p g) : Measure K :=
  RealRMK.rieszMeasure (cPositive p hp)

private instance cRiesz_finite (p : StrongDual ℝ C(K, ℝ)) (hp) :
    IsFiniteMeasure (cRiesz p hp) := by unfold cRiesz; infer_instance

private instance cRiesz_regular (p : StrongDual ℝ C(K, ℝ)) (hp) :
    (cRiesz p hp).Regular := by unfold cRiesz; infer_instance

private lemma cRiesz_integral (p : StrongDual ℝ C(K, ℝ)) (hp) (g : C(K, ℝ)) :
    (∫ x, g x ∂cRiesz p hp) = p g := by
  have h := RealRMK.integral_rieszMeasure (cPositive p hp)
    (CompactlySupportedContinuousMap.continuousMapEquiv g)
  exact h

private lemma cRiesz_mass (p : StrongDual ℝ C(K, ℝ)) (hp) :
    (cRiesz p hp) Set.univ = ENNReal.ofReal (p 1) := by
  have h := cRiesz_integral p hp (1 : C(K, ℝ))
  change (∫ _ : K, (1 : ℝ) ∂cRiesz p hp) = p 1 at h
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [← h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma cIntegral_le_measure {μ : Measure K} [IsFiniteMeasure μ] {A : Set K}
    (hA : MeasurableSet A) (g : K → ℝ) (hg : Integrable g μ)
    (hg₁ : ∀ x, g x ≤ 1) (hg₀ : ∀ x ∉ A, g x ≤ 0) :
    (∫ x, g x ∂μ) ≤ μ.real A := by
  calc
    _ ≤ ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ := by
      refine integral_mono hg ((integrable_const 1).indicator hA) fun x => ?_
      by_cases hx : x ∈ A
      · simpa [hx] using hg₁ x
      · simpa [hx] using hg₀ x hx
    _ = _ := by rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

private lemma c_abs_integral_limit {μ : Measure K} [IsFiniteMeasure μ]
    (f : ℕ → C(K, 𝕜)) (B : ℝ) (hf : ∀ n, ‖f n‖ ≤ B)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖f n x‖) (f := fun _ => 0) (fun _ => B)
    (fun n => (f n).continuous.norm.aestronglyMeasurable) (integrable_const B)
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (ContinuousMap.norm_coe_le_norm _ _).trans (hf n))
    (by filter_upwards [hpt] with x hx
        simpa only [norm_zero] using hx.norm)
  simpa using h

private lemma c_remove_null [SecondCountableTopology K]
    (l : ℕ → StrongDual 𝕜 C(K, 𝕜)) (p : ℕ → StrongDual ℝ C(K, ℝ))
    (hp : ∀ n (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → 0 ≤ p n g)
    (hle : ∀ n f, ‖l n f‖ ≤ p n (cNorm f))
    (q : StrongDual ℝ C(K, ℝ))
    (hq : ∀ g : C(K, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ q g)
    (μ : Measure K) (hac : ∀ n, cRiesz (p n) (hp n) ≪ μ)
    (f : ℕ → C(K, 𝕜)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0))
    (d : ℝ) (hd : 0 < d) (hbad : ∀ n, d ≤ ‖l n (f n)‖) :
    ∃ v : ℕ → C(K, 𝕜), (∀ n, ‖v n‖ ≤ 1) ∧
      Tendsto (fun n => q (cNorm (v n))) atTop (𝓝 0) ∧
      ∀ n, d / 2 ≤ ‖l n (v n)‖ := by
  classical
  let ν := cRiesz q hq
  letI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (cRiesz q hq))
  letI : ν.Regular := inferInstanceAs (cRiesz q hq).Regular
  let B : Set K := {x | ¬Tendsto (fun n => f n x) atTop (𝓝 0)}
  have hB : MeasurableSet B := (measurableSet_tendsto_fun (g := fun _ : K => (0 : 𝕜))
    (fun n => (f n).continuous.measurable) measurable_const).compl
  have hB₀ : μ B = 0 := ae_iff.mp hpt
  let w (n : ℕ) : ℝ := 1 / 2 ^ n
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hwt : Tendsto w atTop (𝓝 0) := by
    have h : Summable w := by
      convert (hasSum_geometric_two' 2).summable using 1
      ext n
      simp [w, pow_succ]
    exact h.tendsto_atTop_zero
  have hF (n : ℕ) : ∃ F : Set K, F ⊆ B ∧ IsCompact F ∧ ν (B \ F) < ENNReal.ofReal (w n) :=
    hB.exists_isCompact_sdiff_lt (measure_ne_top _ _) (by positivity)
  choose F hFB hFc hFν using hF
  have hU (n : ℕ) : ∃ U : Set K, F n ⊆ U ∧ IsOpen U ∧
      cRiesz (p n) (hp n) U < ENNReal.ofReal (d / 2) := by
    apply (F n).exists_isOpen_lt_of_lt
    rw [hac n (measure_mono_null (hFB n) hB₀)]
    positivity
  choose U hFU hUo hUν using hU
  have hφ (n : ℕ) : ∃ φ : C(K, ℝ), EqOn φ 0 (F n) ∧ EqOn φ 1 (U n)ᶜ ∧
      ∀ x, φ x ∈ Icc (0 : ℝ) 1 :=
    exists_continuous_zero_one_of_isClosed (hFc n).isClosed (hUo n).isClosed_compl
      (Set.disjoint_left.mpr fun _ hx hy => hy (hFU n hx))
  choose φ hφF hφU hφb using hφ
  let v (n : ℕ) := cScale (φ n) (f n)
  have hv (n : ℕ) (x : K) : ‖v n x‖ = φ n x * ‖f n x‖ := by
    rw [show v n x = _ from cScale_apply _ _ _, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (hφb n x).1]
  have hvf (n : ℕ) (x : K) : ‖v n x‖ ≤ ‖f n x‖ := by
    rw [hv]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφb n x).2
  have hv₁ (n : ℕ) (x : K) : ‖v n x‖ ≤ 1 :=
    (hvf n x).trans ((ContinuousMap.norm_coe_le_norm _ _).trans (hf n))
  refine ⟨v, fun n => (ContinuousMap.norm_le _ zero_le_one).2 (hv₁ n), ?_, fun n => ?_⟩
  · have hres : Tendsto (fun n => ∫ x, ‖f n x‖ ∂ν.restrict Bᶜ) atTop (𝓝 0) :=
      c_abs_integral_limit f 1 hf ((ae_restrict_iff' hB.compl).2
        (ae_of_all _ fun x hx => not_not.mp hx))
    have hbound (n : ℕ) : q (cNorm (v n)) ≤ (∫ x, ‖f n x‖ ∂ν.restrict Bᶜ) + w n := by
      rw [← cRiesz_integral q hq]
      change (∫ x, ‖v n x‖ ∂ν) ≤ _
      have hh : (∫ x in B, ‖v n x‖ ∂ν) ≤ w n := by
        let g := B.indicator (fun x => ‖v n x‖)
        have hgi : Integrable g ν :=
          ((v n).continuous.norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).indicator hB
        have hle' := cIntegral_le_measure (μ := ν) (hB.diff (hFc n).isClosed.measurableSet)
          g hgi
          (fun x => by by_cases hx : x ∈ B <;> simp [g, hx, hv₁ n x])
          (fun x hx => by
            by_cases hxB : x ∈ B
            · have hxF : x ∈ F n := by by_contra hh; exact hx ⟨hxB, hh⟩
              simp [g, hxB, hv, show φ n x = 0 from hφF n hxF]
            · simp [g, hxB])
        rw [integral_indicator hB] at hle'
        exact hle'.trans (by
          rw [measureReal_def]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hFν n).le).trans_eq
            (ENNReal.toReal_ofReal (hw n).le))
      rw [← integral_add_compl hB
        ((v n).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      refine (add_le_add hh (integral_mono ?_ ?_ (hvf n))).trans_eq (add_comm _ _)
      · exact (v n).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact (f n).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact squeeze_zero (fun n => hq _ fun x => by rw [cNorm_apply]; positivity)
      hbound (by simpa using hres.add hwt)
  · have hpt' (x : K) : ‖(f n - v n) x‖ = (1 - φ n x) * ‖f n x‖ := by
      rw [show (f n - v n) x = ((1 - φ n x : ℝ) : 𝕜) * f n x by
        simp [v, cScale_apply, sub_mul], norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (sub_nonneg.mpr (hφb n x).2)]
    have hh := cIntegral_le_measure (μ := cRiesz (p n) (hp n)) (hUo n).measurableSet
      (fun x => ‖(f n - v n) x‖)
      ((f n - v n).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => by
        rw [hpt']
        exact mul_le_one₀ (by linarith [(hφb n x).1]) (norm_nonneg _)
          ((ContinuousMap.norm_coe_le_norm _ _).trans (hf n)))
      (fun x hx => by
        rw [hpt', show φ n x = 1 from hφU n hx, sub_self, zero_mul])
    have hz : ‖l n (f n - v n)‖ ≤ d / 2 := by
      refine (hle _ _).trans ?_
      rw [← cRiesz_integral (p n) (hp n)]
      refine hh.trans ?_
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUν n).le).trans_eq
        (ENNReal.toReal_ofReal (half_pos hd).le)
    have ht := norm_le_insert' (l n (f n)) (l n (v n))
    rw [← map_sub] at ht
    linarith [hbad n]

end CMeasure

section CFinish

open scoped Function

variable {K 𝕜 : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [Nonempty K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] [RCLike 𝕜]

private lemma c_positive_subseq (p : ℕ → StrongDual ℝ C(K, ℝ)) (M : ℝ)
    (hp₁ : ∀ n, ‖p n‖ ≤ M)
    (hp : ∀ n (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → 0 ≤ p n g) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : StrongDual ℝ C(K, ℝ),
      (∀ g : C(K, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ q g) ∧
      ∀ g, Tendsto (fun n => p (s n) g) atTop (𝓝 (q g)) := by
  obtain ⟨s, hs, q, -, hq⟩ := weakStar_subseq (𝕜 := ℝ) p hp₁
  exact ⟨s, hs, q, fun g hg => ge_of_tendsto' (hq g) (fun n => hp _ _ hg), hq⟩

private lemma c_singular_dp (T : C(K, 𝕜) →L[𝕜] C(K, 𝕜)) (hT : IsStrictlySingular T)
    (u : ℕ → C(K, 𝕜)) (hu : WeakNull (𝕜 := 𝕜) u) : Tendsto (T ∘ u) atTop (𝓝 0) := by
  by_contra h
  rw [Metric.tendsto_atTop] at h
  push_neg at h
  obtain ⟨d, hd, h⟩ := h
  have hh (n : ℕ) : ∃ i ≥ n, d ≤ ‖T (u i)‖ := by simpa using h n
  choose k hk hk' using hh
  let t : ℕ → ℕ := Nat.rec (k 0) fun _ j => k (j + 1)
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (t j)).trans_le (hk (t j + 1))
  have ht' (n : ℕ) : d ≤ ‖T (u (t n))‖ := by
    cases n with
    | zero => exact hk' 0
    | succ n => exact hk' (t n + 1)
  obtain ⟨B, hB⟩ := weakNull_norm_bounded u hu
  let c := B + 1
  have hc : 0 < c := by dsimp [c]; linarith [(norm_nonneg (u 0)).trans (hB 0)]
  let f (n : ℕ) := (c⁻¹ : 𝕜) • u (t n)
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := by
    rw [show f n = _ by rfl, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hc, inv_mul_le_iff₀ hc]
    exact (hB _).trans (by dsimp [c]; linarith)
  have hTf (n : ℕ) : d / c ≤ ‖T (f n)‖ := by
    rw [show f n = _ by rfl, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hc, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (ht' n) (inv_nonneg.mpr hc.le)
  choose e he he' using fun n => exists_dual_vector'' 𝕜 (T (f n))
  let l (n : ℕ) := (e n).comp T
  have hl (n : ℕ) (x : C(K, 𝕜)) : ‖l n x‖ ≤ ‖T x‖ :=
    ((e n).le_opNorm (T x)).trans (mul_le_of_le_one_left (norm_nonneg _) (he n))
  have hl' (n : ℕ) : ‖l n‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (he n))
  choose p hp₁ hp hle using fun n => c_positive_domination (l n) (hl' n)
  obtain ⟨s, hs, q, hq, hlim⟩ := c_positive_subseq p ‖T‖ hp₁ hp
  have hpt (x : K) : Tendsto (fun n => f (s n) x) atTop (𝓝 0) := by
    have h := (hu (ContinuousMap.evalCLM 𝕜 x)).comp (ht.comp hs).tendsto_atTop
    simpa [f, Function.comp_apply, smul_eq_mul] using h.const_mul (c⁻¹ : 𝕜)
  have hnull : Tendsto (fun n => q (cNorm (f (s n)))) atTop (𝓝 0) := by
    simp_rw [← cRiesz_integral q hq, cNorm_apply]
    exact c_abs_integral_limit (f ∘ s) 1 (fun n => hf _) (ae_of_all _ hpt)
  refine c_glide T (continuous_singular_disjoint T hT) (l ∘ s) (fun n => hl (s n))
    (p ∘ s) q ‖T‖ (fun n => hp (s n)) hq (fun n => hp₁ (s n))
    (fun n => hle (s n)) hlim (f ∘ s) (fun n => hf _) hnull (d / c) (by positivity) fun n => ?_
  change d / c ≤ ‖e (s n) (T (f (s n)))‖
  rw [he', RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  exact hTf _

private lemma c_common_measure (p : ℕ → StrongDual ℝ C(K, ℝ)) (M : ℝ)
    (hp₁ : ∀ n, ‖p n‖ ≤ M)
    (hp : ∀ n (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → 0 ≤ p n g) :
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ ∀ n, cRiesz (p n) (hp n) ≪ μ := by
  let w (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  let m (n : ℕ) := ENNReal.ofReal (w n) • cRiesz (p n) (hp n)
  let μ := Measure.sum m
  have hM : 0 ≤ M := (norm_nonneg (p 0)).trans (hp₁ 0)
  have hw' : HasSum w 1 := hasSum_geometric_two' 1
  refine ⟨μ, ⟨?_⟩, fun n =>
    (Measure.absolutelyContinuous_smul (by positivity : ENNReal.ofReal (w n) ≠ 0)).trans
      (Measure.le_sum m n).absolutelyContinuous⟩
  rw [show μ Set.univ = ∑' n, m n Set.univ from Measure.sum_apply m MeasurableSet.univ]
  have hf : (∑' n, m n Set.univ) ≤ ENNReal.ofReal M := by
    calc
      _ ≤ ∑' n, ENNReal.ofReal (w n * M) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [show m n Set.univ = ENNReal.ofReal (w n) * cRiesz (p n) (hp n) Set.univ by rfl,
          cRiesz_mass, ENNReal.ofReal_mul (hw n).le]
        gcongr
        have hOne : ‖(1 : C(K, ℝ))‖ ≤ 1 :=
          (ContinuousMap.norm_le _ zero_le_one).2 fun _ => by simp
        exact (le_abs_self _).trans (((p n).le_opNorm 1).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hOne).trans (hp₁ n)))
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw n).le hM)
          (hw'.mul_right M).summable, (hw'.mul_right M).tsum_eq, one_mul]
  exact hf.trans_lt ENNReal.ofReal_lt_top

private lemma c_uniform_control (T : C(K, 𝕜) →L[𝕜] C(K, 𝕜)) (hT : IsStrictlySingular T) :
    ∃ (μ : Measure K), ∃ _ : IsFiniteMeasure μ,
      ∀ ε > 0, ∃ δ > 0, ∀ f : C(K, 𝕜), ‖f‖ ≤ 1 →
        ‖ContinuousMap.toLp 1 μ 𝕜 f‖ < δ → ‖T f‖ ≤ ε := by
  classical
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq (α := K)
  let l (n : ℕ) := (ContinuousMap.evalCLM 𝕜 (x n)).comp T
  have hl (n : ℕ) (f : C(K, 𝕜)) : ‖l n f‖ ≤ ‖T f‖ := ContinuousMap.norm_coe_le_norm _ _
  have hl' (n : ℕ) : ‖l n‖ ≤ ‖T‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun f => (hl n f).trans (T.le_opNorm f)
  choose p hp₁ hp hle using fun n => c_positive_domination (l n) (hl' n)
  obtain ⟨μ, hμ, hac⟩ := c_common_measure p ‖T‖ hp₁ hp
  letI := hμ
  refine ⟨μ, hμ, fun ε hε => ?_⟩
  by_contra! h
  have hh (n : ℕ) : ∃ f : C(K, 𝕜), ‖f‖ ≤ 1 ∧
      ‖ContinuousMap.toLp 1 μ 𝕜 f‖ < 1 / 2 ^ n ∧ ε < ‖T f‖ := h _ (by positivity)
  choose f hf hfμ hfT using hh
  have he (n : ℕ) : ∃ k, ε < ‖l k (f n)‖ := by
    by_contra! hb
    have hs : IsClosed {y : K | ‖T (f n) y‖ ≤ ε} :=
      isClosed_le (T (f n)).continuous.norm continuous_const
    exact (hfT n).not_ge ((ContinuousMap.norm_le _ hε.le).2 fun y =>
      (closure_minimal (Set.range_subset_iff.mpr hb) hs) (hx y))
  choose k hk using he
  have hn : Tendsto (fun n => ContinuousMap.toLp 1 μ 𝕜 (f n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hfμ n).le) ?_
    have hsum : HasSum (fun n : ℕ => (1 : ℝ) / 2 ^ n) 2 := by
      convert hasSum_geometric_two' 2 using 1
      ext n
      norm_num
    exact hsum.summable.tendsto_atTop_zero
  have hm := (tendstoInMeasure_of_tendsto_Lp hn).congr
    (fun n => ContinuousMap.coeFn_toLp (p := 1) (𝕜 := 𝕜) μ (f n)) (Lp.coeFn_zero _ _ _)
  obtain ⟨t, ht, hpt⟩ := hm.exists_seq_tendsto_ae
  -- Use the almost-everywhere convergent subsequence first, so the limiting positive functional
  -- is taken along the same indices.
  obtain ⟨s', hs', q', hq', hlim'⟩ := c_positive_subseq (p ∘ k ∘ t) ‖T‖
    (fun n => hp₁ _) (fun n => hp _)
  let i := t ∘ s'
  obtain ⟨v, hv, hvq, hvl⟩ := c_remove_null (l ∘ k ∘ i) (p ∘ k ∘ i) (fun n => hp _)
    (fun n => hle _) q' hq' μ (fun n => hac _) (f ∘ i) (fun n => hf _)
    (by filter_upwards [hpt] with y hy
        exact hy.comp hs'.tendsto_atTop)
    ε hε (fun n => (hk _).le)
  exact c_glide T (continuous_singular_disjoint T hT) (l ∘ k ∘ i) (fun n => hl _)
    (p ∘ k ∘ i) q' ‖T‖ (fun n => hp _) hq' (fun n => hp₁ _)
    (fun n => hle _) hlim' v hv hvq (ε / 2) (half_pos hε) hvl

private lemma c_pointwise_cauchy (u : ℕ → C(K, 𝕜)) (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M)
    (h : ∀ x, CauchySeq (fun n => u n x)) (l : StrongDual 𝕜 C(K, 𝕜)) :
    CauchySeq (fun n => l (u n)) := by
  classical
  obtain ⟨p, -, hp, hb⟩ := c_positive_domination l le_rfl
  rw [Metric.cauchySeq_iff]
  by_contra! hn
  obtain ⟨d, hd, hn⟩ := hn
  choose a ha b hb' hab using hn
  let f n := u (a n) - u (b n)
  have hpt (x : K) : Tendsto (fun n => f n x) atTop (𝓝 0) := by
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (h x)
    have ha' : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
    have hb'' : Tendsto b atTop atTop := tendsto_atTop_mono hb' tendsto_id
    simpa [f, Function.comp_apply] using (hz.comp ha').sub (hz.comp hb'')
  have hlim := c_abs_integral_limit (μ := cRiesz p hp) f (M + M)
    (fun n => (norm_sub_le _ _).trans (add_le_add (hu _) (hu _))) (ae_of_all _ hpt)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hd).exists
  have hh := hb (f n)
  rw [← cRiesz_integral p hp] at hh
  exact (hab n).not_gt (by
    rw [dist_eq_norm, ← map_sub]
    exact hh.trans_lt hn)

private def cLpIncl (μ : Measure K) [IsFiniteMeasure μ] : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 1 μ :=
  let F : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 1 μ :=
    { toFun := fun x => ⟨x.1, Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  F.mkContinuous ((μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal)
    fun x => by
      rw [Lp.norm_def, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp x).2.ne
        (by apply ENNReal.rpow_ne_top_of_nonneg (by norm_num); exact measure_ne_top _ _))
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (Lp.aestronglyMeasurable x))

set_option maxHeartbeats 1000000 in
private lemma c_singular_weakCauchy [TopologicalSpace.PseudoMetrizableSpace K] (T : C(K, 𝕜) →L[𝕜] C(K, 𝕜)) (hT : IsStrictlySingular T) :
    WeakCauchyImage T := by
  classical
  obtain ⟨μ, hμ, hcontrol⟩ := c_uniform_control T hT
  letI := hμ
  intro u hu
  let J := ContinuousMap.toLp 2 μ 𝕜 (E := 𝕜)
  haveI : TopologicalSpace.SeparableSpace (Lp 𝕜 2 μ) :=
    (ContinuousMap.toLp_denseRange 𝕜 μ 𝕜 (p := 2) (by norm_num)).separableSpace J.continuous
  obtain ⟨s, hs, w, hw⟩ := simultaneous_weak_limits (𝕜 := 𝕜) (fun (_ : ℕ) n => J (u n)) (fun _ => ‖J‖)
    (fun _ n => (J.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu n)))
  refine ⟨s, hs, fun l => c_pointwise_cauchy (fun n => T (u (s n))) ‖T‖
    (fun n => (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu _))) (fun x => ?_) l⟩
  rw [Metric.cauchySeq_iff]
  by_contra! h
  obtain ⟨d, hd, h⟩ := h
  choose a ha b hb hab using h
  let e := (ContinuousMap.evalCLM 𝕜 x).comp T
  let z (n : ℕ) := u (s (a n)) - u (s (b n))
  choose r hr hr' using fun n => RCLike.exists_norm_eq_mul_self (e (z n))
  let v (n : ℕ) := r n • z n
  let A : Set C(K, 𝕜) := {f | ‖f‖ ≤ 2 ∧ d ≤ RCLike.re (e f)}
  have hA : Convex ℝ A := by
    have hball : Convex ℝ (Metric.closedBall (0 : C(K, 𝕜)) 2) := convex_closedBall _ _
    have hhalf : Convex ℝ {f : C(K, 𝕜) | d ≤ RCLike.re (e f)} := by
      exact convex_halfSpace_ge (RCLike.reLm.comp (e.restrictScalars ℝ).toLinearMap).isLinear d
    change Convex ℝ ({f : C(K, 𝕜) | ‖f‖ ≤ 2} ∩ {f | d ≤ RCLike.re (e f)})
    rw [← show Metric.closedBall (0 : C(K, 𝕜)) 2 = {f | ‖f‖ ≤ 2} by
      ext f; simp [Metric.mem_closedBall, dist_eq_norm]]
    exact hball.inter hhalf
  have hmem (n : ℕ) : v n ∈ A := by
    refine ⟨?_, ?_⟩
    · change ‖r n • z n‖ ≤ 2
      rw [norm_smul, hr, one_mul]
      exact (norm_sub_le _ _).trans (by linarith [hu (s (a n)), hu (s (b n))])
    · change d ≤ RCLike.re (e (r n • z n))
      rw [map_smul, smul_eq_mul, ← hr', RCLike.ofReal_re]
      simpa [e, z, dist_eq_norm] using hab n
  obtain ⟨δ, hδ, hδT⟩ := hcontrol (d / 4) (by positivity)
  have hzero : (0 : Lp 𝕜 2 μ) ∉ closure (J '' A) := by
    intro hzero
    let I := cLpIncl (𝕜 := 𝕜) μ
    have hI : ∀ f, I (J f) = ContinuousMap.toLp 1 μ 𝕜 f := fun f => rfl
    obtain ⟨_, ⟨f, hf, rfl⟩, hclose⟩ := Metric.mem_closure_iff.mp hzero
      (δ / (‖I‖ + 1)) (by positivity)
    have hn : ‖J f‖ < δ / (‖I‖ + 1) := by simpa [dist_comm] using hclose
    have hnorm : ‖ContinuousMap.toLp 1 μ 𝕜 ((2⁻¹ : 𝕜) • f)‖ < δ := by
      rw [map_smul, norm_smul, ← hI]
      have h₂ : ‖(2⁻¹ : 𝕜)‖ ≤ 1 := by
        norm_num [norm_inv, show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast, RCLike.norm_ofReal]
      refine (mul_le_of_le_one_left (norm_nonneg _) h₂).trans_lt ((I.le_opNorm _).trans_lt ?_)
      rw [lt_div_iff₀ (by positivity : 0 < ‖I‖ + 1)] at hn
      nlinarith [norm_nonneg (J f)]
    have hbdd : ‖(2⁻¹ : 𝕜) • f‖ ≤ 1 := by
      rw [norm_smul, norm_inv, show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast,
        RCLike.norm_ofReal]
      norm_num
      linarith [hf.1]
    have hfT := hδT _ hbdd hnorm
    rw [map_smul, norm_smul, norm_inv, show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast,
      RCLike.norm_ofReal] at hfT
    norm_num at hfT
    have hh := (RCLike.re_le_norm (e f)).trans (ContinuousMap.norm_coe_le_norm (T f) x)
    linarith [hf.2]
  obtain ⟨L, c, hc, hsep⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := 𝕜)
    (hA.linear_image (J.restrictScalars ℝ).toLinearMap |>.closure) isClosed_closure hzero
  have hz : Tendsto (fun n => L (J (z n))) atTop (𝓝 0) := by
    have ha' : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
    have hb' : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
    simpa [z, Function.comp_apply] using ((hw 0 L).comp ha').sub ((hw 0 L).comp hb')
  have hz' : Tendsto (fun n => ‖L (J (v n))‖) atTop (𝓝 0) := by
    simpa [v, map_smul, norm_smul, hr] using hz.norm
  have hc' : 0 < c := by simpa using hc
  obtain ⟨n, hn⟩ := (hz'.eventually_lt_const hc').exists
  exact (hsep _ (subset_closure (mem_image_of_mem _ (hmem n)))).not_gt
    ((RCLike.re_le_norm _).trans_lt hn)

end CFinish

private lemma endpoint_C (𝕜 : Type) [RCLike 𝕜] :
    CompactProducts 𝕜 C(unitInterval, 𝕜) :=
  compactProducts_of_weakly_compact_and_dunfordPettis c_singular_weakCauchy c_singular_dp

private lemma compactProducts_large_p (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h₂ : 2 < p) (hfin : p < ⊤) :
    CompactProducts 𝕜 (IntervalLp 𝕜 p) :=
  compactProducts_of_dichotomy
    (by exact_mod_cast (ENNReal.toReal_lt_toReal (by norm_num) hfin.ne).2 h₂)
    (kadec_pelczynski 𝕜 p h₂ hfin)
    (interval_lp_weak_cauchy 𝕜 p h₂ hfin)

private lemma compactProducts_middle_p (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h₁ : 1 < p) (h₂ : p < 2) :
    CompactProducts 𝕜 (IntervalLp 𝕜 p) := by
  obtain ⟨q, hq, hq₂, hqfin, e, hsing⟩ := interval_lp_duality 𝕜 p h₁ h₂
  intro S T hS hT
  apply compact_of_compact_adjoint
  have h := compactProducts_large_p 𝕜 q hq₂ hqfin _ _ (hsing T hT) (hsing S hS)
  have h' := (h.comp_clm e.toContinuousLinearMap).clm_comp e.symm.toContinuousLinearMap
  have heq : ((fun l => e.symm ((e.toContinuousLinearMap.comp
          ((ContinuousLinearMap.precomp 𝕜 T).comp e.symm.toContinuousLinearMap))
        ((e.toContinuousLinearMap.comp ((ContinuousLinearMap.precomp 𝕜 S).comp
          e.symm.toContinuousLinearMap)) (e l)))) :
      StrongDual 𝕜 (IntervalLp 𝕜 p) → StrongDual 𝕜 (IntervalLp 𝕜 p)) =
      ContinuousLinearMap.precomp 𝕜 (S.comp T) := by
    funext l
    ext x
    simp [ContinuousLinearMap.precomp_apply]
  rw [← heq]
  exact h'

theorem OMA.solution : type_of% @OMA.S_mo_242599.main := by
  intro 𝕜 _
  constructor
  · intro p hp hfin
    obtain h₂ | rfl | h₂ := lt_trichotomy p 2
    · obtain h₁ | h₁ := lt_or_eq_of_le hp.out
      · exact compactProducts_middle_p 𝕜 p h₁ h₂
      · subst p
        exact endpoint_L1 𝕜
    · exact compactProducts_hilbert
    · exact compactProducts_large_p 𝕜 p h₂ hfin
  · exact endpoint_C 𝕜
