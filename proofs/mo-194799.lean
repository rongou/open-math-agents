/-
SPDX-License-Identifier: Apache-2.0
Formal statement by James Reed (upstream commit bdc7b07ae852352054a4b443b329bf79c96a0d5a).
Proof from @UlteriorAI (PR #191787, commit 91658bee040df1f0efe7444d73382fd410a75756).
Source: https://github.com/lefttosolve2/open-math-agents/blob/91658bee040df1f0efe7444d73382fd410a75756/proofs/mo-194799.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_194799

-- Problem: Is $\mathcal{K}(H)$ injective $\mathcal{B}(H)$-module?
-- Upstream: formal-conjectures statements/mo-194799.lean:0 (declaration OMA.S_mo_194799.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Set InnerProductSpace
open scoped Topology InnerProductSpace BigOperators

namespace OMA.S_mo_194799

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_weakVectorLimit (f : ℕ → H) (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) :
    ∃ z : H, ‖z‖ ≤ C ∧ ∀ y : H,
      Tendsto (fun n => ⟪f n, y⟫_ℂ) (Ultrafilter.toFilter (hyperfilter ℕ)) (𝓝 ⟪z, y⟫_ℂ) := by
  let g (n : ℕ) : WeakDual ℂ H := StrongDual.toWeakDual (toDual ℂ H (f n))
  have hg : ∀ n, g n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C := by
    intro n
    simpa [g, Metric.mem_closedBall, dist_zero_right] using h n
  obtain ⟨w, hw, hlim⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) C).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map g) (by
        rw [Ultrafilter.mem_map]
        exact Filter.Eventually.of_forall hg)
  let z := (toDual ℂ H).symm (WeakDual.toStrongDual w)
  refine ⟨z, ?_, fun y => ?_⟩
  · simpa [z, Metric.mem_closedBall, dist_zero_right] using hw
  · change Tendsto g (Ultrafilter.toFilter (hyperfilter ℕ)) (𝓝 w) at hlim
    have hi := ((WeakDual.eval_continuous (𝕜 := ℂ) y).tendsto w).comp hlim
    simpa [g, Function.comp_def, toDual_apply_apply, z, toDual_symm_apply] using hi

/-- Evaluate a map on a rank-one operator and then on its defining unit vector. -/
private noncomputable def rankOneEvaluation (e : H) (T : ((H →L[ℂ] H) →L[ℂ] compactOps H)) : (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun x => (T (rankOne ℂ x e)).1 e
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
    (‖T‖ * ‖e‖ * ‖e‖) (fun x => by
      calc
        ‖(T (rankOne ℂ x e)).1 e‖ ≤ ‖T (rankOne ℂ x e)‖ * ‖e‖ :=
          (T (rankOne ℂ x e)).1.le_opNorm e
        _ ≤ (‖T‖ * ‖rankOne ℂ x e‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
        _ = (‖T‖ * ‖e‖ * ‖e‖) * ‖x‖ := by rw [norm_rankOne]; ring)

private theorem norm_rankOneEvaluation_apply (e : H) (he : ‖e‖ = 1) (T : ((H →L[ℂ] H) →L[ℂ] compactOps H)) (x : H) :
    ‖rankOneEvaluation e T x‖ ≤ ‖T‖ * ‖x‖ := by
  have hnorm : ‖rankOneEvaluation e T‖ ≤ ‖T‖ * ‖e‖ * ‖e‖ := by
    unfold rankOneEvaluation
    apply LinearMap.mkContinuous_norm_le
    positivity
  have hx := (rankOneEvaluation e T).le_opNorm x
  rw [he, mul_one, mul_one] at hnorm
  exact hx.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))

private theorem rankOneEvaluation_rho (e : H) (he : ‖e‖ = 1) (k : compactOps H) :
    rankOneEvaluation e (rho k) = k.1 := by
  ext x
  change k.1 (rankOne ℂ x e e) = k.1 x
  rw [rankOne_apply, inner_self_eq_norm_sq_to_K, he]
  simp

private theorem rankOneEvaluation_rightAct (e : H) (T : ((H →L[ℂ] H) →L[ℂ] compactOps H)) (a : (H →L[ℂ] H)) :
    rankOneEvaluation e (rightAct T a) = rankOneEvaluation e T * a := by
  ext x
  change (T (a.comp (rankOne ℂ x e))).1 e = (T (rankOne ℂ (a x) e)).1 e
  rw [comp_rankOne]

private theorem exists_weakOperatorLimit (f : ℕ → (H →L[ℂ] H)) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n x, ‖f n x‖ ≤ C * ‖x‖) :
    ∃ S : (H →L[ℂ] H), ‖S‖ ≤ C ∧ ∀ x y : H,
      Tendsto (fun n => ⟪f n x, y⟫_ℂ) (Ultrafilter.toFilter (hyperfilter ℕ)) (𝓝 ⟪S x, y⟫_ℂ) := by
  choose z hz hl using fun x : H => exists_weakVectorLimit (fun n => f n x) (C * ‖x‖)
    (fun n => hf n x)
  let L : H →ₗ[ℂ] H :=
    { toFun := z
      map_add' := by
        intro x y
        apply ext_inner_right ℂ
        intro w
        simpa only [inner_add_left] using
          tendsto_nhds_unique (by simpa only [map_add, inner_add_left] using hl (x + y) w)
            ((hl x w).add (hl y w))
      map_smul' := by
        intro c x
        apply ext_inner_right ℂ
        intro w
        simpa only [RingHom.id_apply, inner_smul_left] using
          tendsto_nhds_unique (by simpa only [map_smul, inner_smul_left] using hl (c • x) w)
            ((hl x w).const_mul (starRingEnd ℂ c)) }
  exact ⟨L.mkContinuous C hz, L.mkContinuous_norm_le hC hz, hl⟩

private theorem small_infinite_subset (μ : Set ℕ → ℝ) (C δ : ℝ) (hδ : 0 < δ)
    (hvar : ∀ (s : Finset ℕ) (f : ℕ → Set ℕ), (s : Set ℕ).PairwiseDisjoint f →
      ∑ i ∈ s, |μ (f i)| ≤ C) {Eset : Set ℕ} (hA : Eset.Infinite) :
    ∃ B ⊆ Eset, B.Infinite ∧ ∀ D ⊆ B, |μ D| ≤ δ := by
  classical
  let e := (hA.natEmbedding Eset).trans (Function.Embedding.subtype (· ∈ Eset))
  let X (i : ℕ) := range (fun j : ℕ => e (Nat.pair i j))
  have hXsub : ∀ i, X i ⊆ Eset := by
    rintro i _ ⟨j, rfl⟩
    exact (hA.natEmbedding Eset (Nat.pair i j)).property
  have hXinj : ∀ {i j k l : ℕ}, e (Nat.pair i j) = e (Nat.pair k l) → (i, j) = (k, l) :=
    fun h => Nat.pairEquiv.injective (e.injective h)
  have hXinf : ∀ i, (X i).Infinite := fun i => infinite_range_of_injective fun _ _ h =>
    congrArg Prod.snd (hXinj h)
  have hXdis : Pairwise (fun i j => Disjoint (X i) (X j)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨l, h⟩
    exact hij (congrArg Prod.fst (hXinj h.symm))
  by_contra! h
  choose D hD hDlarge using fun i => h (X i) (hXsub i) (hXinf i)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / δ)
  have hn' : C < (n : ℝ) * δ := (div_lt_iff₀ hδ).1 hn
  have hsum := hvar (Finset.range n) D fun i _ j _ hij =>
    (hXdis hij).mono (hD i) (hD j)
  have hsum' : (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, |μ (D i)| := by
    calc
      _ = ∑ _i ∈ Finset.range n, δ := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hDlarge i).le
  linarith

private structure PhillipsState where
  past : Finset ℕ
  pool : Set ℕ
  infinite_pool : pool.Infinite
  disjoint_past : Disjoint (past : Set ℕ) pool

/-- The diagonal-singleton consequence of Phillips' lemma. The proof recursively
chooses a singleton after the preceding finite set has small charge, then shrinks
the pool so the later singletons have small charge in the current row.
See R. S. Phillips, *On linear transformations*, §7.5,
https://doi.org/10.1090/S0002-9947-1940-0004094-3. -/
private theorem phillips_diagonal (μ : ℕ → Set ℕ → ℝ) (C ε : ℝ) (hε : 0 < ε)
    (hadd : ∀ n (Eset B : Set ℕ), Disjoint Eset B → μ n (Eset ∪ B) = μ n Eset + μ n B)
    (hvar : ∀ n (s : Finset ℕ) (f : ℕ → Set ℕ), (s : Set ℕ).PairwiseDisjoint f →
      ∑ i ∈ s, |μ n (f i)| ≤ C)
    (hnull : ∀ Eset, Tendsto (fun n => μ n Eset) atTop (𝓝 0))
    (hdiag : ∀ n, ε < μ n {n}) : False := by
  classical
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have step_exists (s : PhillipsState) (k : ℕ) :
      ∃ (n : ℕ) (t : PhillipsState), k ≤ n ∧ n ∈ s.pool ∧
        t.past = insert n s.past ∧ t.pool ⊆ s.pool \ {n} ∧
        |μ n (s.past : Set ℕ)| ≤ δ ∧ ∀ D ⊆ t.pool, |μ n D| ≤ δ := by
    have hpast := ((hnull (s.past : Set ℕ)).abs.eventually_lt_const (by simpa using hδ))
    obtain ⟨m, hm⟩ := eventually_atTop.1 hpast
    obtain ⟨n, hnp, hn⟩ := s.infinite_pool.exists_gt (max m k)
    obtain ⟨B, hB, hBi, hBsmall⟩ :=
      small_infinite_subset (μ n) C δ hδ (hvar n)
        (s.infinite_pool.sdiff (finite_singleton n))
    have hd : Disjoint ((↑(insert n s.past) : Set ℕ)) B := by
      rw [Finset.coe_insert, ← singleton_union, disjoint_union_left]
      exact ⟨Set.disjoint_left.2 fun x hx hxb => (hB hxb).2 hx,
        s.disjoint_past.mono_right (hB.trans sdiff_subset)⟩
    exact ⟨n, ⟨insert n s.past, B, hBi, hd⟩, (le_max_right _ _).trans hn.le,
      hnp, rfl, hB, (hm n ((le_max_left _ _).trans hn.le)).le, hBsmall⟩
  choose pick next hpick_ge hpick_pool hnext_past hnext_pool hpast_small hpool_small
    using step_exists
  let state : ℕ → PhillipsState :=
    Nat.rec ⟨∅, univ, infinite_univ, by simp⟩ fun k s => next s k
  let n (k : ℕ) := pick (state k) k
  have hpool : Antitone (fun k => (state k).pool) :=
    antitone_nat_of_succ_le fun k => (hnext_pool (state k) k).trans sdiff_subset
  have hpast : ∀ k, ((state k).past : Set ℕ) = n '' Iio k := by
    intro k
    induction k with
    | zero => simp [state]
    | succ k ih =>
      change ((next (state k) k).past : Set ℕ) = n '' Iio (k + 1)
      rw [hnext_past, Finset.coe_insert, ih, show Iio (k + 1) = insert k (Iio k) by ext; simp,
        image_insert_eq]
  have hdecomp (k : ℕ) : range n = ((state k).past : Set ℕ) ∪ ({n k} ∪ (n '' Ioi k)) := by
    rw [hpast]
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      rcases lt_trichotomy j k with h | rfl | h
      · exact Or.inl ⟨j, h, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨j, h, rfl⟩)
    · rintro (⟨j, _, rfl⟩ | rfl | ⟨j, _, rfl⟩) <;> exact mem_range_self _
  have htail (k : ℕ) : n '' Ioi k ⊆ (state (k + 1)).pool := by
    rintro _ ⟨j, hj, rfl⟩
    exact hpool (Nat.succ_le_of_lt hj) (hpick_pool (state j) j)
  have hl := (hnull (range n)).abs.eventually_lt_const (by simpa using hδ)
  obtain ⟨k, hk⟩ := eventually_atTop.1 hl
  have hdk : Disjoint ({n k} : Set ℕ) (n '' Ioi k) := by
    refine Set.disjoint_left.2 fun x hx hxt => ?_
    exact (hnext_pool (state k) k (htail k hxt)).2 hx
  have hdp : Disjoint ((state k).past : Set ℕ) ({n k} ∪ (n '' Ioi k)) :=
    (state k).disjoint_past.mono_right (union_subset
      (singleton_subset_iff.2 (hpick_pool (state k) k)) ((htail k).trans (hpool (Nat.le_succ k))))
  have hsum : μ (n k) (range n) =
      μ (n k) ((state k).past : Set ℕ) + (μ (n k) {n k} + μ (n k) (n '' Ioi k)) := by
    conv_lhs => rw [hdecomp k]
    rw [hadd _ _ _ hdp, hadd _ _ _ hdk]
  have hp := abs_le.1 (hpast_small (state k) k)
  have ht := abs_le.1 (hpool_small (state k) k _ (htail k))
  have hh := le_abs_self (μ (n k) (range n))
  have hk' := hk (n k) (hpick_ge (state k) k)
  have hlarge := hdiag (n k)
  dsimp [δ] at hp ht hk'
  linarith

private theorem noncompact_witness (S : (H →L[ℂ] H)) (hS : ¬ IsCompactOperator S) :
    ∃ ε > 0, ∃ x : ℕ → H, Orthonormal ℂ x ∧ ∀ j, ε < ‖S (x j)‖ := by
  classical
  have hclosed : IsClosed {K : (H →L[ℂ] H) | IsCompactOperator K} :=
    isClosed_setOfPred_isCompactOperator
  have hopen := hclosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen S hS
  let ε := r / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hchoose (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
      ∃ v ∈ Vᗮ, ‖v‖ = 1 ∧ ε < ‖S v‖ := by
    by_contra! h
    let P := V.starProjection
    have hSP : IsCompactOperator (S * P) := by
      have hp : IsCompactOperator V.orthogonalProjectionOnto :=
        isCompactOperator_of_locallyCompactSpace_dom _
      exact hp.clm_comp (S.comp V.subtypeL)
    have hbound (x : H) : ‖(S - S * P) x‖ ≤ ε * ‖x‖ := by
      let y := Vᗮ.starProjection x
      have heq : (S - S * P) x = S y := by
        simp [y, P, Submodule.starProjection_orthogonal_val, map_sub]
      rw [heq]
      by_cases hy : y = 0
      · simpa [hy] using mul_nonneg hε.le (norm_nonneg x)
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let c : ℂ := (↑‖y‖)⁻¹
      have hv : c • y ∈ Vᗮ := Vᗮ.smul_mem c (Vᗮ.starProjection_apply_mem x)
      have hc : ‖c‖ = ‖y‖⁻¹ := by simp [c]
      have hvn : ‖c • y‖ = 1 := by rw [norm_smul, hc, inv_mul_cancel₀ hyn.ne']
      have hb := h (c • y) hv hvn
      rw [map_smul, norm_smul, hc, inv_mul_eq_div, div_le_iff₀ hyn] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le x) hε.le)
    have hn := ContinuousLinearMap.opNorm_le_bound (S - S * P) hε.le hbound
    have hm : S * P ∈ Metric.ball S r := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact hn.trans_lt (by dsimp [ε]; linarith)
    exact (hball hm) hSP
  have grow (n : ℕ) (v : Fin n → H) :
      ∃ x, ‖x‖ = 1 ∧ ε < ‖S x‖ ∧ ∀ i, ⟪v i, x⟫_ℂ = 0 := by
    let V := Submodule.span ℂ (range v)
    let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range v)
    obtain ⟨x, hx, hn, hs⟩ := hchoose V
    exact ⟨x, hn, hs, fun i => Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self i)) hx⟩
  choose next hn hs ho using grow
  let x : ℕ → H := Nat.strongRec (motive := fun _ => H) (fun j rec => next j (fun i => rec i i.isLt))
  have hx (n : ℕ) : x n = next n (fun i => x i) := by
    unfold x
    rw [Nat.strongRec_eq]
  refine ⟨ε, hε, x, ?_, fun j => hx j ▸ hs j (fun i => x i)⟩
  constructor
  · intro n
    rw [hx n]
    exact hn n _
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [hx j]
      exact ho j (fun i => x i) ⟨i, h⟩
    · rw [inner_eq_zero_symm, hx i]
      exact ho i (fun i => x i) ⟨j, h⟩

private theorem tendsTo_zero_of_compact_orthonormal (K : (H →L[ℂ] H)) (hK : IsCompactOperator K)
    {e : ℕ → H} (he : Orthonormal ℂ e) : Tendsto (fun n => K (e n)) atTop (𝓝 0) := by
  have hweak (y : H) : Tendsto (fun n => ⟪K (e n), y⟫_ℂ) atTop (𝓝 0) := by
    have hs := (he.inner_products_summable (ContinuousLinearMap.adjoint K y)).tendsto_atTop_zero
    have hnorm : Tendsto (fun n => ‖⟪K (e n), y⟫_ℂ‖) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs (ε ^ 2) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
      have hi : ‖⟪K (e n), y⟫_ℂ‖ = ‖⟪e n, ContinuousLinearMap.adjoint K y⟫_ℂ‖ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [hi, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      nlinarith [norm_nonneg (⟪e n, ContinuousLinearMap.adjoint K y⟫_ℂ)]
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  by_contra h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hfreq)
  obtain ⟨y, _, ψ, hψ, hy⟩ := hK.isCompact_closure_image_closedBall 1 |>.isSeqCompact
    (x := fun n => K (e (φ n))) (fun n =>
      subset_closure ⟨e (φ n), by simp [Metric.mem_closedBall, he.norm_eq_one], rfl⟩)
  have hy0 : y = 0 := by
    apply ext_inner_right ℂ
    intro w
    rw [inner_zero_left]
    exact tendsto_nhds_unique (hy.inner tendsto_const_nhds)
      ((hweak w).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  subst y
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hy ε hε
  exact (not_lt_of_ge (hbad (ψ m))) (hm m le_rfl)

private noncomputable def mask (s : Set ℕ) : (lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2) := by
  classical
  let f (x : (lp (fun _ : ℕ => ℂ) 2)) : (lp (fun _ : ℕ => ℂ) 2) := ⟨s.indicator x, (lp.memℓp x).mono' (fun i => by
    by_cases hi : i ∈ s <;> simp [hi])⟩
  exact LinearMap.mkContinuous
    { toFun := f
      map_add' := by
        intro x y
        ext i
        change s.indicator (fun j => x j + y j) i = s.indicator (⇑x) i + s.indicator (⇑y) i
        by_cases hi : i ∈ s <;> simp [hi]
      map_smul' := by intro c x; ext i; by_cases hi : i ∈ s <;> simp [f, hi] }
    1 (fun x => by
      rw [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      intro i
      by_cases hi : i ∈ s <;> simp [f, hi])

private theorem mask_apply (s : Set ℕ) (z : (lp (fun _ : ℕ => ℂ) 2)) (i : ℕ) :
    mask s z i = s.indicator z i := rfl

private theorem norm_mask_le (s : Set ℕ) : ‖mask s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro i
  by_cases hi : i ∈ s <;> simp [mask_apply, hi]

private noncomputable def synthesis {e : ℕ → H} (he : Orthonormal ℂ e) : (lp (fun _ : ℕ => ℂ) 2) →ₗᵢ[ℂ] H :=
  he.orthogonalFamily.linearIsometry

private theorem synthesis_single {e : ℕ → H} (he : Orthonormal ℂ e) (j : ℕ) (c : ℂ) :
    synthesis he (lp.single 2 j c) = c • e j := by
  exact he.orthogonalFamily.linearIsometry_apply_single c

private theorem adjoint_synthesis_apply {e : ℕ → H} (he : Orthonormal ℂ e) (z : H) (j : ℕ) :
    (synthesis he).toContinuousLinearMap.adjoint z j = ⟪e j, z⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right (synthesis he).toContinuousLinearMap
    (lp.single 2 j (1 : ℂ)) z
  rw [LinearIsometry.coe_toContinuousLinearMap, synthesis_single, one_smul] at h
  simpa [lp.inner_single_left] using h

private noncomputable def maskedShift {e x : ℕ → H} (he : Orthonormal ℂ e) (hx : Orthonormal ℂ x)
    (s : Set ℕ) : (H →L[ℂ] H) :=
  (synthesis hx).toContinuousLinearMap.comp
    ((mask s).comp (synthesis he).toContinuousLinearMap.adjoint)

private theorem maskedShift_norm {e x : ℕ → H} (he : Orthonormal ℂ e) (hx : Orthonormal ℂ x)
    (s : Set ℕ) : ‖maskedShift he hx s‖ ≤ 1 := by
  have h₁ : ‖(synthesis hx).toContinuousLinearMap‖ ≤ 1 := (synthesis hx).norm_toContinuousLinearMap_le
  have h₂ : ‖(synthesis he).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (synthesis he).norm_toContinuousLinearMap_le
  calc
    _ ≤ ‖(synthesis hx).toContinuousLinearMap‖ *
        (‖mask s‖ * ‖(synthesis he).toContinuousLinearMap.adjoint‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * 1) := by gcongr; exact norm_mask_le s
    _ = 1 := by norm_num

private theorem maskedShift_singleton {e x : ℕ → H} (he : Orthonormal ℂ e) (hx : Orthonormal ℂ x)
    (j : ℕ) : maskedShift he hx {j} = rankOne ℂ (x j) (e j) := by
  ext z
  change synthesis hx (mask {j} ((synthesis he).toContinuousLinearMap.adjoint z)) = _
  have hm : mask {j} ((synthesis he).toContinuousLinearMap.adjoint z) =
      lp.single 2 j ⟪e j, z⟫_ℂ := by
    ext i
    rw [mask_apply, lp.single_apply]
    by_cases hi : i = j
    · subst i; simp [adjoint_synthesis_apply]
    · simp [hi]
  rw [hm, synthesis_single, rankOne_apply]

private theorem maskedShift_union {e x : ℕ → H} (he : Orthonormal ℂ e) (hx : Orthonormal ℂ x)
    {s t : Set ℕ} (h : Disjoint s t) : maskedShift he hx (s ∪ t) =
      maskedShift he hx s + maskedShift he hx t := by
  ext z
  let w := (synthesis he).toContinuousLinearMap.adjoint z
  change synthesis hx (mask (s ∪ t) w) = synthesis hx (mask s w) + synthesis hx (mask t w)
  rw [← map_add]
  congr 1
  ext i
  simp only [mask_apply, lp.coeFn_add, Pi.add_apply]
  rw [Set.indicator_union_of_disjoint h]

private theorem charge_variation (μ : Set ℕ → ℝ) (C : ℝ)
    (hadd : ∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t)
    (hC : ∀ s, |μ s| ≤ C) (s : Finset ℕ) (f : ℕ → Set ℕ)
    (hf : (s : Set ℕ).PairwiseDisjoint f) :
    ∑ i ∈ s, |μ (f i)| ≤ 2 * C := by
  classical
  have hzero : μ ∅ = 0 := by
    have h := hadd ∅ ∅ (by simp)
    simpa using (show μ ∅ = 0 from by simp only [empty_union] at h; linarith)
  have hsum (t : Finset ℕ) (ht : (t : Set ℕ).PairwiseDisjoint f) :
      ∑ i ∈ t, μ (f i) = μ (⋃ i ∈ (t : Set ℕ), f i) := by
    induction t using Finset.induction_on with
    | empty => simp [hzero]
    | @insert i t hi ih =>
      have hit : Disjoint (f i) (⋃ j ∈ (t : Set ℕ), f j) := by
        refine disjoint_iUnion_right.2 fun j => disjoint_iUnion_right.2 fun hj => ?_
        exact ht (by simp) (by simp [hj]) (by
          intro he
          subst j
          exact hi hj)
      rw [Finset.sum_insert hi, ih (Set.Pairwise.mono (by simp [Finset.coe_insert]) ht),
        Finset.coe_insert, biUnion_insert, hadd _ _ hit]
  let pos := s.filter fun i => 0 ≤ μ (f i)
  let neg := s.filter fun i => ¬ 0 ≤ μ (f i)
  have hp : (∑ i ∈ pos, |μ (f i)|) ≤ C := by
    calc
      _ = ∑ i ∈ pos, μ (f i) := Finset.sum_congr rfl fun i hi =>
        abs_of_nonneg (Finset.mem_filter.1 hi).2
      _ = μ (⋃ i ∈ (pos : Set ℕ), f i) := hsum pos (Set.Pairwise.mono (Finset.filter_subset _ _) hf)
      _ ≤ C := le_abs_self _ |>.trans (hC _)
  have hn : (∑ i ∈ neg, |μ (f i)|) ≤ C := by
    calc
      _ = -(∑ i ∈ neg, μ (f i)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi =>
          abs_of_neg (lt_of_not_ge (Finset.mem_filter.1 hi).2)
      _ = -μ (⋃ i ∈ (neg : Set ℕ), f i) := by rw [hsum neg (Set.Pairwise.mono (Finset.filter_subset _ _) hf)]
      _ ≤ C := neg_le_abs _ |>.trans (hC _)
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun i => 0 ≤ μ (f i))]
  exact (add_le_add hp hn).trans_eq (by ring)

/-- A noncompact limit would give uniformly positive singleton charges by selecting
distinct columns. Compactness of the outputs of `T` forces pointwise convergence of
these charges, so Phillips' lemma rules this out. -/
private theorem compact_weakLimit {e : ℕ → H} (he : Orthonormal ℂ e) (T : ((H →L[ℂ] H) →L[ℂ] compactOps H)) (S : (H →L[ℂ] H))
    (hS : ∀ x y : H, Tendsto (fun n => ⟪rankOneEvaluation (e n) T x, y⟫_ℂ) (Ultrafilter.toFilter (hyperfilter ℕ)) (𝓝 ⟪S x, y⟫_ℂ)) :
    IsCompactOperator S := by
  classical
  by_contra hnS
  obtain ⟨δ, hδ, x, hx, hxlarge⟩ := noncompact_witness S hnS
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let y (j : ℕ) : H := (((‖S (x j)‖ : ℝ) : ℂ)⁻¹) • S (x j)
  have hy_norm (j : ℕ) : ‖y j‖ = 1 := by
    simp only [y, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (hδ.trans (hxlarge j)).ne'
  have hy_re (j : ℕ) : (⟪S (x j), y j⟫_ℂ).re = ‖S (x j)‖ := by
    have hn : ‖S (x j)‖ ≠ 0 := (hδ.trans (hxlarge j)).ne'
    simp only [y, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hnC : (↑‖S (x j)‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    have hc : (↑‖S (x j)‖ : ℂ)⁻¹ * (↑‖S (x j)‖ : ℂ)^2 = (↑‖S (x j)‖ : ℂ) := by
      field_simp
    change ((↑‖S (x j)‖ : ℂ)⁻¹ * (↑‖S (x j)‖ : ℂ)^2).re = _
    simp [hc]
  have hfreq (j : ℕ) : ∃ᶠ n in atTop, ε < (⟪rankOneEvaluation (e n) T (x j), y j⟫_ℂ).re := by
    have h := (Complex.continuous_re.tendsto _).comp (hS (x j) (y j))
    rw [hy_re] at h
    have hevt := h.eventually_const_lt (show ε < ‖S (x j)‖ by dsimp [ε]; linarith [hxlarge j])
    exact hevt.frequently.filter_mono Nat.hyperfilter_le_atTop
  have hpick : ∀ k j : ℕ, ∃ n > k,
      ε < (⟪rankOneEvaluation (e n) T (x j), y j⟫_ℂ).re :=
    fun k j => frequently_atTop'.1 (hfreq j) k
  choose pick hpick_gt hpick_lt using hpick
  let n : ℕ → ℕ := Nat.rec (pick 0 0) fun j prev => pick prev (j + 1)
  have hn : StrictMono n := strictMono_nat_of_lt_succ fun j => hpick_gt (n j) (j + 1)
  have hlarge (j : ℕ) : ε < (⟪rankOneEvaluation (e (n j)) T (x j), y j⟫_ℂ).re := by
    cases j with
    | zero => exact hpick_lt 0 0
    | succ j => exact hpick_lt (n j) (j + 1)
  let e' := e ∘ n
  have he' : Orthonormal ℂ e' := he.comp n hn.injective
  let μ (j : ℕ) (s : Set ℕ) :=
    (⟪(T (maskedShift he' hx s)).1 (e' j), y j⟫_ℂ).re
  have hadd (j : ℕ) (s t : Set ℕ) (hst : Disjoint s t) :
      μ j (s ∪ t) = μ j s + μ j t := by
    simp [μ, maskedShift_union he' hx hst]
  have hbound (j : ℕ) (s : Set ℕ) : |μ j s| ≤ ‖T‖ := by
    let K := T (maskedShift he' hx s)
    calc
      _ ≤ ‖⟪K.1 (e' j), y j⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖K.1 (e' j)‖ := by simpa [hy_norm] using norm_inner_le_norm (K.1 (e' j)) (y j)
      _ ≤ ‖K.1‖ := (K.1).unit_le_opNorm (e' j) (he'.norm_eq_one j).le
      _ ≤ ‖T‖ := T.unit_le_opNorm (maskedShift he' hx s) (maskedShift_norm he' hx s)
  refine phillips_diagonal μ (2 * ‖T‖) ε hε hadd
    (fun j => charge_variation (μ j) ‖T‖ (hadd j) (hbound j)) ?_ ?_
  · intro s
    let K := T (maskedShift he' hx s)
    have hk := (tendsTo_zero_of_compact_orthonormal K.1 K.2 he').norm
    rw [norm_zero] at hk
    have ha : Tendsto (fun j => |μ j s|) atTop (𝓝 0) := by
      refine squeeze_zero (fun j => abs_nonneg _) (fun j => ?_) hk
      exact (Complex.abs_re_le_norm _).trans (by
        simpa [hy_norm] using norm_inner_le_norm (K.1 (e' j)) (y j))
    exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using ha)
  · intro j
    simpa [μ, maskedShift_singleton, rankOneEvaluation, e'] using hlarge j

private theorem exists_split (F : ((H →L[ℂ] H) →L[ℂ] compactOps H) →ₗ[ℂ] (H →L[ℂ] H)) (hF : ∀ T, ‖F T‖ ≤ ‖T‖)
    (hc : ∀ T, IsCompactOperator (F T))
    (hrho : ∀ k : compactOps H, F (rho k) = k.1)
    (hact : ∀ T a, F (rightAct T a) = F T * a) :
    ∃ τ : ((H →L[ℂ] H) →L[ℂ] compactOps H) →L[ℂ] compactOps H,
      (∀ x : compactOps H, τ (rho x) = x) ∧
      ∀ (T : ((H →L[ℂ] H) →L[ℂ] compactOps H)) (a : (H →L[ℂ] H)), (τ (rightAct T a)).1 = (τ T).1 * a := by
  let G : ((H →L[ℂ] H) →L[ℂ] compactOps H) →ₗ[ℂ] compactOps H :=
    { toFun := fun T => ⟨F T, hc T⟩
      map_add' := fun T V => Subtype.ext (F.map_add T V)
      map_smul' := fun c T => Subtype.ext (F.map_smul c T) }
  have hG : ∀ T : ((H →L[ℂ] H) →L[ℂ] compactOps H), ‖G T‖ ≤ (1 : ℝ) * ‖T‖ := by
    intro T
    change ‖F T‖ ≤ 1 * ‖T‖
    simpa using hF T
  let τ : ((H →L[ℂ] H) →L[ℂ] compactOps H) →L[ℂ] compactOps H :=
    { toLinearMap := G
      cont := AddMonoidHomClass.continuous_of_bound G 1 hG }
  exact ⟨τ, fun k => Subtype.ext (hrho k), hact⟩

private theorem split_of_unit (e : H) (he : ‖e‖ = 1) [FiniteDimensional ℂ H] :
    ∃ τ : ((H →L[ℂ] H) →L[ℂ] compactOps H) →L[ℂ] compactOps H,
      (∀ x : compactOps H, τ (rho x) = x) ∧
      ∀ (T : ((H →L[ℂ] H) →L[ℂ] compactOps H)) (a : (H →L[ℂ] H)), (τ (rightAct T a)).1 = (τ T).1 * a := by
  let F : ((H →L[ℂ] H) →L[ℂ] compactOps H) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := rankOneEvaluation e
      map_add' := by
        intro T V
        ext x
        change ((T + V) (rankOne ℂ x e)).1 e = _
        simp [rankOneEvaluation]
      map_smul' := by
        intro c T
        ext x
        change ((c • T) (rankOne ℂ x e)).1 e = _
        simp [rankOneEvaluation] }
  refine exists_split F (fun T => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    (norm_rankOneEvaluation_apply e he T)) (fun T => isCompactOperator_of_locallyCompactSpace_dom (F T))
    (rankOneEvaluation_rho e he) (rankOneEvaluation_rightAct e)

private theorem split_of_orthonormal {e : ℕ → H} (he : Orthonormal ℂ e) :
    ∃ τ : ((H →L[ℂ] H) →L[ℂ] compactOps H) →L[ℂ] compactOps H,
      (∀ x : compactOps H, τ (rho x) = x) ∧
      ∀ (T : ((H →L[ℂ] H) →L[ℂ] compactOps H)) (a : (H →L[ℂ] H)), (τ (rightAct T a)).1 = (τ T).1 * a := by
  choose S hSbound hS using fun T : ((H →L[ℂ] H) →L[ℂ] compactOps H) =>
    exists_weakOperatorLimit (fun n => rankOneEvaluation (e n) T) ‖T‖ (norm_nonneg T)
      (fun n => norm_rankOneEvaluation_apply (e n) (he.norm_eq_one n) T)
  let F : ((H →L[ℂ] H) →L[ℂ] compactOps H) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := S
      map_add' := by
        intro T V
        ext x
        apply ext_inner_right ℂ
        intro y
        change ⟪S (T + V) x, y⟫_ℂ = ⟪S T x + S V x, y⟫_ℂ
        rw [inner_add_left]
        refine tendsto_nhds_unique (hS (T + V) x y) ?_
        simpa [rankOneEvaluation, inner_add_left] using (hS T x y).add (hS V x y)
      map_smul' := by
        intro c T
        ext x
        apply ext_inner_right ℂ
        intro y
        change ⟪S (c • T) x, y⟫_ℂ = ⟪c • S T x, y⟫_ℂ
        rw [inner_smul_left]
        refine tendsto_nhds_unique (hS (c • T) x y) ?_
        simpa [rankOneEvaluation, inner_smul_left, mul_comm] using (hS T x y).mul_const (starRingEnd ℂ c) }
  refine exists_split F hSbound (fun T => compact_weakLimit he T (S T) (hS T)) ?_ ?_
  · intro k
    ext x
    apply ext_inner_right ℂ
    intro y
    change ⟪S (rho k) x, y⟫_ℂ = ⟪k.1 x, y⟫_ℂ
    have h := hS (rho k) x y
    simp only [rankOneEvaluation_rho _ (he.norm_eq_one _) _] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro T a
    ext x
    apply ext_inner_right ℂ
    intro y
    change ⟪S (rightAct T a) x, y⟫_ℂ = ⟪S T (a x), y⟫_ℂ
    have h := hS (rightAct T a) x y
    simp only [rankOneEvaluation_rightAct, mul_apply_eq_comp] at h
    exact tendsto_nhds_unique h (hS T (a x) y)

end OMA.S_mo_194799

theorem OMA.solution : type_of% @OMA.S_mo_194799.main := by
  intro H _ _ _
  classical
  rcases subsingleton_or_nontrivial H with h | h
  · exact ⟨0, fun x => Subsingleton.elim _ _, fun T a => Subsingleton.elim _ _⟩
  by_cases hfin : FiniteDimensional ℂ H
  · obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    exact OMA.S_mo_194799.split_of_unit e he
  · have hid : ¬ IsCompactOperator (1 : H →L[ℂ] H) := fun hc =>
      hfin (FiniteDimensional.of_isCompactOperator_id hc)
    obtain ⟨_, _, e, he, _⟩ := OMA.S_mo_194799.noncompact_witness _ hid
    exact OMA.S_mo_194799.split_of_orthonormal he
