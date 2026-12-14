import OMAStatements.S_mo_372332

noncomputable section
open Set TopologicalSpace
namespace OMA.S_mo_372332

theorem universality (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeparableSpace E] : Nonempty (E →ₗᵢ[𝕜] Universal 𝕜) := by
  let K : Set (WeakDual 𝕜 E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := ⟨⟨0, by simp [K, Metric.mem_closedBall]⟩⟩
  let : MetrizableSpace K := WeakDual.metrizable_of_isCompact 𝕜 E K hK
  let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨π, hπ, hsur⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let ev (x : E) : Universal 𝕜 :=
    ⟨fun t => (π t).val x, (WeakDual.eval_continuous x).comp (continuous_subtype_val.comp hπ)⟩
  refine ⟨{ toFun := ev, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }⟩
  · intro x y
    ext t
    exact map_add (π t).val x y
  · intro c x
    ext t
    exact map_smul (π t).val c x
  · intro x
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
      intro t
      have hb : ‖(π t).val.toStrongDual‖ ≤ 1 := by
        simpa only [K, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using (π t).property
      exact ((π t).val.toStrongDual.le_opNorm x).trans <| by
        simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg x)
    · obtain ⟨f, hf, hx⟩ := exists_dual_vector'' 𝕜 x
      let v : K := ⟨f.toWeakDual, by simpa [K, Metric.mem_closedBall] using hf⟩
      obtain ⟨t, ht⟩ := hsur v
      have he : ev x t = f x := by change (π t).val x = f x; rw [ht]; rfl
      have h := (ev x).norm_coe_le_norm t
      rw [he, hx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h
      exact h

theorem cube_distortion {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (n : ℕ) (T : (Fin n → 𝕜) →ₗ[𝕜] H) (D L : ℝ) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (lower : ∀ x, ‖x‖ ≤ D * ‖T x‖) (upper : ∀ x, ‖T x‖ ≤ L * ‖x‖) :
    (n : ℝ) ≤ D^2 * L^2 := by
  classical
  have step : ∀ k : ℕ, k ≤ n → ∃ x : Fin n → 𝕜,
      (∀ i, ‖x i‖ ≤ 1) ∧ (∀ i : Fin n, k ≤ i.val → x i = 0) ∧
      (k : ℝ) ≤ D^2 * ‖T x‖^2 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, by simp, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx, hz, hl⟩ := ih (by omega)
      let j : Fin n := ⟨k, by omega⟩
      let y : Fin n → 𝕜 := Pi.single j 1
      have hj : x j = 0 := hz j le_rfl
      have hyn : ‖y‖ = 1 := by simp [y, Pi.norm_single]
      have hy := lower y
      rw [hyn] at hy
      have hy2 : 1 ≤ D^2 * ‖T y‖^2 := by
        simpa only [one_pow,mul_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hy 2
      have hpar := parallelogram_law_with_norm 𝕜 (T x) (T y)
      have choose : ‖T x‖^2 + ‖T y‖^2 ≤ ‖T x + T y‖^2 ∨
          ‖T x‖^2 + ‖T y‖^2 ≤ ‖T x - T y‖^2 := by
        by_contra! hh
        linarith [hh.1,hh.2]
      rcases choose with h | h
      · refine ⟨x + y, ?_, ?_, ?_⟩
        · intro i
          by_cases he : i = j
          · subst i; simp [y,hj]
          · simpa [y,Pi.single_eq_of_ne he] using hx i
        · intro i hi
          have he : i ≠ j := fun e => by subst i; change k+1 ≤ k at hi; omega
          simp [y,Pi.single_eq_of_ne he,hz i (by omega)]
        · rw [map_add, Nat.cast_succ]
          have hm := mul_le_mul_of_nonneg_left h (sq_nonneg D)
          linarith only [hl,hy2,hm]
      · refine ⟨x - y, ?_, ?_, ?_⟩
        · intro i
          by_cases he : i = j
          · subst i; simp [y,hj]
          · simpa [y,Pi.single_eq_of_ne he] using hx i
        · intro i hi
          have he : i ≠ j := fun e => by subst i; change k+1 ≤ k at hi; omega
          simp [y,Pi.single_eq_of_ne he,hz i (by omega)]
        · rw [map_sub, Nat.cast_succ]
          have hm := mul_le_mul_of_nonneg_left h (sq_nonneg D)
          linarith only [hl,hy2,hm]
  obtain ⟨x,hx,_,h⟩ := step n le_rfl
  have hxn : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hx
  have htn : ‖T x‖ ≤ L := (upper x).trans (by simpa using mul_le_mul_of_nonneg_left hxn hL)
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htn 2) (sq_nonneg D))

theorem no_hilbert {𝕜 B H : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (J : Universal 𝕜 →ₗᵢ[𝕜] B) :
    IsEmpty (B ≃L[𝕜] H) := by
  constructor
  intro e
  let L := ‖e.toContinuousLinearMap‖
  let D := ‖e.symm.toContinuousLinearMap‖
  obtain ⟨n, hn⟩ := exists_nat_gt (D^2 * L^2)
  obtain ⟨u⟩ := universality 𝕜 (Fin n → 𝕜)
  let T : (Fin n → 𝕜) →ₗ[𝕜] H := e.toContinuousLinearMap.toLinearMap.comp (J.toLinearMap.comp u.toLinearMap)
  have lo (x : Fin n → 𝕜) : ‖x‖ ≤ D * ‖T x‖ := by
    change ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e (J (u x))‖
    have h := e.symm.toContinuousLinearMap.le_opNorm (e (J (u x)))
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      LinearIsometry.norm_map] using h
  have hi (x : Fin n → 𝕜) : ‖T x‖ ≤ L * ‖x‖ := by
    change ‖e (J (u x))‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖
    have h := e.toContinuousLinearMap.le_opNorm (J (u x))
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometry.norm_map] using h
  exact hn.not_ge (cube_distortion n T D L (norm_nonneg _) (norm_nonneg _) lo hi)

theorem quotient_copy {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [CompleteSpace B] [SeparableSpace B] (J : Universal 𝕜 →ₗᵢ[𝕜] B)
    (M : Submodule 𝕜 B) [IsClosed (M : Set B)] :
    ∃ f : (B ⧸ M) →ₗᵢ[𝕜] B, IsClosed (Set.range f) := by
  let : SeparableSpace (B ⧸ M) :=
    (Submodule.mkQ_surjective M).denseRange.separableSpace M.continuous_mkQ
  obtain ⟨g⟩ := universality 𝕜 (B ⧸ M)
  exact ⟨J.comp g, (J.comp g).isometry.isClosedEmbedding.isClosed_range⟩

theorem full (𝕜 : Type) [RCLike 𝕜] :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E],
      Nonempty (E →ₗᵢ[𝕜] Universal 𝕜)) ∧
    (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B] [SeparableSpace B],
      (Universal 𝕜 →ₗᵢ[𝕜] B) →
      (∀ (M : Submodule 𝕜 B) [IsClosed (M : Set B)],
        ∃ f : (B ⧸ M) →ₗᵢ[𝕜] B, IsClosed (Set.range f)) ∧
      (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H], IsEmpty (B ≃L[𝕜] H))) ∧
    (∀ (M : Submodule 𝕜 (Universal 𝕜)) [IsClosed (M : Set (Universal 𝕜))],
      ∃ f : ((Universal 𝕜) ⧸ M) →ₗᵢ[𝕜] Universal 𝕜, IsClosed (Set.range f)) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H],
      IsEmpty (Universal 𝕜 ≃L[𝕜] H)) := by
  refine ⟨fun E _ _ _ => universality 𝕜 E, ?_, ?_, ?_⟩
  · intro B _ _ _ _ J
    exact ⟨fun M _ => quotient_copy J M, fun H _ _ => no_hilbert J⟩
  · exact fun M _ => quotient_copy (LinearIsometry.id) M
  · exact fun H _ _ => no_hilbert (LinearIsometry.id)

end OMA.S_mo_372332

theorem OMA.solution : type_of% @OMA.S_mo_372332.main := by
  exact @OMA.S_mo_372332.full
