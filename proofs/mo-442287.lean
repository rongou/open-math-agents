import OMAStatements.S_mo_442287

open OMA.S_mo_442287
open scoped InnerProductSpace Topology NNReal

namespace OMA.P_mo_442287

section BasicWOTAndUltraweak

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma t2Space_of_le {α : Type*} {τ₁ τ₂ : TopologicalSpace α}
    (hle : τ₁ ≤ τ₂) (ht2 : @T2Space α τ₂) : @T2Space α τ₁ := by
  letI : TopologicalSpace α := τ₁
  refine ⟨fun {x y} hne => ?_⟩
  obtain ⟨u, v, hu, hv, huv, hxu, hyv⟩ := @t2_separation α τ₂ ht2 x y hne
  exact ⟨u, v, hle u hu, hle v hv, huv, hxu, hyv⟩

lemma weakOperatorTopology_t2Space :
    @T2Space (H →L[ℂ] H) (weakOperatorTopology H) := by
  letI : TopologicalSpace (H →L[ℂ] H) := weakOperatorTopology H
  have hEmb : Topology.IsEmbedding
      (ContinuousLinearMapWOT.ofCLM : (H →L[ℂ] H) → (H →WOT[ℂ] H)) :=
    ⟨Topology.IsInducing.induced _, ContinuousLinearMapWOT.ofCLM_injective⟩
  exact hEmb.t2Space

lemma ultraweak_summable (p : UltraweakTest H) (T : H →L[ℂ] H) :
    Summable (fun n => ⟪p.val.2 n, T (p.val.1 n)⟫_ℂ) := by
  have hsum : Summable (fun n => ‖T‖ * ((‖p.val.1 n‖ ^ 2 + ‖p.val.2 n‖ ^ 2) / 2)) :=
    ((p.2.1.add p.2.2).div_const 2).mul_left ‖T‖
  refine hsum.of_norm_bounded fun n => ?_
  have h1 : ‖⟪p.val.2 n, T (p.val.1 n)⟫_ℂ‖ ≤ ‖p.val.2 n‖ * ‖T (p.val.1 n)‖ :=
    norm_inner_le_norm _ _
  have h2 : ‖T (p.val.1 n)‖ ≤ ‖T‖ * ‖p.val.1 n‖ := T.le_opNorm _
  have h3 : ‖p.val.2 n‖ * ‖p.val.1 n‖ ≤ (‖p.val.1 n‖ ^ 2 + ‖p.val.2 n‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖p.val.1 n‖ - ‖p.val.2 n‖)]
  calc
    ‖⟪p.val.2 n, T (p.val.1 n)⟫_ℂ‖ ≤ ‖p.val.2 n‖ * (‖T‖ * ‖p.val.1 n‖) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = ‖T‖ * (‖p.val.2 n‖ * ‖p.val.1 n‖) := by ring
    _ ≤ ‖T‖ * ((‖p.val.1 n‖ ^ 2 + ‖p.val.2 n‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

noncomputable def ultraweakLM : (H →L[ℂ] H) →ₗ[ℂ] (UltraweakTest H → ℂ) where
  toFun T p := ∑' n, ⟪p.val.2 n, T (p.val.1 n)⟫_ℂ
  map_add' T S := by
    ext p
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply, inner_add_right]
    exact (ultraweak_summable H p T).tsum_add (ultraweak_summable H p S)
  map_smul' c T := by
    ext p
    simp only [RingHom.id_apply, Pi.smul_apply, ContinuousLinearMap.smul_apply,
      inner_smul_right, smul_eq_mul]
    exact (ultraweak_summable H p T).tsum_mul_left c

lemma ultraweakTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup (H →L[ℂ] H) (ultraweakTopology H) _ := by
  letI : TopologicalSpace (H →L[ℂ] H) := ultraweakTopology H
  exact topologicalAddGroup_induced (ultraweakLM H).toAddMonoidHom

lemma ultraweakTopology_continuousSMul :
    @ContinuousSMul ℂ (H →L[ℂ] H) _ inferInstance (ultraweakTopology H) := by
  letI : TopologicalSpace (H →L[ℂ] H) := ultraweakTopology H
  exact ContinuousSMul.induced (ultraweakLM H)

lemma ultraweakTopology_le_wot [CompleteSpace H] :
    ultraweakTopology H ≤ weakOperatorTopology H := by
  rw [← continuous_id_iff_le]
  letI : TopologicalSpace (H →L[ℂ] H) := ultraweakTopology H
  change @Continuous (H →L[ℂ] H) (H →L[ℂ] H) (ultraweakTopology H) (weakOperatorTopology H) id
  rw [continuous_induced_rng]
  refine ContinuousLinearMapWOT.continuous_iff.2 fun x y => ?_
  let p : UltraweakTest H :=
    ⟨(fun n => if n = 0 then x else 0, fun n => if n = 0 then y else 0),
      ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp_all),
       summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp_all)⟩⟩
  have hfun : (fun T : H →L[ℂ] H => ⟪y, ContinuousLinearMapWOT.ofCLM T x⟫_ℂ) =
      fun T => ultraweakLM H T p := by
    ext T
    simp only [ultraweakLM, LinearMap.coe_mk, AddHom.coe_mk, p]
    rw [tsum_eq_single 0]
    · simp [ContinuousLinearMapWOT.ofCLM]
    · intro n hn
      simp [hn]
  dsimp only [Function.comp_def, id_eq]
  rw [hfun]
  exact (continuous_apply p).comp continuous_induced_dom

end BasicWOTAndUltraweak

section FiniteDimDirection

lemma unique_tvs_topology_of_finiteDimensional
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H]
    (τ : TopologicalSpace (H →L[ℂ] H))
    (hle : τ ≤ weakOperatorTopology H)
    (hadd : @IsTopologicalAddGroup (H →L[ℂ] H) τ _)
    (hsmul : @ContinuousSMul ℂ (H →L[ℂ] H) _ inferInstance τ) :
    τ = moduleTopology ℂ (H →L[ℂ] H) := by
  have : FiniteDimensional ℂ (H →L[ℂ] H) :=
    Module.Finite.equiv (LinearMap.toContinuousLinearMap : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →L[ℂ] H))
  have ht2 : @T2Space (H →L[ℂ] H) τ := t2Space_of_le hle (weakOperatorTopology_t2Space H)
  letI : TopologicalSpace (H →L[ℂ] H) := τ
  haveI : IsTopologicalAddGroup (H →L[ℂ] H) := hadd
  haveI : ContinuousSMul ℂ (H →L[ℂ] H) := hsmul
  haveI : T2Space (H →L[ℂ] H) := ht2
  haveI : IsModuleTopology ℂ (H →L[ℂ] H) := isModuleTopologyOfFiniteDimensional
  exact eq_moduleTopology ℂ (H →L[ℂ] H)

lemma not_finiteDimensional_of_admissible
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (h : ∃ τ : TopologicalSpace (H →L[ℂ] H),
      IsAdmissible H τ ∧ τ ≠ ultraweakTopology H ∧
        ∀ σ : TopologicalSpace (H →L[ℂ] H), IsAdmissible H σ → σ ≤ τ → σ = τ) :
    ¬ FiniteDimensional ℂ H := by
  intro hfd
  rcases h with ⟨τ, hadm, hne, _⟩
  rcases hadm with ⟨hle, _, hadd, hsmul, _⟩
  have hτ : τ = moduleTopology ℂ (H →L[ℂ] H) :=
    @unique_tvs_topology_of_finiteDimensional H _ _ _ hfd τ hle hadd hsmul
  have huw : ultraweakTopology H = moduleTopology ℂ (H →L[ℂ] H) :=
    @unique_tvs_topology_of_finiteDimensional H _ _ _ hfd (ultraweakTopology H)
      (ultraweakTopology_le_wot H)
      (ultraweakTopology_isTopologicalAddGroup H)
      (ultraweakTopology_continuousSMul H)
  exact hne (hτ.trans huw.symm)

end FiniteDimDirection

section WOTCompactness

lemma wot_isCompact_closedBall_one
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    @IsCompact (H →L[ℂ] H) (weakOperatorTopology H) (Metric.closedBall 0 1) := by
  letI : TopologicalSpace (H →L[ℂ] H) := weakOperatorTopology H
  have hInd : Topology.IsInducing
      (ContinuousLinearMapWOT.ofCLM : (H →L[ℂ] H) → (H →WOT[ℂ] H)) :=
    Topology.IsInducing.induced _
  rw [hInd.isCompact_iff]
  have hEmb : Topology.IsEmbedding
      (ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H) :=
    ContinuousLinearMapWOT.isEmbedding_inducingFn
  rw [hEmb.isCompact_iff]
  let Φ : (H →L[ℂ] H) → (H × StrongDual ℂ H → ℂ) :=
    fun T p => p.2 (T p.1)
  have himg : ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H ''
      (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) 1) =
      Φ '' Metric.closedBall (0 : H →L[ℂ] H) 1 := by
    ext f
    simp only [Set.mem_image, Φ]
    constructor
    · rintro ⟨A, ⟨T, hT, rfl⟩, rfl⟩
      exact ⟨T, hT, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨ContinuousLinearMapWOT.ofCLM T, ⟨T, hT, rfl⟩, rfl⟩
  rw [himg]
  let K : Set (H × StrongDual ℂ H → ℂ) :=
    Set.univ.pi fun p => Metric.closedBall (0 : ℂ) (‖p.2‖ * ‖p.1‖)
  have hK : IsCompact K := isCompact_univ_pi fun p => isCompact_closedBall _ _
  have hsub : Φ '' Metric.closedBall (0 : H →L[ℂ] H) 1 ⊆ K := by
    rintro _ ⟨T, hT, rfl⟩ p -
    rw [Metric.mem_closedBall, dist_zero_right]
    have hTnorm : ‖T‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hT
    calc
      ‖Φ T p‖ = ‖p.2 (T p.1)‖ := rfl
      _ ≤ ‖p.2‖ * ‖T p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖T‖ * ‖p.1‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (1 * ‖p.1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖p.2‖ * ‖p.1‖ := by rw [one_mul]
  refine hK.of_isClosed_subset ?_ hsub
  refine isClosed_of_closure_subset fun f hf => ?_
  have h_eval_closed : ∀ {P : (H × StrongDual ℂ H → ℂ) → Prop},
      IsClosed { g : H × StrongDual ℂ H → ℂ | P g } →
      (∀ T ∈ Metric.closedBall (0 : H →L[ℂ] H) 1, P (Φ T)) → P f := by
    intro P hP hPT
    exact hP.closure_subset_iff.2 (Set.image_subset_iff.2 hPT) hf
  have h_add_x : ∀ x₁ x₂ y', f (x₁ + x₂, y') = f (x₁, y') + f (x₂, y') := by
    intro x₁ x₂ y'
    refine h_eval_closed (P := fun g => g (x₁ + x₂, y') = g (x₁, y') + g (x₂, y')) ?_ ?_
    · exact isClosed_eq (continuous_apply (x₁ + x₂, y'))
        ((continuous_apply (x₁, y')).add (continuous_apply (x₂, y')))
    · intro T _; simp [Φ, map_add]
  have h_smul_x : ∀ (c : ℂ) x y', f (c • x, y') = c * f (x, y') := by
    intro c x y'
    refine h_eval_closed (P := fun g => g (c • x, y') = c * g (x, y')) ?_ ?_
    · exact isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
    · intro T _; simp [Φ, map_smul]
  have h_add_y : ∀ x y₁' y₂', f (x, y₁' + y₂') = f (x, y₁') + f (x, y₂') := by
    intro x y₁' y₂'
    refine h_eval_closed (P := fun g => g (x, y₁' + y₂') = g (x, y₁') + g (x, y₂')) ?_ ?_
    · exact isClosed_eq (continuous_apply (x, y₁' + y₂'))
        ((continuous_apply (x, y₁')).add (continuous_apply (x, y₂')))
    · intro T _; simp [Φ]
  have h_smul_y : ∀ (c : ℂ) x y', f (x, c • y') = c * f (x, y') := by
    intro c x y'
    refine h_eval_closed (P := fun g => g (x, c • y') = c * g (x, y')) ?_ ?_
    · exact isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
    · intro T _; simp [Φ]
  have h_norm : ∀ x y', ‖f (x, y')‖ ≤ ‖y'‖ * ‖x‖ := by
    intro x y'
    refine h_eval_closed (P := fun g => ‖g (x, y')‖ ≤ ‖y'‖ * ‖x‖) ?_ ?_
    · exact isClosed_le (continuous_apply _).norm continuous_const
    · intro T hT
      have := hsub ⟨T, hT, rfl⟩ (x, y') (Set.mem_univ _)
      simpa [Metric.mem_closedBall, dist_zero_right] using this
  let φ : H → StrongDual ℂ H := fun x =>
    LinearMap.mkContinuous
      { toFun := fun y => star (f (x, InnerProductSpace.toDual ℂ H y))
        map_add' := fun y₁ y₂ => by
          rw [map_add, h_add_y, star_add]
        map_smul' := fun c y => by
          rw [map_smulₛₗ, RingHom.id_apply]
          change star (f (x, (star c) • InnerProductSpace.toDual ℂ H y)) = _
          rw [h_smul_y, star_mul', star_star, smul_eq_mul, mul_comm] }
      ‖x‖
      (fun y => by
        rw [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
        calc
          ‖f (x, InnerProductSpace.toDual ℂ H y)‖ ≤ ‖InnerProductSpace.toDual ℂ H y‖ * ‖x‖ :=
            h_norm x _
          _ = ‖y‖ * ‖x‖ := by rw [(InnerProductSpace.toDual ℂ H).norm_map]
          _ = ‖x‖ * ‖y‖ := mul_comm _ _)
  let T : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun x => (InnerProductSpace.toDual ℂ H).symm (φ x)
        map_add' := fun x₁ x₂ => by
          apply (InnerProductSpace.toDual ℂ H).injective
          simp only [LinearIsometryEquiv.apply_symm_apply, map_add]
          ext y
          change star (f (x₁ + x₂, InnerProductSpace.toDual ℂ H y)) =
            star (f (x₁, InnerProductSpace.toDual ℂ H y)) +
              star (f (x₂, InnerProductSpace.toDual ℂ H y))
          rw [h_add_x, star_add]
        map_smul' := fun c x => by
          apply (InnerProductSpace.toDual ℂ H).injective
          simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply, map_smulₛₗ]
          ext y
          change star (f (c • x, InnerProductSpace.toDual ℂ H y)) =
            starRingEnd ℂ c * star (f (x, InnerProductSpace.toDual ℂ H y))
          rw [h_smul_x, star_mul', RCLike.star_def, mul_comm] }
      1
      (fun x => by
        rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul,
          (InnerProductSpace.toDual ℂ H).symm.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
  refine ⟨T, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · ext ⟨x, y'⟩
    let y : H := (InnerProductSpace.toDual ℂ H).symm y'
    have hy : InnerProductSpace.toDual ℂ H y = y' :=
      (InnerProductSpace.toDual ℂ H).apply_symm_apply y'
    calc
      Φ T (x, y') = y' (T x) := rfl
      _ = ⟪y, T x⟫_ℂ := by rw [← hy, InnerProductSpace.toDual_apply_apply]
      _ = star ⟪T x, y⟫_ℂ := (inner_conj_symm y (T x)).symm
      _ = star (InnerProductSpace.toDual ℂ H (T x) y) := rfl
      _ = star (φ x y) := by
        have hTx : T x = (InnerProductSpace.toDual ℂ H).symm (φ x) := rfl
        rw [hTx, LinearIsometryEquiv.apply_symm_apply]
      _ = star (star (f (x, InnerProductSpace.toDual ℂ H y))) := rfl
      _ = f (x, y') := by rw [star_star, hy]

end WOTCompactness

section WotNullTopology

def NullPair (H : Type*) [NormedAddCommGroup H] :=
  { p : (ℕ → H) × (ℕ → H) //
    Filter.Tendsto p.1 Filter.atTop (𝓝 0) ∧ Filter.Tendsto p.2 Filter.atTop (𝓝 0) }

lemma wotNullSeminorm_bddAbove {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : NullPair H) (T : H →L[ℂ] H) :
    BddAbove (Set.range fun n => ‖⟪p.1.2 n, T (p.1.1 n)⟫_ℂ‖) := by
  obtain ⟨M1, hM1⟩ := p.2.1.norm.bddAbove_range
  obtain ⟨M2, hM2⟩ := p.2.2.norm.bddAbove_range
  refine ⟨‖T‖ * M1 * M2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : ‖p.1.1 n‖ ≤ M1 := hM1 ⟨n, rfl⟩
  have h2 : ‖p.1.2 n‖ ≤ M2 := hM2 ⟨n, rfl⟩
  have hm1 : 0 ≤ M1 := (norm_nonneg _).trans h1
  calc
    ‖⟪p.1.2 n, T (p.1.1 n)⟫_ℂ‖ ≤ ‖p.1.2 n‖ * ‖T (p.1.1 n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖p.1.2 n‖ * (‖T‖ * ‖p.1.1 n‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ * ‖p.1.1 n‖ * ‖p.1.2 n‖ := by ring
    _ ≤ ‖T‖ * M1 * M2 := by
      refine mul_le_mul ?_ h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) hm1)
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

noncomputable def wotNullSeminorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : NullPair H) : Seminorm ℂ (H →L[ℂ] H) :=
  Seminorm.ofSMulLE
    (fun T => ⨆ n, ‖⟪p.1.2 n, T (p.1.1 n)⟫_ℂ‖)
    (by simp)
    (fun T S => ciSup_le fun n => by
      have hT := le_ciSup (wotNullSeminorm_bddAbove p T) n
      have hS := le_ciSup (wotNullSeminorm_bddAbove p S) n
      calc
        ‖⟪p.1.2 n, (T + S) (p.1.1 n)⟫_ℂ‖
            = ‖⟪p.1.2 n, T (p.1.1 n)⟫_ℂ + ⟪p.1.2 n, S (p.1.1 n)⟫_ℂ‖ := by
          simp
        _ ≤ ‖⟪p.1.2 n, T (p.1.1 n)⟫_ℂ‖ + ‖⟪p.1.2 n, S (p.1.1 n)⟫_ℂ‖ := norm_add_le _ _
        _ ≤ (⨆ m, ‖⟪p.1.2 m, T (p.1.1 m)⟫_ℂ‖) + (⨆ m, ‖⟪p.1.2 m, S (p.1.1 m)⟫_ℂ‖) :=
          add_le_add hT hS)
    (fun c T => ciSup_le fun n => by
      have hT := le_ciSup (wotNullSeminorm_bddAbove p T) n
      calc
        ‖⟪p.1.2 n, (c • T) (p.1.1 n)⟫_ℂ‖ = ‖c‖ * ‖⟪p.1.2 n, T (p.1.1 n)⟫_ℂ‖ := by
          simp
        _ ≤ ‖c‖ * (⨆ m, ‖⟪p.1.2 m, T (p.1.1 m)⟫_ℂ‖) :=
          mul_le_mul_of_nonneg_left hT (norm_nonneg _))

noncomputable def wotNullFamily (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    SeminormFamily ℂ (H →L[ℂ] H) (NullPair H) :=
  wotNullSeminorm

noncomputable abbrev wotNullTopology (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    TopologicalSpace (H →L[ℂ] H) :=
  (wotNullFamily H).moduleFilterBasis.topology

lemma wotNullTopology_withSeminorms (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    WithSeminorms (topology := wotNullTopology H) (wotNullFamily H) :=
  WithSeminorms.mk (topology := wotNullTopology H) rfl

lemma wotNullTopology_le_wot
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    wotNullTopology H ≤ weakOperatorTopology H := by
  rw [← continuous_id_iff_le]
  letI : TopologicalSpace (H →L[ℂ] H) := wotNullTopology H
  change @Continuous (H →L[ℂ] H) (H →L[ℂ] H) (wotNullTopology H) (weakOperatorTopology H) id
  rw [continuous_induced_rng]
  refine ContinuousLinearMapWOT.continuous_iff.2 fun x y => ?_
  have hx_tend : Filter.Tendsto (fun n : ℕ => if n = 0 then x else 0) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm
      (Filter.eventually_atTop.2 ⟨1, fun n hn => if_neg (by omega)⟩))
  have hy_tend : Filter.Tendsto (fun n : ℕ => if n = 0 then y else 0) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm
      (Filter.eventually_atTop.2 ⟨1, fun n hn => if_neg (by omega)⟩))
  let p : NullPair H :=
    ⟨(fun n => if n = 0 then x else 0, fun n => if n = 0 then y else 0), hx_tend, hy_tend⟩
  let f : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun T => ⟪y, T x⟫_ℂ
      map_add' := fun T S => by simp
      map_smul' := fun c T => by simp }
  have hp : WithSeminorms (wotNullFamily H) := wotNullTopology_withSeminorms H
  refine hp.continuous_of_isBounded (norm_withSeminorms ℂ ℂ) f ?_
  intro _
  refine ⟨{p}, 1, fun T => ?_⟩
  simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
  change ‖⟪y, T x⟫_ℂ‖ ≤ ⨆ n, ‖⟪p.1.2 n, T (p.1.1 n)⟫_ℂ‖
  exact le_ciSup_of_le (wotNullSeminorm_bddAbove p T) 0 (by simp [p])

lemma tendsto_wotNull_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : Type*} {l : Filter α} {u : α → (H →L[ℂ] H)} {y₀ : H →L[ℂ] H} :
    Filter.Tendsto u l (@nhds _ (wotNullTopology H) y₀) ↔
      ∀ p ε, 0 < ε → ∀ᶠ x in l, wotNullFamily H p (u x - y₀) < ε := by
  letI : TopologicalSpace (H →L[ℂ] H) := wotNullTopology H
  exact (wotNullTopology_withSeminorms H).tendsto_nhds u y₀

lemma wotNullTopology_isCompact_closedBall_one
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    @IsCompact (H →L[ℂ] H) (wotNullTopology H) (Metric.closedBall 0 1) := by
  have hcompWOT : @IsCompact (H →L[ℂ] H) (weakOperatorTopology H) (Metric.closedBall 0 1) :=
    wot_isCompact_closedBall_one H
  have hcont : @ContinuousOn (H →L[ℂ] H) (H →L[ℂ] H)
      (weakOperatorTopology H) (wotNullTopology H) id (Metric.closedBall 0 1) := by
    intro T₀ hT₀
    change @Filter.Tendsto (H →L[ℂ] H) (H →L[ℂ] H) id
      (@nhdsWithin (H →L[ℂ] H) (weakOperatorTopology H) T₀ (Metric.closedBall 0 1))
      (@nhds (H →L[ℂ] H) (wotNullTopology H) T₀)
    rw [tendsto_wotNull_iff]
    intro p ε hε
    letI : TopologicalSpace (H →L[ℂ] H) := weakOperatorTopology H
    have hpx : Filter.Tendsto (fun n => ‖p.1.1 n‖) Filter.atTop (𝓝 0) := by
      simpa using p.2.1.norm
    have hpy : Filter.Tendsto (fun n => ‖p.1.2 n‖) Filter.atTop (𝓝 0) := by
      simpa using p.2.2.norm
    have hmul : Filter.Tendsto (fun n => ‖p.1.1 n‖ * ‖p.1.2 n‖) Filter.atTop (𝓝 0) := by
      simpa using hpx.mul hpy
    rw [Metric.tendsto_atTop] at hmul
    obtain ⟨N, hN⟩ := hmul (ε / 4) (by positivity)
    have hfin : ∀ᶠ T in @nhds (H →L[ℂ] H) (weakOperatorTopology H) T₀,
        ∀ n ∈ Finset.range N, ‖⟪p.1.2 n, (T - T₀) (p.1.1 n)⟫_ℂ‖ ≤ ε / 2 := by
      rw [Filter.eventually_all_finset (Finset.range N)]
      intro n _
      have hwc : @Continuous (H →L[ℂ] H) ℂ (weakOperatorTopology H) _
          (fun T => ⟪p.1.2 n, (T - T₀) (p.1.1 n)⟫_ℂ) := by
        have h1 : @Continuous (H →L[ℂ] H) (H →WOT[ℂ] H) (weakOperatorTopology H) _
            ContinuousLinearMapWOT.ofCLM := continuous_induced_dom
        have h2 : Continuous (fun T : H →L[ℂ] H => ⟪p.1.2 n, T (p.1.1 n)⟫_ℂ) :=
          ContinuousLinearMapWOT.continuous_inner_apply h1 (p.1.1 n) (p.1.2 n)
        have h3 : Continuous (fun T : H →L[ℂ] H =>
            ⟪p.1.2 n, T (p.1.1 n)⟫_ℂ - ⟪p.1.2 n, T₀ (p.1.1 n)⟫_ℂ) :=
          h2.sub continuous_const
        convert h3 using 1
        ext T
        simp
      have hc0 : ContinuousAt (fun T : H →L[ℂ] H =>
          ‖⟪p.1.2 n, (T - T₀) (p.1.1 n)⟫_ℂ‖) T₀ :=
        hwc.continuousAt.norm
      have hval : ‖⟪p.1.2 n, (T₀ - T₀) (p.1.1 n)⟫_ℂ‖ < ε / 2 := by
        simp [sub_self, hε]
      exact (hc0.eventually (gt_mem_nhds hval)).mono fun _ hlt => hlt.le
    have hmem_ball : ∀ᶠ T in
        @nhdsWithin (H →L[ℂ] H) (weakOperatorTopology H) T₀ (Metric.closedBall 0 1),
        T ∈ Metric.closedBall (0 : H →L[ℂ] H) 1 :=
      eventually_mem_nhdsWithin
    refine (hmem_ball.and (hfin.filter_mono nhdsWithin_le_nhds)).mono fun T ⟨hTmem, hT⟩ => ?_
    have hTdiff : ‖T - T₀‖ ≤ 2 := by
      have h1 : ‖T‖ ≤ 1 := by
        have ht := hTmem
        rwa [Metric.mem_closedBall, dist_zero_right] at ht
      have h2 : ‖T₀‖ ≤ 1 := by
        have ht := hT₀
        rwa [Metric.mem_closedBall, dist_zero_right] at ht
      calc
        ‖T - T₀‖ ≤ ‖T‖ + ‖T₀‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    have hsup : (wotNullFamily H p) (T - T₀) ≤ ε / 2 := by
      change (⨆ n, ‖⟪p.1.2 n, (T - T₀) (p.1.1 n)⟫_ℂ‖) ≤ ε / 2
      refine ciSup_le fun n => ?_
      by_cases hn : n < N
      · exact hT n (Finset.mem_range.2 hn)
      · have hn' : N ≤ n := le_of_not_gt hn
        have hprod : ‖p.1.1 n‖ * ‖p.1.2 n‖ < ε / 4 := by
          have := hN n hn'
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at this
          exact this
        calc
          ‖⟪p.1.2 n, (T - T₀) (p.1.1 n)⟫_ℂ‖ ≤ ‖p.1.2 n‖ * ‖(T - T₀) (p.1.1 n)‖ :=
            norm_inner_le_norm _ _
          _ ≤ ‖p.1.2 n‖ * (‖T - T₀‖ * ‖p.1.1 n‖) :=
            mul_le_mul_of_nonneg_left ((T - T₀).le_opNorm _) (norm_nonneg _)
          _ = ‖T - T₀‖ * (‖p.1.1 n‖ * ‖p.1.2 n‖) := by ring
          _ ≤ 2 * (ε / 4) :=
            mul_le_mul hTdiff hprod.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two
          _ = ε / 2 := by ring
    exact hsup.trans_lt (half_lt_self hε)
  have himg := @IsCompact.image_of_continuousOn (H →L[ℂ] H) (H →L[ℂ] H)
    (weakOperatorTopology H) (wotNullTopology H) (Metric.closedBall 0 1) id hcompWOT hcont
  simpa using himg

lemma wotNullTopology_isAdmissible
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsAdmissible H (wotNullTopology H) := by
  have hp := wotNullTopology_withSeminorms H
  refine ⟨wotNullTopology_le_wot H, wotNullTopology_isCompact_closedBall_one H, ?_⟩
  let : TopologicalSpace (H →L[ℂ] H) := wotNullTopology H
  exact ⟨hp.topologicalAddGroup, hp.continuousSMul, hp.toLocallyConvexSpace⟩

end WotNullTopology

section Maximality

lemma isCompact_closedBall_of_admissible
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : TopologicalSpace (H →L[ℂ] H)) (hadm : IsAdmissible H σ) (n : ℕ) :
    @IsCompact (H →L[ℂ] H) σ (Metric.closedBall 0 (n : ℝ)) := by
  rcases hadm with ⟨_, hcomp, _, hsmul, _⟩
  let : TopologicalSpace (H →L[ℂ] H) := σ
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, Metric.closedBall_zero]
    exact isCompact_singleton
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have himg : ((n : ℂ) • ·) '' Metric.closedBall (0 : H →L[ℂ] H) 1 =
        Metric.closedBall (0 : H →L[ℂ] H) (n : ℝ) := by
      ext T
      simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨S, hS, rfl⟩
        rw [norm_smul, Complex.norm_natCast]
        nlinarith
      · intro hT
        refine ⟨((n : ℂ)⁻¹) • T, ?_, ?_⟩
        · rw [norm_smul, norm_inv, Complex.norm_natCast]
          rw [inv_mul_le_one₀ hn_pos]
          exact hT
        · rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
    rw [← himg]
    exact hcomp.image (continuous_const_smul (n : ℂ))

lemma isClosed_inner_le_one_of_le_wot
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : TopologicalSpace (H →L[ℂ] H)) (hle : σ ≤ weakOperatorTopology H)
    (q : H × H) :
    @IsClosed (H →L[ℂ] H) σ { T : H →L[ℂ] H | ‖⟪q.2, T q.1⟫_ℂ‖ ≤ 1 } := by
  have h2 : @Continuous (H →L[ℂ] H) (H →WOT[ℂ] H) (weakOperatorTopology H) _
      ContinuousLinearMapWOT.ofCLM := by
    let : TopologicalSpace (H →L[ℂ] H) := weakOperatorTopology H
    exact continuous_induced_dom
  have hclosed_wot :
      @IsClosed (H →L[ℂ] H) (weakOperatorTopology H)
        { T : H →L[ℂ] H | ‖⟪q.2, T q.1⟫_ℂ‖ ≤ 1 } := by
    let : TopologicalSpace (H →L[ℂ] H) := weakOperatorTopology H
    have h3 : Continuous (fun T : H →L[ℂ] H => ⟪q.2, T q.1⟫_ℂ) :=
      ContinuousLinearMapWOT.continuous_inner_apply h2 q.1 q.2
    exact isClosed_Iic.preimage h3.norm
  let : TopologicalSpace (H →L[ℂ] H) := σ
  exact isOpen_compl_iff.1 (hle _ hclosed_wot.isOpen_compl)

lemma isOpen_preimage_const_add {α : Type*} [AddGroup α] (σ : TopologicalSpace α)
    (hadd : @IsTopologicalAddGroup α σ _) (a : α) {U : Set α} (hU : @IsOpen α σ U) :
    @IsOpen α σ ((fun x => a + x) ⁻¹' U) := by
  let : TopologicalSpace α := σ
  have : IsTopologicalAddGroup α := hadd
  exact hU.preimage (continuous_const_add a)

lemma mem_nhds_of_add_left_mem_nhds_zero {α : Type*} [AddGroup α] (τ : TopologicalSpace α)
    (hadd : @IsTopologicalAddGroup α τ _) (a : α) {U : Set α}
    (hV : ((fun x => a + x) ⁻¹' U) ∈ @nhds α τ 0) :
    U ∈ @nhds α τ a := by
  let : TopologicalSpace α := τ
  have : IsTopologicalAddGroup α := hadd
  have hEq : U = (fun x => -a + x) ⁻¹' ((fun x => a + x) ⁻¹' U) := by
    ext x
    simp
  rw [hEq]
  exact (continuous_const_add (-a)).continuousAt.preimage_mem_nhds (by simpa using hV)

lemma wotNullTopology_le_of_admissible
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : TopologicalSpace (H →L[ℂ] H)) (hadm : IsAdmissible H σ) :
    wotNullTopology H ≤ σ := by
  classical
  intro U hU_open
  have hp := wotNullTopology_withSeminorms H
  let : TopologicalSpace (H →L[ℂ] H) := wotNullTopology H
  rw [isOpen_iff_mem_nhds]
  intro T₀ hT₀
  let V : Set (H →L[ℂ] H) := (fun S => T₀ + S) ⁻¹' U
  have hV_open : @IsOpen (H →L[ℂ] H) σ V :=
    isOpen_preimage_const_add σ hadm.2.2.1 T₀ hU_open
  have hV_zero : (0 : H →L[ℂ] H) ∈ V := by simpa [V] using hT₀
  suffices hV_nhds : V ∈ @nhds (H →L[ℂ] H) (wotNullTopology H) 0 from
    mem_nhds_of_add_left_mem_nhds_zero (wotNullTopology H) hp.topologicalAddGroup T₀ hV_nhds
  let W : Finset (H × H) → Set (H →L[ℂ] H) :=
    fun S => ⋂ q ∈ S, { T : H →L[ℂ] H | ‖⟪q.2, T q.1⟫_ℂ‖ ≤ 1 }
  have hW_closed : ∀ S : Finset (H × H), @IsClosed (H →L[ℂ] H) σ (W S) := by
    intro S
    let : TopologicalSpace (H →L[ℂ] H) := σ
    exact isClosed_biInter fun q _ => isClosed_inner_le_one_of_le_wot σ hadm.1 q
  let A : ℕ → Set (H × H) := fun n =>
    if n = 0 then Set.univ
    else { q : H × H | ‖q.1‖ ≤ 1 / Real.sqrt n ∧ ‖q.2‖ ≤ 1 / Real.sqrt n }
  have hstep : ∀ (n : ℕ) (S : Finset (H × H)),
      Metric.closedBall (0 : H →L[ℂ] H) (n : ℝ) ∩ W S ⊆ V →
      ∃ F : Finset (H × H), (↑F : Set (H × H)) ⊆ A n ∧
        Metric.closedBall (0 : H →L[ℂ] H) ((n + 1 : ℕ) : ℝ) ∩ W (S ∪ F) ⊆ V := by
    intro n S hsub
    let K : Set (H →L[ℂ] H) :=
      Metric.closedBall (0 : H →L[ℂ] H) ((n + 1 : ℕ) : ℝ) ∩ (Vᶜ ∩ W S)
    have hK_comp : @IsCompact (H →L[ℂ] H) σ K := by
      let : TopologicalSpace (H →L[ℂ] H) := σ
      exact (isCompact_closedBall_of_admissible H σ hadm (n + 1)).inter_right
        (hV_open.isClosed_compl.inter (hW_closed S))
    let C : H × H → Set (H →L[ℂ] H) := fun q => { T : H →L[ℂ] H | ‖⟪q.2, T q.1⟫_ℂ‖ ≤ 1 }
    have hC_closed : ∀ q : H × H, @IsClosed (H →L[ℂ] H) σ (C q) :=
      fun q => isClosed_inner_le_one_of_le_wot σ hadm.1 q
    have hEmpty : K ∩ ⋂ q ∈ A n, C q = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro T ⟨⟨hTball, hTV, hTW⟩, hTA⟩
      simp only [Set.mem_iInter] at hTA
      have hT_in_Bn : T ∈ Metric.closedBall (0 : H →L[ℂ] H) (n : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_cases hn0 : n = 0
        · subst hn0
          simp only [Nat.cast_zero, norm_le_zero_iff]
          ext x
          by_contra hx
          simp only [_root_.zero_apply] at hx
          have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hx
          let t : ℝ := 2 / ‖T x‖ ^ 2
          have hq := hTA ((t : ℂ) • x, T x) (by simp [A])
          have hnorm : ‖⟪T x, T ((t : ℂ) • x)⟫_ℂ‖ = 2 := by
            rw [T.map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
            simp only [norm_mul, norm_pow, Complex.coe_algebraMap, Complex.norm_real, norm_norm,
              Real.norm_of_nonneg (by positivity : 0 ≤ t)]
            dsimp [t]
            field_simp [hpos.ne']
          change ‖⟪T x, T ((t : ℂ) • x)⟫_ℂ‖ ≤ 1 at hq
          linarith
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          refine ContinuousLinearMap.opNorm_le_bound T hn_pos.le fun x => ?_
          by_cases hx : x = 0
          · simp [hx]
          by_cases hTx : T x = 0
          · simp [hTx]; positivity
          let x' : H := ((1 / Real.sqrt n / ‖x‖ : ℝ) : ℂ) • x
          let y' : H := ((1 / Real.sqrt n / ‖T x‖ : ℝ) : ℂ) • T x
          have hmem : (x', y') ∈ A n := by
            simp only [A, hn0, ↓reduceIte, Set.mem_ofPred_eq]
            constructor
            · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              field_simp [norm_ne_zero_iff.mpr hx]
              rfl
            · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              field_simp [norm_ne_zero_iff.mpr hTx]
              rfl
          have hq := hTA (x', y') hmem
          have hinner : ‖⟪y', T x'⟫_ℂ‖ =
              (1 / (n : ℝ)) * (‖T x‖ / ‖x‖) := by
            let rx : ℝ := 1 / Real.sqrt n / ‖x‖
            let ry : ℝ := 1 / Real.sqrt n / ‖T x‖
            have hx' : x' = (rx : ℂ) • x := rfl
            have hy' : y' = (ry : ℂ) • T x := rfl
            rw [hx', hy', T.map_smul, inner_smul_left, inner_smul_right,
              inner_self_eq_norm_sq_to_K]
            simp only [norm_mul, norm_pow, RCLike.norm_conj, Complex.coe_algebraMap,
              Complex.norm_real, norm_norm,
              Real.norm_of_nonneg (by positivity : 0 ≤ rx),
              Real.norm_of_nonneg (by positivity : 0 ≤ ry)]
            have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
            have hxpos : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
            have hTxpos : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr hTx
            dsimp [rx, ry]
            calc
              1 / Real.sqrt n / ‖T x‖ * (1 / Real.sqrt n / ‖x‖ * ‖T x‖ ^ 2)
                  = (1 / (Real.sqrt n * Real.sqrt n)) * (‖T x‖ / ‖x‖) := by
                field_simp [hxpos, hTxpos, (Real.sqrt_pos.mpr hn_pos).ne']
              _ = (1 / (n : ℝ)) * (‖T x‖ / ‖x‖) := by rw [hsq]
          change ‖⟪y', T x'⟫_ℂ‖ ≤ 1 at hq
          rw [hinner] at hq
          have hle : ‖T x‖ / ‖x‖ ≤ n := by
            have := mul_le_mul_of_nonneg_left hq hn_pos.le
            rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul, mul_one] at this
          exact (div_le_iff₀ (norm_pos_iff.mpr hx)).1 hle
      exact hTV (hsub ⟨hT_in_Bn, hTW⟩)
    have hEmpty' : (K ∩ ⋂ q : A n, C q.1) = ∅ := by
      simpa [Set.iInter_subtype] using hEmpty
    obtain ⟨u, hu_empty⟩ :=
      @IsCompact.elim_finite_subfamily_closed (H →L[ℂ] H) σ K (A n) hK_comp
        (fun q => C q.1) (fun q => hC_closed q.1) hEmpty'
    let F : Finset (H × H) := u.image Subtype.val
    have hFA : (↑F : Set (H × H)) ⊆ A n := by
      rintro q hq
      simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Subtype.exists] at hq
      rcases hq with ⟨q', hq'A, _, rfl⟩
      exact hq'A
    have hFempty : K ∩ ⋂ q ∈ F, C q = ∅ := by
      rw [← hu_empty]
      ext T
      simp only [Set.mem_inter_iff, Set.mem_iInter, F, Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨hTK, hTF⟩
        refine ⟨hTK, fun q hqu => hTF q.1 ⟨q.1, q.2, hqu, rfl⟩⟩
      · rintro ⟨hTK, hTu⟩
        refine ⟨hTK, fun q ⟨q', hq'A, hq'u, hqq'⟩ => ?_⟩
        subst hqq'
        exact hTu ⟨q', hq'A⟩ hq'u
    refine ⟨F, hFA, ?_⟩
    rintro T ⟨hTball, hTW⟩
    by_contra hTV
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq] at hTW
    have hTK : T ∈ K := by
      refine ⟨hTball, hTV, ?_⟩
      simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
      intro q hq
      exact hTW q (Finset.mem_union_left F hq)
    have hTF : T ∈ ⋂ q ∈ F, C q := by
      simp only [Set.mem_iInter, C, Set.mem_ofPred_eq]
      intro q hq
      exact hTW q (Finset.mem_union_right S hq)
    have : T ∈ K ∩ ⋂ q ∈ F, C q := ⟨hTK, hTF⟩
    rw [hFempty] at this
    exact this
  let State (n : ℕ) :=
    { S : Finset (H × H) // Metric.closedBall (0 : H →L[ℂ] H) (n : ℝ) ∩ W S ⊆ V }
  let state : (n : ℕ) → State n :=
    Nat.rec
      ⟨∅, fun T ⟨hT, _⟩ => by
        simp only [Nat.cast_zero, Metric.closedBall_zero, Set.mem_singleton_iff] at hT
        rwa [hT]⟩
      fun n prev =>
        ⟨prev.1 ∪ (hstep n prev.1 prev.2).choose,
          (hstep n prev.1 prev.2).choose_spec.2⟩
  let F : ℕ → Finset (H × H) := fun n => (hstep n (state n).1 (state n).2).choose
  have hFA : ∀ n, (↑(F n) : Set (H × H)) ⊆ A n :=
    fun n => (hstep n (state n).1 (state n).2).choose_spec.1
  have hstate_mem : ∀ n q, q ∈ (state n).1 → ∃ k < n, q ∈ F k := by
    intro n
    induction n with
    | zero => intro q hq; simp [state] at hq
    | succ n ih =>
      intro q hq
      change q ∈ (state n).1 ∪ F n at hq
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨k, hk, hqk⟩ := ih q hq
        exact ⟨k, Nat.lt_succ_of_lt hk, hqk⟩
      · exact ⟨n, Nat.lt_succ_self n, hq⟩
  let g : ℕ → H × H := fun m =>
    let nk := Nat.unpair m
    if h : nk.2 < (F nk.1).toList.length then (F nk.1).toList[nk.2] else (0, 0)
  have hg_tend : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ‖(g m).1‖ < ε ∧ ‖(g m).2‖ < ε := by
    intro ε hε
    let N : ℕ := Nat.ceil (1 / ε ^ 2) + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hsqrt_gt : 1 / Real.sqrt N < ε := by
      have h1 : 1 / ε ^ 2 < (N : ℝ) := by
        calc
          1 / ε ^ 2 ≤ (Nat.ceil (1 / ε ^ 2) : ℝ) := Nat.le_ceil _
          _ < (Nat.ceil (1 / ε ^ 2) : ℝ) + 1 := lt_add_one _
          _ = (N : ℝ) := by norm_cast
      have h2 : 1 / ε < Real.sqrt N := by
        have hsq : (1 / ε) ^ 2 < (Real.sqrt N) ^ 2 := by
          rw [Real.sq_sqrt hN_pos.le, one_div_pow]
          exact h1
        exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
      exact (div_lt_comm₀ hε (Real.sqrt_pos.mpr hN_pos)).1 h2
    let bad : Finset ℕ :=
      (Finset.range N).biUnion fun n =>
        (Finset.range (F n).toList.length).image fun k => Nat.pair n k
    let M : ℕ := if h : bad.Nonempty then bad.max' h + 1 else 0
    refine ⟨M, fun m hm => ?_⟩
    have hm_not : m ∉ bad := by
      intro hmem
      have hne : bad.Nonempty := ⟨m, hmem⟩
      have hle : m ≤ bad.max' hne := Finset.le_max' bad m hmem
      have hM_eq : M = bad.max' hne + 1 := dif_pos hne
      omega
    dsimp only [g]
    have hpair : Nat.pair (Nat.unpair m).1 (Nat.unpair m).2 = m := Nat.pair_unpair m
    by_cases hk : (Nat.unpair m).2 < (F (Nat.unpair m).1).toList.length
    · rw [dif_pos hk]
      have hn_ge : N ≤ (Nat.unpair m).1 := by
        by_contra hn_lt
        have hn_lt' : (Nat.unpair m).1 < N := lt_of_not_ge hn_lt
        apply hm_not
        rw [Finset.mem_biUnion]
        refine ⟨(Nat.unpair m).1, Finset.mem_range.2 hn_lt', Finset.mem_image.2 ?_⟩
        exact ⟨(Nat.unpair m).2, Finset.mem_range.2 hk, hpair⟩
      have hn_ne : (Nat.unpair m).1 ≠ 0 := by omega
      have hmem_F : (F (Nat.unpair m).1).toList[(Nat.unpair m).2] ∈ F (Nat.unpair m).1 :=
        Finset.mem_toList.1 (List.getElem_mem hk)
      have hmem_A := hFA (Nat.unpair m).1 hmem_F
      simp only [A, hn_ne, ↓reduceIte, Set.mem_ofPred_eq] at hmem_A
      have hle_sqrt : 1 / Real.sqrt (Nat.unpair m).1 ≤ 1 / Real.sqrt N :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN_pos)
          (Real.sqrt_le_sqrt (Nat.cast_le.2 hn_ge))
      exact ⟨hmem_A.1.trans_lt (hle_sqrt.trans_lt hsqrt_gt),
        hmem_A.2.trans_lt (hle_sqrt.trans_lt hsqrt_gt)⟩
    · rw [dif_neg hk]
      simp [hε]
  have htend1 : Filter.Tendsto (fun m => (g m).1) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := hg_tend ε hε
    exact ⟨M, fun m hm => by simpa [Real.dist_eq, dist_zero_right] using (hM m hm).1⟩
  have htend2 : Filter.Tendsto (fun m => (g m).2) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := hg_tend ε hε
    exact ⟨M, fun m hm => by simpa [Real.dist_eq, dist_zero_right] using (hM m hm).2⟩
  let p₀ : NullPair H := ⟨(fun m => (g m).1, fun m => (g m).2), htend1, htend2⟩
  rw [(wotNullTopology_withSeminorms H).mem_nhds_iff]
  refine ⟨{p₀}, 1, zero_lt_one, ?_⟩
  intro T hT
  simp only [Finset.sup_singleton, Seminorm.mem_ball_zero] at hT
  let n : ℕ := Nat.ceil ‖T‖ + 1
  have hTball : T ∈ Metric.closedBall (0 : H →L[ℂ] H) (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖T‖ ≤ (Nat.ceil ‖T‖ : ℝ) := Nat.le_ceil _
      _ ≤ (Nat.ceil ‖T‖ : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      _ = (n : ℝ) := by norm_cast
  have hTW : T ∈ W (state n).1 := by
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
    intro q hq
    obtain ⟨k, _, hqk⟩ := hstate_mem n q hq
    have hqlist : q ∈ (F k).toList := Finset.mem_toList.2 hqk
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hqlist
    let m : ℕ := Nat.pair k idx
    have hgm : g m = q := by
      dsimp only [g, m]
      rw [Nat.unpair_pair, dif_pos hidx_lt, hidx_eq]
    have hle : ‖⟪q.2, T q.1⟫_ℂ‖ ≤ wotNullFamily H p₀ T := by
      rw [← hgm]
      exact le_ciSup (wotNullSeminorm_bddAbove p₀ T) m
    exact hle.trans hT.le
  exact (state n).2 ⟨hTball, hTW⟩

end Maximality

section SeparationFromUltraweak

lemma exists_orthonormal_seq_of_not_finiteDimensional
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hnot : ¬ FiniteDimensional ℂ H) :
    ∃ e : ℕ → H, Orthonormal ℂ e := by
  let b := Module.Basis.ofVectorSpace ℂ H
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℂ H) := by
    rw [← not_finite_iff_infinite]
    intro hfin
    exact hnot b.finiteDimensional_of_finite
  let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℂ H)
  let v : ℕ → H := fun n => b (emb n)
  have hv : LinearIndependent ℂ v := b.linearIndependent.comp emb emb.injective
  exact ⟨InnerProductSpace.gramSchmidtNormed ℂ v,
    InnerProductSpace.gramSchmidtNormed_orthonormal hv⟩

lemma wotNullTopology_ne_ultraweak
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hnot : ¬ FiniteDimensional ℂ H) :
    wotNullTopology H ≠ ultraweakTopology H := by
  intro heq
  obtain ⟨e, he⟩ := exists_orthonormal_seq_of_not_finiteDimensional H hnot
  let x : ℕ → H := fun n => (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) • e n
  have hx_tend : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine hinv.congr fun n => ?_
    dsimp [x]
    rw [norm_smul, he.norm_eq_one n, mul_one, norm_inv]
    norm_cast
  let p₀ : NullPair H := ⟨(x, x), hx_tend, hx_tend⟩
  let U : Set (H →L[ℂ] H) := (wotNullFamily H p₀).ball 0 1
  have hU_nhds : U ∈ @nhds (H →L[ℂ] H) (wotNullTopology H) 0 := by
    let : TopologicalSpace (H →L[ℂ] H) := wotNullTopology H
    rw [(wotNullTopology_withSeminorms H).mem_nhds_iff]
    exact ⟨{p₀}, 1, zero_lt_one, by simp [U]⟩
  rw [heq] at hU_nhds
  change U ∈ @nhds (H →L[ℂ] H) (TopologicalSpace.induced (ultraweakLM H) Pi.topologicalSpace) 0 at hU_nhds
  rw [nhds_induced, Filter.mem_comap] at hU_nhds
  obtain ⟨t, ht_nhds, ht_sub⟩ := hU_nhds
  rw [show ultraweakLM H 0 = 0 from map_zero _, nhds_pi] at ht_nhds
  obtain ⟨⟨S, r⟩, ⟨⟨hS_fin, hr⟩, hr_sub⟩⟩ :=
    (Filter.hasBasis_pi fun _ => Metric.nhds_basis_ball).mem_iff.1 ht_nhds
  let : Fintype S := hS_fin.fintype
  let k : ℕ := Fintype.card S
  let P : Fin (k + 1) → (H →L[ℂ] H) := fun j =>
    (innerSL ℂ (e j)).smulRight (e j)
  let Φ : (Fin (k + 1) → ℂ) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun c p => ∑ j : Fin (k + 1), c j * ultraweakLM H (P j) p.1
      map_add' := fun c₁ c₂ => by
        ext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext p
        simp [mul_assoc, Finset.mul_sum] }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.1 hbot
    have hle := Φ.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hle
    change k + 1 ≤ k at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_exists : ∃ j₀ : Fin (k + 1), c j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc_ne (funext h)
  obtain ⟨j₀, hj₀⟩ := hc_exists
  let T₀ : H →L[ℂ] H := ∑ j : Fin (k + 1), c j • P j
  let α : ℂ := ((((j₀ : ℕ) : ℝ) + 1) ^ 2 / ‖c j₀‖ : ℝ)
  have hT_uw : ∀ p ∈ S, ultraweakLM H (α • T₀) p = 0 := by
    intro p hp
    rw [map_smul]
    have hT0p : ultraweakLM H T₀ p = 0 := by
      simp only [T₀, map_sum, map_smul]
      have := congr_fun (LinearMap.mem_ker.1 hc_mem) ⟨p, hp⟩
      simpa [Φ] using this
    simp [hT0p]
  have hT_in_t : ultraweakLM H (α • T₀) ∈ t := by
    refine hr_sub ?_
    intro p hp
    simpa [Metric.mem_ball, dist_zero_right, hT_uw p hp] using hr p hp
  have hT_in_U : α • T₀ ∈ U := ht_sub hT_in_t
  simp only [U, Seminorm.mem_ball_zero] at hT_in_U
  change (⨆ n, ‖⟪p₀.1.2 n, (α • T₀) (p₀.1.1 n)⟫_ℂ‖) < 1 at hT_in_U
  have hle_j0 : ‖⟪x (j₀ : ℕ), (α • T₀) (x (j₀ : ℕ))⟫_ℂ‖ < 1 :=
    (le_ciSup (wotNullSeminorm_bddAbove p₀ (α • T₀)) (j₀ : ℕ)).trans_lt hT_in_U
  have hT0_ej0 : T₀ (e j₀) = c j₀ • e j₀ := by
    simp only [T₀, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, P,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [Finset.sum_eq_single j₀]
    · simp [he.norm_eq_one (j₀ : ℕ)]
    · intro j _ hne
      have hne_val : (j : ℕ) ≠ (j₀ : ℕ) := Fin.val_ne_of_ne hne
      simp [he.inner_eq_zero hne_val]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have hinner_val : ‖⟪x (j₀ : ℕ), (α • T₀) (x (j₀ : ℕ))⟫_ℂ‖ = 1 := by
    let r₀ : ℝ := (((j₀ : ℕ) : ℝ) + 1)⁻¹
    have hxr : x (j₀ : ℕ) = (r₀ : ℂ) • e j₀ := rfl
    rw [hxr, _root_.smul_apply, T₀.map_smul, hT0_ej0,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, he.norm_eq_one (j₀ : ℕ)]
    have hc_pos : 0 < ‖c j₀‖ := norm_pos_iff.mpr hj₀
    have hj_pos : (0 : ℝ) < ((j₀ : ℕ) : ℝ) + 1 := by positivity
    simp only [norm_mul, RCLike.norm_conj]
    have hr0_norm : ‖(r₀ : ℂ)‖ = (((j₀ : ℕ) : ℝ) + 1)⁻¹ := by
      dsimp [r₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hα_norm : ‖α‖ = (((j₀ : ℕ) : ℝ) + 1) ^ 2 / ‖c j₀‖ := by
      dsimp [α]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hr0_norm, hα_norm]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, norm_one]
    field_simp [hc_pos.ne', hj_pos.ne']
  linarith

end SeparationFromUltraweak

end OMA.P_mo_442287

theorem OMA.solution : type_of% @OMA.S_mo_442287.main := by
  intro H _ _ _
  constructor
  · exact OMA.P_mo_442287.not_finiteDimensional_of_admissible H
  · intro hnot
    refine ⟨OMA.P_mo_442287.wotNullTopology H,
      OMA.P_mo_442287.wotNullTopology_isAdmissible H,
      OMA.P_mo_442287.wotNullTopology_ne_ultraweak H hnot, ?_⟩
    intro σ hadm hle
    exact le_antisymm hle (OMA.P_mo_442287.wotNullTopology_le_of_admissible H σ hadm)
