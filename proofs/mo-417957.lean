import OMAStatements.S_mo_417957
namespace OMA.Carleman
open OMA.S_mo_417957 MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

theorem generate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set (E → ℂ))
    (small : ∀ F ∈ S, ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ F = ⇑L)
    (norming : ∀ x : E, ∀ u : ℝ, (∀ F ∈ S, (F x).re < u) → ‖x‖ ≤ u) :
    {F : E → ℂ | ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ F = ⇑L} =
      closure (convexHull ℝ S) := by
  let j : WeakDual ℂ E →L[ℂ] (E → ℂ) :=
    { toFun := fun L x => L x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := continuous_pi fun x => WeakDual.eval_continuous x }
  apply Set.Subset.antisymm
  · rintro F ⟨L,hL,rfl⟩
    by_contra h
    obtain ⟨f,u,hf,hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (convex_convexHull ℝ S).closure isClosed_closure h
    obtain ⟨x,hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℂ E) (f.comp j)
    have he (A : E →L[ℂ] ℂ) : f ⇑A = A x :=
      congrArg (fun B : StrongDual ℂ (WeakDual ℂ E) => B (StrongDual.toWeakDual A)) hx.symm
    rw [he] at hu
    have hn := norming x u (by
      intro G hG
      obtain ⟨A,_,rfl⟩ := small G hG
      rw [← he]
      exact hf _ (subset_closure (subset_convexHull ℝ S hG)))
    exact (not_lt_of_ge ((Complex.re_le_norm _).trans ((L.le_opNorm x).trans
      ((mul_le_of_le_one_left (norm_nonneg x) hL).trans hn)))) hu
  · let B := Metric.closedBall (0 : StrongDual ℂ E) 1
    have eq : {F : E → ℂ | ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ F = ⇑L} =
        j '' (WeakDual.toStrongDual ⁻¹' B) := by
      ext F
      constructor
      · rintro ⟨L,hL,rfl⟩
        exact ⟨StrongDual.toWeakDual L, show L ∈ B by simpa [B] using hL, rfl⟩
      · rintro ⟨L,hL,rfl⟩
        exact ⟨WeakDual.toStrongDual L, by simpa [B] using hL, rfl⟩
    have hc : IsClosed {F : E → ℂ | ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧ F = ⇑L} := by
      rw [eq]
      exact ((WeakDual.isCompact_closedBall _ _).image j.continuous).isClosed
    apply closure_minimal _ hc
    apply convexHull_min (fun F hF => small F hF)
    rintro F ⟨A,hA,rfl⟩ G ⟨B',hB,rfl⟩ a b ha hb hab
    refine ⟨a • A + b • B', ?_, rfl⟩
    have hball := convex_closedBall (0 : StrongDual ℂ E) 1
    have hsum := hball (x := A) (y := B') (by simpa using hA) (by simpa using hB) ha hb hab
    simpa using hsum

variable {n : ℕ}

theorem bridge (k : D n → H n) (r : ℝ) (hr : 0 ≤ r) :
    Bound k r ↔ ∃ T : X n, Represents k T.val ∧ ‖T‖ ≤ r := by
  constructor
  · intro h
    choose y hy hb using h
    let A : H n →ₗ⋆[ℂ] H n :=
      { toFun := y
        map_add' := by
          intro g f
          apply Lp.ext
          refine (hy _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (y g) (y f)).symm)
          filter_upwards [hy g, hy f] with x hg hf
          simp [hg, hf, coord, inner_add_left]
        map_smul' := by
          intro c g
          apply Lp.ext
          refine (hy _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul (conj c) (y g)).symm)
          filter_upwards [hy g] with x hg
          simp [hg, coord, inner_smul_left] }
    have ha (g : H n) : ‖A g‖ ≤ r * ‖g‖ := by
      by_cases hg : g = 0
      · simp [hg]
      have hp := norm_pos_iff.mpr hg
      let c : ℂ := (‖g‖ : ℂ)⁻¹
      have hc : ‖c‖ = ‖g‖⁻¹ := by simp [c]
      have hi : ‖A (c • g)‖ ≤ r := hb _ (by rw [norm_smul, hc, inv_mul_cancel₀ hp.ne'])
      rw [map_smulₛₗ, norm_smul, RingHomIsometric.norm_map, hc, inv_mul_eq_div] at hi
      exact (div_le_iff₀ hp).mp hi
    let T := A.mkContinuous r ha
    exact ⟨⟨T,k,hy⟩, hy, T.opNorm_le_bound hr ha⟩
  · rintro ⟨T, hT, ht⟩ g
    refine ⟨T.val g, hT g, fun hg => ?_⟩
    exact (T.val.le_opNorm g).trans (by rw [hg, mul_one]; exact ht)

theorem faithful (k l : D n → H n) (T U : X n) (ht : Represents k T.val)
    (hu : Represents l U.val) : T = U ↔ k =ᵐ[volume] l := by
  constructor
  · rintro rfl
    let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
    obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense (H n)
    have ha : ∀ᵐ x ∂volume, ∀ g ∈ s, ⟪g,k x⟫_ℂ = ⟪g,l x⟫_ℂ :=
      (ae_ball_iff hs).mpr fun g _ => (ht g).symm.trans (hu g)
    filter_upwards [ha] with x hx
    apply ext_inner_left ℂ
    exact fun g => congrFun (Continuous.ext_on hd
      (continuous_id.inner (𝕜 := ℂ) (continuous_const (y := k x)))
      (continuous_id.inner (𝕜 := ℂ) (continuous_const (y := l x))) hx) g
  · intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    refine (ht g).trans (EventuallyEq.trans ?_ (hu g).symm)
    filter_upwards [h] with x hx
    simp [coord, hx]


theorem describe (n : ℕ) :
    dualBall (X n) = closure (convexHull ℝ (tests n)) := by
  apply generate
  · rintro F ⟨g,f,hg,hf,rfl⟩
    let A : X n →ₗ[ℂ] ℂ :=
      { toFun := fun T => ⟪f,T.val g⟫_ℂ
        map_add' := fun T U => inner_add_right _ _ _
        map_smul' := fun c T => inner_smul_right _ _ _ }
    have h (T : X n) : ‖A T‖ ≤ 1 * ‖T‖ := by
      rw [one_mul]
      exact (norm_inner_le_norm f (T.val g)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hf).trans
          ((T.val.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)))
    exact ⟨A.mkContinuous 1 h, ContinuousLinearMap.opNorm_le_bound _ zero_le_one h, rfl⟩
  · intro T u hu
    have b (g : H n) (hg : ‖g‖ ≤ 1) : ‖T.val g‖ ≤ u := by
      obtain ⟨L,hL,he⟩ := exists_dual_vector'' ℂ (T.val g)
      obtain ⟨f,rfl⟩ := (InnerProductSpace.toDual ℂ (H n)).surjective L
      rw [LinearIsometryEquiv.norm_map] at hL
      have ht := hu _ ⟨g,f,hg,hL,rfl⟩
      change ⟪f,T.val g⟫_ℂ = (‖T.val g‖ : ℂ) at he
      rw [he, Complex.ofReal_re] at ht
      exact ht.le
    have hp := (norm_nonneg _).trans (b 0 (by simp))
    exact ContinuousLinearMap.opNorm_le_of_unit_norm (f := T.val) hp fun g hg => b g hg.le

end OMA.Carleman
open OMA.Carleman

theorem OMA.solution : type_of% @OMA.S_mo_417957.main := by
  intro n
  exact ⟨bridge, faithful, describe n⟩

