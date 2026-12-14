import OMAStatements.S_mo_417957

-- Credit: @bigdegenenergy

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate BigOperators Topology

namespace OMA.R_mo_417957_R1
open OMA.S_mo_417957 (D H Op coord Represents Bound X tests dualBall)

/-- Scalar representatives assemble into an algebraic conjugate-linear map. -/
def H1 : Prop :=
  ∀ (n : ℕ) (k : D n → H n),
    (∀ g : H n, ∃ y : H n, ⇑y =ᵐ[volume] coord k g) →
    ∃ A : H n →ₛₗ[starRingEnd ℂ] H n, ∀ g, ⇑(A g) =ᵐ[volume] coord k g

/-- Scalar coordinates determine the kernel up to a single null set. -/
def H2 : Prop :=
  ∀ (n : ℕ) (k l : D n → H n),
    (∀ g : H n, coord k g =ᵐ[volume] coord l g) → k =ᵐ[volume] l

/-- Real parts of two-vector tests recover the operator norm. -/
def H3 : Prop :=
  ∀ (n : ℕ) (T : X n) (c : ℝ),
    (∀ F ∈ tests n, (F T).re ≤ c) → ‖T‖ ≤ c

/-- Closed convex sets in a product are separated by finitely many coordinates. -/
def H4 : Prop :=
  ∀ (ι : Type) (C : Set (ι → ℂ)) (F : ι → ℂ),
    Convex ℝ C → IsClosed C → F ∉ C →
    ∃ (s : Finset ι) (a : ι → ℂ) (u : ℝ),
      (∀ G ∈ C, (∑ i ∈ s, a i * G i).re < u) ∧ u < (∑ i ∈ s, a i * F i).re

lemma assemble_coordinates : H1 := by
  classical
  intro n k h
  choose A hA using h
  refine ⟨{ toFun := A, map_add' := ?_, map_smul' := ?_ }, hA⟩
  · intro g f
    apply Lp.ext
    refine (hA (g + f)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (A g) (A f)).symm)
    filter_upwards [hA g, hA f] with x hx hy
    change coord k (g + f) x = A g x + A f x
    rw [hx, hy]
    exact inner_add_left _ _ _
  · intro c g
    apply Lp.ext
    refine (hA (c • g)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul (starRingEnd ℂ c) (A g)).symm
    filter_upwards [hA g] with x hx
    change coord k (c • g) x = starRingEnd ℂ c * A g x
    rw [hx]
    exact inner_smul_left _ _ _

lemma coordinates_separate : H2 := by
  intro n k l h
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hh := ae_all_iff.mpr (fun j : ℕ => h (TopologicalSpace.denseSeq (H n) j))
  filter_upwards [hh] with x hx
  exact DenseRange.eq_of_inner_right (𝕜 := ℂ) (E := H n)
    (TopologicalSpace.denseRange_denseSeq (α := H n)) hx

set_option maxHeartbeats 1000000 in
lemma tests_are_norming : H3 := by
  intro n T c h
  have hc : 0 ≤ c := by
    simpa using h (fun U : X n => ⟪(0 : H n), U.val 0⟫_ℂ)
      ⟨0, 0, by simp, by simp, rfl⟩
  change ‖T.val‖ ≤ c
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro g hg
  let y := T.val g
  change ‖y‖ ≤ c
  by_cases hy : y = 0
  · simpa [hy] using hc
  · let f : H n := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hf : ‖f‖ = 1 := by
      change ‖((‖y‖⁻¹ : ℝ) : ℂ) • y‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    have hfy : ⟪f, y⟫_ℂ = (‖y‖ : ℂ) := by
      have hn : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
      change ⟪((‖y‖⁻¹ : ℝ) : ℂ) • y, y⟫_ℂ = (‖y‖ : ℂ)
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, Complex.ofReal_inv]
      field_simp
      rfl
    have hb := h (fun U => ⟪f, U.val g⟫_ℂ) ⟨g, f, hg.le, hf.le, rfl⟩
    change (⟪f, y⟫_ℂ).re ≤ c at hb
    simpa [hfy] using hb

private lemma finite_coordinates {ι : Type} (L : (ι → ℂ) →L[ℂ] ℂ) :
    ∃ (s : Finset ι) (a : ι → ℂ), ∀ F, L F = ∑ i ∈ s, a i * F i := by
  classical
  have hn : L ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ι → ℂ) :=
    L.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  rw [nhds_pi, Filter.mem_pi'] at hn
  obtain ⟨s, V, hV, hsub⟩ := hn
  have hz (G : ι → ℂ) (hG : ∀ i ∈ s, G i = 0) : L G = 0 := by
    by_contra hne
    let B := (L G)⁻¹ • G
    have hB : B ∈ Set.pi (↑s : Set ι) V := by
      intro i hi
      have hi' : i ∈ s := hi
      simpa [B, hG i hi'] using mem_of_mem_nhds (hV i)
    have hsmall : L B ∈ Metric.ball (0 : ℂ) 1 := hsub hB
    have heq : L B = 1 := by simp [B, hne]
    simp [heq] at hsmall
  refine ⟨s, fun i => L (Pi.single i 1), ?_⟩
  intro F
  let G : ι → ℂ := ∑ i ∈ s, F i • Pi.single i (1 : ℂ)
  have hG (j : ι) (hj : j ∈ s) : G j = F j := by
    simp [G, Finset.sum_apply, Pi.single_apply, mul_ite, hj]
  have hzero := hz (F - G) (fun i hi => by simp [hG i hi])
  rw [map_sub, sub_eq_zero] at hzero
  rw [hzero]
  simp [G, map_sum, mul_comm]

lemma separate_by_coordinates : H4 := by
  intro ι C F hcv hcl hF
  obtain ⟨L, u, hL, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hcv hcl hF
  obtain ⟨s, a, ha⟩ := finite_coordinates L
  refine ⟨s, a, u, ?_, ?_⟩
  · intro G hG
    rw [← ha]
    exact hL G hG
  · rw [← ha]
    exact hu

private lemma bound_iff_operator (h : H1) (n : ℕ) (k : D n → H n) (r : ℝ) (hr : 0 ≤ r) :
    Bound k r ↔ ∃ T : X n, Represents k T.val ∧ ‖T‖ ≤ r := by
  constructor
  · intro hk
    obtain ⟨A, hA⟩ := h n k (fun g => (hk g).imp (fun _ hy => hy.1))
    have hu (g : H n) (hg : ‖g‖ = 1) : ‖A g‖ ≤ r := by
      obtain ⟨y, hy, hyr⟩ := hk g
      have he : A g = y := Lp.ext ((hA g).trans hy.symm)
      rw [he]
      exact hyr hg
    have hb (g : H n) : ‖A g‖ ≤ r * ‖g‖ := by
      by_cases hg : g = 0
      · simp [hg]
      have hp : 0 < ‖g‖ := norm_pos_iff.mpr hg
      have hv := hu (((‖g‖⁻¹ : ℝ) : ℂ) • g) (by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
      rw [map_smulₛₗ, show starRingEnd ℂ (((‖g‖⁻¹ : ℝ) : ℂ)) = ((‖g‖⁻¹ : ℝ) : ℂ) from
          Complex.conj_ofReal _, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul] at hv
      exact (div_le_iff₀ hp).mp hv
    let T : Op n := A.mkContinuous r hb
    exact ⟨⟨T, k, hA⟩, hA, T.opNorm_le_bound hr hb⟩
  · rintro ⟨T, hT, hrT⟩ g
    exact ⟨T.val g, hT g, fun hg => (T.val.unit_le_opNorm g hg.le).trans hrT⟩

private lemma representation_eq (h : H2) (n : ℕ) (k l : D n → H n)
    (T U : X n) (hT : Represents k T.val) (hU : Represents l U.val) :
    T = U ↔ k =ᵐ[volume] l := by
  constructor
  · rintro rfl
    exact h n k l (fun g => (hT g).symm.trans (hU g))
  · intro he
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    have ha : coord k g =ᵐ[volume] coord l g := he.mono fun x hx => by simp [coord, hx]
    exact (hT g).trans (ha.trans (hU g).symm)

private lemma dualBall_convex_closed (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Convex ℝ (dualBall E) ∧ IsClosed (dualBall E) := by
  let C : Set (E → ℂ) :=
    {F | (∀ x y, F (x + y) = F x + F y) ∧ (∀ (c : ℂ) x, F (c • x) = c • F x) ∧
      ∀ x, ‖F x‖ ≤ ‖x‖}
  have heq : dualBall E = C := by
    ext F
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact ⟨L.map_add, L.map_smul, fun x => L.le_of_opNorm_le hL x |>.trans_eq (one_mul _)⟩
    · rintro ⟨ha, hs, hn⟩
      let A : E →ₗ[ℂ] ℂ := ⟨⟨F, ha⟩, hs⟩
      have hb : ∀ x, ‖A x‖ ≤ 1 * ‖x‖ := by simpa [A] using hn
      let L := A.mkContinuous 1 hb
      exact ⟨L, L.opNorm_le_bound zero_le_one hb, rfl⟩
  rw [heq]
  constructor
  · intro F hF G hG a b ha hb hab
    obtain ⟨hFa, hFs, hFn⟩ := hF
    obtain ⟨hGa, hGs, hGn⟩ := hG
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      change a • F (x + y) + b • G (x + y) =
        (a • F x + b • G x) + (a • F y + b • G y)
      simp only [hFa, hGa, smul_add]
      abel
    · intro c x
      change a • F (c • x) + b • G (c • x) = c • (a • F x + b • G x)
      rw [hFs, hGs, smul_add, smul_comm a c, smul_comm b c]
    · intro x
      change ‖a • F x + b • G x‖ ≤ ‖x‖
      calc
        _ ≤ ‖a • F x‖ + ‖b • G x‖ := norm_add_le _ _
        _ ≤ a * ‖x‖ + b * ‖x‖ := by
          rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
          gcongr
          · exact hFn x
          · exact hGn x
        _ = ‖x‖ := by rw [← add_mul, hab, one_mul]
  · have hC : C =
        (⋂ x : E, ⋂ y : E, {F : E → ℂ | F (x + y) = F x + F y}) ∩
        (⋂ c : ℂ, ⋂ x : E, {F : E → ℂ | F (c • x) = c • F x}) ∩
        (⋂ x : E, {F : E → ℂ | ‖F x‖ ≤ ‖x‖}) := by
      ext F
      simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [hC]
    refine ((isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
      (isClosed_iInter fun c => isClosed_iInter fun x => ?_)).inter
      (isClosed_iInter fun x => ?_)
    · rename_i x y
      exact isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
    · rename_i c x
      exact isClosed_eq (continuous_apply (c • x)) ((continuous_apply x).const_smul c)
    · exact isClosed_le ((continuous_apply _).norm) continuous_const

private lemma inner_eval_mem_dualBall {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ (E →L⋆[ℂ] E)) (g f : E) (hg : ‖g‖ ≤ 1) (hf : ‖f‖ ≤ 1) :
    (fun T : S => ⟪f, T.val g⟫_ℂ) ∈ dualBall S := by
  let L : S →L[ℂ] ℂ := (innerSL ℂ f).comp
    ((ContinuousLinearMap.apply' E (starRingEnd ℂ) g).comp S.subtypeL)
  have hL (T : S) : L T = ⟪f, T.val g⟫_ℂ := rfl
  refine ⟨L, ?_, funext fun T => (hL T).symm⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  rw [hL]
  change ‖⟪f, T.val g⟫_ℂ‖ ≤ 1 * ‖T.val‖
  exact (norm_inner_le_norm (𝕜 := ℂ) f (T.val g)).trans
    (mul_le_mul hf (T.val.unit_le_opNorm g hg) (norm_nonneg _) zero_le_one)

private lemma test_mem_dualBall (n : ℕ) : tests n ⊆ dualBall (X n) := by
  rintro F ⟨g, f, hg, hf, rfl⟩
  exact inner_eval_mem_dualBall (X n) g f hg hf

private lemma dualBall_description (h3 : H3) (h4 : H4) (n : ℕ) :
    dualBall (X n) = closure (convexHull ℝ (tests n)) := by
  classical
  apply Set.Subset.antisymm
  · rintro F ⟨L, hL, rfl⟩
    by_contra hF
    let C := closure (convexHull ℝ (tests n))
    obtain ⟨s, a, u, hs, hu⟩ := h4 (X n) C (⇑L) (convex_convexHull ℝ _).closure
      isClosed_closure hF
    let T : X n := ∑ i ∈ s, a i • i
    have hT : ‖T‖ ≤ u := by
      apply h3 n T u
      intro G hG
      obtain ⟨M, _, rfl⟩ := test_mem_dualBall n hG
      have hb := hs (⇑M) (subset_closure (subset_convexHull ℝ _ hG))
      apply le_of_lt
      simpa [T, map_sum, smul_eq_mul] using hb
    have huu : u < (L T).re := by simpa [T, map_sum, smul_eq_mul] using hu
    have hLT : (L T).re ≤ ‖T‖ := (Complex.re_le_norm _).trans (by
      simpa using L.le_of_opNorm_le hL T)
    exact (not_lt_of_ge (hLT.trans hT)) huu
  · obtain ⟨hc, hcl⟩ := dualBall_convex_closed (X n)
    exact closure_minimal (convexHull_min (test_mem_dualBall n) hc) hcl

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_417957.main := by
  intro h1 h2 h3 h4 n
  exact ⟨bound_iff_operator h1 n, representation_eq h2 n, dualBall_description h3 h4 n⟩

end OMA.R_mo_417957_R1
