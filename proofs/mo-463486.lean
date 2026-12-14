import OMAStatements.S_mo_463486

/-
Crux. For every nonunital complex C-star algebra A, complex Hilbert space H,
surjective complex-linear isometry j : HilbertSum H ≃ₗᵢ[ℂ] H, admissible strong-star
continuous field F, representations π and ρ on H, unit vector e of H, functions
χ : A → ℂ and x : I → H, nontrivial filter l on any type I, and scalar μ,
suppose every x i is a unit vector and χ (star a) = star (χ a),
ρ a e = χ a • e for every a in A,
π a (x i) - χ a • x i tends to zero along l for every a, and
F π (x i) - μ • x i tends to zero along l. Then ⟪e, F ρ e⟫ = μ.
The reflection in the difference of the two orthogonal unit vectors in the
direct sum exchanges them. Its conjugation tends pointwise in operator norm to
the original direct sum, using the approximate eigenvector property at a and star a.
-/

namespace OMA.S_mo_463486

open scoped InnerProductSpace CStarAlgebra ComplexOrder
open Filter Topology WeakDual InnerProductSpace
open ContinuousLinearMap

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem conjugate_apply' (U : unitary (Operator H)) (π : Rep A H) (a : A) :
    conjugate U π a = (U : Operator H) * π a * star (U : Operator H) := by
  exact Unitary.conjStarAlgAut_apply (S := ℂ) U (π a)

private theorem repTendsto {I : Type w} {l : Filter I} {p : I → Rep A H} {π : Rep A H}
    (h : ∀ a : A, Tendsto (fun i => p i a) l (𝓝 (π a))) :
    Tendsto p l (@nhds _ (repTopology A H) π) := by
  simp only [repTopology, nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]
  intro a
  intro ξ
  exact ((continuous_eval_const ξ).tendsto _ |>.comp (h a)).prodMk_nhds
    (((continuous_eval_const ξ).comp continuous_star).tendsto _ |>.comp (h a))

private theorem strongEval (ξ : H) :
    @Continuous (Operator H) H (strongStarTopology H) _ (fun T => T ξ) := by
  letI : TopologicalSpace (Operator H) := strongStarTopology H
  have hc : @Continuous (Operator H) (H → H × H) (strongStarTopology H) _
      (fun T ξ => (T ξ, (star T) ξ)) := continuous_induced_dom
  exact (continuous_apply ξ).fst.comp hc

private noncomputable def firstIn (j : HilbertSum H ≃ₗᵢ[ℂ] H) (x : H) : H :=
  j (WithLp.toLp 2 (x, 0))

private noncomputable def secondIn (j : HilbertSum H ≃ₗᵢ[ℂ] H) (x : H) : H :=
  j (WithLp.toLp 2 (0, x))

private theorem first_inner (j : HilbertSum H ≃ₗᵢ[ℂ] H) (x y : H) :
    ⟪firstIn j x, firstIn j y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp [firstIn, WithLp.prod_inner_apply]

private theorem second_inner (j : HilbertSum H ≃ₗᵢ[ℂ] H) (x y : H) :
    ⟪secondIn j x, secondIn j y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp [secondIn, WithLp.prod_inner_apply]

private theorem first_second_inner (j : HilbertSum H ≃ₗᵢ[ℂ] H) (x y : H) :
    ⟪firstIn j x, secondIn j y⟫_ℂ = 0 := by
  simp [firstIn, secondIn, WithLp.prod_inner_apply]

private theorem direct_first (j : HilbertSum H ≃ₗᵢ[ℂ] H) (S T : Operator H) (x : H) :
    directSumOperator j S T (firstIn j x) = firstIn j (S x) := by
  simp [directSumOperator, firstIn, blockOperator]

private theorem direct_second (j : HilbertSum H ≃ₗᵢ[ℂ] H) (S T : Operator H) (x : H) :
    directSumOperator j S T (secondIn j x) = secondIn j (T x) := by
  simp [directSumOperator, secondIn, blockOperator]

private theorem rank_swap_sq (w : H) (hw : ⟪w, w⟫_ℂ = 2) :
    (1 - rankOne ℂ w w : Operator H) * (1 - rankOne ℂ w w) = 1 := by
  have h : rankOne ℂ w w * rankOne ℂ w w = (2 : ℂ) • rankOne ℂ w w := by
    rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne, hw]
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, h, two_smul]
  abel

private noncomputable def reflection (w : H) (hw : ⟪w, w⟫_ℂ = 2) :
    unitary (Operator H) :=
  ⟨1 - rankOne ℂ w w, by
    have hs : star (1 - rankOne ℂ w w : Operator H) = 1 - rankOne ℂ w w := by
      simp [ContinuousLinearMap.star_eq_adjoint]
    exact ⟨by rw [hs, rank_swap_sq w hw], by rw [hs, rank_swap_sq w hw]⟩⟩


private theorem first_difference (j : HilbertSum H ≃ₗᵢ[ℂ] H) (x y : H) (c : ℂ) :
    firstIn j x - c • firstIn j y = firstIn j (x - c • y) := by
  simp only [firstIn, ← map_smul, ← map_sub]
  congr 1
  apply WithLp.ofLp_injective 2
  simp

private theorem first_norm (j : HilbertSum H ≃ₗᵢ[ℂ] H) (x : H) :
    ‖firstIn j x‖ = ‖x‖ := by
  simp [firstIn]

private theorem second_eigen (j : HilbertSum H ≃ₗᵢ[ℂ] H) (x : H) (c : ℂ) :
    secondIn j (c • x) = c • secondIn j x := by
  simp only [secondIn, ← map_smul]
  congr 1
  apply WithLp.ofLp_injective 2
  simp

private theorem star_reflection (w : H) (hw : ⟪w, w⟫_ℂ = 2) :
    star (reflection w hw : Operator H) = reflection w hw := by
  change star (1 - rankOne ℂ w w : Operator H) = 1 - rankOne ℂ w w
  simp [ContinuousLinearMap.star_eq_adjoint]

private theorem reflection_bound (T : Operator H) (c : ℂ) (w : H)
    (hw : ⟪w, w⟫_ℂ = 2) :
    let U := reflection w hw
    ‖(U : Operator H) * T * star (U : Operator H) - T‖ ≤
      ‖T w - c • w‖ * ‖w‖ + ‖w‖ * ‖(star T) w - star c • w‖ := by
  dsimp only
  let U := reflection w hw
  let R : Operator H := U
  let S := T - c • (1 : Operator H)
  let P := rankOne ℂ w w
  have hr : R = 1 - P := rfl
  have hs : star R = R := star_reflection w hw
  have hrr : R * R = 1 := rank_swap_sq w hw
  have halg : R * T * star R - T = (S * P - P * S) * R := by
    rw [hs, ← show (R * T - T * R) * R = R * T * R - T by
      rw [sub_mul, mul_assoc T, hrr, mul_one]]
    congr 1
    simp only [S, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    rw [hr]
    noncomm_ring
  rw [halg]
  change ‖(S * P - P * S) * (U : Operator H)‖ ≤ _
  rw [CStarRing.norm_mul_coe_unitary _ U]
  have h₁ : S * P = rankOne ℂ (T w - c • w) w := by
    rw [ContinuousLinearMap.mul_def, comp_rankOne]
    rfl
  have h₂ : P * S = rankOne ℂ w ((star T) w - star c • w) := by
    rw [ContinuousLinearMap.mul_def, rankOne_comp]
    congr 1
    change star S w = _
    simp [S]
  exact (norm_sub_le _ _).trans_eq (by rw [h₁, h₂, norm_rankOne, norm_rankOne])

private theorem character_pinning (j : HilbertSum H ≃ₗᵢ[ℂ] H)
    (F : Rep A H → Operator H) (hF : Admissible j F)
    (hc : @Continuous _ _ (repTopology A H) (strongStarTopology H) F)
    (π ρ : Rep A H) (e : H) (he : ‖e‖ = 1)
    (χ : A → ℂ) {I : Type w} (l : Filter I) [l.NeBot] (x : I → H)
    (hx : ∀ i, ‖x i‖ = 1) (hρ : ∀ a, ρ a e = χ a • e)
    (hπ : ∀ a, Tendsto (fun i => π a (x i) - χ a • x i) l (𝓝 0))
    (hχ : ∀ a, χ (star a) = star (χ a))
    (μ : ℂ) (hμ : Tendsto (fun i => F π (x i) - μ • x i) l (𝓝 0)) :
    ⟪e, F ρ e⟫_ℂ = μ := by
  let p := directSum j π ρ
  let y := secondIn j e
  let z := fun i => firstIn j (x i)
  let w := fun i => z i - y
  have hzz (i) : ⟪z i, z i⟫_ℂ = 1 := by
    exact (first_inner j _ _).trans (inner_self_eq_one_of_norm_eq_one (hx i))
  have hyy : ⟪y, y⟫_ℂ = 1 :=
    (second_inner j _ _).trans (inner_self_eq_one_of_norm_eq_one he)
  have hzy (i) : ⟪z i, y⟫_ℂ = 0 := first_second_inner j _ _
  have hyz (i) : ⟪y, z i⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hzy, map_zero]
  have hw (i) : ⟪w i, w i⟫_ℂ = 2 := by
    simp only [w, inner_sub_left, inner_sub_right, hzz, hyy, hzy, hyz]
    norm_num
  let U := fun i => reflection (w i) (hw i)
  have hy : ‖y‖ = 1 := by simpa [y, secondIn] using he
  have hUy (i) : (U i : Operator H) y = z i := by
    change (1 - rankOne ℂ (w i) (w i) : Operator H) y = _
    rw [sub_apply, one_apply_eq_self, rankOne_apply, show ⟪w i, y⟫_ℂ = -1 by
      simp only [w, inner_sub_left, hzy, hyy, zero_sub], neg_one_smul, sub_neg_eq_add]
    dsimp only [w]
    abel
  have hUs (i) : star (U i : Operator H) = U i := star_reflection _ _
  have hnw (i) : ‖w i‖ ≤ 2 := by
    have hz : ‖z i‖ = 1 := (first_norm j _).trans (hx i)
    simpa [w, hz, hy, one_add_one_eq_two] using norm_sub_le (z i) y
  have herr (a : A) (i : I) :
      ‖p a (w i) - χ a • w i‖ = ‖π a (x i) - χ a • x i‖ := by
    have hp : p a = directSumOperator j (π a) (ρ a) := rfl
    have h₁ : p a (z i) = firstIn j (π a (x i)) := by rw [hp]; exact direct_first j _ _ _
    have h₂ : p a y = χ a • y := by
      rw [hp]
      exact (direct_second j _ _ _).trans ((congrArg (secondIn j) (hρ a)).trans
        (second_eigen j _ _))
    simp only [w, map_sub, smul_sub, h₁, h₂, sub_sub_sub_cancel_right]
    rw [first_difference, first_norm]
  have hpconv : Tendsto (fun i => conjugate (U i) p) l (@nhds _ (repTopology A H) p) := by
    apply repTendsto
    intro a
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm, conjugate_apply']
    have ha := (continuous_norm.tendsto _).comp (hπ a)
    have has := (continuous_norm.tendsto _).comp (hπ (star a))
    simp only [Function.comp_apply, norm_zero] at ha has
    have ht := (ha.mul_const (2 : ℝ)).add (has.const_mul (2 : ℝ))
    simp only [zero_mul, mul_zero, add_zero] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
    refine (reflection_bound (p a) (χ a) (w i) (hw i)).trans ?_
    rw [← map_star, ← hχ, herr, herr]
    exact add_le_add (mul_le_mul_of_nonneg_left (hnw i) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hnw i) (norm_nonneg _))
  have hconv : Tendsto (fun i => F (conjugate (U i) p) y) l (𝓝 (F p y)) := by
    letI : TopologicalSpace (Rep A H) := repTopology A H
    letI : TopologicalSpace (Operator H) := strongStarTopology H
    exact ((strongEval y).tendsto (F p)).comp (hc.tendsto p |>.comp hpconv)
  have hinner := tendsto_const_nhds.inner hconv (𝕜 := ℂ) (x := y)
  have hswap (i : I) : ⟪y, F (conjugate (U i) p) y⟫_ℂ =
      ⟪x i, F π (x i)⟫_ℂ := by
    rw [hF.1, mul_apply_eq_comp, mul_apply_eq_comp, hUs, hUy]
    have ha := ContinuousLinearMap.adjoint_inner_right (U i : Operator H) y (F p (z i))
    rw [← ContinuousLinearMap.star_eq_adjoint, hUs, hUy] at ha
    rw [ha, hF.2.1, direct_first, first_inner]
  have hlim : Tendsto (fun i => ⟪x i, F π (x i)⟫_ℂ) l (𝓝 μ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ht := (continuous_norm.tendsto _).comp hμ
    simp only [Function.comp_apply, norm_zero] at ht
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
    rw [dist_eq_norm, ← show ⟪x i, μ • x i⟫_ℂ = μ by
      rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one (hx i), mul_one], ← inner_sub_right]
    simpa [hx i] using norm_inner_le_norm (𝕜 := ℂ) (x i) (F π (x i) - μ • x i)
  have heq := tendsto_nhds_unique (hinner.congr hswap) hlim
  rw [hF.2.1, direct_second, second_inner] at heq
  exact heq

private theorem finite_approxEigenvectors {B : Type*}
    [CommCStarAlgebra B] (ι : B →⋆ₐ[ℂ] Operator H) (hι : Function.Injective ι) (φ : characterSpace ℂ B) (s : Finset B) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : H, ‖x‖ = 1 ∧ ∀ b ∈ s, ‖(ι b) x - φ b • x‖ < ε := by
  classical
  let G := gelfandStarTransform B
  let W : Set (characterSpace ℂ B) := ⋂ b ∈ s, {ψ | ‖ψ b - φ b‖ < ε / 2}
  have ho : IsOpen W := by
    refine isOpen_biInter_finset fun b _ => isOpen_lt ?_ continuous_const
    exact ((gelfandTransform ℂ B b).continuous.sub continuous_const).norm
  have hφ : φ ∈ W := by
    simp [W, show 0 < ε / 2 by positivity]
  obtain ⟨g, hg₀, hg₁, _⟩ := exists_continuous_zero_one_of_isClosed
    ho.isClosed_compl (isClosed_singleton (x := φ))
    (Set.disjoint_left.mpr fun ψ hψ hc => hψ ((Set.mem_singleton_iff.mp hc).symm ▸ hφ))
  let f : C(characterSpace ℂ B, ℂ) := ⟨fun ψ => (g ψ : ℂ),
    Complex.continuous_ofReal.comp g.continuous⟩
  let q := G.symm f
  have hq : G q = f := G.apply_symm_apply f
  have hq0 : (ι q) ≠ 0 := by
    intro h
    have hq' : q = 0 := hι (h.trans (map_zero ι).symm)
    have h₁ : (G q) φ = 1 := by
      rw [hq]
      change (g φ : ℂ) = 1
      have he : g φ = 1 := hg₁ (Set.mem_singleton φ)
      rw [he, Complex.ofReal_one]
    simp [hq'] at h₁
  have hqpos : 0 < ‖(ι q)‖ := norm_pos_iff.mpr hq0
  have hhalf : ‖(ι q)‖₊ / 2 < ‖(ι q)‖₊ := by
    exact_mod_cast (show ‖(ι q)‖ / 2 < ‖(ι q)‖ by linarith)
  obtain ⟨v, hvn, hv⟩ := (ι q).exists_nnnorm_eq_one_lt_apply_of_lt_opNNNorm hhalf
  have hv' : ‖(ι q)‖ / 2 < ‖(ι q) v‖ := by exact_mod_cast hv
  have hvnorm : ‖v‖ = 1 := by
    change (‖v‖₊ : ℝ) = 1
    rw [hvn, NNReal.coe_one]
  have hvpos : 0 < ‖(ι q) v‖ := by linarith
  have hv0 : (ι q) v ≠ 0 := norm_pos_iff.mp hvpos
  let r : ℂ := (↑‖(ι q) v‖)⁻¹
  refine ⟨r • (ι q) v, norm_smul_inv_norm hv0, fun b hb => ?_⟩
  let d : B := b - φ b • 1
  have hdn : ‖d * q‖ ≤ (ε / 2) * ‖q‖ := by
    rw [← StarAlgEquiv.norm_map G (d * q), map_mul, hq,
      ← StarAlgEquiv.norm_map G q, hq]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ψ => ?_
    change ‖(G d) ψ * f ψ‖ ≤ ε / 2 * ‖f‖
    by_cases hψ : ψ ∈ W
    · have hsmall : ‖(G d) ψ‖ < ε / 2 := by
        change ‖ψ d‖ < ε / 2
        simpa [d, map_sub, map_smul] using (Set.mem_iInter₂.mp hψ b hb)
      rw [norm_mul]
      exact mul_le_mul hsmall.le (ContinuousMap.norm_coe_le_norm f ψ) (norm_nonneg _) (by positivity)
    · have hz : f ψ = 0 := by
        change (g ψ : ℂ) = 0
        have hgz : g ψ = 0 := hg₀ hψ
        rw [hgz, Complex.ofReal_zero]
      rw [hz, mul_zero, norm_zero]
      positivity
  have hdn' : ‖ι (d * q)‖ ≤ ε / 2 * ‖ι q‖ := by
    simpa only [NonUnitalStarAlgHom.norm_map ι hι] using hdn
  have hdv : ‖(ι (d * q)) v‖ ≤ ε / 2 * ‖(ι q)‖ := by
    simpa [hvnorm] using
      ((ι (d * q)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hdn' (norm_nonneg v))
  have hcalc :
      (ι b) (r • (ι q) v) - φ b • (r • (ι q) v) =
        r • (ι (d * q)) v := by
    rw [map_mul, show ι d = ι b - φ b • 1 by simp [d]]
    rw [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, smul_sub, map_smul]
    rw [smul_comm r (φ b)]
  rw [hcalc, norm_smul, show ‖r‖ = ‖(ι q) v‖⁻¹ by simp [r]]
  apply (inv_mul_lt_iff₀ hvpos).2
  exact hdv.trans_lt (by nlinarith)

private theorem jointEigenvectors {B : Type*}
    [CommCStarAlgebra B] (ι : B →⋆ₐ[ℂ] Operator H) (hι : Function.Injective ι) (φ : characterSpace ℂ B) :
    ∃ x : Finset B × ℕ → H, (∀ i, ‖x i‖ = 1) ∧
      ∀ b : B, Tendsto (fun i => (ι b) (x i) - φ b • x i) atTop (𝓝 0) := by
  classical
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have h (i : Finset B × ℕ) := finite_approxEigenvectors ι hι φ i.1 (δ i.2) (by positivity)
  choose x hx hx' using h
  refine ⟨x, hx, fun b => ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs : Tendsto (Prod.snd : Finset B × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hδ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδ
  filter_upwards [eventually_ge_atTop (({b} : Finset B), (0 : ℕ))] with i hi
  exact (hx' i b (hi.1 (Finset.mem_singleton_self b))).le

private noncomputable def asStarCharacter {B : Type*} [CStarAlgebra B]
    (φ : characterSpace ℂ B) : B →⋆ₐ[ℂ] ℂ :=
  { CharacterSpace.toAlgHom φ with map_star' := map_star φ }

private noncomputable def scalarRep (φ : characterSpace ℂ (Unitization ℂ A)) : Rep A H :=
  ((StarAlgHom.ofId ℂ (Operator H)).comp (asStarCharacter φ)).toNonUnitalStarAlgHom.comp
    (Unitization.inrNonUnitalStarAlgHom ℂ A)

private theorem scalarRep_apply (φ : characterSpace ℂ (Unitization ℂ A)) (a : A) (x : H) :
    scalarRep φ a x = φ (a : Unitization ℂ A) • x := by
  change (algebraMap ℂ (Operator H) (φ (a : Unitization ℂ A))) x = _
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]

private theorem scalarRep_cont :
    @Continuous (characterSpace ℂ (Unitization ℂ A)) (Rep A H) _
      (repTopology A H) scalarRep := by
  simp only [continuous_iInf_rng, continuous_induced_rng]
  intro a x
  have ht (b : A) : Continuous (fun φ : characterSpace ℂ (Unitization ℂ A) => scalarRep φ b x) := by
    simp only [scalarRep_apply]
    exact (gelfandTransform ℂ (Unitization ℂ A) (b : Unitization ℂ A)).continuous.smul
      continuous_const
  change Continuous (fun φ : characterSpace ℂ (Unitization ℂ A) =>
    (scalarRep φ a x, (star (scalarRep φ a)) x))
  simpa only [map_star] using (ht a).prodMk (ht (star a))

private theorem field_zero (j : HilbertSum H ≃ₗᵢ[ℂ] H) (F : Rep A H → Operator H)
    (hF : Admissible j F) : F 0 = 0 := by
  have he : {ξ : H | ∃ (a : A) (η : H), (0 : Rep A H) a η = ξ} = {0} := by
    ext ξ
    simp [eq_comm]
  have hs : supportProjection (0 : Rep A H) = 0 := by
    let E := (Submodule.span ℂ {ξ : H | ∃ (a : A) (η : H),
      (0 : Rep A H) a η = ξ}).topologicalClosure
    have hb : IsClosed ((⊥ : Submodule ℂ H) : Set H) := by simp
    have hE : E = ⊥ := by
      dsimp only [E]
      rw [he, Submodule.span_zero_singleton, hb.submodule_topologicalClosure_eq]
    ext x
    change E.starProjection x = 0
    have hle : E ≤ ⊥ := hE.le
    exact (Submodule.mem_bot ℂ).mp (hle (E.starProjection_apply_mem x))
  simpa only [hs, zero_mul] using hF.2.2.1 0

private noncomputable def fieldFunction (F : Rep A H → Operator H)
    (hc : @Continuous _ _ (repTopology A H) (strongStarTopology H) F) (e : H) :
    C(characterSpace ℂ (Unitization ℂ A), ℂ) :=
  ⟨fun φ => ⟪e, F (scalarRep φ) e⟫_ℂ, by
    letI : TopologicalSpace (Rep A H) := repTopology A H
    letI : TopologicalSpace (Operator H) := strongStarTopology H
    exact continuous_const.inner ((strongEval e).comp (hc.comp scalarRep_cont))⟩

private theorem field_mem_bicommutant (j : HilbertSum H ≃ₗᵢ[ℂ] H)
    (F : Rep A H → Operator H) (hF : Admissible j F) (π : Rep A H) :
    F π ∈ StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (Set.range fun a : A => π a) : Set (Operator H)) := by
  let C := StarSubalgebra.centralizer ℂ (Set.range fun a : A => π a)
  haveI : IsClosed (C : Set (Operator H)) := Set.isClosed_centralizer _
  letI : CStarAlgebra C := StarSubalgebra.cstarAlgebra C
  have hU (u : C) (hu : u ∈ unitary C) : (u : Operator H) * F π = F π * (u : Operator H) := by
    let U : unitary (Operator H) := ⟨u, by
      rcases Unitary.mem_iff.mp hu with ⟨h₁, h₂⟩
      exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩⟩
    have hconj : conjugate U π = π := by
      ext a x
      have hcomm := ((StarSubalgebra.mem_centralizer_iff ℂ).mp u.property)
        (π a) (Set.mem_range_self a)
      have hu' : (U : Operator H) * star (U : Operator H) = 1 := U.property.2
      rw [conjugate_apply', show (U : Operator H) * π a = π a * U from hcomm.1.symm,
        mul_assoc, hu', mul_one]
    have he := hF.1 π U
    rw [hconj] at he
    have hu' : star (U : Operator H) * U = 1 := U.property.1
    have hm := congrArg (fun T : Operator H => T * (U : Operator H)) he
    simpa only [← mul_assoc, mul_assoc ((U : Operator H) * F π), hu', mul_one] using hm.symm
  have hC (u : C) : (u : Operator H) * F π = F π * (u : Operator H) := by
    have hu : u ∈ Submodule.span ℂ (unitary C : Set C) := by
      rw [CStarAlgebra.span_unitary]
      trivial
    induction hu using Submodule.span_induction with
    | mem u hu => exact hU u hu
    | zero => simp
    | add u t _ _ h₁ h₂ => simp only [AddMemClass.coe_add, add_mul, mul_add, h₁, h₂]
    | smul k u _ h₁ => simp only [SetLike.val_smul, smul_mul_assoc, mul_smul_comm, h₁]
  refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr fun T hT => ⟨hC ⟨T, hT⟩, ?_⟩
  exact hC ⟨star T, star_mem hT⟩

private theorem propertyD_from_pinning {A : Type u} [NonUnitalCommCStarAlgebra A]
    (j : HilbertSum H ≃ₗᵢ[ℂ] H) (e : H) (he : ‖e‖ = 1) : HasPropertyD A H j := by
  classical
  intro F hF hc
  let f := fieldFunction F hc e
  let a₀ := (gelfandStarTransform (Unitization ℂ A)).symm f
  have ha (φ : characterSpace ℂ (Unitization ℂ A)) : φ a₀ = f φ :=
    DFunLike.congr_fun ((gelfandStarTransform (Unitization ℂ A)).apply_symm_apply f) φ
  let aug := Unitization.starLift (0 : A →⋆ₙₐ[ℂ] ℂ)
  let aφ := CharacterSpace.equivAlgHom.symm aug.toAlgHom
  have haug_eq (x : Unitization ℂ A) : aug x = x.fst := by
    change (0 : A →ₙₐ[ℂ] ℂ).toAlgHom x = x.fst
    rw [NonUnitalAlgHom.toAlgHom_zero]
  have haug (a : A) : aug (a : Unitization ℂ A) = 0 :=
    (haug_eq _).trans (Unitization.fst_inr ℂ a)
  have haφ : (scalarRep aφ : Rep A H) = 0 := by
    ext a x
    rw [scalarRep_apply]
    change aug (a : Unitization ℂ A) • x = 0
    rw [haug, zero_smul]
  have ha₀ : a₀.fst = 0 := by
    have hz := ha aφ
    change aug a₀ = ⟪e, F (scalarRep aφ) e⟫_ℂ at hz
    rw [haφ, field_zero j F hF, zero_apply, inner_zero_right] at hz
    rwa [haug_eq] at hz
  let a : A := a₀.snd
  have h_a : (a : Unitization ℂ A) = a₀ := Unitization.ext (by simpa using ha₀.symm) rfl
  refine ⟨a, fun π => ?_⟩
  let S : Set (Operator H) := Set.range fun a : A => π a
  let C := StarSubalgebra.centralizer ℂ S
  let B := StarSubalgebra.centralizer ℂ (C : Set (Operator H))
  have hBset : (B : Set (Operator H)) = (S ∪ star S).centralizer.centralizer :=
    StarSubalgebra.coe_centralizer_centralizer ℂ S
  haveI : IsClosed (B : Set (Operator H)) := hBset ▸ Set.isClosed_centralizer _
  have hS (T : Operator H) (hT : T ∈ S ∪ star S) : T ∈ S := by
    rcases hT with hT | hT
    · exact hT
    · change star T ∈ S at hT
      obtain ⟨b, hb⟩ := hT
      refine ⟨star b, ?_⟩
      change π b = star T at hb
      change π (star b) = T
      rw [map_star, hb, star_star]
  have hSc : ∀ T ∈ S ∪ star S, ∀ R ∈ S ∪ star S, T * R = R * T := by
    intro T hT R hR
    obtain ⟨b, rfl⟩ := hS T hT
    obtain ⟨c, rfl⟩ := hS R hR
    rw [← map_mul, ← map_mul, mul_comm b c]
  have hBc (x y : B) : x * y = y * x := by
    apply Subtype.ext
    exact Set.centralizer_centralizer_comm_of_comm hSc _ (hBset ▸ x.property)
      _ (hBset ▸ y.property)
  letI : CommCStarAlgebra B :=
    { StarSubalgebra.cstarAlgebra B with mul_comm := hBc }
  let πB : A →⋆ₙₐ[ℂ] B :=
    { toFun := fun b => ⟨π b, by
        change π b ∈ (B : Set (Operator H))
        rw [hBset]
        exact Set.subset_centralizer_centralizer (Set.mem_union_left _ (Set.mem_range_self b))⟩
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun x y => Subtype.ext (map_add π x y)
      map_smul' := fun k x => Subtype.ext (map_smul π k x)
      map_mul' := fun x y => Subtype.ext (map_mul π x y)
      map_star' := fun x => Subtype.ext (map_star π x) }
  let T : B := ⟨F π, field_mem_bicommutant j F hF π⟩
  have hsep (φ : characterSpace ℂ B) : φ T = φ (πB a) := by
    let ψ := CharacterSpace.equivAlgHom.symm
      ((asStarCharacter φ).comp (Unitization.starLift πB)).toAlgHom
    have hψ (b : A) : ψ (b : Unitization ℂ A) = φ (πB b) := by
      change φ (algebraMap ℂ B (b : Unitization ℂ A).fst + πB (b : Unitization ℂ A).snd) = _
      rw [Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add]
    obtain ⟨x, hx, hlim⟩ := jointEigenvectors B.subtype
      Subtype.val_injective φ
    have hpin := character_pinning j F hF hc π (scalarRep ψ) e he
      (fun b => ψ (b : Unitization ℂ A)) atTop x hx
      (fun b => scalarRep_apply ψ b e)
      (fun b => by
        have hπ : B.subtype (πB b) = π b := rfl
        rw [hψ b, ← hπ]
        exact hlim (πB b))
      (fun b => by rw [hψ, hψ, map_star, map_star])
      (φ T) (hlim T)
    change f ψ = φ T at hpin
    rw [← hpin, ← ha, ← h_a, hψ]
  have ht : T = πB a := (gelfandStarTransform B).injective
    (ContinuousMap.ext fun φ => hsep φ)
  exact congrArg Subtype.val ht

end OMA.S_mo_463486

theorem OMA.solution : type_of% @OMA.S_mo_463486.main := by
  intro A _ H _ _ _ hinf _ j
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp (fun h => by
    letI := h
    exact hinf inferInstance)
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact OMA.S_mo_463486.propertyD_from_pinning j (((↑‖x‖ : ℂ)⁻¹) • x) (norm_smul_inv_norm hx)
