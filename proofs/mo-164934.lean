import OMAStatements.S_mo_164934
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

namespace OMA.P_mo_164934

open CStarAlgebra Matrix Filter Topology

lemma fst_inl_mul_inr {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) (hsmul : ∀ (c : ℂ) {x : A}, x ∈ I → c • x ∈ I)
    {x : A} (hx : x ∈ I) (u : Unitization ℂ A) :
    ∃ y ∈ I, u * Unitization.inr x = Unitization.inr y := by
  refine ⟨u.fst • x + u.snd * x, I.add_mem (hsmul u.fst hx) (I.mul_mem_left u.snd x hx), ?_⟩
  ext <;> simp

lemma inr_mul_unit {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) (hsmul : ∀ (c : ℂ) {x : A}, x ∈ I → c • x ∈ I)
    {x : A} (hx : x ∈ I) (v : Unitization ℂ A) :
    ∃ y ∈ I, Unitization.inr x * v = Unitization.inr y := by
  refine ⟨v.fst • x + x * v.snd, I.add_mem (hsmul v.fst hx) (I.mul_mem_right x v.snd hx), ?_⟩
  ext <;> simp

lemma mem_ideal_matrix_mul_left {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) (hsmul : ∀ (c : ℂ) {x : A}, x ∈ I → c • x ∈ I)
    {n : Type*} [Fintype n] [DecidableEq n]
    (L R : CStarMatrix n n (Unitization ℂ A)) {X : CStarMatrix n n A}
    (hX : ∀ i j, X i j ∈ I) :
    ∃ Y : CStarMatrix n n A, (∀ i j, Y i j ∈ I) ∧
      L * X.map (Unitization.inr (R := ℂ) (A := A)) * R =
        Y.map (Unitization.inr (R := ℂ) (A := A)) := by
  have hL : ∀ i j, ∃ y ∈ I,
      (L * X.map (Unitization.inr (R := ℂ) (A := A))) i j = Unitization.inr y := by
    intro i j
    rw [CStarMatrix.mul_apply]
    induction (Finset.univ : Finset n) using Finset.induction_on with
    | empty => exact ⟨0, I.zero_mem, by simp⟩
    | @insert k s hks ih =>
      obtain ⟨y₁, hy₁, h1⟩ := fst_inl_mul_inr I hsmul (hX k j) (L i k)
      obtain ⟨y₂, hy₂, h2⟩ := ih
      refine ⟨y₁ + y₂, I.add_mem hy₁ hy₂, ?_⟩
      rw [Finset.sum_insert hks, CStarMatrix.map_apply, h1, h2, Unitization.inr_add]
  choose Y₁ hY₁ hL_eq using hL
  let M₁ : CStarMatrix n n A := CStarMatrix.ofMatrix Y₁
  have hR : ∀ i j, ∃ y ∈ I,
      (M₁.map (Unitization.inr (R := ℂ) (A := A)) * R) i j = Unitization.inr y := by
    intro i j
    rw [CStarMatrix.mul_apply]
    induction (Finset.univ : Finset n) using Finset.induction_on with
    | empty => exact ⟨0, I.zero_mem, by simp⟩
    | @insert k s hks ih =>
      obtain ⟨y₁, hy₁, h1⟩ := inr_mul_unit I hsmul (hY₁ i k) (R k j)
      obtain ⟨y₂, hy₂, h2⟩ := ih
      refine ⟨y₁ + y₂, I.add_mem hy₁ hy₂, ?_⟩
      rw [Finset.sum_insert hks, CStarMatrix.map_apply, show M₁ i k = Y₁ i k from rfl,
        h1, h2, Unitization.inr_add]
  choose Y₂ hY₂ hR_eq using hR
  refine ⟨CStarMatrix.ofMatrix Y₂, hY₂, ?_⟩
  have hL' : L * X.map (Unitization.inr (R := ℂ) (A := A)) =
      M₁.map (Unitization.inr (R := ℂ) (A := A)) := CStarMatrix.ext hL_eq
  rw [hL']
  exact CStarMatrix.ext hR_eq

lemma map_inl_mul {A : Type*} [NonUnitalCStarAlgebra A]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M N : CStarMatrix n n ℂ) :
    (M * N).map (Unitization.inl (R := ℂ) (A := A)) =
      M.map Unitization.inl * N.map Unitization.inl := by
  refine CStarMatrix.ext fun i j => ?_
  change Unitization.inlRingHom ℂ A (∑ k : n, M i k * N k j) =
    ∑ k : n, Unitization.inlRingHom ℂ A (M i k) * Unitization.inlRingHom ℂ A (N k j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => map_mul _ _ _

lemma map_inl_star {A : Type*} [NonUnitalCStarAlgebra A]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : CStarMatrix n n ℂ) :
    (star M).map (Unitization.inl (R := ℂ) (A := A)) = star (M.map Unitization.inl) :=
  CStarMatrix.ext fun i j => by
    change Unitization.inl (star (M j i)) = star (Unitization.inl (M j i))
    rw [Unitization.inl_star]

lemma map_inr_star {A : Type*} [NonUnitalCStarAlgebra A]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : CStarMatrix n n A) :
    (star M).map (Unitization.inr (R := ℂ) (A := A)) = star (M.map Unitization.inr) :=
  CStarMatrix.ext fun i j => by
    change Unitization.inr (star (M j i)) = star (Unitization.inr (M j i))
    simp [Unitization.inr_star]

lemma map_inr_add {A : Type*} [NonUnitalCStarAlgebra A]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M N : CStarMatrix n n A) :
    (M + N).map (Unitization.inr (R := ℂ) (A := A)) = M.map Unitization.inr + N.map Unitization.inr :=
  CStarMatrix.ext fun i j => by simp [Unitization.inr_add]

lemma map_inr_smul {A : Type*} [NonUnitalCStarAlgebra A]
    {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M : CStarMatrix n n A) :
    (c • M).map (Unitization.inr (R := ℂ) (A := A)) = c • M.map Unitization.inr :=
  CStarMatrix.ext fun i j => by simp [Unitization.inr_smul]

lemma map_inr_continuous_mat {A : Type*} [NonUnitalCStarAlgebra A]
    {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun M : Matrix n n A => (CStarMatrix.ofMatrix M).map (Unitization.inr (R := ℂ) (A := A))) :=
  CStarMatrix.ofMatrixL.continuous.comp
    (continuous_pi fun i => continuous_pi fun j =>
      Unitization.continuous_inr.comp ((continuous_apply j).comp (continuous_apply i)))

lemma cfc_proj_approx {B : Type*} [CStarAlgebra B]
    (e E₀ : B) (he : IsIdempotentElem e ∧ IsSelfAdjoint e)
    (hE₀ : IsIdempotentElem E₀ ∧ IsSelfAdjoint E₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X : B, IsSelfAdjoint X → ‖(X + E₀) - e‖ < δ →
      ∃ e' L R : B, IsIdempotentElem e' ∧ IsSelfAdjoint e' ∧ ‖e' - e‖ < ε ∧
        e' - E₀ = (1 - E₀) * X * L + E₀ * X * R := by
  let S : Set ℝ := Set.Icc (-1 / 3 : ℝ) (1 / 3) ∪ Set.Icc (2 / 3 : ℝ) (4 / 3)
  have hS_comp : IsCompact S := isCompact_Icc.union isCompact_Icc
  have hS_nhds : S ∈ nhdsSet (spectrum ℝ e) := by
    have hspec : spectrum ℝ e ⊆ ({0, 1} : Set ℝ) :=
      (isIdempotentElem_iff_spectrum_subset ℝ e he.2).1 he.1
    refine mem_nhdsSet_iff_forall.mpr fun t ht => ?_
    rcases hspec ht with rfl | rfl
    · refine Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) Set.subset_union_left
    · refine Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) Set.subset_union_right
  let χ : ℝ → ℝ := fun t => max 0 (min 1 (3 * t - 1))
  let f : ℝ → ℝ := fun t => χ t * (max (1 / 3) t)⁻¹
  let g : ℝ → ℝ := fun t => (1 - χ t) * (max (1 / 3) (1 - t))⁻¹
  have hχ_cont : Continuous χ := by fun_prop
  have hf_cont : Continuous f := by
    refine hχ_cont.mul (Continuous.inv₀ (by fun_prop) fun t => ?_)
    have : (1 / 3 : ℝ) ≤ max (1 / 3) t := le_max_left _ _
    linarith
  have hg_cont : Continuous g := by
    refine (continuous_const.sub hχ_cont).mul (Continuous.inv₀ (by fun_prop) fun t => ?_)
    have : (1 / 3 : ℝ) ≤ max (1 / 3) (1 - t) := le_max_left _ _
    linarith
  have hspec_near : ∀ᶠ y : B in nhds e, spectrum ℝ y ⊆ S :=
    (upperHemicontinuous_spectrum ℝ B).upperHemicontinuousAt e S hS_nhds |>.mono
      fun _ h => subset_of_mem_nhdsSet h
  have hcfc_e : cfc χ e = e := by
    conv_rhs => rw [← cfc_id' ℝ e]
    refine cfc_congr (R := ℝ) fun t ht => ?_
    have hspec : spectrum ℝ e ⊆ ({0, 1} : Set ℝ) :=
      (isIdempotentElem_iff_spectrum_subset ℝ e he.2).1 he.1
    rcases hspec ht with rfl | rfl <;> norm_num [χ]
  have hcont_cfc : Filter.Tendsto (fun y : B => cfc χ y) (nhdsWithin e IsSelfAdjoint) (nhds e) := by
    have ht : Filter.Tendsto (fun y : B => cfc χ y) (nhdsWithin e IsSelfAdjoint) (nhds (cfc χ e)) := by
      refine Filter.Tendsto.cfc hS_comp χ continuousWithinAt_id.tendsto ?_ ?_ ?_ he.2
        hχ_cont.continuousOn
      · exact eventually_nhdsWithin_of_eventually_nhds hspec_near
      · exact eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ h => h)
      · exact subset_of_mem_nhdsSet hS_nhds
    rwa [hcfc_e] at ht
  have h_ev : ∀ᶠ y : B in nhds e, spectrum ℝ y ⊆ S ∧ (IsSelfAdjoint y → ‖cfc χ y - e‖ < ε) := by
    refine hspec_near.and ?_
    have hball : ∀ᶠ y : B in nhds e, IsSelfAdjoint y → dist (cfc χ y) e < ε :=
      eventually_nhdsWithin_iff.mp (hcont_cfc (Metric.ball_mem_nhds e hε))
    filter_upwards [hball] with y hy hysa
    simpa only [dist_eq_norm] using hy hysa
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_ev
  refine ⟨δ, hδ_pos, fun X hX hdist => ?_⟩
  let y := X + E₀
  have hy_sa : IsSelfAdjoint y := hX.add hE₀.2
  obtain ⟨hy_spec, hy_ball⟩ := hδ_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)
  have he'_dist : ‖cfc χ y - e‖ < ε := hy_ball hy_sa
  let e' : B := cfc χ y
  refine ⟨e', cfc f y, cfc g y, ?_, ?_, he'_dist, ?_⟩
  · dsimp [IsIdempotentElem, e']
    rw [← cfc_mul χ χ y hχ_cont.continuousOn hχ_cont.continuousOn]
    refine cfc_congr fun t ht => ?_
    rcases hy_spec ht with h1 | h2
    · have : χ t = 0 := by dsimp [χ]; rw [min_eq_right (by linarith [h1.2]), max_eq_left (by linarith [h1.2])]
      simp [this]
    · have : χ t = 1 := by dsimp [χ]; rw [min_eq_left (by linarith [h2.1]), max_eq_right (by linarith)]
      simp [this]
  · dsimp [e']
    rw [IsSelfAdjoint, ← cfc_star χ y]
    exact cfc_congr fun t _ => by simp
  · have he'_mul : e' = y * cfc f y := by
      have hidy : y * cfc f y = cfc (fun t => t * f t) y := by
        have hcid : cfc (fun t : ℝ => t) y = y := cfc_id' ℝ y
        rw [cfc_mul (fun t : ℝ => t) f y continuousOn_id hf_cont.continuousOn, hcid]
      dsimp [e']
      rw [hidy]
      refine cfc_congr fun t ht => ?_
      rcases hy_spec ht with h1 | h2
      · have hχ0 : χ t = 0 := by dsimp [χ]; rw [min_eq_right (by linarith [h1.2]), max_eq_left (by linarith [h1.2])]
        simp [f, hχ0]
      · have hχ1 : χ t = 1 := by dsimp [χ]; rw [min_eq_left (by linarith [h2.1]), max_eq_right (by linarith)]
        have hmax : max (1 / 3) t = t := max_eq_right (by linarith [h2.1])
        dsimp [f]
        rw [hχ1, one_mul, hmax, mul_inv_cancel₀ (by linarith [h2.1])]
    have hone_sub_e' : 1 - e' = (1 - y) * cfc g y := by
      have hc1 : cfc (fun _ : ℝ => (1 : ℝ)) y = 1 := cfc_one ℝ y
      have hcid : cfc (fun t : ℝ => t) y = y := cfc_id' ℝ y
      have hL_sub : 1 - e' = cfc (fun t => 1 - χ t) y := by
        dsimp [e']
        rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) χ y continuousOn_const hχ_cont.continuousOn, hc1]
      have hR_sub : (1 - y) * cfc g y = cfc (fun t => (1 - t) * g t) y := by
        have h1y : 1 - y = cfc (fun t : ℝ => 1 - t) y := by
          rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t) y continuousOn_const continuousOn_id,
            hc1, hcid]
        rw [cfc_mul (fun t : ℝ => 1 - t) g y
          (continuousOn_const.sub continuousOn_id) hg_cont.continuousOn, ← h1y]
      rw [hL_sub, hR_sub]
      refine cfc_congr fun t ht => ?_
      rcases hy_spec ht with h1 | h2
      · have hχ0 : χ t = 0 := by dsimp [χ]; rw [min_eq_right (by linarith [h1.2]), max_eq_left (by linarith [h1.2])]
        have hmax : max (1 / 3) (1 - t) = 1 - t := max_eq_right (by linarith [h1.2])
        dsimp [g]
        rw [hχ0, sub_zero, one_mul, hmax, mul_inv_cancel₀ (by linarith [h1.2])]
      · have hχ1 : χ t = 1 := by dsimp [χ]; rw [min_eq_left (by linarith [h2.1]), max_eq_right (by linarith)]
        simp [g, hχ1]
    have hsplit : e' - E₀ = (1 - E₀) * e' - E₀ * (1 - e') := by
      rw [sub_mul, one_mul, mul_sub, mul_one]
      abel
    rw [hsplit, hone_sub_e', he'_mul]
    have h1 : (1 - E₀) * (y * cfc f y) = (1 - E₀) * X * cfc f y := by
      have hE1 : (1 - E₀) * E₀ = 0 := by rw [sub_mul, one_mul, hE₀.1.eq, sub_self]
      calc (1 - E₀) * (y * cfc f y)
          = ((1 - E₀) * (X + E₀)) * cfc f y := by simp [y, mul_assoc]
        _ = ((1 - E₀) * X + (1 - E₀) * E₀) * cfc f y := by rw [mul_add]
        _ = (1 - E₀) * X * cfc f y := by rw [hE1, add_zero]
    have h2 : E₀ * ((1 - y) * cfc g y) = -(E₀ * X * cfc g y) := by
      have hE2 : E₀ * (1 - E₀) = 0 := by rw [mul_sub, mul_one, hE₀.1.eq, sub_self]
      calc E₀ * ((1 - y) * cfc g y)
          = (E₀ * ((1 - E₀) - X)) * cfc g y := by
              simp [y, sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc]
        _ = (E₀ * (1 - E₀) - E₀ * X) * cfc g y := by rw [mul_sub]
        _ = -(E₀ * X * cfc g y) := by rw [hE2, zero_sub, neg_mul]
    rw [h1, h2, sub_neg_eq_add]

lemma solve_with_order
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder (Unitization ℂ A)]
    [StarOrderedRing (Unitization ℂ A)]
    (I : TwoSidedIdeal A)
    (hsmul : ∀ (c : ℂ) {x : A}, x ∈ I → c • x ∈ I)
    (hstar : ∀ {x : A}, x ∈ I → star x ∈ I)
    (hdense : Dense (I : Set A))
    {n : Type*} [Fintype n] [DecidableEq n]
    (a : CStarMatrix n n A) (e₀ : CStarMatrix n n ℂ)
    (he₀ : IsIdempotentElem e₀ ∧ IsSelfAdjoint e₀)
    (he : let e := a.map Unitization.inr + e₀.map Unitization.inl
      IsIdempotentElem e ∧ IsSelfAdjoint e)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x' : CStarMatrix n n A, (∀ i j, x' i j ∈ I) ∧
      let e' := x'.map Unitization.inr + e₀.map Unitization.inl
      IsIdempotentElem e' ∧ IsSelfAdjoint e' ∧
      ‖e' - (a.map Unitization.inr + e₀.map Unitization.inl)‖ < ε := by
  let E₀ : CStarMatrix n n (Unitization ℂ A) := e₀.map Unitization.inl
  let e : CStarMatrix n n (Unitization ℂ A) := a.map Unitization.inr + E₀
  have hE₀ : IsIdempotentElem E₀ ∧ IsSelfAdjoint E₀ :=
    ⟨by dsimp [IsIdempotentElem] at he₀ ⊢; rw [← map_inl_mul, he₀.1],
     by rw [IsSelfAdjoint, ← map_inl_star, he₀.2]⟩
  have ha_sa : IsSelfAdjoint a := by
    have h1 : star (a.map (Unitization.inr (R := ℂ) (A := A))) = a.map Unitization.inr := by
      have := he.2
      rw [IsSelfAdjoint, star_add, hE₀.2.star_eq] at this
      exact add_right_cancel this
    refine CStarMatrix.ext fun i j => ?_
    have hij := congrArg (fun M : CStarMatrix n n (Unitization ℂ A) => (M i j).snd) h1
    simpa [CStarMatrix.star_apply, Unitization.inr_star] using hij
  obtain ⟨δ, hδ_pos, hδ⟩ := cfc_proj_approx e E₀ he hE₀ hε
  have hW_mem : (fun M : Matrix n n A => (CStarMatrix.ofMatrix M).map (Unitization.inr (R := ℂ) (A := A))) ⁻¹'
      Metric.ball (a.map Unitization.inr) δ ∈ nhds (CStarMatrix.ofMatrix.symm a) :=
    map_inr_continuous_mat.continuousAt (Metric.ball_mem_nhds _ hδ_pos)
  have hdenseM : Dense (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n => (I : Set A)) :=
    dense_pi Set.univ fun _ _ => dense_pi Set.univ fun _ _ => hdense
  obtain ⟨x₀_mat, hx₀_in, hx₀_mem⟩ := hdenseM.inter_nhds_nonempty hW_mem
  have hx₀_ideal : ∀ i j, x₀_mat i j ∈ I := fun i j => hx₀_in i trivial j trivial
  let x₀ : CStarMatrix n n A := CStarMatrix.ofMatrix x₀_mat
  have hx₀_dist : ‖x₀.map (Unitization.inr (R := ℂ) (A := A)) - a.map Unitization.inr‖ < δ := by
    change dist (x₀.map (Unitization.inr (R := ℂ) (A := A))) (a.map Unitization.inr) < δ at hx₀_mem
    simpa only [dist_eq_norm] using hx₀_mem
  let x : CStarMatrix n n A := (1 / 2 : ℂ) • (x₀ + star x₀)
  have hx_ideal : ∀ i j, x i j ∈ I := fun i j =>
    hsmul (1 / 2 : ℂ) (I.add_mem (hx₀_ideal i j) (hstar (hx₀_ideal j i)))
  have hx_sa : IsSelfAdjoint x := by
    refine CStarMatrix.ext fun i j => ?_
    change star (x j i) = x i j
    simp [x, CStarMatrix.star_apply]
    abel
  have hX_sa : IsSelfAdjoint (x.map (Unitization.inr (R := ℂ) (A := A))) := by
    rw [IsSelfAdjoint, ← map_inr_star, hx_sa.star_eq]
  have hX_dist : ‖(x.map (Unitization.inr (R := ℂ) (A := A)) + E₀) - e‖ < δ := by
    have hdiff : (x.map (Unitization.inr (R := ℂ) (A := A)) + E₀) - e =
        x.map Unitization.inr - a.map Unitization.inr := by simp [e]
    rw [hdiff]
    let d : CStarMatrix n n (Unitization ℂ A) := x₀.map Unitization.inr - a.map Unitization.inr
    have hdx : x.map (Unitization.inr (R := ℂ) (A := A)) - a.map Unitization.inr =
        (1 / 2 : ℂ) • (d + star d) := by
      rw [map_inr_smul, map_inr_add, map_inr_star]
      have ha' : star (a.map (Unitization.inr (R := ℂ) (A := A))) = a.map Unitization.inr := by
        rw [← map_inr_star, ha_sa.star_eq]
      dsimp [d]
      rw [star_sub, ha']
      module
    rw [hdx, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hle : ‖d + star d‖ ≤ ‖d‖ + ‖d‖ := (norm_add_le d (star d)).trans (by rw [norm_star])
    linarith [hx₀_dist]
  obtain ⟨e', L, R, he'_idem, he'_sa, he'_dist, hid⟩ := hδ _ hX_sa hX_dist
  obtain ⟨Y₁, hY₁, hY₁_eq⟩ := mem_ideal_matrix_mul_left I hsmul (1 - E₀) L hx_ideal
  obtain ⟨Y₂, hY₂, hY₂_eq⟩ := mem_ideal_matrix_mul_left I hsmul E₀ R hx_ideal
  refine ⟨Y₁ + Y₂, fun i j => I.add_mem (hY₁ i j) (hY₂ i j), ?_⟩
  have he'_eq : (Y₁ + Y₂).map Unitization.inr + E₀ = e' := by
    rw [map_inr_add, ← hY₁_eq, ← hY₂_eq, ← hid, sub_add_cancel]
  simpa [e, E₀, he'_eq] using ⟨he'_idem, he'_sa, he'_dist⟩

end OMA.P_mo_164934

theorem OMA.solution : type_of% @OMA.S_mo_164934.main := by
  intro A _ I hsmul hstar hdense n _ _ a e₀ he₀ he ε hε
  exact @OMA.P_mo_164934.solve_with_order A _
    (CStarAlgebra.spectralOrder _) (CStarAlgebra.spectralOrderedRing _)
    I hsmul hstar hdense n _ _ a e₀ he₀ he ε hε
