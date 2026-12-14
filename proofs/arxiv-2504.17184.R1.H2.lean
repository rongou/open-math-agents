import OMAReductions.R_arxiv_2504_17184_R1

noncomputable section
open Polynomial MeasureTheory
namespace StiffArithmetic

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

def projection {d : ℕ} (v x : Ambient d) := @inner ℝ _ _ v x

def linearForm {d : ℕ} (v : Ambient d) : MvPolynomial (Fin d) ℝ :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

theorem linearForm_eval {d : ℕ} (v x : Ambient d) :
    MvPolynomial.eval (fun i => x i) (linearForm v) = projection v x := by
  simp [linearForm, projection, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem linearForm_degree {d : ℕ} (v : Ambient d) : (linearForm v).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

def liftProjection {d : ℕ} (v : Ambient d) (q : ℝ[X]) : MvPolynomial (Fin d) ℝ :=
  ∑ i ∈ Finset.range (q.natDegree+1), MvPolynomial.C (q.coeff i) * (linearForm v)^i

theorem liftProjection_eval {d : ℕ} (v x : Ambient d) (q : ℝ[X]) :
    MvPolynomial.eval (fun i => x i) (liftProjection v q) = q.eval (projection v x) := by
  rw [eval_eq_sum_range]
  simp [liftProjection, linearForm_eval]

theorem liftProjection_degree {d : ℕ} (v : Ambient d) (q : ℝ[X]) :
    (liftProjection v q).totalDegree ≤ q.natDegree := by
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i hi
  have h := MvPolynomial.totalDegree_pow (linearForm v) i
  have hi' := Finset.mem_range.mp hi
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  exact h.trans ((Nat.mul_le_mul_left i (linearForm_degree v)).trans (by omega))

def sphereAverage {d : ℕ} (v : Ambient d) (q : ℝ[X]) :=
  (∫ y : Metric.sphere (0 : Ambient d) 1, q.eval (projection v (y : Ambient d))
     ∂((volume : Measure (Ambient d)).toSphere)) /
      (((volume : Measure (Ambient d)).toSphere Set.univ).toReal)

/-- The projected nodes carry their positive rational relative multiplicities. -/
theorem projected_quadrature {d m : ℕ} {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (nodes : Finset ℝ) (weight : ℝ → ℚ),
      ‖v‖ = 1 ∧ nodes = pts.image (projection v) ∧ nodes.card ≤ m ∧
      (∀ s ∈ nodes, 0 < weight s) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ s ∈ nodes, (weight s : ℝ) * q.eval s = sphereAverage v q := by
  classical
  obtain ⟨ne, _, design, v, vu, bound⟩ := stiff
  let nodes := pts.image (projection v)
  let w (s : ℝ) : ℚ := ((pts.filter (fun x => projection v x = s)).card : ℚ) / pts.card
  refine ⟨v, nodes, w, vu, rfl, bound, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp hs
    have has : (pts.filter (fun z => projection v z = s)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,eq⟩⟩
    exact div_pos (by exact_mod_cast has.card_pos) (by exact_mod_cast ne.card_pos)
  · intro q hq
    have id := design (liftProjection v q) ((liftProjection_degree v q).trans hq)
    simp only [liftProjection_eval] at id
    change _ = sphereAverage v q at id
    rw [← id]
    have ht := Finset.sum_fiberwise_of_maps_to' (s := pts) (t := nodes) (g := projection v)
      (fun x hx => Finset.mem_image_of_mem _ hx) (fun s => q.eval s)
    simp only [Finset.sum_const, nsmul_eq_mul] at ht
    rw [← ht, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    simp [w, div_mul_eq_mul_div]

def nodalPolynomial (nodes : Finset ℝ) : ℝ[X] := ∏ s ∈ nodes, (X-C s)

/-- The projected nodal polynomial is orthogonal to every test polynomial
of degree at most m−1 under the normalized sphere measure. -/
theorem nodal_orthogonality {d m : ℕ} {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) (hm : 0 < m) :
    ∃ (v : Ambient d) (nodes : Finset ℝ), ‖v‖ = 1 ∧ nodes = pts.image (projection v) ∧
      nodes.card ≤ m ∧ ∀ q : ℝ[X], q.natDegree < m →
      sphereAverage v (nodalPolynomial nodes * q) = 0 := by
  classical
  obtain ⟨v,nodes,w,hv,hN,card,_,quad⟩ := projected_quadrature stiff
  refine ⟨v,nodes,hv,hN,card,?_⟩
  intro q hq
  have deg : (nodalPolynomial nodes).natDegree = nodes.card := by simp [nodalPolynomial]
  rw [← quad _ ((natDegree_mul_le).trans (by omega))]
  apply Finset.sum_eq_zero
  intro s hs
  have z : (nodalPolynomial nodes).eval s = 0 := by
    simp only [nodalPolynomial, eval_prod]
    exact Finset.prod_eq_zero hs (by simp)
  simp [z]

end StiffArithmetic
end

noncomputable section
open Polynomial MeasureTheory
namespace StiffArithmetic

private theorem projection_continuous {d : ℕ} (v : Ambient d) : Continuous (projection v) :=
  continuous_const.inner continuous_id

private theorem projection_interval {d : ℕ} (hd : 2 ≤ d) {v : Ambient d} (hv : ‖v‖ = 1) :
    Set.Icc (-1 : ℝ) 1 ⊆ projection v '' Metric.sphere (0 : Ambient d) 1 := by
  have hr : 1 < Module.rank ℝ (Ambient d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Ambient] using (show 1 < d by omega))
  have hp : v ∈ Metric.sphere (0 : Ambient d) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hn : -v ∈ Metric.sphere (0 : Ambient d) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have iv := (isPreconnected_sphere hr (0 : Ambient d) 1).intermediate_value hn hp
    (projection_continuous v).continuousOn
  simpa [projection,real_inner_self_eq_norm_sq,hv] using iv

theorem sphere_square_positive {d : ℕ} (hd : 2 ≤ d) {v : Ambient d} (hv : ‖v‖ = 1)
    {P : ℝ[X]} (hn : P ≠ 0) : 0 < sphereAverage v (P*P) := by
  have ex : ∃ t ∈ Set.Icc (-1 : ℝ) 1, P.eval t ≠ 0 := by
    by_contra! h
    apply hn
    exact eq_zero_of_infinite_isRoot _ ((Set.Icc_infinite (by norm_num : (-1:ℝ)<1)).mono h)
  obtain ⟨t,ht,nonzero⟩ := ex
  obtain ⟨y,ys,iy⟩ := projection_interval hd hv ht
  let f (a : Metric.sphere (0 : Ambient d) 1) := (P.eval (projection v (a : Ambient d)))^2
  have cf : Continuous f := (P.continuous.comp ((projection_continuous v).comp continuous_subtype_val)).pow 2
  have pos : 0 < ∫ a, f a ∂(volume : Measure (Ambient d)).toSphere := by
    apply cf.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun _ => sq_nonneg _) (x := ⟨y, ys⟩)
    simpa only [f, iy, ne_eq, pow_eq_zero_iff (by decide : 2 ≠ 0)] using nonzero
  have : Nonempty (Metric.sphere (0 : Ambient d) 1) := ⟨⟨y,ys⟩⟩
  have mass : 0 < (((volume : Measure (Ambient d)).toSphere) Set.univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ Set.univ_nonempty) (measure_ne_top _ _)
  apply div_pos _ mass
  simpa [f,pow_two] using pos

/-- The canonical design hypothesis forces exactly m distinct projections. -/
theorem projected_gauss_rule {d m : ℕ} (hd : 2 ≤ d) {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (nodes : Finset ℝ) (w : ℝ → ℚ), ‖v‖ = 1 ∧
      nodes = pts.image (projection v) ∧ nodes.card = m ∧
      (∀ s ∈ nodes, 0 < w s) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ s ∈ nodes, (w s : ℝ)*q.eval s = sphereAverage v q := by
  classical
  obtain ⟨v,nodes,w,hv,hN,card,positive,quad⟩ := projected_quadrature stiff
  refine ⟨v,nodes,w,hv,hN,?_,positive,quad⟩
  apply card.antisymm
  by_contra! lt
  let P := nodalPolynomial nodes
  have pmon : P.Monic := monic_prod_X_sub_C _ _
  have pd : P.natDegree = nodes.card := by simp [P,nodalPolynomial]
  have z : sphereAverage v (P*P) = 0 := by
    rw [← quad _ (natDegree_mul_le.trans (by omega))]
    apply Finset.sum_eq_zero
    intro s hs
    have es : P.eval s = 0 := by
      simp only [P, nodalPolynomial, eval_prod]
      exact Finset.prod_eq_zero hs (by simp)
    simp [es]
  exact (ne_of_gt (sphere_square_positive hd hv pmon.ne_zero)) z

end StiffArithmetic
end

noncomputable section
open MeasureTheory Set Metric
open scoped Pointwise
namespace StiffArithmetic

abbrev UnitSphere (d : ℕ) := sphere (0 : Ambient d) 1

def sphereRotation {d : ℕ} (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) : UnitSphere d ≃ₜ UnitSphere d where
  toFun x := ⟨e x, by simpa only [mem_sphere, dist_zero_right, e.norm_map] using x.property⟩
  invFun x := ⟨e.symm x, by simpa only [mem_sphere, dist_zero_right, e.symm.norm_map] using x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Orthogonal transformations preserve the exact spherical measure used by the canonical statement. -/
theorem sphereRotation_preserving {d : ℕ} (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    MeasurePreserving (sphereRotation e)
      (volume : Measure (Ambient d)).toSphere (volume : Measure (Ambient d)).toSphere := by
  let E := sphereRotation e
  let μ : Measure (Ambient d) := volume
  refine ⟨E.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply E.continuous.measurable hs, μ.toSphere_apply' (E.continuous.measurable hs),
    μ.toSphere_apply' hs]
  congr 1
  have cone :
      Ioo (0:ℝ) 1 • (Subtype.val '' (E ⁻¹' s)) =
        e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext z
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨E y,hy,rfl⟩,(e.map_smul r (y:Ambient d)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨E.symm y,by simpa using hy,rfl⟩,e.injective ?_⟩
      rw [e.map_smul]
      change r • e (e.symm (y:Ambient d)) = e z
      simpa using he
  rw [cone]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

end StiffArithmetic
end

noncomputable section
open MeasureTheory Polynomial
namespace StiffArithmetic

def axisStatistic {d : ℕ} (v u : Ambient d) (T : ℝ[X]) (x : Ambient d) :=
  projection u x * T.eval (projection v x)

theorem design_rotation_statistic {d t : ℕ} {pts : Finset (Ambient d)}
    (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (T : ℝ[X]) (deg : 1+T.natDegree ≤ t)
    (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    (∑ x ∈ pts, axisStatistic v u T x) / pts.card =
      (∑ x ∈ pts, axisStatistic (e v) (e u) T x) / pts.card := by
  let μ := (volume : Measure (Ambient d)).toSphere
  have mean (V U : Ambient d) :
      (∑ x ∈ pts, axisStatistic V U T x) / pts.card =
      (∫ y : UnitSphere d, axisStatistic V U T y ∂μ) / (μ Set.univ).toReal := by
    have hd := (MvPolynomial.totalDegree_mul (linearForm U) (liftProjection V T)).trans
      ((Nat.add_le_add (linearForm_degree U) (liftProjection_degree V T)).trans deg)
    simpa [axisStatistic, linearForm_eval, liftProjection_eval, μ] using design _ hd
  rw [mean,mean]
  congr 1
  have h := (sphereRotation_preserving e).integral_comp (sphereRotation e).measurableEmbedding
    (fun y : UnitSphere d => axisStatistic (e v) (e u) T y)
  change (∫ y : UnitSphere d, projection (e u) (e (y : Ambient d)) *
    T.eval (projection (e v) (e (y : Ambient d))) ∂μ) = _ at h
  simpa [axisStatistic, projection,e.inner_map_map] using h

/-- Differentiate a finite rotational moment, with no differentiation under an integral. -/
theorem finite_rotation_derivative {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (P : ℝ[X])
    (fixed : ∀ t : ℝ,
      ∑ i ∈ S, (Real.cos t*b i-Real.sin t*a i) * P.eval (Real.cos t*a i+Real.sin t*b i) =
        ∑ i ∈ S, b i * P.eval (a i)) :
    ∑ i ∈ S, ((b i)^2*P.derivative.eval (a i) - a i*P.eval (a i)) = 0 := by
  let f (i : ι) (t : ℝ) :=
    (Real.cos t*b i-Real.sin t*a i) * P.eval (Real.cos t*a i+Real.sin t*b i)
  have dc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have ds : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have diff (i : ι) : HasDerivAt (f i)
      ((b i)^2*P.derivative.eval (a i) - a i*P.eval (a i)) 0 := by
    let A (t : ℝ) := Real.cos t*b i-Real.sin t*a i
    let B (t : ℝ) := Real.cos t*a i+Real.sin t*b i
    have hA : HasDerivAt A (-a i) 0 := by
      simpa [A, Pi.sub_def] using ((dc.mul_const (b i)).sub (ds.mul_const (a i)))
    have hB : HasDerivAt B (b i) 0 := by
      simpa [B, Pi.add_def] using ((dc.mul_const (a i)).add (ds.mul_const (b i)))
    apply (hA.mul ((P.hasDerivAt (B 0)).comp 0 hB)).congr_deriv
    simp [A,B]
    ring
  have h := HasDerivAt.fun_sum (u := S) (fun i _ => diff i)
  have same : (fun t => ∑ i ∈ S, f i t) = (fun _ : ℝ => ∑ i ∈ S, b i * P.eval (a i)) :=
    funext fixed
  rw [same] at h
  exact h.unique (hasDerivAt_const _ _)

end StiffArithmetic
end

noncomputable section
open Polynomial Submodule
open scoped InnerProductSpace
namespace StiffArithmetic

/-- Reflection in the projection axis reverses the transverse component. -/
theorem design_transverse_sum {d t : ℕ} {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (orth : ⟪v,u⟫_ℝ = 0) (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, axisStatistic v u T x = 0 := by
  let e := (ℝ ∙ v).reflection
  have fix : e v = v := reflection_mem_subspace_eq_self (mem_span_singleton_self v)
  have flip : e u = -u := reflection_mem_subspace_orthogonalComplement_eq_neg
    (mem_orthogonal_singleton_iff_inner_right.mpr orth)
  have h := design_rotation_statistic design v u T deg e
  rw [fix, flip, div_left_inj' (by exact_mod_cast ne.card_pos.ne' : (pts.card:ℝ) ≠ 0)] at h
  have sign (x : Ambient d) : axisStatistic v (-u) T x = -(axisStatistic v u T x) := by
    simp [axisStatistic, projection, inner_neg_left]
  simp_rw [sign, Finset.sum_neg_distrib] at h
  linarith

/-- Differentiate the transverse moment in the plane of two orthonormal directions. -/
theorem design_plane_pearson {d t : ℕ} {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts)
    (v u : Ambient d) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (orth : ⟪v,u⟫_ℝ = 0)
    (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, ((projection u x)^2*T.derivative.eval (projection v x) -
      projection v x*T.eval (projection v x)) = 0 := by
  apply finite_rotation_derivative
  intro θ
  let V := Real.cos θ • v + Real.sin θ • u
  let U := Real.cos θ • u - Real.sin θ • v
  have vu : ⟪u,v⟫_ℝ = 0 := (real_inner_comm v u).trans orth
  have rot : ⟪V,U⟫_ℝ = 0 := by
    simp [V, U, inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      orth, vu, real_inner_self_eq_norm_sq, hv, hu]
    <;> ring
  have base := design_transverse_sum ne design v u orth T deg
  have rotated := design_transverse_sum ne design V U rot T deg
  simpa [V, U, axisStatistic, projection, inner_sub_left, inner_add_left, real_inner_smul_left]
    using rotated.trans base.symm

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- The one-variable integration-by-parts identity for a sphere, tested on a quadrature rule. -/
def DiscretePearson (S : Finset ℝ) (w : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ T : ℝ[X], T.natDegree ≤ 2*S.card-2 →
    ∑ z ∈ S, w z * ((1-z^2)*T.derivative.eval z-b*z*T.eval z) = 0

private theorem nodal_zero {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    (nodalPolynomial S).eval x = 0 := by
  simp only [nodalPolynomial, eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

private theorem nodal_factor {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    nodalPolynomial S = (X-C x)*nodalPolynomial (S.erase x) :=
  (Finset.mul_prod_erase S (fun t : ℝ => X-C t) hx).symm

theorem pearson_at_node {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (h : DiscretePearson S w b)
    {x : ℝ} (hx : x ∈ S) (hw : w x ≠ 0) :
    (1-x^2)*(nodalPolynomial S).derivative.derivative.eval x =
      b*x*(nodalPolynomial S).derivative.eval x := by
  classical
  let R := nodalPolynomial (S.erase x)
  have eval_ne : R.eval x ≠ 0 := by
    simp only [R, nodalPolynomial, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun z hz => sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm)
  have n : R.natDegree = S.card-1 := by simp [R,nodalPolynomial, Finset.card_erase_of_mem hx]
  have hp := h (R*R) (natDegree_mul_le.trans (by omega))
  rw [Finset.sum_eq_single x] at hp
  · rw [nodal_factor hx]
    change (1-x^2)*(((X-C x)*R).derivative.derivative.eval x) =
      b*x*(((X-C x)*R).derivative.eval x)
    simp [derivative_mul] at hp ⊢
    apply (mul_right_cancel₀ eval_ne)
    linear_combination hp.resolve_left hw
  · intro z hz ne
    have rz : R.eval z = 0 := nodal_zero (Finset.mem_erase.mpr ⟨ne,hz⟩)
    simp [derivative_mul,rz]
  · exact fun hh => (hh hx).elim

/-- Applying integration by parts to a polynomial supported to first order at
two nodes gives the Christoffel weight ratio without an orthogonal-polynomial table. -/
theorem pearson_weight_ratio {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (h : DiscretePearson S w b)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    w x*(1-x^2)*((nodalPolynomial S).derivative.eval x)^2 =
    w y*(1-y^2)*((nodalPolynomial S).derivative.eval y)^2 := by
  classical
  by_cases equal : x=y
  · subst y; rfl
  have hy' := Finset.mem_erase.mpr ⟨Ne.symm equal,hy⟩
  let U := (S.erase x).erase y
  let R := nodalPolynomial U
  let T : ℝ[X] := (X-C x)*(X-C y)*R^2
  have nr : R.natDegree = S.card-1-1 := by
    simp [R,U,nodalPolynomial,Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx]
  have d2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨x,hx,y,hy,equal⟩
  have td : T.natDegree ≤ 2*S.card-2 := by
    have h₁ : ((X-C x)*(X-C y)).natDegree ≤ 2 := by
      exact natDegree_mul_le.trans (by simp)
    have h₂ : T.natDegree ≤ ((X-C x)*(X-C y)).natDegree + (R^2).natDegree := natDegree_mul_le
    rw [natDegree_pow] at h₂
    omega
  let v (z : ℝ) := w z*((1-z^2)*T.derivative.eval z-b*z*T.eval z)
  have pair : v x + v y = 0 := by
    have all := h T td
    change ∑ z ∈ S, v z = 0 at all
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hy'] at all
    have tail : ∑ z ∈ U, v z = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have rz : R.eval z = 0 := nodal_zero hz
      simp [v,T,derivative_mul,derivative_pow,rz]
    change v x + (v y + ∑ z ∈ U, v z) = 0 at all
    simpa [tail] using all
  rw [nodal_factor hx, nodal_factor hy']
  change w x*(1-x^2)*(((X-C x)*((X-C y)*R)).derivative.eval x)^2 =
    w y*(1-y^2)*(((X-C x)*((X-C y)*R)).derivative.eval y)^2
  simp [v,T,derivative_mul,derivative_pow] at pair ⊢
  linear_combination (x-y)*pair

end StiffArithmetic
end

noncomputable section
open Polynomial
open scoped InnerProductSpace
namespace StiffArithmetic

/-- Sum the plane identity over the other vectors of an orthonormal basis through the axis. -/
theorem design_sphere_pearson {d t : ℕ} (hd : 0 < d) {pts : Finset (Ambient d)}
    (ne : pts.Nonempty) (unit : ∀ x ∈ pts, ‖x‖ = 1)
    (design : OMA.S_arxiv_2504_17184.IsSphDesign d t pts) (v : Ambient d) (hv : ‖v‖ = 1)
    (T : ℝ[X]) (deg : 1+T.natDegree ≤ t) :
    ∑ x ∈ pts, ((1-(projection v x)^2)*T.derivative.eval (projection v x) -
      ((d:ℝ)-1)*projection v x*T.eval (projection v x)) = 0 := by
  classical
  let i₀ : Fin d := ⟨0,hd⟩
  have oneVec : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict (fun _ => v)) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hv)
  obtain ⟨B, extB⟩ := oneVec.exists_orthonormalBasis_extension_of_card_eq (by simp [Ambient])
  have first : B i₀ = v := extB i₀ (Set.mem_singleton i₀)
  let J := Finset.univ.erase i₀
  have size : (J.card:ℝ) = (d:ℝ)-1 := by
    simp [J, Nat.cast_sub (by omega : 1 ≤ d)]
  have pythag (x : Ambient d) (hx : x ∈ pts) :
      ∑ i ∈ J, (projection (B i) x)^2 = 1-(projection v x)^2 := by
    have total := B.sum_sq_inner_right x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), first, unit x hx] at total
    change ∑ i ∈ Finset.univ.erase i₀, ⟪B i,x⟫_ℝ ^ 2 = 1-⟪v,x⟫_ℝ ^ 2
    linarith
  let term (i : Fin d) (x : Ambient d) := (projection (B i) x)^2*T.derivative.eval (projection v x) -
    projection v x*T.eval (projection v x)
  have perPoint (x : Ambient d) (hx : x ∈ pts) :
      ∑ i ∈ J, term i x = (1-(projection v x)^2)*T.derivative.eval (projection v x) -
        ((d:ℝ)-1)*projection v x*T.eval (projection v x) := by
    simp only [term, Finset.sum_sub_distrib, ← Finset.sum_mul, pythag x hx, Finset.sum_const,
      nsmul_eq_mul, size] <;> ring
  rw [← Finset.sum_congr rfl perPoint, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have perp : ⟪v,B i⟫_ℝ = 0 := by
    rw [← first]
    exact B.orthonormal.inner_eq_zero (Finset.ne_of_mem_erase hi).symm
  exact design_plane_pearson ne design v (B i) hv (B.orthonormal.norm_eq_one i) perp T deg

/-- A stiff design induces a positive rational quadrature rule satisfying the sphere Pearson identity. -/
theorem stiff_pearson_rule {d m : ℕ} (hd : 2 ≤ d) {pts : Finset (Ambient d)}
    (stiff : OMA.S_arxiv_2504_17184.IsStiff d m pts) :
    ∃ (v : Ambient d) (S : Finset ℝ) (w : ℝ → ℚ), ‖v‖ = 1 ∧ S = pts.image (projection v) ∧
      S.card = m ∧ (∀ z ∈ S, 0 < w z) ∧ (∑ z ∈ S, (w z : ℝ)) = 1 ∧
      DiscretePearson S (fun z => (w z : ℝ)) ((d:ℝ)-1) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 2*m-1 →
        ∑ z ∈ S, (w z:ℝ)*q.eval z = sphereAverage v q := by
  classical
  obtain ⟨v,S,_,hv,hs,hc,_,_⟩ := projected_gauss_rule hd stiff
  let w (s : ℝ) : ℚ := ((pts.filter (fun x => projection v x = s)).card : ℚ) / pts.card
  have ne := stiff.1
  have hcpos : 0 < S.card := by rw [hs]; exact (ne.image (projection v)).card_pos
  have denom : (pts.card:ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  have grouped (f : ℝ → ℝ) : ∑ z ∈ S, (w z : ℝ)*f z =
      (∑ x ∈ pts, f (projection v x)) / pts.card := by
    have fiber := Finset.sum_fiberwise_of_maps_to' (s := pts) (t := S) (g := projection v)
      (fun x hx => by rw [hs]; exact Finset.mem_image_of_mem _ hx) f
    simp only [Finset.sum_const, nsmul_eq_mul] at fiber
    rw [← fiber, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    simp [w,div_mul_eq_mul_div]
  refine ⟨v,S,w,hv,hs,hc,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp (hs ▸ hz)
    have has : (pts.filter (fun y => projection v y = z)).Nonempty :=
      ⟨x,Finset.mem_filter.mpr ⟨hx,hxz⟩⟩
    exact div_pos (by exact_mod_cast has.card_pos) (by exact_mod_cast ne.card_pos)
  · simpa [nsmul_eq_mul,denom] using grouped (fun _ => (1:ℝ))
  · intro T hT
    rw [grouped (fun z => (1-z^2)*T.derivative.eval z-((d:ℝ)-1)*z*T.eval z)]
    rw [design_sphere_pearson (by omega) ne stiff.2.1 stiff.2.2.1 v hv T (by omega), zero_div]
  · intro q hq
    rw [grouped (fun z => q.eval z)]
    simpa only [liftProjection_eval, sphereAverage] using
      stiff.2.2.1 (liftProjection v q) ((liftProjection_degree v q).trans hq)

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def jacobiDefect {K : Type*} [Field K] (b eig : K) (P : K[X]) :=
  P.derivative.derivative - X*(X*P.derivative.derivative) -
    C b*(X*P.derivative) + C eig*P

theorem coeff_jacobiDefect {K : Type*} [Field K] (b eig : K) (P : K[X]) (k : ℕ) :
    (jacobiDefect b eig P).coeff k =
      ((k:K)+1)*((k:K)+2)*P.coeff (k+2) + (eig-(k:K)*((k:K)+b-1))*P.coeff k := by
  cases k with
  | zero => simp [jacobiDefect, coeff_derivative]; ring
  | succ k =>
    cases k with
    | zero => simp [jacobiDefect, coeff_derivative, coeff_X_mul]; ring
    | succ k =>
      simp only [jacobiDefect, coeff_add, coeff_sub, coeff_C_mul, Nat.succ_eq_add_one,
        coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
      ring

/-- The integration-by-parts identity at the nodes gives the global polynomial equation. -/
theorem nodal_jacobi_equation {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ} (ne : S.Nonempty)
    (pearson : DiscretePearson S w b) (pos : ∀ x ∈ S, w x ≠ 0) :
    let P := nodalPolynomial S
    let m : ℝ := S.card
    (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C (m*(m+b-1))*P := by
  let P := nodalPolynomial S
  let m : ℝ := S.card
  let eig := m*(m+b-1)
  have degree : P.natDegree = S.card := by simp [P,nodalPolynomial]
  have zero : jacobiDefect b eig P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    · intro x hx
      have atNode := pearson_at_node pearson hx (pos x hx)
      have root : P.eval x = 0 := by
        simp only [P,nodalPolynomial,eval_prod]
        exact Finset.prod_eq_zero hx (by simp)
      change (1-x^2)*P.derivative.derivative.eval x = b*x*P.derivative.eval x at atNode
      simp [jacobiDefect,root]
      linear_combination atNode
    · have bound : (jacobiDefect b eig P).natDegree ≤ S.card-1 := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        have ge : S.card ≤ k := by have := ne.card_pos; omega
        rw [coeff_jacobiDefect,coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < k+2)]
        rcases ge.eq_or_lt with eq | lt
        · subst k; simp [eig,m]
        · simp [coeff_eq_zero_of_natDegree_lt (degree.trans_lt lt)]
      have := ne.card_pos
      omega
  change (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P
  unfold jacobiDefect at zero
  linear_combination zero

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A rational polynomial which takes the same value on all conjugates
of a real algebraic number takes a rational value there. -/
theorem rational_value_on_conjugates {x b : ℝ} (hx : IsIntegral ℚ x) (T : ℚ[X])
    (hs : ((minpoly ℚ x).map (algebraMap ℚ ℝ)).Splits)
    (value : ∀ y : ℝ, aeval y (minpoly ℚ x) = 0 → aeval y T = b) :
    ∃ u : ℚ, (u : ℝ) = b := by
  let M := minpoly ℚ x
  let ι := algebraMap ℚ ℝ
  let rem := T %ₘ M
  have mon : M.Monic := minpoly.monic hx
  have deg : 0 < M.natDegree := minpoly.natDegree_pos hx
  have remdeg : rem.natDegree < M.natDegree :=
    natDegree_modByMonic_lt _ mon (by intro h; simp [h] at deg)
  let Q := rem.map ι - C b
  have small : Q.natDegree < (M.map ι).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    apply (natDegree_sub_le _ _).trans_lt
    rw [natDegree_C, max_zero, natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact remdeg
  have eq : Q = 0 := by
    by_contra h
    have dvd : M.map ι ∣ Q := by
      apply hs.dvd_of_roots_le_roots (mon.map ι).ne_zero
      have sep : M.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hx)
      apply (Multiset.le_iff_subset (nodup_roots sep.map)).mpr
      intro y hy
      have z : M.eval₂ ι y = 0 := by
        simpa only [IsRoot,eval_map] using (mem_roots (mon.map ι).ne_zero).mp hy
      apply (mem_roots h).mpr
      change (rem.map ι - C b).eval y = 0
      rw [eval_sub, eval_C, eval_map]
      exact sub_eq_zero.mpr ((eval₂_modByMonic_eq_self_of_root z).trans (value y z))
    exact (not_le_of_gt small) (natDegree_le_of_dvd dvd h)
  refine ⟨rem.coeff 0, ?_⟩
  have E : rem.map ι = C b := sub_eq_zero.mp eq
  change ι (rem.coeff 0) = b
  simpa only [coeff_map, coeff_C_zero] using congrArg (fun f : ℝ[X] => f.coeff 0) E

/-- Rational quadrature weights separating the absolute values of real roots
force the square of each root to be rational. The rational polynomial W can
represent the reciprocal weights as in Bannai, Kurihara and Nozaki. -/
theorem rational_node_square {F W : ℚ[X]} (fn : F ≠ 0)
    (fs : (F.map (algebraMap ℚ ℝ)).Splits)
    (weights : ∀ x : ℝ, aeval x F = 0 → ∃ u : ℚ, aeval x W = (u : ℝ))
    (separate : ∀ x y : ℝ, aeval x F = 0 → aeval y F = 0 →
      aeval x W = aeval y W → x^2 = y^2) {x : ℝ} (fx : aeval x F = 0) :
    ∃ u : ℚ, (u : ℝ) = x^2 := by
  let ι := algebraMap ℚ ℝ
  have hx : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨F,fn,fx⟩).isIntegral
  have fd := minpoly.dvd ℚ x fx
  have ds := fs.of_dvd ((Polynomial.map_ne_zero_iff ι.injective).mpr fn) (Polynomial.map_dvd ι fd)
  obtain ⟨w,hw⟩ := weights x fx
  have wd : minpoly ℚ x ∣ W-C w := minpoly.dvd ℚ x (by simp [hw])
  apply rational_value_on_conjugates hx (X^2) ds
  intro y hy
  have hyf : aeval y F = 0 := by
    obtain ⟨g,hg⟩ := fd
    simp [hg, hy]
  have hyw : aeval y W = (w : ℝ) := by
    obtain ⟨g,hg⟩ := wd
    have h := congrArg (aeval y) hg
    simpa [hy, sub_eq_zero] using h
  simpa using separate y x hyf fx (hyw.trans hw.symm)

end StiffArithmetic
end

noncomputable section
open Polynomial Set
namespace StiffArithmetic

/-- A Sonin energy for the symmetric Jacobi differential equation. -/
def jacobiEnergy {K : Type*} [CommRing K] (eig : K) (P : K[X]) :=
  C eig * P^2 + (1-X^2)*P.derivative^2

theorem jacobiEnergy_derivative {K : Type*} [CommRing K] {b eig : K} {P : K[X]}
    (ode : (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P) :
    (jacobiEnergy eig P).derivative = C (2*(b-1))*X*P.derivative^2 := by
  simp [jacobiEnergy, derivative_mul, derivative_pow, map_sub, map_mul]
  simp only [show C (2 : K) = (2 : K[X]) from map_ofNat C 2]
  linear_combination 2*P.derivative*ode

/-- A nonconstant real polynomial with nonnegative derivative on a ray
is strictly increasing there: any interval of constancy forces a polynomial identity. -/
theorem strictMono_nonnegative_ray {W : ℝ[X]} (nonconst : W.derivative ≠ 0)
    (pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ W.derivative.eval x) :
    StrictMonoOn (fun x => W.eval x) (Ici 0) := by
  have mono : MonotoneOn (fun x => W.eval x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) W.continuous.continuousOn W.differentiable.differentiableOn
    intro x hx
    rw [W.deriv]
    exact pos x (interior_subset hx)
  intro x hx y hy lt
  apply lt_of_le_of_ne (mono hx hy lt.le)
  intro eq
  have every : ∀ z ∈ Icc x y, (W-C (W.eval x)).IsRoot z := by
    intro z hz
    have hz0 : z ∈ Ici (0:ℝ) := le_trans hx hz.1
    have h1 := mono hx hz0 hz.1
    have h2 := mono hz0 hy hz.2
    change (W-C (W.eval x)).eval z = 0
    simp only [eval_sub,eval_C,sub_eq_zero]
    exact le_antisymm (h2.trans_eq eq.symm) h1
  have hzero := eq_zero_of_infinite_isRoot _ ((Icc_infinite lt).mono every)
  exact nonconst (by rw [sub_eq_zero.mp hzero, derivative_C])

theorem jacobiEnergy_separates {P : ℝ[X]} {b eig : ℝ} (hb : 1 < b)
    (dp : P.derivative ≠ 0)
    (ode : (1-X^2)*P.derivative.derivative = C b*X*P.derivative-C eig*P)
    (evenE : ∀ z : ℝ, (jacobiEnergy eig P).eval (-z) = (jacobiEnergy eig P).eval z)
    {x y : ℝ} (eq : (jacobiEnergy eig P).eval x = (jacobiEnergy eig P).eval y) :
    x^2 = y^2 := by
  let E := jacobiEnergy eig P
  have k : 0 < 2*(b-1) := by linarith
  have deriv : E.derivative = C (2*(b-1))*X*P.derivative^2 := jacobiEnergy_derivative ode
  have mono : StrictMonoOn (fun x => E.eval x) (Ici 0) := by
    apply strictMono_nonnegative_ray
    · rw [deriv]
      exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr k.ne') X_ne_zero) (pow_ne_zero _ dp)
    · intro x hx
      rw [deriv]
      simp only [eval_mul,eval_C,eval_X,eval_pow]
      exact mul_nonneg (mul_nonneg k.le hx) (sq_nonneg _)
  have ev (z : ℝ) : E.eval |z| = E.eval z := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz]; exact evenE z
  have h : |x| = |y| := mono.injOn (abs_nonneg x) (abs_nonneg y)
    ((ev x).trans (eq.trans (ev y).symm))
  calc x^2 = |x|^2 := (sq_abs x).symm
       _ = |y|^2 := congrArg (fun z : ℝ => z^2) h
       _ = y^2 := sq_abs y

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def jacobiLowerRatio (m k : ℕ) (b : ℚ) : ℚ :=
  -((k:ℚ)+1)*((k:ℚ)+2) / (((m:ℚ)-k)*((m:ℚ)+k+b-1))

theorem jacobi_lower_coeff {P : ℝ[X]} {m : ℕ} {b : ℚ} (hb : 1 ≤ b)
    (ode : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P = 0) {k : ℕ} (lt : k < m) :
    P.coeff k = (jacobiLowerRatio m k b : ℝ) * P.coeff (k+2) := by
  have eqn := congrArg (fun p : ℝ[X] => p.coeff k) ode
  simp only [coeff_jacobiDefect,coeff_zero] at eqn
  have hkm : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast lt)
  have hb' : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  have hm : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pos : 0 < (m:ℝ)+k+(b:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold jacobiLowerRatio
  push_cast
  field_simp [hkm.ne',pos.ne']
  linear_combination eqn

/-- A monic Jacobi solution has rational coefficients and its parity is its degree's parity. -/
theorem jacobi_rational_and_parity {P : ℝ[X]} {m : ℕ} {b : ℚ}
    (hb : 1 ≤ b) (mon : P.Monic) (deg : P.natDegree=m)
    (ode : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P = 0) :
    (∃ F : ℚ[X], F.map (algebraMap ℚ ℝ) = P) ∧
    (∀ k : ℕ, k%2 ≠ m%2 → P.coeff k=0) ∧
    (∀ x : ℝ, P.eval (-x) = (-1:ℝ)^m*P.eval x) := by
  let prop (k : ℕ) := (∃ q : ℚ, (q:ℝ)=P.coeff k) ∧
    ((-1:ℝ)^k * P.coeff k = (-1:ℝ)^m * P.coeff k)
  have all (j : ℕ) : ∀ k : ℕ, m-k=j → prop k := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro k delta
      rcases lt_trichotomy k m with lt | eq | gt
      · obtain ⟨⟨q,hq⟩,par⟩ := ih (m-(k+2)) (by omega) (k+2) rfl
        rw [pow_add] at par
        norm_num at par
        have ck := jacobi_lower_coeff hb ode lt
        dsimp [prop]
        rw [ck, ← hq]
        constructor
        · exact ⟨jacobiLowerRatio m k b*q, Rat.cast_mul _ _⟩
        · rw [← hq] at par
          rcases par with h | h <;> simp [h]
      · subst k
        exact ⟨⟨1, by rw [← deg]; simpa using mon.coeff_natDegree.symm⟩,rfl⟩
      · have z := coeff_eq_zero_of_natDegree_lt (deg.trans_lt gt)
        simp [prop,z]
  have every (k : ℕ) := all (m-k) k rfl
  constructor
  · apply (mem_lifts P).mp
    exact (lifts_iff_coeff_lifts P).mpr fun k => (every k).1
  constructor
  · intro k diff
    have par := (every k).2
    rw [neg_one_pow_eq_pow_mod_two k,neg_one_pow_eq_pow_mod_two m] at par
    have km : k%2=0 ∨ k%2=1 := by omega
    have mm : m%2=0 ∨ m%2=1 := by omega
    rcases km with h | h <;> rcases mm with g | g <;>
      rw [h,g] at par diff <;> norm_num at par diff <;> linarith
  · intro x
    simp only [eval_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show -x = (-1:ℝ)*x by ring,mul_pow]
    linear_combination x^k * (every k).2

theorem jacobi_energy_even {P : ℝ[X]} {m : ℕ}
    (par : ∀ x : ℝ, P.eval (-x) = (-1:ℝ)^m*P.eval x) (eig x : ℝ) :
    (jacobiEnergy eig P).eval (-x) = (jacobiEnergy eig P).eval x := by
  have eqf : (fun z : ℝ => P.eval (-z)) = (fun z : ℝ => (-1:ℝ)^m*P.eval z) := funext par
  have dh := (P.hasDerivAt (-x)).comp x (hasDerivAt_id x).neg
  change HasDerivAt (fun z : ℝ => P.eval (-z)) _ x at dh
  rw [eqf] at dh
  have ds := dh.unique ((P.hasDerivAt x).const_mul ((-1:ℝ)^m))
  have dp : P.derivative.eval (-x) = -((-1:ℝ)^m * P.derivative.eval x) := by
    linarith
  have sq : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simp only [jacobiEnergy,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X,par x,dp,
    neg_sq,mul_pow,sq,one_mul]

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

def discreteMoment (S : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) := ∑ x ∈ S, w x * x^k

theorem pearson_moment_recurrence {S : Finset ℝ} {w : ℝ → ℝ} {b : ℝ}
    (pearson : DiscretePearson S w b) {k : ℕ} (hk : k ≤ 2*S.card-2) :
    ((k:ℝ)+b)*discreteMoment S w (k+1) = (k:ℝ)*discreteMoment S w (k-1) := by
  have eq := pearson ((X:ℝ[X])^k) (by simpa using hk)
  have val (x : ℝ) : w x * ((1-x^2)*(((X:ℝ[X])^k).derivative.eval x)-b*x*((X:ℝ[X])^k).eval x) =
      (k:ℝ)*(w x*x^(k-1))-((k:ℝ)+b)*(w x*x^(k+1)) := by
    cases k with
    | zero => simp; ring
    | succ k =>
      rw [derivative_X_pow_succ]
      simp only [eval_mul,eval_C,eval_pow,eval_X,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring
  simp_rw [val] at eq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at eq
  exact (sub_eq_zero.mp eq).symm

theorem rational_pearson_moments {S : Finset ℝ} {w : ℝ → ℝ} {b : ℚ}
    (hb : 0 < b) (pearson : DiscretePearson S w (b:ℝ)) (mass : discreteMoment S w 0 = 1)
    (k : ℕ) (hk : k ≤ 2*S.card-1) : ∃ u : ℚ, discreteMoment S w k = (u:ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨1, by simpa using mass⟩
    | succ k =>
      obtain ⟨q,hq⟩ := ih (k-1) (by omega) (by omega)
      have recurrence := pearson_moment_recurrence pearson (k := k) (by omega)
      have pos : (0:ℝ) < (k:ℝ)+(b:ℝ) := by
        have h : (0:ℝ)<(b:ℝ) := by exact_mod_cast hb
        positivity
      refine ⟨(k:ℚ)*q/((k:ℚ)+b), ?_⟩
      push_cast
      apply (eq_div_iff pos.ne').mpr
      simpa [mul_comm,hq] using recurrence

theorem rational_weighted_eval {S : Finset ℝ} {w : ℝ → ℝ} {P : ℚ[X]}
    (moments : ∀ k ≤ P.natDegree, ∃ u : ℚ, discreteMoment S w k = (u:ℝ)) :
    ∃ q : ℚ, (∑ x ∈ S, w x * aeval x P) = (q:ℝ) := by
  classical
  choose m hm using moments
  refine ⟨∑ i ∈ (Finset.range (P.natDegree+1)).attach,
    P.coeff i.1 * m i.1 (by have := Finset.mem_range.mp i.2; omega), ?_⟩
  simp_rw [aeval_eq_sum_range,Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i hi
  have h := hm i.1 (by have := Finset.mem_range.mp i.2; omega)
  rw [← h]
  dsimp [discreteMoment]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  change w x * ((P.coeff i.1 : ℝ) * x ^ i.1) = (P.coeff i.1 : ℝ) * (w x * x ^ i.1)
  ring

/-- The common value of weight times polynomial energy is rational.
Reduce modulo the rational nodal polynomial to stay within quadrature exactness. -/
theorem rational_christoffel_scale {S : Finset ℝ} (ne : S.Nonempty) {w : ℝ → ℝ} {b : ℚ}
    (hb : 0 < b) (pearson : DiscretePearson S w (b:ℝ)) (mass : discreteMoment S w 0 = 1)
    {F E : ℚ[X]} (fm : F.Monic) (fd : F.natDegree = S.card)
    (nodes : ∀ x ∈ S, aeval x F = 0) {K : ℝ}
    (scale : ∀ x ∈ S, w x * aeval x E = K) : ∃ u : ℚ, K = (u:ℝ) := by
  let R := E %ₘ F
  have pos := ne.card_pos
  have hR : R.natDegree < S.card := by
    rw [← fd]
    exact natDegree_modByMonic_lt _ fm (by intro eq; simp [eq] at fd; omega)
  obtain ⟨q,hq⟩ := rational_weighted_eval (P := R) (fun k hk =>
    rational_pearson_moments hb pearson mass k (by omega))
  have each (x : ℝ) (hx : x ∈ S) : w x * aeval x R = K := by
    rw [show aeval x R = aeval x E from aeval_modByMonic_eq_self_of_root (nodes x hx)]
    exact scale x hx
  simp_rw [Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul] at hq
  refine ⟨q/S.card, ?_⟩
  push_cast
  apply (eq_div_iff (by exact_mod_cast pos.ne' : (S.card:ℝ)≠0)).mpr
  simpa [mul_comm] using hq

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem nodal_eval_zero_iff {S : Finset ℝ} {x : ℝ} :
    (nodalPolynomial S).eval x = 0 ↔ x ∈ S := by
  classical
  simp [nodalPolynomial,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

/-- In the spherical Pearson rule, rational weights force every squared node to be rational. -/
theorem pearson_rational_squares {S : Finset ℝ} (ne : S.Nonempty) {w : ℝ → ℚ} {b : ℚ}
    (hb : 1 < b) (pos : ∀ x ∈ S, 0 < w x)
    (pearson : DiscretePearson S (fun x => (w x:ℝ)) (b:ℝ))
    (mass : discreteMoment S (fun x => (w x:ℝ)) 0 = 1) :
    ∀ x ∈ S, ∃ q : ℚ, (q:ℝ)=x^2 := by
  classical
  let P := nodalPolynomial S
  let eigRat : ℚ := (S.card:ℚ)*(S.card+b-1)
  let eigReal : ℝ := (S.card:ℝ)*(S.card+(b:ℝ)-1)
  have castEig : (eigRat:ℝ) = eigReal := by simp [eigRat,eigReal]
  have positive (x : ℝ) (hx : x ∈ S) : (w x:ℝ) ≠ 0 := by exact_mod_cast (pos x hx).ne'
  have ode := nodal_jacobi_equation ne pearson positive
  change (1-X^2)*P.derivative.derivative = C (b:ℝ)*X*P.derivative-C eigReal*P at ode
  have defect : jacobiDefect (b:ℝ) eigReal P = 0 := by
    unfold jacobiDefect
    linear_combination ode
  have mon : P.Monic := monic_prod_X_sub_C _ _
  have deg : P.natDegree = S.card := by simp [P,nodalPolynomial]
  obtain ⟨⟨F,mapF⟩,_,par⟩ := jacobi_rational_and_parity hb.le mon deg defect
  let E := jacobiEnergy eigRat F
  have emap : E.map (algebraMap ℚ ℝ) = jacobiEnergy eigReal P := by
    simp [E,jacobiEnergy,← derivative_map,mapF,castEig]
  have fe (x : ℝ) : aeval x F = P.eval x := by rw [← eval_map_algebraMap,mapF]
  have ee (x : ℝ) : aeval x E = (jacobiEnergy eigReal P).eval x := by rw [← eval_map_algebraMap,emap]
  have px (x : ℝ) : aeval x F = 0 ↔ x ∈ S := by rw [fe]; exact nodal_eval_zero_iff
  obtain ⟨s,hs⟩ := ne
  let K := (w s:ℝ)*aeval s E
  have scale (x : ℝ) (hx : x ∈ S) : (w x:ℝ)*aeval x E = K := by
    have ratio := pearson_weight_ratio pearson hx hs
    have zx : P.eval x = 0 := nodal_eval_zero_iff.mpr hx
    have zs : P.eval s = 0 := nodal_eval_zero_iff.mpr hs
    simp [K,ee,jacobiEnergy,zx,zs,mul_assoc] at ⊢
    simpa [P,mul_assoc] using ratio
  have fm : F.Monic := monic_map_iff.mp (mapF.symm ▸ mon)
  have fd : F.natDegree = S.card := by simpa [← mapF] using deg
  obtain ⟨q,hq⟩ := rational_christoffel_scale (S := S) ⟨s,hs⟩
    (lt_trans zero_lt_one hb) pearson mass fm fd (fun x hx => (px x).mpr hx) scale
  have weights (x : ℝ) (h : aeval x F=0) : ∃ u : ℚ, aeval x E=(u:ℝ) := by
    have hx := (px x).mp h
    refine ⟨q/w x,?_⟩
    rw [Rat.cast_div,eq_div_iff (positive x hx),mul_comm,scale x hx,hq]
  have splits : (F.map (algebraMap ℚ ℝ)).Splits := by
    rw [mapF]
    exact Splits.prod (fun x _ => Splits.X_sub_C x)
  have dp : P.derivative ≠ 0 := derivative_ne_zero.mpr (by rw [deg]; exact (Finset.card_pos.mpr ⟨s,hs⟩).ne')
  intro x hx
  apply rational_node_square fm.ne_zero splits weights _ ((px x).mpr hx)
  intro y z _ _ equal
  rw [ee,ee] at equal
  apply jacobiEnergy_separates (by exact_mod_cast hb : (1:ℝ)<(b:ℝ)) dp ode
    (jacobi_energy_even par eigReal) equal

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A monic polynomial that splits over the fraction field of an integrally
closed domain splits after any reduction of its coefficients. -/
theorem monic_splits_after_reduction {R K S : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] [CommRing S]
    (φ : R →+* S) {P : R[X]} (hm : P.Monic)
    (hs : (P.map (algebraMap R K)).Splits) : (P.map φ).Splits := by
  have down : P.Splits := by
    apply Splits.of_splits_map_of_injective (IsFractionRing.injective R K) hs
    intro a ha
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    refine ⟨P, hm, ?_⟩
    simpa only [IsRoot, aeval_def, ← eval_map] using (mem_roots (hm.map _).ne_zero).mp ha
  exact down.map φ

theorem monic_splits_mod_prime_of_rational_factors {p : ℕ} [Fact p.Prime]
    {P : ℤ_[p][X]} {Q : ℚ[X]} (hm : P.Monic) (hs : Q.Splits)
    (hQ : Q.map (algebraMap ℚ ℚ_[p]) = P.map (algebraMap ℤ_[p] ℚ_[p])) :
    (P.map PadicInt.toZMod).Splits := by
  apply monic_splits_after_reduction (K := ℚ_[p]) _ hm
  rw [← hQ]
  exact hs.map _

/-- Clearing denominators and then reducing can lower the degree, but every
surviving factor of a split polynomial is still linear or constant. -/
theorem splits_after_reduction {R K F : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field F] (φ : R →+* F) (P : R[X]) :
    (P.map (algebraMap R K)).Splits → (P.map φ).Splits := by
  classical
  have inj := IsFractionRing.injective R K
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ f hf =>
    intro _
    exact Splits.of_natDegree_le_one ((natDegree_map_le).trans (by
      simp [natDegree_eq_zero_of_isUnit hf]))
  | h₃ f g hf hg ih =>
    intro hs
    rw [Polynomial.map_mul] at hs ⊢
    have gf : g.map (algebraMap R K) ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hg.ne_zero
    have ff : f.map (algebraMap R K) ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
    obtain ⟨sg,sf⟩ := (splits_mul gf ff).mp hs
    apply Splits.mul _ (ih sf)
    apply Splits.of_natDegree_le_one
    apply natDegree_map_le.trans
    by_cases hg0 : g.natDegree = 0
    · omega
    have prim := hg.irreducible.isPrimitive hg0
    have irr : Irreducible (g.map (algebraMap R K)) :=
      prim.irreducible_iff_irreducible_map_fraction_map.mp hg.irreducible
    have degree := sg.natDegree_le_one_of_irreducible irr
    rwa [natDegree_map_eq_of_injective inj] at degree

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- When the reduced constant coefficient vanishes, a monic split polynomial
over the p-adic integers has an integral root in the open unit ball. -/
theorem exists_root_in_open_ball {p : ℕ} [Fact p.Prime] {P : ℤ_[p][X]} (hm : P.Monic)
    (hs : (P.map (algebraMap ℤ_[p] ℚ_[p])).Splits)
    (hzero : (P.map PadicInt.toZMod).eval 0 = 0) :
    ∃ t ∈ P.roots, ‖t‖ < 1 := by
  have si : P.Splits := by
    simpa using monic_splits_after_reduction (RingHom.id ℤ_[p]) hm hs
  have nz := (hm.map PadicInt.toZMod).ne_zero
  have hr := (mem_roots nz).mpr hzero
  rw [si.roots_map_of_ne_zero nz, Multiset.mem_map] at hr
  obtain ⟨t, ht, hz⟩ := hr
  refine ⟨t, ht, ?_⟩
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact hz

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- For the coefficient valuations on a local face, the constant term and
the degree-j term must have the same valuation at every root of norm below one. -/
theorem root_on_local_face {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {P : K[X]} {j : ℕ} (hj : 0 < j) (hd : j ≤ P.natDegree)
    {A : Γ} (hA : 0 < A) (low : ∀ i < j, v (P.coeff i) = A)
    (high : ∀ i, j ≤ i → i ≤ P.natDegree → v (P.coeff i) = 1)
    {t : K} (ht : P.eval t = 0) (hp : 0 < v t) (hl : v t < 1) :
    A = (v t)^j := by
  let f (i : ℕ) := P.coeff i * t^i
  have tot : ∑ i ∈ Finset.range (P.natDegree+1), f i = 0 := by
    change (∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * t^i) = 0
    rwa [← eval_eq_sum_range]
  have no_max (k : ℕ) (hk : k ≤ P.natDegree) (nz : 0 < v (f k))
      (dom : ∀ i ≤ P.natDegree, i ≠ k → v (f i) < v (f k)) : False := by
    have eq := v.map_sum_eq_of_lt (f := f) (s := Finset.range (P.natDegree+1))
      (j := k) (Finset.mem_range.mpr (by omega)) (by
        intro i hi
        have ha := Finset.mem_sdiff.mp hi
        exact dom i (by have := Finset.mem_range.mp ha.1; omega)
          (by simpa using ha.2))
    rw [tot, map_zero] at eq
    exact (ne_of_gt nz) eq.symm
  have zero' : v (f 0) = A := by simp [f, low 0 hj]
  have face : v (f j) = (v t)^j := by simp [f, high j le_rfl hd]
  have small (i : ℕ) (hi : i < j) (hi0 : 0 < i) : v (f i) < A := by
    have hpow : (v t)^i < 1 := by
      simpa using pow_lt_pow_right_of_lt_one₀ hp hl hi0
    simpa [f, low i hi] using mul_lt_mul_of_pos_left hpow hA
  have large (i : ℕ) (hi : j < i) (hD : i ≤ P.natDegree) : v (f i) < (v t)^j := by
    simpa [f, high i hi.le hD] using pow_lt_pow_right_of_lt_one₀ hp hl hi
  rcases lt_trichotomy A ((v t)^j) with lt | eq | gt
  · exfalso
    apply no_max j hd (face.symm ▸ pow_pos hp j)
    intro i hD hi
    rw [face]
    rcases lt_or_gt_of_ne hi with ltj | gtj
    · by_cases h0 : i=0
      · simpa [h0,zero'] using lt
      · exact (small i ltj (by omega)).trans lt
    · exact large i gtj hD
  · exact eq
  · exfalso
    apply no_max 0 (Nat.zero_le _) (zero'.symm ▸ hA)
    intro i hD hi
    rw [zero']
    rcases lt_trichotomy i j with ltj | rfl | gtj
    · exact small i ltj (by omega)
    · rwa [face]
    · exact (large i gtj hD).trans gt

end StiffArithmetic
end

noncomputable section
namespace StiffArithmetic
open Polynomial

/-- If a nonzero binomial of degree j<p splits over the prime field, its
nonzero roots form a coset of a subgroup of order j. -/
theorem split_binomial_degree_dvd {p j : ℕ} [Fact p.Prime] (hj : 0 < j) (hjlt : j < p)
    {a : ZMod p} (ha : a ≠ 0) (split : (X^j-C a).Splits) : j ∣ p-1 := by
  classical
  let f : (ZMod p)[X] := X^j-C a
  have nd : f.natDegree = j := by simp [f]
  have fn : f ≠ 0 := by intro h; simp [h] at nd; omega
  have sep : f.Separable :=
    separable_X_pow_sub_C' p j a (Nat.not_dvd_of_pos_of_lt hj hjlt) ha
  let S := f.roots.toFinset
  have hs : S.card=j := by
    dsimp [S]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), ← nd]
    exact splits_iff_card_roots.mp split
  have mem (x : ZMod p) : x ∈ S ↔ x^j=a := by
    simp only [S,Multiset.mem_toFinset,mem_roots fn,IsRoot,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have powt := (mem t).mp ht
  have nz (x : ZMod p) (hx : x ∈ S) : x ≠ 0 := by
    intro z
    have hh := (mem x).mp hx
    rw [z,zero_pow (by omega : j≠0)] at hh
    exact ha hh.symm
  let G := rootsOfUnity j (ZMod p)
  let bij : G ≃ ↥S := {
    toFun := fun u => ⟨((u.val : (ZMod p)ˣ) : ZMod p)*t, (mem _).mpr (by
      rw [mul_pow,(mem_rootsOfUnity' j u.val).mp u.property,one_mul,powt])⟩
    invFun := fun s => ⟨Units.mk0 (s.val/t) (div_ne_zero (nz _ s.property) (nz t ht)),
      (mem_rootsOfUnity' j _).mpr (by
        change (s.val/t)^j=1
        rw [div_pow,(mem _).mp s.property,powt,div_self ha])⟩
    left_inv := by
      intro u
      apply Subtype.ext
      apply Units.ext
      change ((u.val : ZMod p)*t)/t=_
      exact mul_div_cancel_right₀ _ (nz t ht)
    right_inv := by
      intro s
      apply Subtype.ext
      change s.val/t*t=s.val
      exact div_mul_cancel₀ _ (nz t ht) }
  have card : Nat.card G = j := by
    rw [Nat.card_congr bij,Nat.card_eq_fintype_card,Fintype.card_coe,hs]
  have div := G.card_subgroup_dvd_card
  rw [← card,← ZMod.card_units p,← Nat.card_eq_fintype_card]
  exact div

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- A rationally split polynomial whose reduction has only its constant
and degree-j terms forces j to divide the order of the residue field's units. -/
theorem divisor_of_binomial_reduction {R K : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p j : ℕ} [Fact p.Prime] (φ : R →+* ZMod p) {P : R[X]}
    (hs : (P.map (algebraMap R K)).Splits) (hj : 0 < j) (hjp : j < p)
    {A B : ZMod p} (ha : A ≠ 0) (hb : B ≠ 0)
    (hred : P.map φ = C A * X^j + C B) : j ∣ p-1 := by
  have hs' := splits_after_reduction φ P hs
  have fac : C A * X^j + C B = C A * (X^j - C (-B / A)) := by
    rw [mul_sub, ← C_mul]
    have h : A * (-B / A) = -B := by field_simp
    rw [h, map_neg, sub_neg_eq_add]
  rw [hred, fac] at hs'
  apply split_binomial_degree_dvd hj hjp (div_ne_zero (neg_ne_zero.mpr hb) ha)
  exact (splits_mul_iff_right (C_ne_zero.mpr ha) (Splits.C _)).mp hs'

end StiffArithmetic
end

noncomputable section
open Polynomial
open scoped NNReal

namespace StiffArithmetic

private theorem face_reduction_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- Suppose the coefficients below degree `j` have a common norm strictly between zero
and one, and the remaining coefficients through the leading term have norm one.
Splitting over the p-adic field forces `j` to divide `p - 1`. -/
theorem divisor_of_padic_local_face {p j : ℕ} [Fact p.Prime] {P : ℤ_[p][X]}
    (hm : P.Monic) (hs : (P.map (algebraMap ℤ_[p] ℚ_[p])).Splits)
    (hj : 0 < j) (hjp : j < p) (hd : j ≤ P.natDegree)
    {A : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (low : ∀ i < j, ‖P.coeff i‖ = A)
    (high : ∀ i, j ≤ i → i ≤ P.natDegree → ‖P.coeff i‖ = 1) : j ∣ p - 1 := by
  classical
  have hz : (P.map PadicInt.toZMod).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, face_reduction_zero_iff, low 0 hj]
    exact hA1
  obtain ⟨t, ht, ht1⟩ := exists_root_in_open_ball hm hs hz
  have ev : P.eval t = 0 := (mem_roots hm.ne_zero).mp ht
  have tn : t ≠ 0 := by
    intro z
    rw [z, ← coeff_zero_eq_eval_zero] at ev
    have h := low 0 hj
    rw [ev, norm_zero] at h
    exact hA.ne' h.symm
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let u : ℚ_[p] := ι t
  let F := P.map ι
  have fu (i : ℕ) : ‖F.coeff i‖ = ‖P.coeff i‖ := by
    simp [F, ι, PadicInt.algebraMap_apply]
  have fd : F.natDegree = P.natDegree := hm.natDegree_map ι
  have fe : F.eval u = 0 := by simp only [F, u, eval_map_apply, ev, map_zero]
  have hu : 0 < ‖u‖ := (norm_pos_iff.mpr tn : 0 < ‖t‖)
  have hu1 : ‖u‖ < 1 := ht1
  let v : Valuation ℚ_[p] ℝ≥0 := NormedField.valuation
  let a : ℝ≥0 := ⟨A, hA.le⟩
  have lo (i : ℕ) (hi : i < j) : v (F.coeff i) = a := by
    apply NNReal.eq
    exact (fu i).trans (low i hi)
  have hi (i : ℕ) (hij : j ≤ i) (hid : i ≤ F.natDegree) : v (F.coeff i) = 1 := by
    apply NNReal.eq
    exact (fu i).trans (high i hij (hid.trans_eq fd))
  have sj := root_on_local_face v hj (hd.trans_eq fd.symm) (A := a)
    (show 0 < a from hA) lo hi fe (show 0 < v u from hu) (show v u < 1 from hu1)
  have slope : A = ‖u‖ ^ j := congrArg NNReal.toReal sj
  let Q : ℚ_[p][X] := C (F.coeff 0)⁻¹ * F.comp (C u * X)
  have qs : Q.Splits := (Splits.C _).mul (hs.comp_of_natDegree_le_one
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have nq (i : ℕ) : ‖Q.coeff i‖ = ‖P.coeff i‖ * ‖u‖ ^ i / A := by
    simp only [Q, coeff_C_mul, comp_C_mul_X_coeff, norm_mul, norm_inv, norm_pow,
      fu, low 0 hj, div_eq_mul_inv]
    ring
  have q0 : ‖Q.coeff 0‖ = 1 := by rw [nq, low 0 hj, pow_zero, mul_one, div_self hA.ne']
  have qj : ‖Q.coeff j‖ = 1 := by
    rw [nq, high j le_rfl hd, one_mul, ← slope, div_self hA.ne']
  have qlt (i : ℕ) (nz : i ≠ 0) (nj : i ≠ j) : ‖Q.coeff i‖ < 1 := by
    rw [nq, div_lt_one hA]
    rcases lt_or_gt_of_ne nj with ltj | gtj
    · rw [low i ltj]
      have hp : ‖u‖ ^ i < 1 := by
        simpa using pow_lt_pow_right_of_lt_one₀ hu hu1 (Nat.pos_of_ne_zero nz)
      simpa using mul_lt_mul_of_pos_left hp hA
    · calc
        ‖P.coeff i‖ * ‖u‖ ^ i ≤ 1 * ‖u‖ ^ i :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (pow_nonneg hu.le _)
        _ < A := by rw [one_mul, slope]; exact pow_lt_pow_right_of_lt_one₀ hu hu1 gtj
  have liftQ : Q ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts Q).mpr
    intro i
    have hle : ‖Q.coeff i‖ ≤ 1 := by
      by_cases iz : i = 0
      · simpa [iz] using q0.le
      by_cases ij : i = j
      · simpa [ij] using qj.le
      exact (qlt i iz ij).le
    exact ⟨⟨Q.coeff i, hle⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts Q).mp liftQ
  have nr (i : ℕ) : ‖R.coeff i‖ = ‖Q.coeff i‖ := by
    have h := congrArg (fun f : ℚ_[p][X] => f.coeff i) hR
    change (R.map ι).coeff i = Q.coeff i at h
    rw [coeff_map] at h
    change ‖ι (R.coeff i)‖ = _
    rw [h]
  have unit_res (i : ℕ) (h : ‖Q.coeff i‖ = 1) : PadicInt.toZMod (R.coeff i) ≠ 0 := by
    intro hz'
    have hl := (face_reduction_zero_iff _).mp hz'
    rw [nr, h] at hl
    exact lt_irrefl _ hl
  apply divisor_of_binomial_reduction (K := ℚ_[p]) PadicInt.toZMod (P := R)
    (show (R.map ι).Splits from hR.symm ▸ qs) hj hjp (unit_res j qj) (unit_res 0 q0)
  ext i
  rw [coeff_map, coeff_add, coeff_C_mul_X_pow, coeff_C]
  by_cases ij : i = j
  · subst i
    simp [hj.ne']
  by_cases iz : i = 0
  · subst i
    simp [ij]
  simp only [if_neg ij, if_neg iz, zero_add]
  exact (face_reduction_zero_iff _).mpr ((nr i).trans_lt (qlt i iz ij))

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- The coefficient of degree `n-r` in the reciprocal-square node polynomial. -/
def jacobiFaceCoeff (K : Type*) [Field K] (n e : ℕ) (H : ℤ) (r : ℕ) : K :=
  (-1 : K)^r * (n.choose r : K) *
    (∏ i ∈ Finset.range r, ((H + 2 * (i : ℤ) : ℤ) : K)) /
    (∏ i ∈ Finset.range r, ((2*e + 1 + 2*i : ℕ) : K))

/-- The monic polynomial `S_H` with the rising-factorial quotient written as two products. -/
def jacobiFacePoly (K : Type*) [Field K] (n e : ℕ) (H : ℤ) : K[X] :=
  ∑ i ∈ Finset.range (n+1), monomial i (jacobiFaceCoeff K n e H (n-i))

theorem coeff_jacobiFacePoly (K : Type*) [Field K] (n e i : ℕ) (H : ℤ) :
    (jacobiFacePoly K n e H).coeff i = if i ≤ n then jacobiFaceCoeff K n e H (n-i) else 0 := by
  classical
  simp [jacobiFacePoly, finsetSum_coeff, coeff_monomial]

theorem map_jacobiFacePoly {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (n e : ℕ) (H : ℤ) : (jacobiFacePoly K n e H).map f = jacobiFacePoly L n e H := by
  classical
  have f2 : f 2 = 2 := by simpa only [one_add_one_eq_two, map_one] using f.map_add 1 1
  simp [jacobiFacePoly, Polynomial.map_sum, map_monomial, jacobiFaceCoeff, f2]

theorem jacobiFace_monic_degree (K : Type*) [Field K] (n e : ℕ) (H : ℤ) :
    IsMonicOfDegree (jacobiFacePoly K n e H) n := by
  apply (isMonicOfDegree_iff _ _).mpr
  constructor
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [coeff_jacobiFacePoly, hi.not_ge]
  · simp [coeff_jacobiFacePoly, jacobiFaceCoeff]

private theorem jacobiFace_exception_unique {p n e k i : ℕ} {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hk : k < n) (hi : i < n) (hne : i ≠ k)
    (div : (p : ℤ) ∣ H + 2*(k : ℤ)) : ¬(p : ℤ) ∣ H + 2*(i : ℤ) := by
  intro di
  rcases lt_or_gt_of_ne hne with ilt | igt
  · have hd := dvd_sub div di
    have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega
  · have hd := dvd_sub di div
    have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
    omega

/-- A product of `r` numerator factors has the norm of its unique nonunit factor
exactly when that factor has index below `r`. The denominator and binomial are units. -/
theorem jacobiFace_coeff_norm {p n e k r : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hk : k < n) (hr : r ≤ n)
    (div : (p : ℤ) ∣ H + 2*(k : ℤ)) :
    ‖jacobiFaceCoeff ℚ_[p] n e H r‖ =
      if k < r then ‖((H + 2*(k : ℤ) : ℤ) : ℚ_[p])‖ else 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hnp : n < p := by omega
  have chooseUnit : ‖(n.choose r : ℚ_[p])‖ = 1 := by
    apply Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr ?_)
    intro h
    have d : p ∣ n.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hr]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact hnp.not_ge (hp.dvd_factorial.mp d)
  have denom : (∏ i ∈ Finset.range r, ‖((2*e + 1 + 2*i : ℕ) : ℚ_[p])‖) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hir := Finset.mem_range.mp hi
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have num (i : ℕ) (hi : i ∈ Finset.range r) (hik : i ≠ k) :
      ‖((H + 2*(i : ℤ) : ℤ) : ℚ_[p])‖ = 1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    apply le_of_not_gt
    exact fun h => jacobiFace_exception_unique bound hk ((Finset.mem_range.mp hi).trans_le hr)
      hik div (Padic.norm_intCast_lt_one_iff.mp h)
  simp only [jacobiFaceCoeff, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    chooseUnit, one_mul, norm_prod, denom, div_one]
  split_ifs with h
  · exact Finset.prod_eq_single_of_mem k (Finset.mem_range.mpr h) num
  · exact Finset.prod_eq_one fun i hi => num i hi (by have := Finset.mem_range.mp hi; omega)

/-- A rational splitting of `S_H` forces `j ∣ p-1` whenever its progression contains
a nonzero multiple of `p` at index `n-j`. The integer `H` may be negative. -/
theorem jacobiFace_degree_dvd {p n e j : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hj : 0 < j) (hjn : j ≤ n)
    (div : (p : ℤ) ∣ H + 2*((n-j : ℕ) : ℤ)) (nz : H + 2*((n-j : ℕ) : ℤ) ≠ 0)
    (split : (jacobiFacePoly ℚ n e H).Splits) : j ∣ p-1 := by
  classical
  let F := jacobiFacePoly ℚ_[p] n e H
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let A := ‖((H + 2*((n-j : ℕ) : ℤ) : ℤ) : ℚ_[p])‖
  have a0 : 0 < A := norm_pos_iff.mpr (by exact_mod_cast nz)
  have a1 : A < 1 := Padic.norm_intCast_lt_one_iff.mpr div
  have normF (i : ℕ) (hi : i ≤ n) : ‖F.coeff i‖ = if i < j then A else 1 := by
    rw [show F = _ from rfl, coeff_jacobiFacePoly, if_pos hi,
      jacobiFace_coeff_norm (k := n-j) bound (by omega) (by omega) div]
    have he : n-j < n-i ↔ i < j := by omega
    simp only [he, A]
  have liftF : F ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts F).mpr
    intro i
    have hle : ‖F.coeff i‖ ≤ 1 := by
      by_cases hi : i ≤ n
      · rw [normF i hi]
        split_ifs <;> first | exact a1.le | rfl
      · simp [F, coeff_jacobiFacePoly, hi]
    exact ⟨⟨F.coeff i, hle⟩, rfl⟩
  obtain ⟨R, hR⟩ := (mem_lifts F).mp liftF
  have inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have fm : IsMonicOfDegree F n := jacobiFace_monic_degree _ _ _ _
  have rm : R.Monic := (inj.monic_map_iff).mpr (hR.symm ▸ fm.monic)
  have rd : R.natDegree = n := (rm.natDegree_map ι).symm.trans ((congrArg natDegree hR).trans fm.natDegree_eq)
  have rs : (R.map ι).Splits := by
    rw [hR, show F = _ from (map_jacobiFacePoly (algebraMap ℚ ℚ_[p]) n e H).symm]
    exact split.map _
  have normR (i : ℕ) : ‖R.coeff i‖ = ‖F.coeff i‖ := by
    change ‖ι (R.coeff i)‖ = _
    rw [← coeff_map, hR]
  apply divisor_of_padic_local_face rm rs hj (by omega) (by omega) a0 a1
  · intro i hi
    rw [normR, normF i (by omega), if_pos hi]
  · intro i hi hd
    rw [normR, normF i (by omega), if_neg (by omega)]

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem jacobi_face_successor (n e r : ℕ) (H : ℤ) (hr : r ≤ n) :
    ((r:ℝ)+1)*(2*e+1+2*r)*jacobiFaceCoeff ℝ n e H (r+1) =
      -((n:ℝ)-r)*((H:ℝ)+2*r)*jacobiFaceCoeff ℝ n e H r := by
  have bin : (n.choose (r+1):ℝ)*((r:ℝ)+1)=(n.choose r:ℝ)*((n:ℝ)-r) := by
    have cn := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n r)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hr] using cn
  let D : ℝ := ∏ i ∈ Finset.range r, ((2*e+1+2*i : ℕ):ℝ)
  let A : ℝ := ∏ i ∈ Finset.range r, ((H+2*(i:ℤ):ℤ):ℝ)
  let s : ℝ := (-1:ℝ)^r
  have d0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have f0 : (2*(e:ℝ)+1+2*r) ≠ 0 := by positivity
  simp only [jacobiFaceCoeff,Finset.prod_range_succ,pow_succ]
  change _ * (s * -1 * _ * (A * _) / (D * _)) = _ * (s * _ * A / D)
  push_cast
  calc
    _ = -(s*A*((H:ℝ)+2*r)/D)*((n.choose (r+1):ℝ)*((r:ℝ)+1)) := by
      field_simp [d0,f0] <;> ring
    _ = _ := by rw [bin]; ring

/-- The coefficients of the real nodal equation, read in parity order, give
the explicit rising-factorial formula used by the prime obstruction. -/
theorem jacobi_nodal_coefficients {P : ℝ[X]} (d n e : ℕ) (he : e ≤ 1)
    (ode : jacobiDefect ((d:ℝ)-1)
      ((2*(n:ℝ)+e)*(2*n+e+d-2)) P = 0) :
    ∀ r ≤ n, P.coeff (2*r+e) =
      P.coeff e * jacobiFaceCoeff ℝ n e ((d:ℤ)+2*n-2+2*e) r := by
  intro r
  induction r with
  | zero => simp [jacobiFaceCoeff]
  | succ r ih =>
    intro hr
    have hrn : r ≤ n := by omega
    have eqn := congrArg (fun p : ℝ[X] => p.coeff (2*r+e)) ode
    simp only [coeff_jacobiDefect,coeff_zero] at eqn
    rw [ih hrn] at eqn
    let H : ℤ := (d:ℤ)+2*n-2+2*e
    have step := jacobi_face_successor n e r H hrn
    dsimp [H] at step
    push_cast at eqn step
    have ij : 2*(r+1)+e = 2*r+e+2 := by omega
    rw [ij]
    have fpos : 2*((r:ℝ)+1)*(2*e+1+2*r) ≠ 0 := by positivity
    apply mul_left_cancel₀ fpos
    interval_cases e
    · push_cast at *
      linear_combination eqn - 2 * P.coeff 0 * step
    · push_cast at *
      linear_combination eqn - 2 * P.coeff 1 * step

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

theorem parity_polynomial_expansion {P : ℝ[X]} {n e : ℕ} (he : e ≤ 1)
    (deg : P.natDegree=2*n+e) (wrong : ∀ k, k%2 ≠ e → P.coeff k=0) :
    P = ∑ r ∈ Finset.range (n+1), monomial (2*r+e) (P.coeff (2*r+e)) := by
  classical
  ext k
  rw [finsetSum_coeff]
  by_cases good : k%2=e ∧ k ≤ 2*n+e
  · rw [Finset.sum_eq_single (k/2)]
    · rw [show 2*(k/2)+e=k by omega,coeff_monomial]; simp
    · intro r _ diff
      simp [coeff_monomial,show 2*r+e ≠ k by omega]
    · intro no
      have : k/2 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
      contradiction
  · have z : P.coeff k=0 := by
      by_cases h : k%2=e
      · apply coeff_eq_zero_of_natDegree_lt
        omega
      · exact wrong k h
    rw [z]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    have := Finset.mem_range.mp hr
    simp [coeff_monomial,show 2*r+e ≠ k by omega]

theorem reciprocal_root_descent {P : ℝ[X]} {n e : ℕ} {H : ℤ}
    (p0 : P ≠ 0) (spl : P.Splits)
    (sqrat : ∀ y : ℝ, P.eval y=0 → ∃ q : ℚ, (q:ℝ)=y^2)
    (expansion : P = ∑ r ∈ Finset.range (n+1),
      monomial (2*r+e) (P.coeff e * (jacobiFaceCoeff ℚ n e H r : ℝ))) :
    (jacobiFacePoly ℚ n e H).Splits := by
  let J := jacobiFacePoly ℚ n e H
  have transform (x : ℂ) (nz : x ≠ 0) :
      aeval x P = (P.coeff e : ℂ)* x^(2*n+e)*aeval ((x^2)⁻¹) J := by
    calc
      aeval x P = ∑ r ∈ Finset.range (n+1),
          (P.coeff e : ℂ)*(jacobiFaceCoeff ℚ n e H r : ℂ)*x^(2*r+e) := by
        conv_lhs => rw [expansion, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp [aeval_monomial]
      _ = _ := by
        simp only [J,jacobiFacePoly,map_sum,aeval_monomial,eq_ratCast,Finset.mul_sum]
        rw [← Finset.sum_range_reflect (fun r => (P.coeff e : ℂ) *
          (jacobiFaceCoeff ℚ n e H r : ℂ)*x^(2*r+e))]
        apply Finset.sum_congr rfl
        intro i hi
        have hn : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        simp only [Nat.add_sub_cancel]
        have power : x^(2*n+e) = x^(2*(n-i)+e)*(x^2)^i := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        rw [power,inv_pow]
        field_simp [nz] <;> ring
  apply Splits.of_splits_map_of_injective (algebraMap ℚ ℂ).injective (IsAlgClosed.splits _)
  intro z hz
  by_cases z0 : z=0
  · exact ⟨0,by simp [z0]⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (by decide : 0 < 2)
  have nz : x ≠ 0 := fun h => (inv_ne_zero z0) (by simpa [h] using hx.symm)
  have sz : (x^2)⁻¹ = z := by rw [hx,inv_inv]
  have jz : aeval z J = 0 := by
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots hz
  have px : (P.map (algebraMap ℝ ℂ)).IsRoot x := by
    rw [IsRoot.def,eval_map_algebraMap,transform x nz,sz,jz,mul_zero]
  obtain ⟨y,hy⟩ := spl.mem_range_of_isRoot p0 px
  have py : P.eval y=0 := by
    rw [← hy,IsRoot.def,eval_map_apply] at px
    exact (algebraMap ℝ ℂ).injective (px.trans (map_zero _).symm)
  obtain ⟨q,hq⟩ := sqrat y py
  refine ⟨q⁻¹,?_⟩
  rw [map_inv₀,← sz]
  congr 1
  rw [← hy,eq_ratCast]
  change (q:ℂ) = (y:ℂ)^2
  simpa only [Complex.ofReal_ratCast,Complex.ofReal_pow] using congrArg Complex.ofReal hq

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

private def stepProduct (a : ℚ) (r : ℕ) := ∏ i ∈ Finset.range r, (a+2*i)

private theorem stepProduct_last (a : ℚ) (r : ℕ) :
    stepProduct a (r+1) = stepProduct a r * (a+2*r) := Finset.prod_range_succ _ _

private theorem stepProduct_first (a : ℚ) (r : ℕ) :
    stepProduct a (r+1) = stepProduct (a+2) r * a := by
  rw [stepProduct, Finset.prod_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

private theorem stepProduct_pos {c : ℚ} (hc : 0 < c) (r : ℕ) : 0 < stepProduct c r := by
  apply Finset.prod_pos
  intro i _
  positivity

private def ratio (a c : ℚ) (r : ℕ) := stepProduct a r / stepProduct c r

private theorem ratio_first (a c : ℚ) (r : ℕ) :
    ratio a c (r+1) = a/c * ratio (a+2) (c+2) r := by
  simp only [ratio, stepProduct_first, mul_div_mul_comm]
  ring

private def transform (a c : ℚ) (n : ℕ) :=
  ∑ r ∈ Finset.range (n+1), (n.choose r : ℚ) * ((-1)^r * ratio a c r)

private theorem transform_succ (a c : ℚ) (n : ℕ) :
    transform a c (n+1) = transform a c n - a/c * transform (a+2) (c+2) n := by
  unfold transform
  rw [Finset.sum_choose_succ_mul (fun r _ => (-1)^r * ratio a c r), Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [ratio_first, pow_succ]
  ring

private theorem reflected_ratio_succ (a c : ℚ) (hc : 0 < c) (n : ℕ) :
    ratio (c-a) c n - a/c * ratio (c-a) (c+2) n = ratio (c-a) c (n+1) := by
  have hd0 := (stepProduct_pos hc n).ne'
  have hd1 := (stepProduct_pos (by linarith : 0 < c+2) n).ne'
  have hlast : 0 < c+2*(n : ℚ) := by positivity
  have pivot : stepProduct (c+2) n * c = stepProduct c n * (c+2*n) :=
    (stepProduct_first c n).symm.trans (stepProduct_last c n)
  simp only [ratio, stepProduct_last]
  field_simp [hd0, hd1, hc.ne', hlast.ne']
  linear_combination (a * stepProduct (c-a) n) * pivot

/-- Finite Chu--Vandermonde with step two. This evaluates the binomial transform
that occurs in every coefficient of `S_H(1-X)`. -/
theorem jacobi_reflection_sum (a c : ℚ) (hc : 0 < c) (n : ℕ) :
    (∑ r ∈ Finset.range (n+1), (n.choose r : ℚ) *
      ((-1)^r * ((∏ i ∈ Finset.range r, (a+2*i))/(∏ i ∈ Finset.range r, (c+2*i))))) =
    (∏ i ∈ Finset.range n, (c-a+2*i))/(∏ i ∈ Finset.range n, (c+2*i)) := by
  change transform a c n = ratio (c-a) c n
  induction n generalizing a c with
  | zero => simp [transform, ratio, stepProduct]
  | succ n ih =>
    rw [transform_succ, ih a c hc, ih (a+2) (c+2) (by linarith),
      show c+2-(a+2)=c-a by ring]
    exact reflected_ratio_succ a c hc n

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

private theorem mirror_power_coeff (k t : ℕ) :
    ((1-X : ℚ[X])^k).coeff t = (k.choose t : ℚ)*(-1)^t := by
  have he : ((1+X : ℚ[X])^k).comp (C (-1)*X) = (1-X)^k := by
    simp [pow_comp, add_comp, sub_eq_add_neg]
  rw [← he, comp_C_mul_X_coeff, coeff_one_add_X_pow]

theorem jacobi_reflection_polynomial (n e : ℕ) (H : ℤ) :
    (jacobiFacePoly ℚ n e H).comp (1-X) = C ((-1 : ℚ)^n)*jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H) := by
  classical
  let c : ℚ := 2*(e : ℚ)+1
  let q (a : ℚ) (r : ℕ) := (∏ i ∈ Finset.range r, (a+2*i))/(∏ i ∈ Finset.range r, (c+2*i))
  have jc (a : ℤ) (r : ℕ) : jacobiFaceCoeff ℚ n e a r = (-1)^r*(n.choose r : ℚ)*q a r := by
    simp [jacobiFaceCoeff, q, c, div_eq_mul_inv, mul_assoc]
  have hc : 0 < c := by dsimp [c]; positivity
  ext t
  have lhs : ((jacobiFacePoly ℚ n e H).comp (1-X)).coeff t =
      ∑ r ∈ Finset.range (n+1), jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t) := by
    simp only [jacobiFacePoly, sum_comp, monomial_comp, finsetSum_coeff, coeff_C_mul, mirror_power_coeff]
    rw [← Finset.sum_range_reflect (fun r => jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t))]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [show n-(n-i)=i by omega]
  rw [lhs, coeff_C_mul, coeff_jacobiFacePoly]
  by_cases ht : t ≤ n
  · rw [if_pos ht, jc]
    have scale (r : ℕ) (hr : r ≤ n) : (n.choose r : ℚ)*((n-r).choose t : ℚ) =
        (n.choose t : ℚ)*((n-t).choose r : ℚ) := by
      by_cases h : t ≤ n-r
      · have z := Nat.choose_mul (n := n) (k := n-r) (s := t) h
        rw [Nat.choose_symm hr, show n-r-t=n-t-r by omega,
          Nat.choose_symm (by omega : r ≤ n-t)] at z
        exact_mod_cast z
      · simp [Nat.choose_eq_zero_of_lt (by omega : n-r < t), Nat.choose_eq_zero_of_lt (by omega : n-t < r)]
    let v (r : ℕ) := ((n-t).choose r : ℚ)*((-1)^r*q H r)
    have hs : (∑ r ∈ Finset.range (n+1), jacobiFaceCoeff ℚ n e H r * (((n-r).choose t : ℚ)*(-1)^t)) =
        ((-1)^t*(n.choose t : ℚ))*∑ r ∈ Finset.range (n-t+1), v r := by
      have cut : (∑ r ∈ Finset.range (n-t+1), v r) = ∑ r ∈ Finset.range (n+1), v r := by
        apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
        intro i _ hi
        have h : n-t < i := by
          simp only [Finset.mem_range, not_lt] at hi
          omega
        simp [v, Nat.choose_eq_zero_of_lt h]
      rw [cut, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [jc]
      dsimp [v]
      linear_combination (-1 : ℚ)^r*q H r*(-1)^t * scale r (by have := Finset.mem_range.mp hr; omega)
    have vd : (∑ r ∈ Finset.range (n-t+1), v r) = q (c-H) (n-t) := jacobi_reflection_sum H c hc (n-t)
    have sig : (-1 : ℚ)^n * (-1)^(n-t) = (-1)^t := by
      rw [← pow_add, show n+(n-t)=2*(n-t)+t by omega, pow_add, pow_mul]
      norm_num
    rw [hs, vd, Nat.choose_symm ht, show ((2*(e : ℤ)+1-H : ℤ) : ℚ) = c-H by dsimp [c]; norm_cast]
    linear_combination -((n.choose t : ℚ)*q (c-H) (n-t))*sig
  · rw [if_neg ht, mul_zero]
    apply Finset.sum_eq_zero
    intro r _
    simp [Nat.choose_eq_zero_of_lt (by omega : n-r < t)]

theorem jacobi_reflected_splits {n e : ℕ} {H : ℤ} (s : (jacobiFacePoly ℚ n e H).Splits) :
    (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits := by
  have h := s.comp_of_natDegree_le_one (g := 1-X) ((natDegree_sub_le _ _).trans (by simp))
  rw [jacobi_reflection_polynomial] at h
  exact (splits_mul_iff_right (C_ne_zero.mpr (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0))) (Splits.C _)).mp h

end StiffArithmetic
end

noncomputable section
open Polynomial

namespace StiffArithmetic

variable {K : Type*} [CommRing K]

/-- Polynomial numerator of successive derivatives of a two-factor power. -/
def companion (s l : K[X]) : ℕ → K[X]
  | 0 => 1
  | j+1 => s * derivative (companion s l j) + (l - (j : K[X]) * derivative s) * companion s l j

/-- The usual iterates of formal differentiation. -/
def jet (P : K[X]) : ℕ → K[X]
  | 0 => P
  | j+1 => derivative (jet P j)

theorem companion_derivative (s l : K[X]) (N : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N) (j : ℕ) :
    derivative (companion s l (j+1)) =
      ((j : K[X])+1) * (C N - (j : K[X])) * companion s l j := by
  induction j with
  | zero => simp [companion, hl]
  | succ j ih =>
    change derivative (s * derivative (companion s l (j+1)) +
      (l - ((j+1:ℕ):K[X]) * derivative s) * companion s l (j+1)) = _
    rw [ih]
    simp only [derivative_add, derivative_mul, map_sub, derivative_natCast, derivative_one,
      derivative_C, Nat.cast_add, Nat.cast_one, hl, hs, ih, zero_mul, mul_zero, add_zero, zero_add,
      sub_zero]
    change _ = (((j:K[X])+1)+1) * (C N - ((j:K[X])+1)) *
      (s * derivative (companion s l j) + (l - (j:K[X]) * derivative s) * companion s l j)
    conv_lhs => rw [show companion s l (j+1) = s * derivative (companion s l j) +
      (l - (j:K[X])*derivative s) * companion s l j from rfl]
    ring

/-- Differentiating the affine first-order equation gives all its second-order consequences. -/
theorem jet_equation (s l P : K[X]) (N c : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N)
    (hP : s * derivative P - l*P = C c) (j : ℕ) :
    s * jet P (j+2) = (l - ((j:K[X])+1)*derivative s) * jet P (j+1) +
      (((j:K[X])+1) * (C N-(j:K[X]))) * jet P j := by
  induction j with
  | zero =>
    have h := congrArg (fun T : K[X] => derivative T) hP
    simp only [map_sub, derivative_mul, derivative_C, hl] at h
    simp only [Nat.cast_zero, zero_add, sub_zero, one_mul, jet]
    linear_combination h
  | succ j ih =>
    have h := congrArg (fun T : K[X] => derivative T) ih
    simp only [derivative_add, derivative_mul, map_sub, derivative_natCast, derivative_one,
      derivative_C, hl, hs, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at h
    change s * derivative (jet P (j+2)) = (l - (((j+1:ℕ):K[X])+1)*derivative s) *
      jet P (j+2) + ((((j+1:ℕ):K[X])+1)*(C N-((j+1:ℕ):K[X]))) * jet P (j+1)
    simp only [Nat.cast_add, Nat.cast_one]
    change derivative s * jet P (j+2) + s * derivative (jet P (j+2)) =
      (C N - (j+1:K[X])*2) * jet P (j+1) +
      (l-(j+1:K[X])*derivative s) * jet P (j+2) +
      ((j+1:K[X])*(C N-(j:K[X]))) * jet P (j+1) at h
    linear_combination h

/-- The normalized derivatives have a constant nonzero first-order remainder whenever
the scalar product below is nonzero. -/
def remainderScalar (N : K) : ℕ → K
  | 0 => 1
  | j+1 => -(((j:K)+1) * (N-(j:K))) * remainderScalar N j

theorem jet_remainder (s l P : K[X]) (N c : K)
    (hs : derivative (derivative s) = 2) (hl : derivative l = C N)
    (hP : s * derivative P - l*P = C c) (j : ℕ) :
    (s * companion s l j) * jet P (j+1) - companion s l (j+1) * jet P j =
      C (remainderScalar N j * c) := by
  induction j with
  | zero => simpa [companion, jet, remainderScalar] using hP
  | succ j ih =>
    have hh := jet_equation s l P N c hs hl hP j
    have hr := companion_derivative s l N hs hl j
    change (s * companion s l (j+1)) * jet P (j+2) -
      (s * derivative (companion s l (j+1)) + (l-((j+1:ℕ):K[X])*derivative s)*companion s l (j+1)) *
        jet P (j+1) = _
    rw [hr]
    simp only [remainderScalar, map_mul, map_neg, map_add, map_sub, map_one, C_eq_natCast,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    linear_combination (companion s l (j+1)) * hh -
      (((j:K[X])+1)*(C N-(j:K[X]))) * ih

/-- At a root of the companion the numerator in the first-order equation agrees with the
derivative of its leading polynomial. -/
theorem companion_root {s l : K[X]} {j : ℕ} {a : K}
    (h : (companion s l j).eval a = 0) :
    (companion s l (j+1)).eval a = (derivative (s * companion s l j)).eval a := by
  simp [companion, derivative_mul, h]


/-- Signed coefficients of the expansion at infinity of X^(N-i)(X-1)^i. -/
def signedBinom (i r : ℕ) : K := (-1)^r * (i.choose r : K)

/-- Horner form of the polynomial part of X^(N-i)(X-1)^i. -/
def truncBinom (i : ℕ) : ℕ → K[X]
  | 0 => 1
  | N+1 => X * truncBinom i N + C (signedBinom i (N+1))

theorem signedBinom_step {i r : ℕ} (hr : r ≤ i) :
    ((r:K)+1) * signedBinom i (r+1) = ((r:K) - (i:K)) * signedBinom i r := by
  have h := congrArg (fun t : ℕ => (t:K)) (Nat.choose_succ_right_eq i r)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hr] at h
  simp only [signedBinom, pow_succ]
  linear_combination -((-1:K)^r) * h

theorem truncBinom_equation {i N : ℕ} (hN : N ≤ i) :
    (X*(X-1)) * derivative (truncBinom i N : K[X]) -
      ((N:K[X])*X + ((i:K[X])-(N:K[X]))) * truncBinom i N =
      C (((N:K) - (i:K))*signedBinom i N) := by
  induction N with
  | zero => simp [truncBinom, signedBinom]
  | succ N ih =>
    have h := ih (by omega)
    have hb := congrArg (fun t : K => C t) (signedBinom_step (K:=K) (i:=i) (r:=N) (by omega))
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at h hb ⊢
    simp only [truncBinom, derivative_add, derivative_mul, derivative_X, derivative_C,
      one_mul, add_zero, Nat.cast_succ]
    linear_combination X * h - X * hb

theorem companion_natDegree_le [Nontrivial K] (s l : K[X]) (hs : s.natDegree ≤ 2)
    (hl : l.natDegree ≤ 1) (j : ℕ) : (companion s l j).natDegree ≤ j := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      simpa [companion] using hl
    have ha : (s * derivative (companion s l j)).natDegree ≤ j+1 := by
      have h := natDegree_mul_le (p:=s) (q:=derivative (companion s l j))
      have hd := natDegree_derivative_le (companion s l j)
      omega
    have hv : ((j:K[X])*derivative s).natDegree ≤ 1 := by
      have h := natDegree_mul_le (p:=(j:K[X])) (q:=derivative s)
      rw [natDegree_natCast] at h
      have hd := natDegree_derivative_le s
      omega
    have hm : (l-(j:K[X])*derivative s).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le hl hv)
    have hn : ((l-(j:K[X])*derivative s)*companion s l j).natDegree ≤ j+1 := by
      have h := natDegree_mul_le (p:=l-(j:K[X])*derivative s) (q:=companion s l j)
      omega
    exact (natDegree_add_le _ _).trans (max_le ha hn)

/-- The explicit truncated binomial and its derivatives have the required constant remainder. -/
theorem truncBinom_jet_remainder {i N : ℕ} (hN : N ≤ i) (j : ℕ) :
    let s : K[X] := X*(X-1)
    let l : K[X] := (N:K[X])*X + ((i:K[X])-(N:K[X]))
    let P : K[X] := truncBinom i N
    (s * companion s l j) * jet P (j+1) - companion s l (j+1) * jet P j =
      C (remainderScalar (N:K) j * (((N:K) - (i:K))*signedBinom i N)) := by
  dsimp only
  apply jet_remainder _ _ _ _ _
  · simp [derivative_mul]
    norm_num
  · simp [derivative_mul]
  · exact truncBinom_equation hN

section PositiveCharacteristic

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

private theorem cast_diff_ne_zero {a b : ℕ} (hab : a < b) (hbp : b < p) :
    (a:F) - (b:F) ≠ 0 := by
  intro hz
  exact hab.ne (CharP.natCast_injOn_Iio F p (lt_trans hab hbp) hbp (sub_eq_zero.mp hz))

private theorem stepScalar_ne_zero {N j : ℕ} (hj : j < N) (hN : N < p) :
    (((j:F)+1)*((N:F)-(j:F))) ≠ 0 := by
  apply mul_ne_zero
  · rw [← Nat.cast_succ]
    exact (CharP.cast_eq_zero_iff F p (j+1)).not.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
  · intro hh
    exact cast_diff_ne_zero (F:=F) hj hN (sub_eq_zero.mpr (sub_eq_zero.mp hh).symm)

theorem remainderScalar_ne_zero {N j : ℕ} (hj : j ≤ N) (hN : N < p) :
    remainderScalar (N:F) j ≠ 0 := by
  induction j with
  | zero => simp [remainderScalar]
  | succ j ih =>
    exact mul_ne_zero (neg_ne_zero.mpr (stepScalar_ne_zero (by omega) hN)) (ih (by omega))

theorem signedBinom_ne_zero {i N : ℕ} (hNi : N ≤ i) (hip : i < p) :
    (signedBinom i N : F) ≠ 0 := by
  induction N with
  | zero => simp [signedBinom]
  | succ N ih =>
    intro hz
    have h := signedBinom_step (K:=F) (i:=i) (r:=N) (by omega)
    rw [hz, mul_zero] at h
    exact mul_ne_zero (cast_diff_ne_zero (by omega) hip) (ih (by omega)) h.symm

theorem genericScalar_ne_zero {i N j : ℕ} (hNi : N < i) (hip : i < p) (hj : j ≤ N) :
    (remainderScalar (N:F) j * (((N:F)-(i:F))*signedBinom i N)) ≠ 0 :=
  mul_ne_zero (remainderScalar_ne_zero hj (lt_trans hNi hip))
    (mul_ne_zero (cast_diff_ne_zero hNi hip) (signedBinom_ne_zero hNi.le hip))

theorem companion_ne_zero {N j : ℕ} (s l : F[X]) (hs : derivative (derivative s) = 2)
    (hl : derivative l = C (N:F)) (hN : N < p) (hj : j ≤ N) :
    companion s l j ≠ 0 := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    intro hz
    have hd := companion_derivative s l (N:F) hs hl j
    rw [hz, derivative_zero] at hd
    have hn : (C (((j:F)+1)*((N:F)-(j:F))) : F[X]) ≠ 0 :=
      C_ne_zero.mpr (stepScalar_ne_zero (by omega) hN)
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at hn
    exact mul_ne_zero hn (ih (by omega)) hd.symm

/-- Positive companion index gives an algebraic root with the two local values used by
the finite-field obstruction. This theorem can be applied in an algebraic closure. -/
theorem generic_eval_witness [IsAlgClosed F] {i N j : ℕ}
    (hNi : N < i) (hip : i < p) (hpos : 0 < j) (hj : j ≤ N) :
    let s : F[X] := X*(X-1)
    let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
    let A := s * companion s l j
    let B := companion s l (j+1)
    ∃ a : F, A.eval a = 0 ∧ B.eval a = (derivative A).eval a ∧ B.eval a ≠ 0 := by
  let s : F[X] := X*(X-1)
  let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
  have hs : derivative (derivative s) = 2 := by simp [s, derivative_mul]; norm_num
  have hl : derivative l = C (N:F) := by simp [l, derivative_mul]
  have hd : derivative (companion s l j) ≠ 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [companion_derivative s l (N:F) hs hl t]
    have hn : (C (((t:F)+1)*((N:F)-(t:F))) : F[X]) ≠ 0 :=
      C_ne_zero.mpr (stepScalar_ne_zero (by omega) (lt_trans hNi hip))
    simp only [map_mul, map_sub, map_add, map_one, C_eq_natCast] at hn
    exact mul_ne_zero hn (companion_ne_zero s l hs hl (lt_trans hNi hip) (by omega))
  have hdeg : (companion s l j).degree ≠ 0 := fun he =>
    hd (derivative_of_natDegree_zero (natDegree_eq_zero_iff_degree_le_zero.mpr he.le))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (companion s l j) hdeg
  change (companion s l j).eval a = 0 at ha
  refine ⟨a, by simp [s,l] at ha ⊢; exact Or.inr ha, companion_root ha, ?_⟩
  intro hzero
  have hrem := congrArg (fun T : F[X] => T.eval a)
    (truncBinom_jet_remainder (K:=F) hNi.le j)
  change ((s * companion s l j) * jet (truncBinom i N) (j+1) -
    companion s l (j+1) * jet (truncBinom i N) j).eval a = _ at hrem
  change (companion s l (j+1)).eval a = 0 at hzero
  simp only [eval_sub, eval_mul, eval_C, ha, hzero, mul_zero, zero_mul, sub_zero] at hrem
  exact genericScalar_ne_zero hNi hip hj hrem.symm


/-- A nonconstant common divisor of A and A'-B detects the obstruction over the base field. -/
theorem divisor_pole_obstruction (A B R f g : F[X]) (c : F) (hc : c ≠ 0)
    (h6 : (6:F) ≠ 0) (hr : R.natDegree ≠ 0) (hRA : R ∣ A) (hRB : R ∣ derivative A-B)
    (ode : A*g-B*f = C c) : ¬ A ∣ (2*B+derivative A)*(B+derivative A) := by
  obtain ⟨s,hs⟩ := hRA
  obtain ⟨v,hv⟩ := hRB
  rintro ⟨u,hu⟩
  have dA : derivative A = B + R*v := by linear_combination hv
  rw [dA,hs] at hu
  have rel : 6*B^2 = R*(s*u-5*B*v-R*v^2) := by linear_combination hu
  have divis : R ∣ C (6*c^2) := by
    refine ⟨6*R*(s*g)^2-12*s*g*B*f+(s*u-5*B*v-R*v^2)*f^2, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← ode, hs]
    linear_combination (f^2)*rel
  have hd := natDegree_le_of_dvd divis (C_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 2 hc)))
  rw [natDegree_C] at hd
  exact hr (Nat.eq_zero_of_le_zero hd)

theorem companion_dvd_difference (s l : F[X]) (j : ℕ) :
    companion s l j ∣ derivative (s*companion s l j)-companion s l (j+1) := by
  refine ⟨((j:F[X])+1)*derivative s-l, ?_⟩
  change derivative (s*companion s l j) -
    (s*derivative (companion s l j)+(l-(j:F[X])*derivative s)*companion s l j) = _
  rw [derivative_mul]
  ring

theorem companion_natDegree_eq {N j : ℕ} (s l : F[X])
    (hds : derivative (derivative s) = 2) (hdl : derivative l = C (N:F))
    (hs : s.natDegree ≤ 2) (hl : l.natDegree ≤ 1) (hNp : N < p) (hj : j ≤ N) :
    (companion s l j).natDegree = j := by
  induction j with
  | zero => simp [companion]
  | succ j ih =>
    have hn := stepScalar_ne_zero (F:=F) (j:=j) (by omega) hNp
    have hh : derivative (companion s l (j+1)) =
        C (((j:F)+1)*((N:F)-(j:F))) * companion s l j := by
      simpa only [map_mul,map_sub,map_add,map_one,C_eq_natCast] using
        companion_derivative s l (N:F) hds hdl j
    have dh : (derivative (companion s l (j+1))).natDegree = j := by
      rw [hh,natDegree_C_mul hn,ih (by omega)]
    have hpos : (companion s l (j+1)).natDegree ≠ 0 := by
      intro hz
      have t := derivative_of_natDegree_zero hz
      rw [hh] at t
      exact mul_ne_zero (C_ne_zero.mpr hn) (companion_ne_zero s l hds hdl hNp (by omega)) t
    have upper := companion_natDegree_le s l hs hl (j+1)
    have lower := natDegree_derivative_le (companion s l (j+1))
    omega

theorem truncBinom_natDegree (i N : ℕ) :
    (truncBinom i N : F[X]) ≠ 0 ∧ (truncBinom i N : F[X]).natDegree = N := by
  induction N with
  | zero => simp [truncBinom]
  | succ N ih =>
    have hh : (X*(truncBinom i N : F[X])).natDegree = N+1 := by
      rw [natDegree_mul X_ne_zero ih.1,natDegree_X,ih.2]
      omega
    have d : (truncBinom i (N+1) : F[X]).natDegree = N+1 := by
      change (_+C _).natDegree = _
      rw [natDegree_add_eq_left_of_natDegree_lt,hh]
      rw [natDegree_C,hh]
      omega
    exact ⟨fun hz => by rw [hz,natDegree_zero] at d; omega,d⟩

theorem jet_natDegree_of_lt {P : F[X]} {N j : ℕ} (hP : P.natDegree = N)
    (hNp : N < p) (hj : j ≤ N) : (jet P j).natDegree = N-j := by
  induction j with
  | zero => simpa [jet] using hP
  | succ j ih =>
    let Q := jet P j
    have hd : Q.natDegree = N-j := ih (by omega)
    have hp : 0 < Q.natDegree := by omega
    have he : Q.natDegree-1+1 = Q.natDegree := by omega
    have hn : (Q.natDegree:F) ≠ 0 :=
      (CharP.cast_eq_zero_iff F p _).not.mpr (Nat.not_dvd_of_pos_of_lt hp (by omega))
    have hc : (derivative Q).coeff (Q.natDegree-1) ≠ 0 := by
      rw [coeff_derivative, he, ← Nat.cast_add_one, he, coeff_natDegree]
      apply mul_ne_zero (leadingCoeff_ne_zero.mpr _) hn
      intro hz
      simp [hz] at hp
    have hl := le_natDegree_of_ne_zero hc
    have hu := natDegree_derivative_le Q
    change (derivative Q).natDegree = _
    omega

/-- Concrete polynomial data for the generic prime obstruction. The input polynomial is
the unnormalized derivative of the truncation, a nonzero scalar multiple of the node polynomial. -/
theorem generic_polynomial_data {i N j : ℕ} (hNi : N < i) (hip : i < p)
    (hpos : 0 < j) (hj : j+1 ≤ N) (hsmall : 2*j+3 < N-j) :
    let f := jet (truncBinom i N : F[X]) j
    f.natDegree = N-j ∧ f ≠ 0 ∧
    ∃ (A B R : F[X]) (c : F), c ≠ 0 ∧ A ≠ 0 ∧
      A.natDegree+B.natDegree < f.natDegree ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative f-B*f = C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let s : F[X] := X*(X-1)
  let l : F[X] := (N:F[X])*X + ((i:F[X])-(N:F[X]))
  let f := jet (truncBinom i N : F[X]) j
  have hs : derivative (derivative s) = 2 := by simp [s, derivative_mul]; norm_num
  have hl : derivative l = C (N:F) := by simp [l, derivative_mul]
  have hns : s.natDegree ≤ 2 := by
    dsimp [s]
    compute_degree
  have hnl : l.natDegree ≤ 1 := by
    dsimp [l]
    compute_degree
  have hn := lt_trans hNi hip
  have dr := companion_natDegree_eq s l hs hl hns hnl hn (j:=j) (by omega)
  have db := companion_natDegree_eq s l hs hl hns hnl hn hj
  have df : f.natDegree = N-j := jet_natDegree_of_lt (truncBinom_natDegree i N).2 hn (by omega)
  refine ⟨df, fun hz => by change f=0 at hz; rw [hz,natDegree_zero] at df; omega, ?_⟩
  refine ⟨s*companion s l j, companion s l (j+1), companion s l j, _,
    genericScalar_ne_zero hNi hip (by omega : j ≤ N), ?_, ?_, ?_,
    truncBinom_jet_remainder hNi.le j, by omega, dvd_mul_left _ _, companion_dvd_difference _ _ _⟩
  · apply mul_ne_zero
    · exact mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1:F))
    · exact companion_ne_zero s l hs hl hn (by omega)
  · have ds := natDegree_mul_le (p:=s) (q:=companion s l j)
    change _ < f.natDegree
    omega
  · have ds := natDegree_mul_le (p:=s) (q:=companion s l j)
    have dd := natDegree_derivative_le (s*companion s l j)
    omega
end PositiveCharacteristic

theorem truncBinom_coeff {i N r : ℕ} (hr : r ≤ N) :
    (truncBinom i N : K[X]).coeff (N-r) = signedBinom i r := by
  induction N with
  | zero =>
    obtain rfl : r=0 := by omega
    simp [truncBinom,signedBinom]
  | succ N ih =>
    by_cases hb : r ≤ N
    · have he : N+1-r = (N-r)+1 := by omega
      simp [truncBinom,he,coeff_X_mul,ih hb]
    · obtain rfl : r=N+1 := by omega
      simp [truncBinom]

theorem jet_eq_iterate (P : K[X]) (j : ℕ) : jet P j = derivative^[j] P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [jet,Function.iterate_succ_apply',ih]

theorem descFactorial_choose_swap (N j r : ℕ) :
    (N-r).descFactorial j * N.choose r = N.descFactorial j * (N-j).choose r := by
  have hr := Nat.choose_mul (n:=N) (k:=r+j) (s:=r) (by omega)
  have hj := Nat.choose_mul (n:=N) (k:=r+j) (s:=j) (by omega)
  rw [Nat.choose_symm_add (a:=r) (b:=j)] at hr
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hr hj
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  nlinarith only [congrArg (fun x : ℕ => j.factorial*x) (hr.symm.trans hj)]

theorem jet_coeff_cross {i N j r : ℕ} (hj : j ≤ N) (hr : r ≤ N-j) :
    (jet (truncBinom i N : K[X]) j).coeff (N-j-r) * (N.choose r:K) =
      (N.descFactorial j:K) * signedBinom i r * ((N-j).choose r:K) := by
  rw [jet_eq_iterate,coeff_iterate_derivative,show N-j-r+j=N-r by omega,truncBinom_coeff (by omega),
    nsmul_eq_mul]
  have h := congrArg (fun x : ℕ => (x:K)) (descFactorial_choose_swap N j r)
  simp only [Nat.cast_mul] at h
  linear_combination signedBinom i r * h

/-- Polynomial used in the public reduction, including its Fermat-power inverse. -/
def nodePolynomial (p n N i : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ Finset.range (n+1), C ((-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) *
      (N.choose r:ZMod p)^(p-2)) * X^(n-r)

theorem nodePolynomial_coeff {p n N i r : ℕ} (hr : r ≤ n) :
    (nodePolynomial p n N i).coeff (n-r) =
      (-1:ZMod p)^r * (n.choose r:ZMod p) * (i.choose r:ZMod p) * (N.choose r:ZMod p)^(p-2) := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b hb hbr
    have hb' := Finset.mem_range.mp hb
    simp [show n-r ≠ n-b by omega]
  · simp [Finset.mem_range,hr]

theorem nodePolynomial_coeff_gt {p n N i t : ℕ} (ht : n < t) :
    (nodePolynomial p n N i).coeff t = 0 := by
  classical
  simp only [nodePolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro b _
  simp [show t ≠ n-b by omega]

theorem jet_eq_scaled_node {p i N j : ℕ} [Fact p.Prime] (hNp : N < p) (hj : j ≤ N) :
    jet (truncBinom i N : (ZMod p)[X]) j =
      C (N.descFactorial j : ZMod p) * nodePolynomial p (N-j) N i := by
  ext t
  rw [coeff_C_mul]
  by_cases ht : t ≤ N-j
  · let r := N-j-t
    have hr : r ≤ N-j := by dsimp [r]; omega
    have he : N-j-r=t := by dsimp [r]; omega
    rw [← he,nodePolynomial_coeff hr]
    have h := jet_coeff_cross (K:=ZMod p) (i:=i) hj hr
    have hn : (N.choose r : ZMod p) ≠ 0 := by
      have hh := signedBinom_ne_zero (F:=ZMod p) (by omega : r ≤ N) hNp
      exact right_ne_zero_of_mul hh
    have hp : p.Prime := Fact.out
    have hinv : (N.choose r:ZMod p)*(N.choose r:ZMod p)^(p-2) = 1 := by
      rw [← pow_succ',show p-2+1=p-1 by have := hp.two_le; omega]
      exact ZMod.pow_card_sub_one_eq_one hn
    simp only [signedBinom] at h
    linear_combination (N.choose r:ZMod p)^(p-2)*h -
      (jet (truncBinom i N : (ZMod p)[X]) j).coeff (N-j-r)*hinv
  · have hd := jet_natDegree_of_lt (F:=ZMod p) (truncBinom_natDegree i N).2 hNp hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega),nodePolynomial_coeff_gt (by omega),mul_zero]

theorem node_polynomial_data {p i N j : ℕ} [Fact p.Prime] (hNi : N < i) (hip : i < p)
    (hpos : 0 < j) (hj : j+1 ≤ N) (hsmall : 2*j+3 < N-j) :
    let f := nodePolynomial p (N-j) N i
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p), c ≠ 0 ∧ A ≠ 0 ∧ f.natDegree=N-j ∧
      A.natDegree+B.natDegree < N-j ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative f-B*f=C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let f := nodePolynomial p (N-j) N i
  let z : ZMod p := N.descFactorial j
  have hscale : jet (truncBinom i N : (ZMod p)[X]) j = C z*f :=
    jet_eq_scaled_node (lt_trans hNi hip) (by omega)
  obtain ⟨hd, hne, A, B, R, c, hc, hA, hsum, hdA, heq, hR, hRA, hRB⟩ :=
    generic_polynomial_data (F:=ZMod p) hNi hip hpos hj hsmall
  have hz : z ≠ 0 := by
    intro h
    apply hne
    rw [hscale,h,map_zero,zero_mul]
  have hd' : f.natDegree = N-j := by simpa only [hscale,natDegree_C_mul hz] using hd
  refine ⟨A,B,R,c/z,div_ne_zero hc hz,hA,hd',by simpa only [hd] using hsum,hdA,?_,hR,hRA,hRB⟩
  rw [hscale,derivative_C_mul] at heq
  change A*derivative f-B*f = C (c/z)
  apply mul_left_cancel₀ (C_ne_zero.mpr hz)
  have hc' : C z*C (c/z) = C c := by rw [← C_mul,mul_div_cancel₀ c hz]
  rw [hc']
  linear_combination heq

/-- The fourth bridge in the proposed reduction, on its literal Fermat-normalized polynomial. -/
theorem normalized_H4 (m p : ℕ) (_hm : 11 ≤ m) (hp : p.Prime) (_hp3 : 3 < p) :
    let n := m/2
    let N := (p-1)/2-m%2
    let k := N-n
    let f : ℕ → (ZMod p)[X] := fun i => nodePolynomial p n N i
    1 ≤ k → 2*k+3 < n → ∀ i : ℕ, N < i → i < p →
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p), c ≠ 0 ∧ A ≠ 0 ∧ (f i).natDegree=n ∧
      A.natDegree+B.natDegree < n ∧ (derivative A).natDegree ≤ B.natDegree ∧
      A*derivative (f i)-B*(f i)=C c ∧ R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B := by
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro hk hsmall i hNi hip
  let n := m/2
  let N := (p-1)/2-m%2
  let k := N-n
  change 1 ≤ k at hk
  change 2*k+3 < n at hsmall
  change N < i at hNi
  have hkn : k = N-n := rfl
  have e : N-k=n := by omega
  simpa only [e] using node_polynomial_data (p:=p) hNi hip (j:=k) hk (by omega) (by omega)
end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

private theorem jacobi_residue_exists {p : ℕ} [Fact p.Prime] (hp : 2 < p) (H : ℤ) :
    ∃ i : ℕ, i < p ∧ (p : ℤ) ∣ H + 2*(i : ℤ) := by
  let x : ZMod p := -(H : ZMod p)/2
  refine ⟨x.val, x.val_lt, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hn : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  dsimp [x]
  field_simp [hn] <;> ring

/-- The two congruences in the order certificate, for the original and reflected
Jacobi parameters in dimension `d`. -/
theorem jacobi_residue_divisors {p d n e : ℕ} [Fact p.Prime] (hd : 3 ≤ d) (hn : 3 ≤ n)
    (bound : 2*n+2*e-1 < p) (H : ℤ) (param : H = (d : ℤ)+2*n-2+2*e)
    (s : (jacobiFacePoly ℚ n e H).Splits)
    (s' : (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits)
    {i : ℕ} (residue : (p : ℤ) ∣ H+2*(i : ℤ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n →
      (i+j=n ∨ i=((p-1)/2-e-n)+j) → j ∣ p-1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
  intro j hj hjn branches
  rcases branches with h | h
  · apply jacobiFace_degree_dvd bound (by omega) hjn _ _ s
    · simpa [show n-j=i by omega] using residue
    · omega
  · apply jacobiFace_degree_dvd bound (by omega) hjn _ _ s'
    · have he : (2*(e : ℤ)+1-H)+2*((n-j : ℕ) : ℤ) = (p : ℤ) - (H+2*(i : ℤ)) := by omega
      rw [he]
      exact dvd_sub (dvd_refl _) residue
    · omega

private theorem jacobi_progression_product {K : Type*} [Field K] (a r : ℕ) :
    (∏ q ∈ Finset.range r, (2*(q : K)-2*(a : K))) = (-2 : K)^r * (a.descFactorial r : K) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, pow_succ]
    by_cases h : r ≤ a
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
      ring
    · rw [Nat.descFactorial_of_lt (by omega : a < r), Nat.descFactorial_of_lt (by omega : a < r+1)]
      simp

/-- Modulo `p`, the finite-field node polynomial in H2 is exactly `S_H`. -/
theorem jacobiFace_eq_nodePolynomial {p n e N i : ℕ} [Fact p.Prime] {H : ℤ}
    (hp : 2 < p) (hn : n ≤ N) (hN : N < p) (paramN : 2*N+2*e+1=p)
    (ri : (p : ℤ) ∣ H+2*(i : ℤ)) : jacobiFacePoly (ZMod p) n e H = nodePolynomial p n N i := by
  classical
  have hp' : p.Prime := Fact.out
  have two : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hHi : (H : ZMod p)+2*(i : ZMod p)=0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ri
  have hNe : 2*(N : ZMod p)+2*(e : ZMod p)+1=0 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) paramN
    simpa using h
  ext t
  by_cases ht : t ≤ n
  · let r := n-t
    have hr : r ≤ n := by dsimp [r]; omega
    have hrt : n-r=t := by dsimp [r]; omega
    have c := nodePolynomial_coeff (p := p) (N := N) (i := i) hr
    rw [hrt] at c
    rw [coeff_jacobiFacePoly, if_pos ht, c]
    change jacobiFaceCoeff (ZMod p) n e H r = _
    have num : (∏ q ∈ Finset.range r, ((H + 2*(q : ℤ) : ℤ) : ZMod p)) =
        (-2 : ZMod p)^r * (i.descFactorial r : ZMod p) := by
      rw [← jacobi_progression_product]
      apply Finset.prod_congr rfl
      intro q _
      push_cast
      linear_combination hHi
    have den : (∏ q ∈ Finset.range r, ((2*e+1+2*q : ℕ) : ZMod p)) =
        (-2 : ZMod p)^r * (N.descFactorial r : ZMod p) := by
      rw [← jacobi_progression_product]
      apply Finset.prod_congr rfl
      intro q _
      push_cast
      linear_combination hNe
    have fac : (r.factorial : ZMod p) ≠ 0 := (CharP.cast_eq_zero_iff _ p _).not.mpr
      (fun h => (by omega : r < p).not_ge (hp'.dvd_factorial.mp h))
    have ch : (N.choose r : ZMod p) ≠ 0 :=
      right_ne_zero_of_mul (signedBinom_ne_zero (F := ZMod p) (hr.trans hn) hN)
    have cn : (N.choose r : ZMod p)*(N.choose r : ZMod p)^(p-2) = 1 := by
      rw [← pow_succ', show p-2+1=p-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ch
    rw [jacobiFaceCoeff, num, den, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul]
    have s : (-2 : ZMod p)^r ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr two)
    apply (div_eq_iff (mul_ne_zero s (mul_ne_zero fac ch))).mpr
    linear_combination -((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
      (-2 : ZMod p)^r * (r.factorial : ZMod p)) * cn
  · rw [coeff_jacobiFacePoly, if_neg ht, nodePolynomial_coeff_gt (by omega)]

private def jacobiNumerator (n r : ℕ) (H : ℤ) : ℤ :=
  (-1)^r * (n.choose r : ℤ) * ∏ i ∈ Finset.range r, (H+2*(i : ℤ))

private def jacobiDenominator (e r : ℕ) : ℕ := ∏ i ∈ Finset.range r, (2*e+1+2*i)

private theorem jacobi_quotient (K : Type*) [Field K] (n e r : ℕ) (H : ℤ) :
    jacobiFaceCoeff K n e H r = (jacobiNumerator n r H : K)/(jacobiDenominator e r : K) := by
  simp [jacobiFaceCoeff, jacobiNumerator, jacobiDenominator]

/-- Reducing the rationally split polynomial preserves splitting. Multiplying each
coefficient by its integral denominator identifies its reduction even when the
numerator vanishes modulo the prime. -/
theorem jacobiFace_splits_mod {p n e : ℕ} [Fact p.Prime] {H : ℤ}
    (bound : 2*n+2*e-1 < p) (hs : (jacobiFacePoly ℚ n e H).Splits) :
    (jacobiFacePoly (ZMod p) n e H).Splits := by
  classical
  let ι := algebraMap ℤ_[p] ℚ_[p]
  let F := jacobiFacePoly ℚ_[p] n e H
  have hden (r : ℕ) (hr : r ≤ n) : (jacobiDenominator e r : ZMod p) ≠ 0 := by
    rw [jacobiDenominator, Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hir := Finset.mem_range.mp hi
    exact (CharP.cast_eq_zero_iff _ p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hnorm (r : ℕ) (hr : r ≤ n) : ‖(jacobiDenominator e r : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      ((CharP.cast_eq_zero_iff (ZMod p) p _).not.mp (hden r hr)))
  have lf : F ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts F).mpr
    intro i
    refine ⟨⟨F.coeff i, ?_⟩, rfl⟩
    by_cases hi : i ≤ n
    · rw [show F = _ from rfl, coeff_jacobiFacePoly, if_pos hi, jacobi_quotient, norm_div,
        hnorm _ (Nat.sub_le _ _), div_one]
      exact Padic.norm_int_le_one _
    · simp [F, coeff_jacobiFacePoly, hi]
  obtain ⟨R,hR⟩ := (mem_lifts F).mp lf
  have fs : (R.map ι).Splits := by
    rw [hR, show F = _ from (map_jacobiFacePoly (algebraMap ℚ ℚ_[p]) n e H).symm]
    exact hs.map _
  have hc (i : ℕ) : ι (R.coeff i) = (jacobiFacePoly ℚ_[p] n e H).coeff i := by
    rw [← coeff_map, hR]
  have eq : R.map PadicInt.toZMod = jacobiFacePoly (ZMod p) n e H := by
    ext i
    rw [coeff_map, coeff_jacobiFacePoly]
    by_cases hi : i ≤ n
    · rw [if_pos hi, jacobi_quotient]
      let r := n-i
      have hpD : (jacobiDenominator e r : ℚ_[p]) ≠ 0 := by
        intro h
        have hu := hnorm r (Nat.sub_le _ _)
        simp [h] at hu
      have rel : R.coeff i * (jacobiDenominator e r : ℤ_[p]) = (jacobiNumerator n r H : ℤ_[p]) := by
        apply IsFractionRing.injective ℤ_[p] ℚ_[p]
        change ι _ = ι _
        rw [map_mul, map_natCast, map_intCast, hc i, coeff_jacobiFacePoly, if_pos hi, jacobi_quotient]
        exact div_mul_cancel₀ _ hpD
      apply (eq_div_iff (hden r (Nat.sub_le _ _))).mpr
      simpa only [map_mul, map_natCast, map_intCast] using congrArg PadicInt.toZMod rel
    · rw [if_neg hi]
      have rc : R.coeff i = 0 := by
        apply IsFractionRing.injective ℤ_[p] ℚ_[p]
        change ι _ = ι _
        rw [map_zero, hc i, coeff_jacobiFacePoly, if_neg hi]
      rw [rc, map_zero]
  rw [← eq]
  exact splits_after_reduction (K := ℚ_[p]) _ R fs

/-- All arithmetic claims in H2 follow from rational splitting at the dimension
parameter and its reflection. -/
theorem jacobi_arithmetic_certificate {p d n e : ℕ} [Fact p.Prime] (hd : 3 ≤ d) (hn : 3 ≤ n)
    (bound : 2*n+2*e-1 < p) (H : ℤ) (param : H = (d : ℤ)+2*n-2+2*e)
    (s : (jacobiFacePoly ℚ n e H).Splits)
    (s' : (jacobiFacePoly ℚ n e (2*(e : ℤ)+1-H)).Splits) :
    ∃ i : ℕ, i < p ∧ (nodePolynomial p n ((p-1)/2-e) i).Splits ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ n → (i+j=n ∨ i=((p-1)/2-e-n)+j) → j ∣ p-1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨i,hi,hri⟩ := jacobi_residue_exists (p := p) (by omega) H
  refine ⟨i, hi, ?_, jacobi_residue_divisors hd hn bound H param s s' hri⟩
  rw [← jacobiFace_eq_nodePolynomial (H := H) (e := e) (by omega) (by omega) (by omega)
    (by omega) hri]
  exact jacobiFace_splits_mod bound s

end StiffArithmetic
end

noncomputable section
namespace StiffArithmetic
open OMA.R_arxiv_2504_17184_R1

/-- The geometric input, in characteristic zero, has no prime-dependent clauses. -/
def rational_node_splittings : Prop := ∀ d m : ℕ, 3 ≤ d → 11 ≤ m →
  (∃ pts : Finset (EuclideanSpace ℝ (Fin d)), OMA.S_arxiv_2504_17184.IsStiff d m pts) →
  let n := m/2
  let e := m%2
  let H : ℤ := (d : ℤ)+2*n-2+2*e
  (jacobiFacePoly ℚ n e H).Splits ∧ (jacobiFacePoly ℚ n e (2*(e:ℤ)+1-H)).Splits

theorem arithmetic_of_rational_nodes (geom : rational_node_splittings) : H2 := by
  intro d m hd hm ex p hp bound
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨original,reflected⟩ := geom d m hd hm ex
  exact jacobi_arithmetic_certificate hd (n := m/2) (e := m%2) (by omega) bound _ rfl original reflected

end StiffArithmetic
end

noncomputable section
namespace StiffArithmetic
open OMA.R_arxiv_2504_17184_R1

def rational_reciprocal_nodes : Prop := ∀ d m : ℕ, 3 ≤ d → 11 ≤ m →
  (∃ pts : Finset (EuclideanSpace ℝ (Fin d)), OMA.S_arxiv_2504_17184.IsStiff d m pts) →
  let n := m/2
  let e := m%2
  (jacobiFacePoly ℚ n e ((d : ℤ)+2*n-2+2*e)).Splits

end StiffArithmetic
end

noncomputable section
open Polynomial
namespace StiffArithmetic

/-- Every hypothetical stiff design in the target range yields the rational
splitting required by the local prime obstruction. -/
theorem geometry_reciprocal_nodes : rational_reciprocal_nodes := by
  classical
  intro d m hd hm ⟨pts,stiff⟩
  obtain ⟨_,S,w,_,_,card,pos,mass,pearson,_⟩ := stiff_pearson_rule (by omega) stiff
  let n := m/2
  let e := m%2
  let H : ℤ := (d:ℤ)+2*n-2+2*e
  let b : ℚ := (d:ℚ)-1
  let P := nodalPolynomial S
  have he : e ≤ 1 := by dsimp [e]; omega
  have nm : 2*n+e=m := by dsimp [n,e]; omega
  have hb : 1 < b := by
    dsimp [b]
    have lower : (3:ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have realb : (b:ℝ)=(d:ℝ)-1 := by simp [b]
  rw [← realb] at pearson
  have nz (z : ℝ) (hz : z ∈ S) : (w z:ℝ) ≠ 0 := by exact_mod_cast (pos z hz).ne'
  have ode := nodal_jacobi_equation ne pearson nz
  have deg : P.natDegree=m := by simp [P,nodalPolynomial,card]
  have mon : P.Monic := monic_prod_X_sub_C _ _
  change (1-X^2)*P.derivative.derivative =
    C (b:ℝ)*X*P.derivative - C ((S.card:ℝ)*(S.card+(b:ℝ)-1))*P at ode
  rw [card] at ode
  have defect : jacobiDefect (b:ℝ) ((m:ℝ)*(m+(b:ℝ)-1)) P=0 := by
    unfold jacobiDefect
    linear_combination ode
  have par := (jacobi_rational_and_parity hb.le mon deg defect).2.1
  have defect' : jacobiDefect ((d:ℝ)-1)
      ((2*(n:ℝ)+e)*(2*n+e+d-2)) P=0 := by
    have mn : (m:ℝ)=2*n+e := by exact_mod_cast nm.symm
    rw [realb,mn] at defect
    convert defect using 2 <;> ring
  have coeffs := jacobi_nodal_coefficients d n e he defect'
  change (jacobiFacePoly ℚ n e H).Splits
  apply reciprocal_root_descent (P := P) mon.ne_zero (Splits.prod fun z _ => Splits.X_sub_C z)
  · intro z hz
    exact pearson_rational_squares ne hb pos pearson (by simpa [discreteMoment] using mass)
      z (nodal_eval_zero_iff.mp hz)
  · calc
      P = _ := parity_polynomial_expansion he (deg.trans nm.symm) par
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [coeffs r (by simpa using Finset.mem_range.mp hr)]
        congr 2
        simp [H,jacobiFaceCoeff]

theorem stiff_arithmetic_H2 : OMA.R_arxiv_2504_17184_R1.H2 := by
  apply arithmetic_of_rational_nodes
  intro d m hd hm ex
  have h := geometry_reciprocal_nodes d m hd hm ex
  exact ⟨h,jacobi_reflected_splits h⟩

end StiffArithmetic
end

theorem OMA.solution : OMA.R_arxiv_2504_17184_R1.H2 := StiffArithmetic.stiff_arithmetic_H2
