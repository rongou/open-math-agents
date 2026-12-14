import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1
import Mathlib

/-!
Finite cover of a compact surface with boundary by compact cores of disc and half-disc charts,
the `H1` step of the reduction
`PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R4.H1.R1.H1.R1`.

The proof has four parts.
* The fixed-point ray construction (a fixed-point-free self-map of the closed ball gives a
  retraction onto the sphere), from `ClassificationOfSurfaces/Moise/Brouwer.lean` of
  mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32 as adapted in
  liao9yuan/differential-geometry-mathdb at 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
  (Apache-2.0, Copyright (c) 2026 ClassificationOfSurfaces contributors).
* Invariance of domain from Brouwer's fixed-point theorem (Tao's analytic argument), from
  `ClassificationOfSurfaces/Topology/InvarianceOfDomain.lean` at the same commits, adapted there
  from Kai Lam's mathlib4 PR 36770 (commit 230d75acb32d80e7d7c4f4cd028b139f3dc28be7) and Steven
  Sivek's TopologicalManifolds (commit 05f80330d5a41b05376ae90eb8aa32c0166721db)
  (Apache-2.0, Copyright (c) 2025 Steven Sivek and 2026 Kai Lam). Only the open-map form is kept.
  These two parts are copied unchanged from the proof of
  `PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H2` submitted in
  open-math-agents pull request 276050.
* New here: there is no retraction of the closed unit disc onto the unit circle, because such a
  retraction would extend to a map `ℂ → Circle` fixing the circle, and lifting it through the
  covering map `Circle.exp` (Mathlib's lifting theorem for simply connected spaces) would make
  the loop `t ↦ exp (i t)` on `[0, 2π]` lift to a closed path, while its lifts are `t ↦ t + c`.
  This gives Brouwer's fixed-point theorem, hence invariance of domain, in `ℝ²`.
* New here: by invariance of domain applied to chart transitions, every chart sends exactly the
  boundary points to the edge of the half-plane. Around each point a chart then gives a disc
  (interior point) or half-disc (boundary point) of some radius `r`, rescaled to the unit disc or
  half-disc; the points within `r / 2` form an open set inside the core, and compactness picks
  finitely many cores.
-/

noncomputable section OMABrouwerRay


namespace DifferentialGeometry.Topology.FixedPoint

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scale at which the ray from `p` through `x` meets the unit sphere.  Its intended use is
when `p` lies in the unit ball and `p ≠ x`. -/
noncomputable def fixedPointRayScale (p x : E) : ℝ :=
  let d := x - p
  let a := ⟪d, d⟫_ℝ
  let b := ⟪p, d⟫_ℝ
  (-b + Real.sqrt (b ^ 2 + a * (1 - ⟪p, p⟫_ℝ))) / a

private lemma fixedPointRayScale_mul_inner (p x : E) (hpx : p ≠ x) :
    ⟪x - p, x - p⟫_ℝ * fixedPointRayScale p x =
      -⟪p, x - p⟫_ℝ + Real.sqrt
        (⟪p, x - p⟫_ℝ ^ 2 + ⟪x - p, x - p⟫_ℝ * (1 - ⟪p, p⟫_ℝ)) := by
  rw [fixedPointRayScale]
  have hdenom : ⟪x - p, x - p⟫_ℝ ≠ 0 :=
    inner_self_ne_zero.mpr (sub_ne_zero.mpr hpx.symm)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hdenom]

private lemma quadratic_root (a b c : ℝ) (ha : 0 < a) (hc : c ≤ 1) :
    a * ((-b + Real.sqrt (b ^ 2 + a * (1 - c))) / a) ^ 2 +
        2 * b * ((-b + Real.sqrt (b ^ 2 + a * (1 - c))) / a) + c = 1 := by
  let D := b ^ 2 + a * (1 - c)
  let t := (-b + Real.sqrt D) / a
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have ht : a * t = -b + Real.sqrt D := by
    dsimp [t]
    field_simp [ha.ne']
  have hsqrt : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  change a * t ^ 2 + 2 * b * t + c = 1
  have htb : a * t + b = Real.sqrt D := by
    linarith
  calc
    a * t ^ 2 + 2 * b * t + c = ((a * t + b) ^ 2 - b ^ 2) / a + c := by
      field_simp [ha.ne']
      ring
    _ = (D - b ^ 2) / a + c := by rw [htb, hsqrt]
    _ = 1 := by
      dsimp [D]
      field_simp [ha.ne']
      ring

private lemma fixedPointRayScale_quadratic (p x : E) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) :
    ⟪x - p, x - p⟫_ℝ * fixedPointRayScale p x ^ 2 +
        2 * ⟪p, x - p⟫_ℝ * fixedPointRayScale p x + ⟪p, p⟫_ℝ = 1 := by
  have ha : 0 < ⟪x - p, x - p⟫_ℝ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr hpx.symm)
  have hc : ⟪p, p⟫_ℝ ≤ 1 := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg p]
  simpa [fixedPointRayScale] using quadratic_root
    ⟪x - p, x - p⟫_ℝ ⟪p, x - p⟫_ℝ ⟪p, p⟫_ℝ ha hc

private lemma fixedPointRayEndpoint_mem_sphere (p x : E) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) :
    p + fixedPointRayScale p x • (x - p) ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hquad := fixedPointRayScale_quadratic p x hpx hp
  have hsq : ‖p + fixedPointRayScale p x • (x - p)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm p (x - p)]
    nlinarith [hquad]
  nlinarith [norm_nonneg (p + fixedPointRayScale p x • (x - p))]

private lemma fixedPointRayScale_eq_one_of_mem_sphere (p x : E) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) (hx : ‖x‖ = 1) :
    fixedPointRayScale p x = 1 := by
  let a := ⟪x - p, x - p⟫_ℝ
  let b := ⟪p, x - p⟫_ℝ
  let c := ⟪p, p⟫_ℝ
  let t := fixedPointRayScale p x
  have hroot : a * t ^ 2 + 2 * b * t + c = 1 := by
    simpa [a, b, c, t] using fixedPointRayScale_quadratic p x hpx hp
  have hxinner : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]
    norm_num
  have hrootOne : a + 2 * b + c = 1 := by
    rw [show x = p + (x - p) by abel] at hxinner
    simp only [inner_add_left, inner_add_right] at hxinner
    rw [real_inner_comm p (x - p)] at hxinner
    dsimp only [a, b, c]
    nlinarith [hxinner]
  let s : EuclideanGeometry.Sphere E := ⟨0, 1⟩
  have hxmem : x ∈ s := by
    change dist x (0 : E) = 1
    simpa [dist_zero_right] using hx
  have hple : dist p s.center ≤ s.radius := by
    simpa [s, dist_zero_right] using hp
  have hgeom : 0 < ⟪x - p, x⟫_ℝ := by
    simpa [s] using
      (EuclideanGeometry.inner_pos_or_eq_of_dist_le_radius hxmem hple).resolve_right hpx.symm
  have hab : 0 < a + b := by
    have hinner : ⟪x - p, x⟫_ℝ = a + b := by
      calc
        ⟪x - p, x⟫_ℝ = ⟪x - p, (x - p) + p⟫_ℝ := by
          congr 1
          abel
        _ = a + b := by
          rw [inner_add_right, real_inner_comm p (x - p)]
    rwa [hinner] at hgeom
  have ht : a * t = -b + Real.sqrt (b ^ 2 + a * (1 - c)) := by
    simpa [a, b, c, t] using fixedPointRayScale_mul_inner p x hpx
  have hfactor : 0 < a * (t + 1) + 2 * b := by
    nlinarith [Real.sqrt_nonneg (b ^ 2 + a * (1 - c))]
  have hprod : (t - 1) * (a * (t + 1) + 2 * b) = 0 := by
    nlinarith [hroot, hrootOne]
  have htOne : t = 1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact False.elim (hfactor.ne' h)
  exact htOne

private lemma continuous_fixedPointRayScale
    (f : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1)
    (hf : Continuous f) (hne : ∀ x, f x ≠ x) :
    Continuous fun x ↦ fixedPointRayScale (f x).1 x.1 := by
  have hfv : Continuous fun x ↦ (f x).1 := continuous_subtype_val.comp hf
  have hxv : Continuous fun x : Metric.closedBall (0 : E) 1 ↦ x.1 :=
    continuous_subtype_val
  have hd : Continuous fun x ↦ x.1 - (f x).1 := hxv.sub hfv
  have ha : Continuous fun x ↦ ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ := hd.inner hd
  have hb : Continuous fun x ↦ ⟪(f x).1, x.1 - (f x).1⟫_ℝ := hfv.inner hd
  have hc : Continuous fun x ↦ ⟪(f x).1, (f x).1⟫_ℝ := hfv.inner hfv
  have hdisc : Continuous fun x ↦
      ⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ * (1 - ⟪(f x).1, (f x).1⟫_ℝ) :=
    hb.pow 2 |>.add (ha.mul (continuous_const.sub hc))
  have hdenom : ∀ x, ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ ≠ 0 := by
    intro x
    apply inner_self_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro h
    apply hne x
    exact Subtype.ext h.symm
  change Continuous fun x ↦
    (-⟪(f x).1, x.1 - (f x).1⟫_ℝ +
      Real.sqrt (⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ *
          (1 - ⟪(f x).1, (f x).1⟫_ℝ))) /
      ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ
  have hsqrt : Continuous fun x ↦
      Real.sqrt (⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ *
          (1 - ⟪(f x).1, (f x).1⟫_ℝ)) := by
    exact Real.continuous_sqrt.comp hdisc
  exact (hb.neg.add hsqrt).div ha hdenom

/-- A fixed-point-free continuous self-map of the unit ball determines a retraction onto its sphere. -/
theorem exists_retraction_closedBall_sphere_of_continuous_of_no_fixedPoint
    (f : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1)
    (hf : Continuous f) (hne : ∀ x, f x ≠ x) :
    ∃ r : Metric.closedBall (0 : E) 1 → Metric.sphere (0 : E) 1,
      Continuous r ∧ ∀ x : Metric.sphere (0 : E) 1,
        r ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = x := by
  let r : Metric.closedBall (0 : E) 1 → Metric.sphere (0 : E) 1 := fun x ↦
    ⟨(f x).1 + fixedPointRayScale (f x).1 x.1 • (x.1 - (f x).1), by
      apply fixedPointRayEndpoint_mem_sphere
      · intro heq
        apply hne x
        exact Subtype.ext heq
      · have hp := (f x).2
        rw [Metric.mem_closedBall, dist_zero_right] at hp
        exact hp⟩
  refine ⟨r, ?_, ?_⟩
  · apply Continuous.subtype_mk
    have hfv : Continuous fun x ↦ (f x).1 := continuous_subtype_val.comp hf
    have hxv : Continuous fun x : Metric.closedBall (0 : E) 1 ↦ x.1 :=
      continuous_subtype_val
    exact hfv.add ((continuous_fixedPointRayScale f hf hne).smul (hxv.sub hfv))
  · intro z
    apply Subtype.ext
    let x : Metric.closedBall (0 : E) 1 :=
      ⟨z.1, Metric.sphere_subset_closedBall z.2⟩
    have hpx : (f x).1 ≠ z.1 := by
      intro heq
      apply hne x
      exact Subtype.ext heq
    have hp : ‖(f x).1‖ ≤ 1 := by
      have hp := (f x).2
      rw [Metric.mem_closedBall, dist_zero_right] at hp
      exact hp
    have hz : ‖z.1‖ = 1 := by
      exact mem_sphere_zero_iff_norm.mp z.2
    have hscale := fixedPointRayScale_eq_one_of_mem_sphere (f x).1 z.1 hpx hp hz
    change (f x).1 + fixedPointRayScale (f x).1 z.1 • (z.1 - (f x).1) = z.1
    rw [hscale, one_smul]
    abel

end DifferentialGeometry.Topology.FixedPoint

end OMABrouwerRay

noncomputable section OMAInvarianceOfDomain

namespace DifferentialGeometry.Topology

open MeasureTheory Metric Set ContinuousLinearMap LinearMap _root_.Topology Polynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (E) in
/-- `BrouwerFixedPoint E` is a typeclass asserting that the Brouwer fixed point theorem holds for
  the closed unit ball in the inner product space `E`.  That is: for every continuous map
  `f : closedBall 0 1 → closedBall 0 1`, there exists `x` such that `f x = x`.
  This is assumed and used to prove invariance of domain. -/
class BrouwerFixedPoint : Prop where
  brouwer_fixed_point (f : (closedBall (0 : E) 1) → (closedBall 0 1))
    (hf : Continuous f) : ∃ x, f x = x

/-- On a compact set, any continuous map can be uniformly approximated by a differentiable map. -/
theorem differentiable_approx_of_continuous {δ : ℝ} (hδ : 0 < δ) {U : Set E}
    (hUcompact : IsCompact U) (G : E → E) (hG_cont : Continuous G) [Nontrivial E] :
    ∃ (P : C(E, E)), Differentiable ℝ P ∧ ∀ y ∈ U, ‖P y - G y‖ < δ := by
  let basis := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  -- We construct the subalgebra of polynomials from `ℝ^n` to `ℝ` and show they are differentiable
  -- Projecting onto one of the axes is continuous and differentiable
  let coord (i : Fin n) : C(E, ℝ) :=
    { toFun := fun x => basis.toBasis.equivFunL x i
      continuous_toFun := by fun_prop}
  have hcoord_diff (i : Fin n) : Differentiable ℝ (coord i) :=
    ((ContinuousLinearMap.proj i).comp
    (basis.toBasis.equivFunL : E →L[ℝ] (Fin n → ℝ))).differentiable
  -- This gives us the subalgebra of polynomials.
  let generator : Set C(E, ℝ) := Set.range coord
  have hgen_diff : ∀ f ∈ generator, Differentiable ℝ f := by
    rintro _ ⟨i, rfl⟩
    exact hcoord_diff i
  let A : Subalgebra ℝ C(E, ℝ) := Algebra.adjoin ℝ generator
  have hA_diff : ∀ f ∈ A, Differentiable ℝ f := by
    let D : Subalgebra ℝ C(E, ℝ) :=
      { carrier := {f | Differentiable ℝ f}
        zero_mem' := differentiable_const 0
        one_mem' := differentiable_const 1
        add_mem' := fun hf hg => hf.add hg
        mul_mem' := fun hf hg => hf.mul hg
        algebraMap_mem' := fun r => differentiable_const r }
    have hA_sub : A ≤ D := Algebra.adjoin_le hgen_diff
    exact fun f hf => hA_sub hf
  -- This subalgebra of polynomials separates points.
  have hAsep : A.SeparatesPoints := by
    intro x y hxy
    have hequiv: basis.toBasis.equivFunL x ≠ basis.toBasis.equivFunL y := by simpa
    obtain ⟨i, hi⟩ : ∃ i : (Fin n), basis.toBasis.equivFunL x i ≠ basis.toBasis.equivFunL y i := by
      contrapose! hequiv
      ext i
      exact (hequiv i)
    have hf_mem : coord i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    exact ⟨coord i, Set.mem_image_of_mem (fun f ↦ f.1) hf_mem, hi⟩
  let G_i (i : Fin n) : C(E, ℝ) :=
    {toFun := fun y => basis.toBasis.equivFunL (G y) i, continuous_toFun := by fun_prop}
  let coordEquiv := basis.toBasis.equivFunL
  have hpos_symm : 0 < ‖(coordEquiv.symm : ((Fin n) → ℝ) →L[ℝ] E)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h_eq => ?_
    let w : Fin n → ℝ := fun _ => 1
    have hw : w ≠ 0 := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp Module.finrank_pos
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
      intro h
      have : w i = 0 := congr_fun h i
      linarith
    have hw0 : (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) w = 0 := by
      rw [norm_eq_zero.1 h_eq.symm]
      rfl
    have hfalse : coordEquiv (coordEquiv.symm w) = coordEquiv 0 := congrArg coordEquiv hw0
    rw [coordEquiv.apply_symm_apply w, map_zero] at hfalse
    exact hw hfalse
  -- Define `C` as the operator norm for l.symm
  let C := ‖(coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E)‖
  let ε' := δ / (2 * C)
  have hε' : 0 < ε' := div_pos (hδ) (mul_pos zero_lt_two hpos_symm)
  -- Using the Stone-Weierstrass theorem, pick each `P_i` to be `ε'-close` to each `G_i`.
  have approx (i : Fin n) :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    hAsep (G_i i) hUcompact hε'
  choose p_i hp_i using approx
  -- Construct `P` as a function from `ℝ^n` to `ℝ^n` using the component functions `P_i`.
  let P : C(E, E) :=
    { toFun := fun y => basis.toBasis.equivFunL.symm (fun i => (p_i i : C(E, ℝ)) y),
      continuous_toFun := by fun_prop}
  -- The difference between `P` and `G` on `Σ` is bounded by `δ`
  have hP_bound : ∀ y ∈ U , ‖P y - G y‖ < δ := by
    intro y hy
    let v : Fin n → ℝ := fun i => (p_i i : C(E, ℝ)) y - (basis.toBasis.equivFunL (G y)) i
    have hv i : |v i| < ε' := by
      grind only [ContinuousMap.coe_mk, Real.norm_eq_abs, (hp_i i).2 y hy]
    have hnorm_v : ‖v‖ < ε' := by rw [pi_norm_lt_iff hε']; exact fun i => hv i
    have hP_eq : P y - G y = coordEquiv.symm v := by
      apply coordEquiv.injective
      rw [map_sub, coordEquiv.apply_symm_apply]
      ext i
      change
        (coordEquiv (coordEquiv.symm (fun j => (p_i j : C(E, ℝ)) y)) - coordEquiv (G y)) i =
          (fun j => (p_i j : C(E, ℝ)) y - coordEquiv (G y) j) i
      rw [coordEquiv.apply_symm_apply]
      rfl
    rw [hP_eq]
    calc
      ‖coordEquiv.symm v‖
      ≤ C * ‖v‖ := le_opNorm (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) v
    _ < C * ε' := mul_lt_mul_of_pos_left hnorm_v hpos_symm
    _ = δ / 2 := by
        unfold ε'
        field_simp [ne_of_gt hpos_symm]
        exact div_self (ne_of_gt hpos_symm)
    _ < δ := half_lt_self hδ
  have hp_i_diff (i : Fin n) : Differentiable ℝ (p_i i) := hA_diff (p_i i) (hp_i i).1
  have hP_diff : Differentiable ℝ P :=
    (basis.toBasis.equivFunL.symm : (Fin n → ℝ) →L[ℝ] E).differentiable.comp
    (differentiable_pi.mpr hp_i_diff)
  use P

variable [BrouwerFixedPoint E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Stability of zero (Lemma 6). If `G` is a left inverse of `f` on the closed ball,
    and `Gtilde` is a continuous function on `f(Bⁿ)` with `‖G - Gtilde‖ ≤ 1` pointwise,
    then `Gtilde` has a zero in `f(Bⁿ)`. -/
lemma stability_of_zero (f : E → E) (hf_cont : ContinuousOn f (closedBall 0 1))
    (G : C(E, E)) (hG_left_inv : ∀ x ∈ closedBall 0 1, G (f x) = x)
    (Gtilde : E → E) (hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1))
    (hbound : ∀ y ∈ f '' closedBall 0 1, ‖G y - Gtilde y‖ ≤ 1) :
    ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 := by
  -- Define the function whose fixed point gives the zero of `Gtilde`
  let diff_fun : E → E := fun x => x - Gtilde (f x)
  -- `B^n` contains the image of itself under diff_fun.
  have hMapsTo : Set.MapsTo diff_fun (closedBall 0 1) (closedBall 0 1) :=
    fun x hx => by grind [mem_closedBall_zero_iff]
  -- `diff_fun` is continuous on `B^n`
  have diff_fun_cont_on : ContinuousOn diff_fun (closedBall 0 1) :=
    (continuousOn_id' _).sub (hGtilde_cont.comp hf_cont (mapsTo_image f _))
  obtain ⟨x, hx⟩ := BrouwerFixedPoint.brouwer_fixed_point
    (Set.MapsTo.restrict diff_fun (closedBall 0 1) (closedBall 0 1) hMapsTo)
    (ContinuousOn.mapsToRestrict diff_fun_cont_on hMapsTo)
  have hx_eq : diff_fun (x : E) = (x : E) := congr_arg Subtype.val hx
  grind

omit [FiniteDimensional ℝ E] [BrouwerFixedPoint E] in
private theorem radialProjection_mem_sep_union_sphere (c : E) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) {s : Set E} (hc : c ∉ s) {y : E} (hy : y ∈ s) :
    c + max (epsilon / ‖y - c‖) (1 : ℝ) • (y - c) ∈
      {z ∈ s | ‖z - c‖ ≥ epsilon} ∪ sphere c epsilon := by
  by_cases h : epsilon < ‖y - c‖
  · have hyc : 0 < ‖y - c‖ := hepsilon.trans h
    grind [max_eq_right_of_lt, one_smul, add_sub_cancel, div_lt_one hyc]
  · right
    simp only [not_lt] at h
    have hy_neq_c : c ≠ y := fun hcy ↦ hc (hcy ▸ hy)
    have hleft : 1 ≤ epsilon / ‖y - c‖ :=
      (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hy_neq_c.symm))).mpr h
    rw [max_eq_left hleft]
    simp [norm_smul, sub_ne_zero_of_ne hy_neq_c.symm, hepsilon.le]

/-- Let `B^n` be the closed unit ball (closedBall 0 1).
Let `f : B^n → ℝ^n` be an continuous injective map.
Then `f(0)` lies in the interior of `f(B^n)`. -/
theorem invariance_of_domain_interior (f : E → E)
    (hf_cont : ContinuousOn f (closedBall 0 1)) (hf_inj : Set.InjOn f (closedBall 0 1))
    : f 0 ∈ interior (f ''(closedBall 0 1)) := by
  -- In the case where `n = 0`, `ℝ^0` has only a single point.
  cases subsingleton_or_nontrivial E
  · have himage : f '' closedBall 0 1 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
    rw [himage, interior_univ]; exact Set.mem_univ _
  -- The equivalence between `B^n` and `f(B^n)`.
  let FEquiv := Equiv.Set.imageOfInjOn f (closedBall 0 1) hf_inj
  -- The inverse map of `f` is continuous.
  let FInvCmap : C(f '' closedBall 0 1, (closedBall (0 : E) 1)) :=
  ⟨FEquiv.symm,  Continuous.continuous_symm_of_equiv_compact_to_t2 (continuous_induced_rng.mpr <|
    ContinuousOn.domRestrict hf_cont)⟩
  -- `f(B^n)` is closed.
  have hballimageclosed : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hf_cont).isClosed
  -- The Tietze extension theorem, finding a continuous function `G` that extends `f⁻¹`.
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hballimageclosed FInvCmap
  -- `G` has a zero at `f 0`.
  have hG0 : G (f 0) = (0 : E) := by
    let fzero' : (f '' closedBall 0 1) := ⟨f 0, ⟨0, by simp, rfl⟩⟩
    have := congr($hG fzero')
    conv_lhs at this => simp [fzero']
    have H : (⟨f 0, ⟨0, by simp, rfl⟩⟩ : f '' closedBall 0 1) = FEquiv ⟨0, by simp⟩ :=
      Subtype.ext rfl
    simp [this, FInvCmap, fzero', H]
  let G' : C(E, E) := ⟨fun x => (G x : E), continuous_subtype_val.comp (ContinuousMap.continuous G)⟩
  -- Prove that `G` restricted to the image equals `FInvCmap`
  have hG_eq : ∀ y (hy : y ∈ f '' closedBall 0 1), G y = FInvCmap ⟨y, hy⟩ := by
    grind [ContinuousMap.restrict_apply]
  -- Now prove the left‑inverse property for `G'`
  have hG'_left_inv : ∀ x ∈ closedBall 0 1, G' (f x) = x := fun x hx =>
    (congr_arg Subtype.val (hG_eq (f x) (mem_image_of_mem f hx))).trans
    (congr_arg Subtype.val (FEquiv.symm_apply_apply ⟨x, hx⟩))
  -- Let `Gtilde : f(B^n) → ℝ^n` be a continuous function such that
  -- `‖G(y) - Gtilde(y)‖ ≤ 1 ∀ y ∈ f(B^n)`. Then `∃ y ∈ f (B^n)` such that `Gtilde(y)=0`.
  have hStability_of_zero (Gtilde : E → E) (hGtilde : ContinuousOn Gtilde (f '' closedBall 0 1))
      (hy : ∀ y ∈ (f '' closedBall 0 1), ‖G y - Gtilde y‖ ≤ 1) :
      ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 :=
    stability_of_zero f hf_cont G' hG'_left_inv Gtilde hGtilde hy
  -- By way of contradiction, we assume that `f(0)` is not an interior point of `f(B^n)` .
  -- From this, we construct a `Gtilde` as in the above lemma to derive a contradiction.
  by_contra hnotinterior
  -- `G` is continuous at `f(0)`.
  have hG_cont_at_f0 : ContinuousAt (fun x => (G x : E)) (f 0) := Continuous.continuousAt
    (continuous_subtype_val.comp (ContinuousMap.continuous G))
  rw [continuousAt_iff] at hG_cont_at_f0
  -- `G` is continuous on the whole space, so by picking `ε > 0` small enough,
  -- we can ensure `‖G(y)‖ ≤ 0.1` whenever `y ∈ ℝ^n` and `‖y - f(0)‖ ≤ 2ε`.
  obtain ⟨twoε, h2εpos, h2ε1⟩ := hG_cont_at_f0 0.1 (by norm_num)
  let ε : ℝ := twoε /2
  have hε1 : ε > 0 := half_pos h2εpos
  have h2εeq : twoε = 2 * ε := by ring
  -- As `f(0)` is not an interior point of `f(B^n)`, there exists a point `c ∈ ℝ^n` with
  -- `‖c - f(0)‖ < ε` not in `f(B^n)`.
  obtain ⟨c, hc1, hc2⟩ : ∃ c, dist c (f 0) < ε ∧ c ∉ f '' closedBall 0 1 := by
    rw [mem_interior] at hnotinterior
    push Not at hnotinterior
    specialize hnotinterior (ball (f 0) ε)
    simp only [isOpen_ball, mem_ball, dist_self, forall_const, imp_not_comm] at hnotinterior
    have hnotball := hnotinterior hε1
    rw [Set.not_subset] at hnotball
    obtain ⟨c, hc⟩ := hnotball
    exact ⟨c, ⟨mem_ball.mp hc.1, (Set.mem_compl_iff (f '' closedBall 0 1) c).mp hc.2⟩⟩
  -- `‖G(y)‖ ≤ 0.1` whenever `‖y - c‖ ≤ ε`.
  have hG_small (y : E) (h : ‖y - c‖ ≤ ε) : ‖(G y : E)‖ ≤ 0.1 := by
    rw [dist_eq_norm] at hc1
    have hdist : ‖y - f 0‖ < 2 * ε := by
      have hineq := norm_add_le (y - c) (c - f 0)
      simp only [sub_add_sub_cancel] at hineq; linarith
    grind [dist_zero_right, dist_eq_norm]
  -- Let `Σ₁ := {y ∈ f(B^n): ‖y - c‖ ≥ ε}`.
  let sigma1 : Set (E) := {y ∈ f '' closedBall 0 1 | ‖y - c‖ ≥ ε}
  -- Let `Σ₂ := {y ∈ ℝ^n : ‖y - c‖ = ε}`.
  let sigma2 : Set (E) := sphere c ε
  -- Let `Σ := Σ₁ ∪ Σ₂`.
  let sigma := sigma1 ∪ sigma2
  -- By construction, `Σ` is compact.
  -- `Σ₁` is compact.
  have hsigma1compact : IsCompact sigma1 := by
    rw [isCompact_iff_isClosed_bounded]
    -- `Σ₁` is the complement of the open ball, so it is closed.
    have hcompl : {y | ‖y - c‖ ≥ ε }ᶜ = ball c ε := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, mem_ball_iff_norm]
    have hopen : IsOpen {y | ‖y - c‖ ≥ ε }ᶜ := hcompl ▸ isOpen_ball
    -- `f(B^n)` is compact as it is the image of a compact set under a continuous function
    -- As compact sets are bounded and `Σ₁` is contained in this, `Σ₁` is bounded.
    have himgcompact := IsCompact.image_of_continuousOn (isCompact_closedBall 0 1) hf_cont
    exact ⟨(IsClosed.and hballimageclosed ({isOpen_compl := (hopen) })), Bornology.IsBounded.subset
    (IsCompact.isBounded himgcompact) (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)⟩
  -- It remains to be shown that `Σ₂` is compact, which follows from it being a sphere.
  have hsigmacompact : IsCompact sigma := IsCompact.union hsigma1compact (isCompact_sphere c ε)
  -- Let `Φ` be the function `Φ(y) := max(ε / ‖y - c‖, 1)) * (y - c)`.
  let Phi : (E) → (E) := fun y => c + (max (ε / ‖y - c‖) (1 : ℝ)) • (y - c)
  -- The image of `f(B^n)` under `Φ` is `Σ`.
  have hPhiimg (y : E) (hy : y ∈ f '' closedBall 0 1) : Phi y ∈ sigma := by
    simpa only [Phi, sigma, sigma1, sigma2] using
      radialProjection_mem_sep_union_sphere c hε1 hc2 hy
  -- `Φ` is continuous.
  have hPhicont : ContinuousOn Phi (f '' closedBall 0 1) := by
    refine ContinuousOn.add continuousOn_const (ContinuousOn.smul ?_
    (ContinuousOn.sub (continuousOn_id' (f '' closedBall 0 1)) continuousOn_const))
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.max ((Continuous.div continuous_const (Continuous.norm
    (Continuous.sub continuous_subtype_val continuous_const)))
    (fun y ↦ by
      change ‖(y : E) - c‖ ≠ 0
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro hyc
      exact hc2 (hyc ▸ y.property)))
      continuous_const
  -- By construction, `G` is non-zero on `Σ₁`
  have hGavoids : ∀ y ∈ sigma1, G y ≠ (0 : (E)) := by
    intro y hy
    by_contra hGeq
    have hG_inj_on_image : Set.InjOn G (f '' closedBall 0 1) := by
      intro x hx y hy h
      have hx_eq : G x = FInvCmap ⟨x, hx⟩ := by grind
      have hy_eq : G y = FInvCmap ⟨y, hy⟩ := by grind
      rw [hx_eq, hy_eq] at h
      exact congr_arg Subtype.val (FEquiv.symm.injective h)
    have hyeq : y = f 0 := by
      have hf0_image : f 0 ∈ f '' closedBall 0 1 := ⟨0, by simp, rfl⟩
      have heq : G y = G (f 0) := SetCoe.ext (Eq.trans hGeq hG0.symm)
      exact hG_inj_on_image hy.1 hf0_image heq
    rw [Set.mem_sep_iff, hyeq] at hy
    rw [dist_eq_norm, ← norm_neg, neg_sub] at hc1; linarith
  -- The norm of `G` is continuous on `Σ₁`
  let normG : E → ℝ := fun y => ‖(G y : E)‖
  have hGconton : ContinuousOn G (f '' closedBall 0 1) := (ContinuousMap.continuous G).continuousOn
  have hgnormconton1 : ContinuousOn normG sigma1 :=
    ContinuousOn.norm (continuous_subtype_val.comp_continuousOn
    (ContinuousOn.mono hGconton (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)))
  -- As `Σ₁` is compact, `G` is bounded below on `Σ₁` by some `δ > 0`.
  -- We can shrink `δ` to assume `δ < 0.1`.
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ : ∃ (δ : ℝ), 0 < δ ∧ δ < 0.1 ∧ ∀ y ∈ sigma1, δ ≤ ‖(G y : E)‖ := by
    by_cases hP : sigma1.Nonempty
    · obtain ⟨z, hz, hmin⟩ := IsCompact.exists_isMinOn hsigma1compact hP hgnormconton1
      let δ := min (normG z) (0.05)
      have hδ_pos : 0 < δ := lt_min_iff.mpr ⟨norm_pos_iff.mpr (hGavoids z hz), by norm_num⟩
      have hδ_lt_0_1 : δ < 0.1 := (min_le_right _ 0.05).trans_lt (by norm_num)
      have hδ_lower : ∀ y ∈ sigma1, normG y ≥ δ := fun y hy => (min_le_left _ _).trans (hmin hy)
      exact ⟨δ, hδ_pos, hδ_lt_0_1, hδ_lower⟩
    · exact ⟨0.05, by norm_num, by norm_num, fun y hy ↦ False.elim (hP ⟨y, hy⟩)⟩
  obtain ⟨P, hP_diff, hP_bound⟩ :=
    differentiable_approx_of_continuous hδ1 hsigmacompact (fun (y : E) => (G y : E)) (by fun_prop)
  have h0_notin_image : (0 : E) ∉ P '' sigma1 := by
    rintro ⟨y, hy, h⟩
    have hG : ‖(G y : E)‖ ≥ δ := hδ3 y hy
    have hP : ‖P y - G y‖ < δ := hP_bound y (Set.subset_union_left hy)
    simp only [h, _root_.zero_sub, norm_neg] at hP
    linarith
  -- It is possible that `P` vanishes on `Σ₂`, so we construct a perturbation `P'` that does not.
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  -- `Σ₂` has measure `0`; `P` is differentiable. The image of `Σ₂` under P also has measure `0`.
  have hP_image_null : volume (P '' (sphere c ε)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hP_diff.differentiableOn
    (MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume c (ne_of_gt hε1))
  -- As the image of `Σ₂` under P also has measure `0`, we can find a point v in the ball of radius
  -- δ that is neither in `Σ₁` nor `Σ₂`
  obtain ⟨v, hvnorm, hv1, hv2⟩ : ∃ (v : E), ‖v‖ < δ ∧ ¬ v ∈ P '' sigma1 ∧ ¬ v ∈ P '' sigma2 := by
    obtain hsigma1empty | hsigma1nonempty := sigma1.eq_empty_or_nonempty
    · have hball_pos := measure_ball_pos volume (0 : E) hδ1
      have hnot_subset2 : ¬ (ball 0 δ ⊆ P '' sigma2) := by
        intro hsub
        have : volume (ball (0 : E) δ) ≤ volume (P '' sigma2) := measure_mono hsub
        rw [show volume (P '' sigma2) = 0 by simpa [sigma2] using hP_image_null] at this
        exact (not_lt_of_ge this) (measure_ball_pos volume (0 : E) hδ1)
      rcases Set.not_subset.1 hnot_subset2 with ⟨v, hv_in_ball, hv_notin_sigma2⟩
      exact ⟨v, mem_ball_zero_iff.mp hv_in_ball, by simp [hsigma1empty], hv_notin_sigma2⟩
    have hP_cont : ContinuousOn (fun v => ‖P v‖) sigma1 := by fun_prop
    -- Let `d` be a point of `Σ₁` such that `‖P(d)‖` takes its minimum value.
    let ⟨d, _, hd⟩ := IsCompact.exists_isMinOn hsigma1compact hsigma1nonempty hP_cont
    -- Let `k` be the minimum of these two, to ensure both properties.
    let k := min ‖P d‖ δ
    obtain ⟨v, hvnorm, hv1⟩ : ∃ a ∈ ball 0 k, a ∉ P '' sphere c ε := by
      rw [← Set.not_subset]
      intro hsub
      have : volume (ball (0 : E) k) ≤ 0 := by rw [← hP_image_null]; exact measure_mono hsub
      exact LT.lt.false (lt_of_lt_of_le (measure_ball_pos volume (0 : E)
        (lt_min_iff.mpr ⟨by simp only [norm_pos_iff, ne_eq]; grind, hδ1⟩)) this)
    refine ⟨v, ⟨by linarith [mem_ball_zero_iff.mp hvnorm, min_le_right ‖P d‖ δ],
      ⟨fun hin1 => ?_, fun hin2 ↦ hv1 hin2⟩⟩⟩
    rcases hin1 with ⟨x, hx, rfl⟩
    linarith [(isMinOn_iff.mp hd) x hx, mem_ball_zero_iff.mp hvnorm, min_le_left ‖P d‖ δ]
  -- Let `P'` be the perturbation of `P` such that `P'(y) = P(y) - v`.
  let P' : C(E, E) := {toFun := fun y => P y - v, continuous_toFun:= by fun_prop}
  -- `v` is not in `Σ`.
  have hv_notin_sigma : v ∉ P '' sigma := by grind
  -- Define `Gtilde : f(B^n) → ℝ^n` as `Gtilde(y) = P'(Φ(y))`.
  let Gtilde : E → E := fun y => P' (Phi y)
  -- `Gtilde` is continuous.
  have hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1) :=
    (ContinuousMap.continuous P').comp_continuousOn hPhicont
  -- `P'` is never `0` on `Σ`. `Gtilde` is never `0`.
  have hGtilde_nonzero : ∀ y ∈ f '' closedBall 0 1, (P' ∘ Phi) y ≠ 0 :=
    fun y hy h_eq => (hv_notin_sigma) ⟨Phi y, hPhiimg y hy, sub_eq_zero.mp h_eq⟩
  -- We bound the difference between `G` and `Gtilde` by `1`.
  have hpeturb_bound : ∀ y ∈ f '' (closedBall (0 : E) 1), ‖G y - Gtilde y‖ ≤ 1 := by
    intro y hy
    -- There are two possible cases for the norm of `y - c`.
    by_cases hP : ε < ‖y - c‖
    · -- If `ε < ‖y - c‖`, then `Φ(y) = y`
      -- Thus `Gtilde(y) = G(Φ(y))`
      have hPhi : Phi y = y := by
        have hright : ε / ‖y - c‖ < 1 := by
          have hyc : 0 < ‖y - c‖ := by linarith
          rwa [div_lt_one hyc]
        simp [Phi, max_eq_right_of_lt hright]
      simp only [hPhi, Gtilde]
      -- We are using `P' = P - v`, `∀ y ∈ Σ, ‖P y - ↑(G y)‖ < δ` and `‖v‖ < δ`
      calc
        ‖G y - P' y‖ = ‖G y - (P y - v)‖ := rfl
        _ ≤ _ := by grw [sub_sub_eq_add_sub, add_sub_right_comm, norm_add_le, norm_sub_rev,
          hP_bound y (Or.inl ⟨hy, le_of_lt hP⟩), add_comm, hvnorm]
        _ ≤ _ := by linarith
    · -- If `‖y - c‖ ≤ ε`, then `Φ y ∈ Σ₂`.
      simp only [not_lt] at hP
      have hy_neq_c : c ≠ y := by grind
      have hleft : 1 ≤ ε / ‖y - c‖ :=
        (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy_neq_c)))).mpr hP
      have hPhi : Phi y = c + (ε / ‖y - c‖) • (y - c) := by grind [max_eq_left]
      have hyimg : Phi y ∈ sphere c ε := by
        simp [hPhi, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
          (sub_ne_zero_of_ne (Ne.symm hy_neq_c)), hε1.le]
      have hP_approx_le : ‖P (Phi y)‖ ≤ ‖(G (Phi y) : E)‖ + δ := by
        linarith [norm_sub_rev (P (Phi y)) (G (Phi y) : E), hP_bound (Phi y) (Or.inr hyimg),
        norm_le_norm_add_norm_sub' (P (Phi y)) (G (Phi y))]
      have hG_phi_small : ‖(G (Phi y) : E)‖ ≤ 0.1 := by
        rw [dist_eq_norm] at hc1
        have hdist : ‖Phi y - f 0‖ < 2 * ε := calc
          ‖Phi y - f 0‖  ≤ ‖Phi y - c‖ + ‖c - f 0‖ := by grw [← sub_add_sub_cancel,norm_add_le]
          _ = ε + ‖c - f 0‖ := by rw [mem_sphere_iff_norm.mp hyimg]
          _ < ε + ε := add_lt_add_right hc1 ε
          _ = 2 * ε := by ring
        rw [← h2εeq, ← dist_eq_norm] at hdist
        grind [h2ε1 hdist, dist_zero_right]
      specialize hG_small y hP
      calc
        ‖G y - P' (Phi y)‖
          = ‖G y - (P (Phi y) - v)‖ := rfl
        _ ≤ ‖(G y : E)‖ + ‖P (Phi y)‖ + ‖v‖ := by grw [sub_sub_eq_add_sub, add_sub_right_comm,
          norm_add_le, norm_sub_le]
        _ ≤ _ := by linarith
  -- We derive a contradiction using the lemma for the stability of zero.
  obtain ⟨y, hy1, hy2⟩ := (((hStability_of_zero)) Gtilde hGtilde_cont) hpeturb_bound
  exact hGtilde_nonzero y hy1 hy2

/-- The invariance of domain theorem: if `U ⊆ E` is open,
  `f : E → E` is continuous on `U` and injective on `U`, then the image `f '' U` is open in `E`. -/
theorem invariance_of_domain_open_map (f : E → E) (U : Set E) (hU : IsOpen U)
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, hfx⟩
  rw [isOpen_iff] at hU
  have hclosedball: ∀ x' ∈ U, ∃ ε' > 0, closedBall x' ε' ⊆ U := by
    intro x' hx'
    obtain ⟨ε, hε, hball⟩ := hU x' hx'
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (div_two_lt_of_pos hε)).trans hball⟩
  obtain ⟨ε, hε , hclosedball⟩ := hclosedball x hxU
  -- Define `g` as a scaling and translating function.
  let g := fun (v : E) => ε • v + x
  have hg_inj : Function.Injective g := by simp [Function.Injective, g, hε.ne']
  have h_g_eq : g '' closedBall 0 1 = closedBall x ε := by
    rw [← Set.image_image (fun v ↦ v + x) (fun v ↦ ε • v) (closedBall 0 1), Set.image_smul,
      smul_unitClosedBall]
    simp only [Real.norm_eq_abs, Set.image_add_right, preimage_add_right_closedBall,
      sub_neg_eq_add, zero_add]
    rw [abs_of_pos hε]
  let e := f ∘ g
  have he_cont : ContinuousOn e (closedBall 0 1):=
    ContinuousOn.image_comp_continuous (h_g_eq ▸ hf_cont.mono hclosedball) (by fun_prop)
  have he_inj : Set.InjOn e (closedBall 0 1) := by
    rw [Set.InjOn.comp_iff hg_inj.injOn, h_g_eq]
    exact Set.InjOn.mono hclosedball hf_inj
  -- `e(0)` is in the interior using the prior version.
  have h_interior : e 0 ∈ interior (e '' closedBall 0 1) :=
    invariance_of_domain_interior e he_cont he_inj
  refine ⟨interior (f '' U), ⟨interior_subset, isOpen_interior, ?_⟩⟩
  unfold e g at h_interior
  rw [Set.image_comp, h_g_eq] at h_interior
  simp only [Function.comp_apply, smul_zero, zero_add] at h_interior
  grw [hfx, hclosedball] at h_interior
  exact h_interior

end DifferentialGeometry.Topology

end OMAInvarianceOfDomain

noncomputable section OMANoRetractionPlane

open Metric

namespace OMA.DimTwoCores

/-- There is no retraction of the closed unit disc of `ℂ` onto the unit circle: such a retraction
would give a continuous map `ℂ → Circle` restricting to the identity on the circle, whose lift
through the covering map `Circle.exp` would make the identity loop of the circle null-homotopic. -/
theorem no_retraction_complex (ρ : closedBall (0 : ℂ) 1 → sphere (0 : ℂ) 1) (hρ : Continuous ρ)
    (hfix : ∀ x : sphere (0 : ℂ) 1, ρ ⟨x.1, sphere_subset_closedBall x.2⟩ = x) : False := by
  have hden : ∀ z : ℂ, (((max 1 ‖z‖ : ℝ)) : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  let c : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨z / ((max 1 ‖z‖ : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact (div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))).2 (le_max_right _ _)⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_id.div (Complex.continuous_ofReal.comp
      (continuous_const.max continuous_norm)) hden
  have hcS : ∀ w : Circle, c (w : ℂ) = ⟨(w : ℂ), sphere_subset_closedBall w.2⟩ := by
    intro w
    apply Subtype.ext
    simp [c, Circle.norm_coe]
  let R : C(ℂ, Circle) := ⟨fun z => ⟨(ρ (c z)).1, (ρ (c z)).2⟩,
    Continuous.subtype_mk ((continuous_subtype_val.comp hρ).comp hc) _⟩
  have hR : ∀ w : Circle, R (w : ℂ) = w := by
    intro w
    apply Circle.ext
    show (ρ (c (w : ℂ))).1 = (w : ℂ)
    rw [hcS w]
    exact congrArg Subtype.val (hfix ⟨(w : ℂ), w.2⟩)
  have h1 : Circle.exp 0 = R 1 := by
    rw [Circle.exp_zero]
    have := hR 1
    rw [Circle.coe_one] at this
    exact this.symm
  obtain ⟨F, ⟨_, hFR⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts R 1 0 h1
  let γ : ℝ → ℝ := fun t => F (Circle.exp t : ℂ)
  have hγc : Continuous γ :=
    F.continuous.comp (continuous_subtype_val.comp Circle.exp.continuous)
  have hγ : ⇑Circle.exp ∘ γ = ⇑Circle.exp := by
    funext t
    have := congrFun hFR (Circle.exp t : ℂ)
    simp only [Function.comp_apply] at this
    simp only [Function.comp_apply, γ, this, hR]
  let γ' : ℝ → ℝ := fun t => t + γ 0
  have hγ'c : Continuous γ' := continuous_id.add continuous_const
  have hγ0 : Circle.exp (γ 0) = 1 := by
    have := congrFun hγ 0
    simp only [Function.comp_apply] at this
    rw [this, Circle.exp_zero]
  have hγ' : ⇑Circle.exp ∘ γ = ⇑Circle.exp ∘ γ' := by
    rw [hγ]
    funext t
    simp only [Function.comp_apply, γ', Circle.exp_add, hγ0, mul_one]
  have heq : γ = γ' := Circle.isCoveringMap_exp.eq_of_comp_eq hγc hγ'c hγ' 0 (by simp [γ'])
  have h2 := congrFun heq (2 * Real.pi)
  have h3 : γ (2 * Real.pi) = γ 0 := by
    simp only [γ, Circle.exp_two_pi, Circle.exp_zero]
  rw [h3] at h2
  simp only [γ'] at h2
  linarith [Real.pi_pos]

/-- There is no retraction of the closed unit disc of `ℝ²` onto the unit circle. -/
theorem no_retraction_closedBall_sphere
    (r : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hr : Continuous r)
    (hfix : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      r ⟨x.1, sphere_subset_closedBall x.2⟩ = x) : False := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let ρ : closedBall (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun z =>
    ⟨L (r ⟨L.symm z.1, by
        rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
        exact mem_closedBall_zero_iff.1 z.2⟩).1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.1 (r _).2⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    refine L.continuous.comp (continuous_subtype_val.comp (hr.comp ?_))
    exact Continuous.subtype_mk (L.symm.continuous.comp continuous_subtype_val) _
  refine no_retraction_complex ρ hρ ?_
  intro x
  apply Subtype.ext
  have hx : L.symm x.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 x.2
  have := hfix ⟨L.symm x.1, hx⟩
  show L (r ⟨L.symm x.1, _⟩).1 = x.1
  rw [this]
  exact L.apply_symm_apply x.1

/-- Brouwer's fixed-point theorem for the closed unit disc of `ℝ²`. -/
instance : DifferentialGeometry.Topology.BrouwerFixedPoint (EuclideanSpace ℝ (Fin 2)) where
  brouwer_fixed_point f hf := by
    by_contra h
    push Not at h
    obtain ⟨r, hr, hfix⟩ :=
      DifferentialGeometry.Topology.FixedPoint.exists_retraction_closedBall_sphere_of_continuous_of_no_fixedPoint
        f hf h
    exact no_retraction_closedBall_sphere r hr hfix

end OMA.DimTwoCores

end OMANoRetractionPlane

noncomputable section OMADimTwoCores

open Metric Set
open scoped Manifold

namespace OMA.DimTwoCores

/-- Two charts of a manifold modelled on the half-plane agree on which points have positive first
coordinate: the transition map is continuous and injective on an open subset of `ℝ²`, so by
invariance of domain its image is open, hence avoids the boundary line. -/
theorem pos_of_pos {M : Type*} [TopologicalSpace M]
    (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) {y : M}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) (hpos : 0 < (e y).1 0) : 0 < (e' y).1 0 := by
  let I := 𝓡∂ 2
  let τ := e.symm.trans e'
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q => (τ (I.symm q)).1
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 < q 0} ∩ I.symm ⁻¹' τ.source
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (τ.open_source.preimage I.continuous_symm)
  have hIs : ∀ q ∈ U, I (I.symm q) = q := fun q hq =>
    I.right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact (show (0 : ℝ) < q 0 from hq.1).le)
  have hcont : ContinuousOn g U :=
    continuous_subtype_val.comp_continuousOn
      (τ.continuousOn.comp I.continuous_symm.continuousOn (fun q hq => hq.2))
  have hinj : InjOn g U := by
    intro q1 h1 q2 h2 h
    have h' : τ (I.symm q1) = τ (I.symm q2) := Subtype.ext h
    have h'' := τ.injOn h1.2 h2.2 h'
    rw [← hIs q1 h1, ← hIs q2 h2, h'']
  have hopen := DifferentialGeometry.Topology.invariance_of_domain_open_map g U hU hcont hinj
  have hsub : g '' U ⊆ range I := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rintro _ ⟨q, -, rfl⟩
    exact (τ (I.symm q)).2
  have hl : I.symm (e y).1 = e y := I.left_inv (e y)
  have hp : (e y).1 ∈ U := by
    refine ⟨hpos, ?_⟩
    show I.symm (e y).1 ∈ τ.source
    rw [hl, OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hy, by simp [e.left_inv hy, hy']⟩
  have hgp : g (e y).1 = (e' y).1 := by
    simp only [g, τ, hl, OpenPartialHomeomorph.coe_trans, Function.comp_apply, e.left_inv hy]
  have hint : g (e y).1 ∈ interior (range I) := interior_maximal hsub hopen ⟨_, hp, rfl⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace, hgp] at hint
  exact hint

/-- A point of a manifold modelled on the half-plane is a boundary point exactly when any chart
around it sends it to the boundary line. -/
theorem mem_boundary_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) {y : M} (hy : y ∈ e.source) :
    y ∈ (𝓡∂ 2).boundary M ↔ (e y).1 0 = 0 := by
  have hb : y ∈ (𝓡∂ 2).boundary M ↔ (chartAt (EuclideanHalfSpace 2) y y).1 0 = 0 := by
    show extChartAt (𝓡∂ 2) y y ∈ frontier (range (𝓡∂ 2)) ↔ _
    rw [frontier_range_modelWithCornersEuclideanHalfSpace, extChartAt_coe]
    simp only [mem_ofPred_eq, Function.comp_apply, modelWithCornersEuclideanHalfSpace_toFun]
    exact eq_comm
  rw [hb]
  have hc := mem_chart_source (EuclideanHalfSpace 2) y
  have h1 := (chartAt (EuclideanHalfSpace 2) y y).2
  have h2 := (e y).2
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < (e y).1 0 := lt_of_le_of_ne h2 (Ne.symm hne)
    have := pos_of_pos e (chartAt (EuclideanHalfSpace 2) y) hy hc hpos
    linarith
  · intro h0
    by_contra hne
    have hpos : 0 < (chartAt (EuclideanHalfSpace 2) y y).1 0 := lt_of_le_of_ne h1 (Ne.symm hne)
    have := pos_of_pos (chartAt (EuclideanHalfSpace 2) y) e hc hy hpos
    linarith

/-- The model disc (`b = false`) or half-disc (`b = true`). -/
abbrev modelDisc (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if b then {p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 ≤ p 0}
  else Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1

theorem mem_modelDisc (b : Bool) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ modelDisc b ↔ ‖q‖ < 1 ∧ (b = true → 0 ≤ q 0) := by
  cases b <;> simp [modelDisc]

/-- A compact core of a disc or half-disc chart whose boundary points are exactly the points on
the edge of the half-disc. -/
def IsCore {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (K : Set M) : Prop :=
  ∃ (b : Bool) (U : Set M) (_ : IsOpen U) (h : U ≃ₜ modelDisc b),
    (∀ y : U, y.1 ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔
      b = true ∧ (h y).1 0 = 0) ∧
    K = Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}

theorem coord_sub_lt {a p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : ‖a - p‖ < r) :
    |a 0 - p 0| < r := by
  have := PiLp.norm_apply_le (a - p) 0
  simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
  linarith

/-- The core of the disc of radius `r` around the image of `x` in a chart. -/
theorem local_core {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (x : M) (hx : x ∈ e.source)
    (b : Bool) (r : ℝ) (hr : 0 < r) (htrue : b = true → (e x).1 0 = 0)
    (hfalse : b = false → r ≤ (e x).1 0)
    (hball : ball (e x).1 r ⊆ (𝓡∂ 2).symm ⁻¹' e.target) :
    ∃ K O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ K ∧ IsCore K := by
  let I := 𝓡∂ 2
  set p : EuclideanSpace ℝ (Fin 2) := (e x).1 with hpdef
  let U : Set M := e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball p r)
  have hUo : IsOpen U :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (isOpen_ball.preimage continuous_subtype_val)
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖r⁻¹ • v‖ = r⁻¹ * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have hmemD : ∀ y ∈ U, r⁻¹ • ((e y).1 - p) ∈ modelDisc b := by
    intro y hy
    rw [mem_modelDisc]
    have hy2 : ‖(e y).1 - p‖ < r := mem_ball_iff_norm.1 hy.2
    refine ⟨?_, fun hb => ?_⟩
    · rw [hnorm, inv_mul_lt_iff₀ hr, mul_one]
      exact hy2
    · have h0 := htrue hb
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [h0, sub_zero]
      exact mul_nonneg (inv_nonneg.2 hr.le) (e y).2
  have hmemH : ∀ q ∈ modelDisc b, 0 ≤ (p + r • q) 0 := by
    intro q hq
    rw [mem_modelDisc] at hq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    cases b with
    | true =>
      have h0 := htrue rfl
      rw [h0, zero_add]
      exact mul_nonneg hr.le (hq.2 rfl)
    | false =>
      have h1 := hfalse rfl
      have h2 := PiLp.norm_apply_le q 0
      rw [Real.norm_eq_abs] at h2
      have h3 : -1 < q 0 := by linarith [neg_abs_le (q 0), hq.1]
      nlinarith
  have hTarget : ∀ q (hq : q ∈ modelDisc b),
      (⟨p + r • q, hmemH q hq⟩ : EuclideanHalfSpace 2) ∈ e.target := by
    intro q hq
    have hw : p + r • q ∈ ball p r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have := ((mem_modelDisc b q).1 hq).1
      nlinarith [norm_nonneg q]
    have h' := hball hw
    have hl : I.symm (p + r • q) = ⟨p + r • q, hmemH q hq⟩ := I.left_inv ⟨p + r • q, hmemH q hq⟩
    simp only [mem_preimage] at h'
    rwa [hl] at h'
  have hcontE : Continuous fun y : U => e y.1 :=
    e.continuousOn.comp_continuous continuous_subtype_val (fun y => y.2.1)
  let h : U ≃ₜ modelDisc b :=
    { toFun := fun y => ⟨r⁻¹ • ((e y.1).1 - p), hmemD y.1 y.2⟩
      invFun := fun q => ⟨e.symm ⟨p + r • q.1, hmemH q.1 q.2⟩, by
        refine ⟨e.map_target (hTarget q.1 q.2), ?_⟩
        simp only [mem_preimage]
        rw [e.right_inv (hTarget q.1 q.2), mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le]
        have := ((mem_modelDisc b q.1).1 q.2).1
        nlinarith [norm_nonneg q.1]⟩
      left_inv := by
        intro y
        apply Subtype.ext
        have hpt : (⟨p + r • (r⁻¹ • ((e y.1).1 - p)), hmemH _ (hmemD y.1 y.2)⟩ :
            EuclideanHalfSpace 2) = e y.1 := by
          apply Subtype.ext
          simp only
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
        show e.symm _ = y.1
        rw [hpt]
        exact e.left_inv y.2.1
      right_inv := by
        intro q
        apply Subtype.ext
        show r⁻¹ • ((e (e.symm ⟨p + r • q.1, hmemH q.1 q.2⟩)).1 - p) = q.1
        rw [e.right_inv (hTarget q.1 q.2)]
        simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_subtype_val.comp hcontE).sub continuous_const).const_smul r⁻¹
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine e.continuousOn_symm.comp_continuous ?_ (fun q => hTarget q.1 q.2)
        exact Continuous.subtype_mk
          (continuous_const.add (continuous_subtype_val.const_smul r)) _ }
  have hh : ∀ y : U, (h y).1 = r⁻¹ • ((e y.1).1 - p) := fun y => rfl
  let O : Set M := e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball p (r / 2))
  refine ⟨Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}, O, ?_, ?_, ?_, ?_⟩
  · exact e.continuousOn.isOpen_inter_preimage e.open_source
      (isOpen_ball.preimage continuous_subtype_val)
  · refine ⟨hx, ?_⟩
    simp only [mem_preimage]
    exact mem_ball_self (half_pos hr)
  · intro y hy
    have hy2 : ‖(e y).1 - p‖ < r / 2 := mem_ball_iff_norm.1 hy.2
    have hyU : y ∈ U := ⟨hy.1, mem_ball_iff_norm.2 (by linarith)⟩
    refine ⟨⟨y, hyU⟩, ?_, rfl⟩
    simp only [mem_ofPred_eq, hh, mem_closedBall_zero_iff, hnorm]
    rw [inv_mul_le_iff₀ hr]
    linarith
  · refine ⟨b, U, hUo, h, ?_, rfl⟩
    intro y
    rw [mem_boundary_iff e y.2.1, hh]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hy2 : ‖(e y.1).1 - p‖ < r := mem_ball_iff_norm.1 y.2.2
    cases b with
    | true =>
      have h0 := htrue rfl
      rw [h0, sub_zero]
      simp [hr.ne']
    | false =>
      have h1 := hfalse rfl
      have h3 := coord_sub_lt hy2
      have h4 : (e y.1).1 0 ≠ 0 := by
        intro h5
        rw [h5, zero_sub, abs_neg] at h3
        have : |p 0| = p 0 := abs_of_nonneg (by linarith)
        linarith
      simp [h4]

/-- Every point of a manifold modelled on the half-plane has an open neighbourhood inside the
compact core of a disc or half-disc chart. -/
theorem exists_core {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (x : M) : ∃ K O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ K ∧ IsCore K := by
  let e := chartAt (EuclideanHalfSpace 2) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hT : IsOpen ((𝓡∂ 2).symm ⁻¹' e.target) :=
    e.open_target.preimage (𝓡∂ 2).continuous_symm
  have hpT : (e x).1 ∈ (𝓡∂ 2).symm ⁻¹' e.target := by
    have hl : (𝓡∂ 2).symm (e x).1 = e x := (𝓡∂ 2).left_inv (e x)
    simp only [mem_preimage]
    rw [hl]
    exact e.map_source hx
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hT _ hpT
  by_cases hp0 : (e x).1 0 = 0
  · exact local_core e x hx true r0 hr0 (fun _ => hp0) (fun h => by simp at h) hball
  · have hpos : 0 < (e x).1 0 := lt_of_le_of_ne (e x).2 (Ne.symm hp0)
    exact local_core e x hx false (min r0 ((e x).1 0)) (lt_min hr0 hpos)
      (fun h => by simp at h) (fun _ => min_le_right _ _)
      ((ball_subset_ball (min_le_left _ _)).trans hball)

end OMA.DimTwoCores

end OMADimTwoCores

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1.H1 := by
  intro M _ _ _ _ _ _
  classical
  choose K O hO hxO hOK hK using fun x : M => OMA.DimTwoCores.exists_core x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxO x⟩)
  refine ⟨t.image K, ?_, ?_⟩
  · intro S hS
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
    exact hK x
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion₂.2 ⟨K x, Finset.mem_image_of_mem K hx, hOK x hyx⟩
