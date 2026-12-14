import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1
import Mathlib

-- Credit: @longvvy
-- Composes the two merged sublemmas of the R1 reduction.

/-! Finite critical values leave a regular interval. A local density for the
oriented primitive then gives smoothness at every level in that interval. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1

open Arxiv.«2607.27197» Filter MeasureTheory Set
open scoped BigOperators Topology Interval ContDiff

/-- Finiteness suffices here, with no quantitative dependence on the number of sites. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    (equilibria q a).Finite

/-- On a neighborhood of a nonzero regular level, the slab integral is
an interval primitive of a twice continuously differentiable density. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    ∀ t : ℝ, t ≠ 0 → t ∉ potential q a '' equilibria q a →
      ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ᶠ s in 𝓝 t, I s = I t + ∫ z in t..s, f z

/-- Integrating a C² density in the level variable yields a C³ primitive. -/
theorem primitive_contDiff_three (f : ℝ → ℝ) (a : ℝ)
    (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 3 (fun t => ∫ s in a..t, f s) := by
  have hdiff : Differentiable ℝ (fun t => ∫ s in a..t, f s) := by
    intro t
    exact (hf.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
  have hderiv : deriv (fun t => ∫ s in a..t, f s) = f := by
    funext t
    exact hf.continuous.deriv_integral f a t
  have hthree : ContDiff ℝ (2 + 1) (fun t => ∫ s in a..t, f s) := by
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨hdiff, ?_, ?_⟩
    · simp
    · rw [hderiv]
      exact hf
  have hnum : (2 : ℕ∞ω) + 1 = 3 := by norm_num
  rw [hnum] at hthree
  exact hthree

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.H1 := by
  intro hfin hdens n hn q a ha hq htotal hmorse _
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  change ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
    ContDiffOn ℝ 3 I (Ioo (potential q a x) b)
  intro x hx
  let c := potential q a x
  let S := insert 0 (potential q a '' equilibria q a)
  have hS : S.Finite := ((hfin n hn q a ha hq htotal hmorse).image _).insert _
  have hc : c ∉ S \ {c} := fun h => h.2 rfl
  have hopen := (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopen
  refine ⟨c+r, by change c < c+r; linarith, ?_⟩
  intro t ht
  change c < t ∧ t < c+r at ht
  have htball : t ∈ Metric.ball c r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]
  have hout : t ∉ S := fun h => hball htball ⟨h, ht.1.ne'⟩
  obtain ⟨f,hf,heq⟩ := hdens n hn q a ha hq htotal t
    (fun h => hout (Or.inl h)) (fun h => hout (Or.inr h))
  have hcd : ContDiff ℝ 3 (fun s => I t + ∫ z in t..s, f z) :=
    contDiff_const.add (primitive_contDiff_three f t hf)
  exact (hcd.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1

-- Reuses the merged proof of Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R7.H1.R1.H2.R1.H1.R1.H1.
/-
The equilibrium set is closed because the force of each nonzero charge dominates
near its site. Nonzero total charge gives boundedness by rescaling at infinity.
The inverse function theorem isolates each equilibrium, so compactness gives finiteness.
The force formula and compactness argument follow
`Arxiv.2607.27197.maxwell_conjecture.variants.three_charges.R1.H1`.
-/

namespace OMA.MaxwellFiniteEquilibria

open Arxiv.«2607.27197» Filter InnerProductSpace Set
open scoped BigOperators Gradient Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)

private noncomputable def coulombTerm (c : ℝ) (v : E) : E :=
  (-c / ‖v‖ ^ 3) • v

private noncomputable def force (x : E) : E :=
  ∑ j, coulombTerm (q j) (x - a j)

private theorem continuousAt_coulombTerm (c : ℝ) {v : E} (hv : v ≠ 0) :
    ContinuousAt (coulombTerm c) v := by
  have hn := norm_ne_zero_iff.mpr hv
  unfold coulombTerm
  fun_prop (disch := exact pow_ne_zero _ hn)

private theorem norm_sub_derivative {b x : E} (hne : x ≠ b) :
    HasFDerivAt (fun y : E => ‖y - b‖) (‖x - b‖⁻¹ • innerSL ℝ (x - b)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hs : HasFDerivAt (fun y : E => ‖y - b‖ ^ 2)
      (2 • innerSL ℝ (x - b)) x := by
    simpa using ((hasFDerivAt_id x).sub_const b).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [hn]
    norm_num

private theorem coulomb_hasGradient (c : ℝ) {b x : E} (hne : x ≠ b) :
    HasGradientAt (fun y : E => c / dist y b) (coulombTerm c (x - b)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := ((hasDerivAt_inv hn).comp_hasFDerivAt x (norm_sub_derivative hne)).const_mul c
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hd using 1
  ext v
  simp [coulombTerm, toDual_apply_apply, div_eq_mul_inv, smul_smul]
  field_simp [hn]
  simp

private theorem mem_equilibria_iff (x : E) :
    x ∈ equilibria q a ↔ x ∉ range a ∧ force q a x = 0 := by
  change (_ ∧ _) ↔ _
  apply and_congr_right
  intro hx
  have hg : HasGradientAt (potential q a) (force q a x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    unfold potential force
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun j _ =>
      (coulomb_hasGradient (q j) (fun h => hx ⟨j, h.symm⟩)).hasFDerivAt
  rw [hg.gradient]

/-- At an equilibrium the Hessian makes the derivative of the differential invertible. -/
private theorem equilibria_discrete
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    IsDiscrete (equilibria q a) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let V := potential q a
  let H := fderiv ℝ (fderiv ℝ V) x
  have hker : H.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra h
    obtain ⟨w, hw⟩ := hnd x hx v h
    apply hw
    simpa [iteratedFDeriv_two_apply, H, V] using congrArg (fun l : E →L[ℝ] ℝ => l w) hv
  have hdim := (toDual ℝ E).toLinearEquiv.finrank_eq
  let L := ContinuousLinearEquiv.ofBijective H hker
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker)
  have hs : ContDiffAt ℝ 2 V x := by
    apply ContDiffAt.sum
    intro j _
    have hne : x ≠ a j := fun h => hx.1 ⟨j, h.symm⟩
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const hne)
      (dist_ne_zero.mpr hne)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ V) x := hs.fderiv_right (by norm_num)
  have hl : HasStrictFDerivAt (fderiv ℝ V) (L : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    hd.hasStrictFDerivAt (by norm_num)
  let U := hl.toOpenPartialHomeomorph (fderiv ℝ V)
  have hxU : x ∈ U.source := hl.mem_toOpenPartialHomeomorph_source
  refine ⟨U.source, U.open_source, Set.ext fun y => ?_⟩
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hyU, hy⟩ => U.injOn hyU hxU ?_, fun h => h ▸ ⟨hxU, hx⟩⟩
  change fderiv ℝ V y = fderiv ℝ V x
  exact (toDual ℝ E).symm.injective (hy.2.trans hx.2.symm)

/-- The force of the other charges is continuous at the given site. -/
private theorem eventually_not_equilibrium_at_site
    (ha : Function.Injective a) (i : Fin n) (hq : q i ≠ 0) :
    ∀ᶠ x in 𝓝 (a i), x ∉ equilibria q a := by
  let rest (x : E) := ∑ j ∈ Finset.univ.erase i, coulombTerm (q j) (x - a j)
  have hc : ContinuousAt rest (a i) := by
    apply tendsto_finsetSum
    intro j hj
    have hne : a i - a j ≠ 0 :=
      sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hj).symm)
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun y : E => y - a j) (x := a i) (by fun_prop)
  have hc' : ContinuousAt (fun x => ‖rest x‖ * ‖x - a i‖ ^ 2) (a i) :=
    hc.norm.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2)
  have hne : ‖rest (a i)‖ * ‖a i - a i‖ ^ 2 ≠ |q i| := by
    simpa using (abs_pos.mpr hq).ne
  filter_upwards [hc'.eventually_ne hne] with x hx
  intro he
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp he
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hsrc ⟨i, h.symm⟩)
  have hrest : rest x = -coulombTerm (q i) (x - a i) := eq_neg_of_add_eq_zero_left
    ((Finset.sum_erase_add Finset.univ (fun j => coulombTerm (q j) (x - a j))
      (Finset.mem_univ i)).trans hzero)
  apply hx
  rw [hrest, norm_neg, coulombTerm, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  field_simp [hn]

private theorem equilibria_closed (ha : Function.Injective a) (hq : ∀ i, q i ≠ 0) :
    IsClosed (equilibria q a) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hsrc : x ∈ range a
  · obtain ⟨i, rfl⟩ := hsrc
    exact eventually_not_equilibrium_at_site q a ha i (hq i)
  have hc : ContinuousAt (force q a) x := by
    apply tendsto_finsetSum
    intro j _
    have hne : x - a j ≠ 0 := sub_ne_zero.mpr fun h => hsrc ⟨j, h.symm⟩
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun y : E => y - a j) (x := x) (by fun_prop)
  have hne : force q a x ≠ 0 :=
    fun h => hx ((mem_equilibria_iff q a x).mpr ⟨hsrc, h⟩)
  exact (hc.eventually_ne hne).mono fun y hy he => hy ((mem_equilibria_iff q a y).mp he).2

private noncomputable def scaledForce (t : ℝ) (e : E) : E :=
  ∑ j, coulombTerm (q j) (e - t • a j)

/-- At reciprocal radius zero the rescaled force is the monopole field. -/
private theorem eventually_scaledForce_ne_zero (htotal : (∑ j, q j) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e ∈ Metric.sphere (0 : E) 1, scaledForce q a t e ≠ 0 := by
  apply (isCompact_sphere (0 : E) (1 : ℝ)).eventually_forall_of_forall_eventually
  intro e he
  have hu : ‖e‖ = 1 := by simpa using he
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at hu
  have hc : ContinuousAt (fun z : ℝ × E => scaledForce q a z.1 z.2) (0, e) := by
    apply tendsto_finsetSum
    intro j _
    have hne : e - (0 : ℝ) • a j ≠ 0 := by simpa using he0
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun z : ℝ × E => z.2 - z.1 • a j) (x := (0, e)) (by fun_prop)
  have hne : scaledForce q a 0 e ≠ 0 := by
    simpa [scaledForce, coulombTerm, hu, ← Finset.sum_smul] using
      smul_ne_zero (neg_ne_zero.mpr htotal) he0
  exact hc.eventually_ne hne

private theorem rescale_force (x : E) (t : ℝ) (ht : 0 < t) (hx : x ∉ range a) :
    scaledForce q a t (t • x) = (1 / t ^ 2) • force q a x := by
  rw [scaledForce, force, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hn : ‖x - a j‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => hx ⟨j, h.symm⟩)
  rw [coulombTerm, coulombTerm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    smul_smul, smul_smul, mul_pow]
  congr 1
  field_simp

private theorem equilibria_bounded (htotal : (∑ j, q j) ≠ 0) :
    Bornology.IsBounded (equilibria q a) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (eventually_scaledForce_ne_zero q a htotal)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨δ⁻¹, fun x hx => ?_⟩
  by_contra! hlarge
  have hnorm : 0 < ‖x‖ := (inv_pos.mpr hδ).trans hlarge
  let t := ‖x‖⁻¹
  have ht : 0 < t := inv_pos.mpr hnorm
  have hsmall : t < δ := (inv_lt_comm₀ hnorm hδ).mpr hlarge
  have htb : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Real.dist_eq, abs_of_pos ht] using hsmall
  have hunit : t • x ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, t, hnorm.ne']
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp hx
  exact hball htb (t • x) hunit (by rw [rescale_force q a x t ht hsrc, hzero, smul_zero])

theorem finite_equilibria (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    (htotal : (∑ j, q j) ≠ 0)
    (hmorse : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    (equilibria q a).Finite :=
  (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨equilibria_closed q a ha hq, equilibria_bounded q a htotal⟩).finite
    (equilibria_discrete q a hmorse)

end OMA.MaxwellFiniteEquilibria

private theorem maxwellSublemma1 :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.H1 := by
  intro n _ q a ha hq htotal hmorse
  exact OMA.MaxwellFiniteEquilibria.finite_equilibria q a ha hq htotal hmorse

-- Reuses the merged proof of Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R7.H1.R1.H2.R1.H1.R1.H2.
-- Credit: @longvvy

/-
# Regular-level C² density for the Coulomb slab integral

Let `V = potential q a` be the 3D Coulomb potential of `n > 0` nonzero point charges `q` at
distinct locations `a` with `∑ j, q j ≠ 0`, and let
`I(t) = ∫ x, (if 0 < V x ∧ V x ≤ t then ‖∇V(x)‖³ else if t < V x ∧ V x ≤ 0 then -‖∇V(x)‖³ else 0)`.

At any nonzero regular value `t ≠ 0`, `t ∉ V '' equilibria q a`:
1. The integrand of `I(s)` vanishes near every pole `a j` and decays as `O(‖x‖⁻⁶)` at infinity,
   so it is globally integrable on `ℝ³`, and for `s` close to `t` (same sign as `t`),
   `I(s) - I(t) = ± ∫_{slab(t, s)} ‖∇V(x)‖³ dx`.
2. Since `t ≠ 0`, the pole-free slab `{x ∉ range a | |V x - t| ≤ ε₀}` is compact (bounded at
   infinity since `V(x) → 0`, and bounded away from every pole `a j` since `|V(x)| → ∞`).
3. At each point `p` of the compact level set `S_t = {x ∉ range a | V x = t}`, `∇V(p) ≠ 0`,
   so some partial derivative `(∇V(p))_j ≠ 0`. Swapping coordinate `0` with `j` and replacing
   coordinate `0` by `V(x)` yields a `C^∞` local diffeomorphism `Ψ_p` straightening `V` to the
   first coordinate, with explicit Jacobian determinant `|det D(Ψ_p⁻¹)(w)| = |(∇V(Ψ_p⁻¹ w))_j|⁻¹`.
4. Covering compact `S_t` by finitely many such charts with `ContDiffBump` functions `β_k`,
   normalizing by `G = ∑ β_k` on a thin neighborhood `|V x - t| ≤ 2ε` where `G ≥ 1/2`, and
   multiplying by a 1D bump `θ(V x)` equal to `1` on `[t - ε, t + ε]` produces smooth compactly
   supported chart densities `h_k : ℝ³ → ℝ`.
5. Applying the change-of-variables formula and Fubini's theorem gives
   `I(s) = I(t) + ∫ z in t..s, f(z)` for `s ∈ (t - ε, t + ε)` where
   `f(u) = ∑ k, ∫ y : ℝ × ℝ, h_k (u, y)`, and differentiating twice under the integral sign
   proves `ContDiff ℝ 2 f`.
-/

namespace MaxwellRegularDensity

open Arxiv.«2607.27197» MeasureTheory Set Filter
open scoped BigOperators Topology Gradient Interval ContDiff

abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def eb (j : Fin 3) : E :=
  EuclideanSpace.single j (1 : ℝ)

private lemma inner_eb_right (v : E) (j : Fin 3) : inner ℝ v (eb j) = v.ofLp j := by
  simp [eb, EuclideanSpace.inner_single_right]

private lemma inner_eb_left (v : E) (j : Fin 3) : inner ℝ (eb j) v = v.ofLp j := by
  rw [real_inner_comm, inner_eb_right]

private noncomputable def gradTerm (p y : E) : E :=
  -(‖y - p‖ ^ 3)⁻¹ • (y - p)

private noncomputable def coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E :=
  ∑ k, q k • gradTerm (a k) y

/- ### Section 1: Explicit gradient and `C^∞` smoothness away from poles -/

private lemma hasFDerivAt_norm_sq_sub (p y : E) :
    HasFDerivAt (fun z : E => ‖z - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - p)) y := by
  have h1 : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const p
  refine h1.norm_sq.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_id, two_smul, add_apply]

private lemma hasDerivAt_rpow_neg_half {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num

private lemma sq_rpow_neg_half {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
  exact Real.rpow_neg_one r

private lemma sq_rpow_neg_three_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num

private lemma sq_rpow_three_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ ((3 / 2 : ℝ)) = r ^ 3 := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num

private lemma hasFDerivAt_inv_dist {p y : E} (h : y ≠ p) :
    HasFDerivAt (fun z : E => (dist z p)⁻¹) (innerSL ℝ (gradTerm p y)) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp := (hasDerivAt_rpow_neg_half hsq).comp_hasFDerivAt y (hasFDerivAt_norm_sq_sub p y)
  have heq : (fun z : E => (dist z p)⁻¹) =ᶠ[𝓝 y] (fun z : E => (‖z - p‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [dist_eq_norm, sq_rpow_neg_half hzpos]
  refine (hcomp.congr_of_eventuallyEq heq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gradTerm, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  rw [sq_rpow_neg_three_halves hpos]
  ring

private lemma hasFDerivAt_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (potential q a) (innerSL ℝ (coulombGrad q a y)) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hsum : HasFDerivAt (fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹)
      (∑ k : Fin n, q k • innerSL ℝ (gradTerm (a k) y)) y :=
    HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_inv_dist (hne k)).const_mul (q k)
  have hpot : potential q a = fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹ := by
    ext z; simp [potential, div_eq_mul_inv]
  rw [hpot]
  refine hsum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [coulombGrad]

private lemma fderiv_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    fderiv ℝ (potential q a) y = innerSL ℝ (coulombGrad q a y) :=
  (hasFDerivAt_potential q a hy).fderiv

private lemma norm_fderiv_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ‖fderiv ℝ (potential q a) y‖ = ‖coulombGrad q a y‖ := by
  rw [fderiv_potential q a hy]
  exact LinearIsometry.norm_map (InnerProductSpace.toDual ℝ E).toLinearIsometry _

private lemma gradient_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ∇ (potential q a) y = coulombGrad q a y := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_potential q a hy]
  rfl

private lemma contDiff_norm_sq_sub (p : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : E => ‖z - p‖ ^ 2) := by
  have heq : (fun z : E => ‖z - p‖ ^ 2) = fun z : E => inner ℝ (z - p) (z - p) := by
    ext z; exact (real_inner_self_eq_norm_sq (z - p)).symm
  rw [heq]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

private lemma contDiffAt_inv_dist {p y : E} (h : y ≠ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (dist z p)⁻¹) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : ‖y - p‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (‖z - p‖ ^ 2) ^ (-(1 / 2 : ℝ))) y := by
    simpa [Function.comp_def] using
      (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) hsq).comp y
        (contDiff_norm_sq_sub p).contDiffAt
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with z hz
  have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [dist_eq_norm, sq_rpow_neg_half hzpos]

private lemma contDiffAt_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (potential q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hpot : potential q a = fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹ := by
    ext z; simp [potential, div_eq_mul_inv]
  rw [hpot]
  exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (contDiffAt_inv_dist (hne k))

private lemma contDiffAt_gradTerm {p y : E} (h : y ≠ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gradTerm p) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : ‖y - p‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hscalar : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ)))) y := by
    simpa [Function.comp_def] using
      ((Real.contDiffAt_rpow_const_of_ne (p := -(3 / 2 : ℝ)) hsq).comp y
        (contDiff_norm_sq_sub p).contDiffAt).neg
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => z - p) y :=
    (contDiff_id.sub contDiff_const).contDiffAt
  refine (hscalar.smul hvec).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with z hz
  have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  change -(‖z - p‖ ^ 3)⁻¹ • (z - p) = (-(‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))) • (z - p)
  rw [sq_rpow_neg_three_halves hzpos]

private lemma contDiffAt_coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coulombGrad q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  exact ContDiffAt.sum fun k _ => (contDiffAt_gradTerm (hne k)).const_smul (q k)

private lemma contDiffAt_norm_fderiv_cube {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (hgrad : coulombGrad q a y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => ‖fderiv ℝ (potential q a) z‖ ^ 3) y := by
  have hpos : 0 < ‖coulombGrad q a y‖ := norm_pos_iff.mpr hgrad
  have hsq_ne : ‖coulombGrad q a y‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hcg := contDiffAt_coulombGrad q a hy
  have hnormsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => ‖coulombGrad q a z‖ ^ 2) y := by
    have heq : (fun z : E => ‖coulombGrad q a z‖ ^ 2) =
        fun z => inner ℝ (coulombGrad q a z) (coulombGrad q a z) := by
      ext z; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact hcg.inner ℝ hcg
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (‖coulombGrad q a z‖ ^ 2) ^ ((3 / 2 : ℝ))) y := by
    simpa [Function.comp_def] using
      (Real.contDiffAt_rpow_const_of_ne (p := (3 / 2 : ℝ)) hsq_ne).comp y hnormsq
  have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  refine hcd.congr_of_eventuallyEq ?_
  have hev_nz : ∀ᶠ z in 𝓝 y, coulombGrad q a z ≠ 0 :=
    hcg.continuousAt.eventually (isOpen_ne.mem_nhds hgrad)
  filter_upwards [hopen_pole.mem_nhds hy, hev_nz] with z hz hzg
  rw [norm_fderiv_potential q a hz, sq_rpow_three_halves (norm_pos_iff.mpr hzg)]

private lemma norm_gradTerm {p y : E} (h : y ≠ p) :
    ‖gradTerm p y‖ = (‖y - p‖ ^ 2)⁻¹ := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [gradTerm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
  field_simp [hpos.ne']

/- ### Section 2: Pole avoidance, infinity decay, global integrability, and slab difference -/

private noncomputable def slabIntegrand {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (s : ℝ) (x : E) : ℝ :=
  let u := potential q a x
  let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
  if 0 < u ∧ u ≤ s then w else if s < u ∧ u ≤ 0 then -w else 0

/-- Away from `Set.range a`, `|potential q a x|` exceeds any bound `B` sufficiently close to each pole. -/
private lemma exists_pole_potential_large {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, x ∉ Set.range a →
      (∃ j : Fin n, dist x (a j) < δ) → B < |potential q a x| := by
  have hsingle : ∀ j : Fin n, ∃ δj : ℝ, 0 < δj ∧ ∀ x : E, x ∉ Set.range a →
      dist x (a j) < δj → B < |potential q a x| := by
    intro j
    let s : Finset (Fin n) := Finset.univ.erase j
    have hr_ex : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ s, 2 * r ≤ ‖a j - a k‖ := by
      by_cases hs : s.Nonempty
      · let d : ℝ := s.inf' hs (fun k => ‖a j - a k‖)
        have hd : 0 < d := (Finset.lt_inf'_iff hs).mpr fun k hk =>
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (ha h.symm))
        exact ⟨d / 2, half_pos hd, fun k hk => by linarith [Finset.inf'_le (fun k => ‖a j - a k‖) hk]⟩
      · exact ⟨1, zero_lt_one, fun k hk => False.elim (hs ⟨k, hk⟩)⟩
    obtain ⟨r, hr_pos, hr_sep⟩ := hr_ex
    let M : ℝ := ∑ k ∈ s, |q k| / r
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ => by positivity
    let B' : ℝ := max B 0
    have hqj_pos : 0 < |q j| := abs_pos.mpr (hq j)
    let δj : ℝ := min r (|q j| / (B' + M + 1))
    have hδj_pos : 0 < δj := lt_min hr_pos (div_pos hqj_pos (by linarith [le_max_right B 0]))
    refine ⟨δj, hδj_pos, fun x hx hlt => ?_⟩
    rw [dist_eq_norm] at hlt
    have hne : ∀ k : Fin n, x ≠ a k := fun k hk => hx ⟨k, hk.symm⟩
    have hxj_pos : 0 < ‖x - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne j))
    have hxj_lt_r : ‖x - a j‖ < r := hlt.trans_le (min_le_left _ _)
    have hxj_lt_ratio : ‖x - a j‖ < |q j| / (B' + M + 1) := hlt.trans_le (min_le_right _ _)
    have hrest : |∑ k ∈ s, q k / dist x (a k)| ≤ M := by
      calc |∑ k ∈ s, q k / dist x (a k)|
          ≤ ∑ k ∈ s, |q k / dist x (a k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ s, |q k| / r := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_div, dist_eq_norm, abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k)))]
            have hxk_ge : r ≤ ‖x - a k‖ := by
              have htri : ‖a j - a k‖ ≤ ‖a j - x‖ + ‖x - a k‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (a j - x) (x - a k)
              have hsym : ‖a j - x‖ = ‖x - a j‖ := norm_sub_rev (a j) x
              linarith [hr_sep k hk, htri, hsym]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hr_pos hxk_ge
    have hsplit : potential q a x = q j / dist x (a j) + ∑ k ∈ s, q k / dist x (a k) :=
      (Finset.add_sum_erase Finset.univ (fun k => q k / dist x (a k)) (Finset.mem_univ j)).symm
    have hmain : B' + M + 1 < |q j / dist x (a j)| := by
      rw [abs_div, dist_eq_norm, abs_of_pos hxj_pos, lt_div_iff₀ hxj_pos]
      have h1 : (B' + M + 1) * ‖x - a j‖ < (B' + M + 1) * (|q j| / (B' + M + 1)) :=
        mul_lt_mul_of_pos_left hxj_lt_ratio (by linarith [le_max_right B 0])
      rwa [mul_div_cancel₀ _ (by linarith [le_max_right B 0] : B' + M + 1 ≠ 0)] at h1
    have htri : |q j / dist x (a j)| - |∑ k ∈ s, q k / dist x (a k)| ≤ |potential q a x| := by
      rw [hsplit]
      have h1 := abs_sub_abs_le_abs_sub (q j / dist x (a j)) (-(∑ k ∈ s, q k / dist x (a k)))
      simpa [sub_neg_eq_add, abs_neg] using h1
    have hB_le : B ≤ B' := le_max_left B 0
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose δj hδj_pos hδj_prop using hsingle
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δj,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hδj_pos j, ?_⟩
  intro x hx ⟨j, hj⟩
  exact hδj_prop j x hx (hj.trans_le (Finset.inf'_le δj (Finset.mem_univ j)))

/-- For large `‖x‖`, `|potential q a x| < c`. -/
private lemma exists_radius_potential_small {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, R < ‖x‖ → |potential q a x| < c := by
  let A : ℝ := ∑ k : Fin n, ‖a k‖
  let S : ℝ := ∑ k : Fin n, |q k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  let R : ℝ := max (2 * A + 1) (2 * S / c + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R, hR_pos, fun x hx => ?_⟩
  have h1 : 2 * A + 1 < ‖x‖ := (le_max_left _ _).trans_lt hx
  have h2 : 2 * S / c + 1 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hx_pos : 0 < ‖x‖ := by linarith
  have hbound : |potential q a x| ≤ 2 * S / ‖x‖ := by
    calc |potential q a x|
        ≤ ∑ k : Fin n, |q k / dist x (a k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, |q k| / (‖x‖ / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hak : ‖a k‖ ≤ A :=
            Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ k)
          have hge : ‖x‖ / 2 ≤ ‖x - a k‖ := by
            have := norm_sub_norm_le x (a k)
            linarith
          have hpos : 0 < ‖x - a k‖ := by linarith
          rw [abs_div, dist_eq_norm, abs_of_pos hpos]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hx_pos) hge
      _ = S / (‖x‖ / 2) := by rw [← Finset.sum_div]
      _ = 2 * S / ‖x‖ := by ring
  have hlt : 2 * S / ‖x‖ < c := by
    rw [div_lt_iff₀ hx_pos]
    have hmul : 2 * S < c * ‖x‖ := by
      have h2' : 2 * S / c < ‖x‖ := by linarith
      have := (div_lt_iff₀ hc).mp h2'
      linarith
    linarith
  exact hbound.trans_lt hlt

/-- Global integrability of the slab integrand `slabIntegrand q a s` on `ℝ³`. -/
private lemma integrable_slabIntegrand {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (s : ℝ) :
    Integrable (slabIntegrand q a s) volume := by
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := exists_pole_potential_large hn q a ha hq (|s| + 1)
  let A : ℝ := ∑ k : Fin n, ‖a k‖
  let S : ℝ := ∑ k : Fin n, |q k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  let R : ℝ := 2 * A + 2
  have hR_pos : 0 < R := by linarith
  -- Compact annular-like region where integrand can be nonzero inside closedBall 0 R
  let K : Set E := Metric.closedBall (0 : E) R ∩ ⋂ j : Fin n, {x : E | δ ≤ dist x (a j)}
  have hK_closed : IsClosed K :=
    Metric.isClosed_closedBall.inter (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_nopole : ∀ x ∈ K, x ∉ Set.range a := by
    intro x hx ⟨j, hj⟩
    have h1 : δ ≤ dist x (a j) := (Set.mem_iInter.mp hx.2) j
    rw [hj, dist_self] at h1
    linarith
  have hcont_K : ContinuousOn (fun x : E => ‖coulombGrad q a x‖ ^ 3) K := fun x hx =>
    (((contDiffAt_coulombGrad q a (hK_nopole x hx)).continuousAt.norm).pow 3).continuousWithinAt
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖coulombGrad q a x‖ ^ 3 ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀max⟩ := hK_comp.exists_isMaxOn hKne hcont_K
      exact ⟨max (‖coulombGrad q a x₀‖ ^ 3) 0, le_max_right _ _,
        fun x hx => (hx₀max hx).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun x hx => False.elim (hKne ⟨x, hx⟩)⟩
  obtain ⟨M, hM_nonneg, hM_bound⟩ := hM_ex
  -- Dominating function: C * (1 + ‖x‖) ^ (-6 : ℝ), integrable on E = ℝ³
  let C : ℝ := max (M * (1 + R) ^ 6) ((16 * S) ^ 3) + 1
  have hC_pos : 0 < C := by positivity
  have hdom_int : Integrable (fun x : E => C * (1 + ‖x‖) ^ (-6 : ℝ)) volume := by
    have hfin : (Module.finrank ℝ E : ℝ) < (6 : ℝ) := by
      simp [E]; norm_num
    exact (integrable_one_add_norm hfin).const_mul C
  have hmeas : AEStronglyMeasurable (slabIntegrand q a s) volume := by
    have hV_meas : Measurable (potential q a) := by
      unfold potential; fun_prop
    have hcg_meas : Measurable (fun x : E => ‖coulombGrad q a x‖ ^ 3) := by
      have h1 : Measurable (coulombGrad q a) := by
        unfold coulombGrad gradTerm; fun_prop
      exact h1.norm.pow_const 3
    have h0_meas : Measurable (fun x : E =>
        let u := potential q a x
        let w := ‖coulombGrad q a x‖ ^ 3
        if 0 < u ∧ u ≤ s then w else if s < u ∧ u ≤ 0 then -w else 0) := by
      refine Measurable.ite
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
        hcg_meas ?_
      exact Measurable.ite
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
        hcg_meas.neg measurable_const
    refine h0_meas.aestronglyMeasurable.congr ?_
    have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    simp only [slabIntegrand, norm_fderiv_potential q a hx]
  refine hdom_int.mono' hmeas ?_
  have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
  have hne_all : ∀ k : Fin n, x ≠ a k := fun k hk => hx ⟨k, hk.symm⟩
  have hpos_one : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hrpow_eq : (1 + ‖x‖) ^ (-6 : ℝ) = ((1 + ‖x‖) ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos_one.le, Real.rpow_natCast]
  by_cases hnear : ∃ j : Fin n, dist x (a j) < δ
  · have hbig : |s| + 1 < |potential q a x| := hδ_prop x hx hnear
    have h0 : slabIntegrand q a s x = 0 := by
      unfold slabIntegrand
      have hc1 : ¬ (0 < potential q a x ∧ potential q a x ≤ s) := by
        rintro ⟨h1, h2⟩
        have : |potential q a x| ≤ |s| := by
          rw [abs_of_pos h1]
          exact h2.trans (le_abs_self s)
        linarith
      have hc2 : ¬ (s < potential q a x ∧ potential q a x ≤ 0) := by
        rintro ⟨h1, h2⟩
        have : |potential q a x| ≤ |s| := by
          rw [abs_of_nonpos h2]
          have : -s ≤ |s| := neg_le_abs s
          linarith
        linarith
      rw [if_neg hc1, if_neg hc2]
    rw [h0, norm_zero]
    positivity
  · push Not at hnear
    have hsi_le : ‖slabIntegrand q a s x‖ ≤ ‖coulombGrad q a x‖ ^ 3 := by
      have hw : ‖fderiv ℝ (potential q a) x‖ ^ 3 = ‖coulombGrad q a x‖ ^ 3 := by
        rw [norm_fderiv_potential q a hx]
      dsimp only [slabIntegrand]
      rw [hw]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_zero]; positivity
    refine hsi_le.trans ?_
    rw [hrpow_eq]
    by_cases hleR : ‖x‖ ≤ R
    · have hxK : x ∈ K :=
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hleR,
          Set.mem_iInter.mpr hnear⟩
      have h1 : ‖coulombGrad q a x‖ ^ 3 ≤ M := hM_bound x hxK
      have hpow_le : (1 + ‖x‖) ^ 6 ≤ (1 + R) ^ 6 := pow_le_pow_left₀ hpos_one.le (by linarith) 6
      have hC_ge : M * (1 + R) ^ 6 ≤ C := (le_max_left _ _).trans (by linarith)
      have hmul : ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6 ≤ C := by
        calc ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6
            ≤ M * (1 + R) ^ 6 := mul_le_mul h1 hpow_le (by positivity) hM_nonneg
          _ ≤ C := hC_ge
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos_one 6)]
      exact hmul
    · push Not at hleR
      have hx_ge2 : 2 ≤ ‖x‖ := by linarith
      have h1x_le : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
      have hcg_le : ‖coulombGrad q a x‖ ≤ 4 * S / ‖x‖ ^ 2 := by
        calc ‖coulombGrad q a x‖
            ≤ ∑ k : Fin n, ‖q k • gradTerm (a k) x‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin n, |q k| / (‖x‖ / 2) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs, norm_gradTerm (hne_all k), ← div_eq_mul_inv]
              have hak : ‖a k‖ ≤ A :=
                Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ k)
              have hge : ‖x‖ / 2 ≤ ‖x - a k‖ := by
                have := norm_sub_norm_le x (a k)
                linarith
              have hsq : (‖x‖ / 2) ^ 2 ≤ ‖x - a k‖ ^ 2 := sq_le_sq' (by linarith) hge
              exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsq
          _ = S / (‖x‖ / 2) ^ 2 := by rw [← Finset.sum_div]
          _ = 4 * S / ‖x‖ ^ 2 := by ring
      have hcube : ‖coulombGrad q a x‖ ^ 3 ≤ (4 * S / ‖x‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hcg_le 3
      have hpow_le : (1 + ‖x‖) ^ 6 ≤ (2 * ‖x‖) ^ 6 := pow_le_pow_left₀ hpos_one.le h1x_le 6
      have hC_ge : (16 * S) ^ 3 ≤ C := (le_max_right _ _).trans (by linarith)
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos_one 6)]
      have hprod_le : (4 * S / ‖x‖ ^ 2) ^ 3 * (2 * ‖x‖) ^ 6 = (16 * S) ^ 3 := by
        have hx0 : ‖x‖ ≠ 0 := by linarith
        field_simp [hx0]
        ring
      calc ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6
          ≤ (4 * S / ‖x‖ ^ 2) ^ 3 * (2 * ‖x‖) ^ 6 :=
            mul_le_mul hcube hpow_le (by positivity) (by positivity)
        _ = (16 * S) ^ 3 := hprod_le
        _ ≤ C := hC_ge

/-- Pointwise slab difference identity when `s` and `t` have the same strict sign. -/
private lemma slabIntegrand_sub_of_le {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {t s : ℝ} (hsame : (0 < t ∧ 0 < s) ∨ (t < 0 ∧ s < 0)) (hle : t ≤ s) (x : E) :
    slabIntegrand q a s x - slabIntegrand q a t x =
      Set.indicator {y : E | t < potential q a y ∧ potential q a y ≤ s}
        (fun y => ‖fderiv ℝ (potential q a) y‖ ^ 3) x := by
  dsimp only [slabIntegrand]
  set u := potential q a x
  set w := ‖fderiv ℝ (potential q a) x‖ ^ 3
  rcases hsame with ⟨ht, hs⟩ | ⟨ht, hs⟩
  · have h1 : ¬ (s < u ∧ u ≤ 0) := fun h => by linarith
    have h2 : ¬ (t < u ∧ u ≤ 0) := fun h => by linarith
    rw [if_neg h1, if_neg h2]
    by_cases hm : t < u ∧ u ≤ s
    · have hmem : x ∈ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_mem hmem, if_pos ⟨ht.trans hm.1, hm.2⟩,
        if_neg (fun h => by linarith [hm.1, h.2]), sub_zero]
    · have hmem : x ∉ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_notMem hmem]
      by_cases hle_t : u ≤ t
      · by_cases hpos : 0 < u
        · rw [if_pos ⟨hpos, hle_t.trans hle⟩, if_pos ⟨hpos, hle_t⟩, sub_self]
        · rw [if_neg (fun h => hpos h.1), if_neg (fun h => hpos h.1), sub_self]
      · have hgt_s : s < u := by
          by_contra h
          exact hm ⟨lt_of_not_ge hle_t, le_of_not_gt h⟩
        rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2]), sub_self]
  · have h1 : ¬ (0 < u ∧ u ≤ s) := fun h => by linarith
    have h2 : ¬ (0 < u ∧ u ≤ t) := fun h => by linarith
    rw [if_neg h1, if_neg h2]
    by_cases hm : t < u ∧ u ≤ s
    · have hmem : x ∈ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_mem hmem, if_neg (fun h => by linarith [hm.2, h.1]),
        if_pos ⟨hm.1, hm.2.trans hs.le⟩, zero_sub, neg_neg]
    · have hmem : x ∉ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_notMem hmem]
      by_cases hgt_s : s < u
      · by_cases hle0 : u ≤ 0
        · rw [if_pos ⟨hgt_s, hle0⟩, if_pos ⟨hle.trans_lt hgt_s, hle0⟩, sub_self]
        · rw [if_neg (fun h => hle0 h.2), if_neg (fun h => hle0 h.2), sub_self]
      · have hle_t : u ≤ t := by
          by_contra h
          exact hm ⟨lt_of_not_ge h, le_of_not_gt hgt_s⟩
        rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]), sub_self]

/- ### Section 3: Explicit straightening diffeomorphism and Jacobian determinant -/

private noncomputable def coordEquiv : E ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma coordEquiv_apply (w : E) :
    coordEquiv w = (w.ofLp 0, (w.ofLp 1, w.ofLp 2)) := by
  rfl

private lemma coordEquiv_symm_apply (u : ℝ) (y : ℝ × ℝ) :
    coordEquiv.symm (u, y) = WithLp.toLp 2 ![u, y.1, y.2] := by
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_coordEquiv :
    MeasurePreserving coordEquiv volume (volume.prod (volume.prod volume)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
      (volume.prod volume) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

/-- Straightening map putting `potential q a x` in coordinate `0` and swapping `0` with `j`. -/
private noncomputable def straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    (x : E) : E :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = 0 then potential q a x else x.ofLp (Equiv.swap (0 : Fin 3) j i))

private lemma straightenMap_ofLp_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3) (x : E) :
    (straightenMap q a j x).ofLp 0 = potential q a x := by
  simp [straightenMap]

/-- Linearization of `straightenMap` given a gradient vector `g : E` with `g.ofLp j ≠ 0`. -/
private noncomputable def straightenCLM (g : E) (j : Fin 3) : E →L[ℝ] E :=
  ((innerSL ℝ g).smulRight (eb 0)) +
    ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) +
    ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2))

private lemma straightenCLM_apply (g : E) (j : Fin 3) (v : E) :
    straightenCLM g j v =
      WithLp.toLp 2 (fun i : Fin 3 =>
        if i = 0 then inner ℝ g v else v.ofLp (Equiv.swap (0 : Fin 3) j i)) := by
  ext i
  fin_cases i
  · simp [straightenCLM, eb]
  · simp [straightenCLM, eb, EuclideanSpace.inner_single_left]
  · simp [straightenCLM, eb, EuclideanSpace.inner_single_left]

/-- Explicit continuous linear inverse of `straightenCLM g j` when `g.ofLp j ≠ 0`. -/
private noncomputable def straightenCLE (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) : E ≃L[ℝ] E :=
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) j
  let invLin : E →L[ℝ] E :=
    (((g.ofLp j)⁻¹ • (innerSL ℝ (eb 0) - g.ofLp (σ 1) • innerSL ℝ (eb 1) -
        g.ofLp (σ 2) • innerSL ℝ (eb 2))).smulRight (eb j)) +
      ((innerSL ℝ (eb 1)).smulRight (eb (σ 1))) +
      ((innerSL ℝ (eb 2)).smulRight (eb (σ 2)))
  ContinuousLinearEquiv.equivOfInverse (straightenCLM g j) invLin
    (by
      intro v
      ext i
      have hinner : inner ℝ g v =
          g.ofLp 0 * v.ofLp 0 + g.ofLp 1 * v.ofLp 1 + g.ofLp 2 * v.ofLp 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [mul_comm]
      fin_cases j <;> fin_cases i <;>
        simp [invLin, straightenCLM_apply, σ, eb, EuclideanSpace.inner_single_left,
          Equiv.swap_apply_def, hinner] at hgj ⊢ <;>
        (try field_simp [hgj]) <;> ring)
    (by
      intro u
      ext i
      have hinner_fn : ∀ w : E, inner ℝ g w =
          g.ofLp 0 * w.ofLp 0 + g.ofLp 1 * w.ofLp 1 + g.ofLp 2 * w.ofLp 2 := fun w => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [mul_comm]
      fin_cases j <;> fin_cases i <;>
        simp [invLin, straightenCLM_apply, σ, eb, EuclideanSpace.inner_single_left,
          Equiv.swap_apply_def, hinner_fn] at hgj ⊢ <;>
        (try field_simp [hgj]) <;> ring)

private lemma coe_straightenCLE (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) :
    (straightenCLE g j hgj : E →L[ℝ] E) = straightenCLM g j := by
  ext v; simp [straightenCLE]

/-- Exact determinant of `straightenCLM g j`: `|det (straightenCLM g j)| = |g.ofLp j|`. -/
private lemma abs_det_straightenCLM (g : E) (j : Fin 3) :
    |(straightenCLM g j).det| = |g.ofLp j| := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : (straightenCLM g j).det =
      LinearMap.det (straightenCLM g j : E →ₗ[ℝ] E) := rfl
  rw [hdet, ← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_three]
  have hM : ∀ r c : Fin 3,
      LinearMap.toMatrix b b (straightenCLM g j : E →ₗ[ℝ] E) r c =
        (straightenCLM g j (eb c)).ofLp r := by
    intro r c
    rw [LinearMap.toMatrix_apply]
    have hbc : b c = eb c := by
      ext k; simp [b, eb]
    rw [hbc]
    simp [b]
  simp only [hM]
  fin_cases j <;>
    simp [straightenCLM_apply, eb, EuclideanSpace.inner_single_right,
      Equiv.swap_apply_def, abs_neg]

/-- Exact determinant of `(straightenCLE g j hgj).symm`: `|det| = |g.ofLp j|⁻¹`. -/
private lemma abs_det_straightenCLE_symm (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) :
    |((straightenCLE g j hgj).symm : E →L[ℝ] E).det| = |g.ofLp j|⁻¹ := by
  have hcomp : (((straightenCLE g j hgj).symm : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
      ((straightenCLE g j hgj : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := by
    ext v; simp
  have hdet_mul : ((straightenCLE g j hgj).symm : E →L[ℝ] E).det *
      (straightenCLE g j hgj : E →L[ℝ] E).det = 1 := by
    change LinearMap.det (((straightenCLE g j hgj).symm : E →L[ℝ] E) : E →ₗ[ℝ] E) *
        LinearMap.det ((straightenCLE g j hgj : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |((straightenCLE g j hgj).symm : E →L[ℝ] E).det| *
      |(straightenCLM g j).det| = 1 := by
    rw [← abs_mul, ← coe_straightenCLE g j hgj, hdet_mul, abs_one]
  rw [abs_det_straightenCLM] at habs
  exact eq_inv_of_mul_eq_one_left habs

private lemma hasFDerivAt_straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (straightenMap q a j) (straightenCLM (coulombGrad q a y) j) y := by
  have h0 : HasFDerivAt (fun z : E => (potential q a z) • eb 0)
      ((innerSL ℝ (coulombGrad q a y)).smulRight (eb 0)) y :=
    (hasFDerivAt_potential q a hy).smul_const (eb 0)
  have h1 : HasFDerivAt (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1)
      ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) y := by
    have heq : (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1) =
        fun z => ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) z := by
      ext z i
      simp [inner_eb_right, real_inner_comm]
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 : HasFDerivAt (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2)
      ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) y := by
    have heq : (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2) =
        fun z => ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) z := by
      ext z i
      simp [inner_eb_right, real_inner_comm]
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  have hsum := (h0.add h1).add h2
  have heq : straightenMap q a j = fun z : E =>
      potential q a z • eb 0 + z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1 +
        z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2 := by
    ext z i
    fin_cases i <;> simp [straightenMap, eb]
  rw [heq]
  exact hsum

private lemma contDiffAt_straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (straightenMap q a j) y := by
  have heq : straightenMap q a j = fun z : E =>
      potential q a z • eb 0 +
        ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) z +
        ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) z := by
    ext z i
    fin_cases i <;> simp [straightenMap, eb, EuclideanSpace.inner_single_left]
  rw [heq]
  exact (((contDiffAt_potential q a hy).smul contDiffAt_const).add
    (ContinuousLinearMap.contDiff _).contDiffAt).add
    (ContinuousLinearMap.contDiff _).contDiffAt

/- ### Section 4: `C²` smoothness of 2D slice integrals of smooth compactly supported functions -/

private lemma slice_integrable_of_compact_support (h : E → ℝ) (hcont : Continuous h)
    (hcs : HasCompactSupport h) (u : ℝ) :
    Integrable (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := hcs.isBounded.subset_closedBall (0 : E)
  let B : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) (max M 1)
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hcont_y : Continuous (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) := by
    have h1 : Continuous (fun y : ℝ × ℝ => WithLp.toLp 2 ![u, y.1, y.2] : ℝ × ℝ → E) := by
      have : (fun y : ℝ × ℝ => WithLp.toLp 2 ![u, y.1, y.2] : ℝ × ℝ → E) =
          fun y => u • eb 0 + y.1 • eb 1 + y.2 • eb 2 := by
        ext y i; fin_cases i <;> simp [eb]
      rw [this]
      fun_prop
    have heq : (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) =
        fun y => h (WithLp.toLp 2 ![u, y.1, y.2]) := by
      ext y; rw [coordEquiv_symm_apply]
    rw [heq]
    exact hcont.comp h1
  have hsupp : Function.support (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) ⊆ B := by
    intro y hy
    have hmem : coordEquiv.symm (u, y) ∈ tsupport h := subset_tsupport h hy
    have hball : ‖coordEquiv.symm (u, y)‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
    have hy1 : |y.1| ≤ ‖coordEquiv.symm (u, y)‖ := by
      have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 1
      simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
    have hy2 : |y.2| ≤ ‖coordEquiv.symm (u, y)‖ := by
      have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 2
      simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
    have hyn : ‖y‖ ≤ max M 1 := by
      rw [Prod.norm_def]
      exact max_le (hy1.trans (hball.trans (le_max_left M 1)))
        (hy2.trans (hball.trans (le_max_left M 1)))
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hyn
  have hcs_y : HasCompactSupport (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) :=
    HasCompactSupport.of_support_subset_isCompact hB_comp hsupp
  exact hcont_y.integrable_of_hasCompactSupport hcs_y

private lemma hasDerivAt_slice_integral (h : E → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) h)
    (hcs : HasCompactSupport h) (u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ y : ℝ × ℝ, h (coordEquiv.symm (u, y)) ∂(volume.prod volume))
      (∫ y : ℝ × ℝ, fderiv ℝ h (coordEquiv.symm (u₀, y)) (eb 0) ∂(volume.prod volume)) u₀ := by
  let h' : E → ℝ := fun x => fderiv ℝ h x (eb 0)
  have hcd' : ContDiff ℝ (⊤ : ℕ∞) h' := by
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ h) := hcd.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (eb 0)).contDiff.comp hfd
  have hcs' : HasCompactSupport h' := by
    refine HasCompactSupport.of_support_subset_isCompact hcs fun x hx => ?_
    by_contra hnot
    have hev : h =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd0 : fderiv ℝ h x = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hx (by simp [h', hfd0])
  obtain ⟨M, hM⟩ := hcs'.isBounded.subset_closedBall (0 : E)
  let M' : ℝ := max M 1
  let B : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) M'
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_vol : (volume.prod volume) B < ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) M').measure_lt_top
  -- Bound |h'| uniformly on E since h' is continuous with compact support
  have hC_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : E, ‖h' x‖ ≤ C₀ := by
    obtain ⟨C₁, hC₁⟩ := hcd'.continuous.bounded_above_of_compact_support hcs'
    exact ⟨max C₁ 0, le_max_right _ _, fun x => (hC₁ x).trans (le_max_left _ _)⟩
  obtain ⟨C₀, _, hC₀⟩ := hC_bound
  let bound : ℝ × ℝ → ℝ := B.indicator (fun _ => C₀)
  have hbound_int : Integrable bound (volume.prod volume) :=
    (integrableOn_const hB_vol.ne).integrable_indicator hB_meas
  have hcont_line : ∀ u : ℝ, Continuous (fun y : ℝ × ℝ => coordEquiv.symm (u, y)) := by
    intro u
    have heq : (fun y : ℝ × ℝ => coordEquiv.symm (u, y)) =
        fun y => u • eb 0 + y.1 • eb 1 + y.2 • eb 2 := by
      ext y i; rw [coordEquiv_symm_apply]; fin_cases i <;> simp [eb]
    rw [heq]; fun_prop
  have hF_meas : ∀ᶠ u in 𝓝 u₀,
      AEStronglyMeasurable (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) (volume.prod volume) :=
    Eventually.of_forall fun u => (hcd.continuous.comp (hcont_line u)).aestronglyMeasurable
  have hF_int : Integrable (fun y : ℝ × ℝ => h (coordEquiv.symm (u₀, y))) (volume.prod volume) :=
    slice_integrable_of_compact_support h hcd.continuous hcs u₀
  have hF'_meas :
      AEStronglyMeasurable (fun y : ℝ × ℝ => h' (coordEquiv.symm (u₀, y))) (volume.prod volume) :=
    (hcd'.continuous.comp (hcont_line u₀)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂(volume.prod volume), ∀ u ∈ Set.univ,
      ‖h' (coordEquiv.symm (u, y))‖ ≤ bound y := by
    refine Eventually.of_forall fun y u _ => ?_
    dsimp only [bound]
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      exact hC₀ _
    · rw [Set.indicator_of_notMem hyB]
      have h0 : h' (coordEquiv.symm (u, y)) = 0 := by
        by_contra hne
        have hmem : coordEquiv.symm (u, y) ∈ tsupport h' := subset_tsupport h' hne
        have hball : ‖coordEquiv.symm (u, y)‖ ≤ M := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
        have hy1 : |y.1| ≤ ‖coordEquiv.symm (u, y)‖ := by
          have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 1
          simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
        have hy2 : |y.2| ≤ ‖coordEquiv.symm (u, y)‖ := by
          have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 2
          simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
        have hyn : ‖y‖ ≤ M' := by
          rw [Prod.norm_def]
          exact max_le (hy1.trans (hball.trans (le_max_left M 1)))
            (hy2.trans (hball.trans (le_max_left M 1)))
        exact hyB (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hyn)
      rw [h0, norm_zero]
  have h_diff : ∀ᵐ y ∂(volume.prod volume), ∀ u ∈ Set.univ,
      HasDerivAt (fun s : ℝ => h (coordEquiv.symm (s, y))) (h' (coordEquiv.symm (u, y))) u := by
    refine Eventually.of_forall fun y u _ => ?_
    have hline : HasDerivAt (fun s : ℝ => coordEquiv.symm (s, y)) (eb 0) u := by
      have heq : (fun s : ℝ => coordEquiv.symm (s, y)) =
          fun s => s • eb 0 + (y.1 • eb 1 + y.2 • eb 2) := by
        ext s i; rw [coordEquiv_symm_apply]; fin_cases i <;> simp [eb]
      rw [heq]
      simpa using ((hasDerivAt_id u).smul_const (eb 0)).add_const (y.1 • eb 1 + y.2 • eb 2)
    have hfd : HasFDerivAt h (fderiv ℝ h (coordEquiv.symm (u, y))) (coordEquiv.symm (u, y)) :=
      (hcd.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt u hline
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.prod volume)
    (F := fun u y => h (coordEquiv.symm (u, y))) (F' := fun u y => h' (coordEquiv.symm (u, y)))
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

private lemma contDiff_slice_integral (h : E → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) h)
    (hcs : HasCompactSupport h) :
    ContDiff ℝ 2 (fun u : ℝ => ∫ y : ℝ × ℝ, h (coordEquiv.symm (u, y)) ∂(volume.prod volume)) := by
  let slice (g : E → ℝ) : ℝ → ℝ := fun u =>
    ∫ y : ℝ × ℝ, g (coordEquiv.symm (u, y)) ∂(volume.prod volume)
  let deriv0 (g : E → ℝ) : E → ℝ := fun x => fderiv ℝ g x (eb 0)
  have hstep : ∀ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ContDiff ℝ (⊤ : ℕ∞) (deriv0 g) ∧ HasCompactSupport (deriv0 g) ∧
      Differentiable ℝ (slice g) ∧ deriv (slice g) = slice (deriv0 g) := by
    intro g hg hgc
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv0 g) :=
      (ContinuousLinearMap.apply ℝ ℝ (eb 0)).contDiff.comp (hg.fderiv_right (by simp))
    have hgc' : HasCompactSupport (deriv0 g) := by
      refine HasCompactSupport.of_support_subset_isCompact hgc fun x hx => ?_
      by_contra hnot
      have hev : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : fderiv ℝ g x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      exact hx (by simp [deriv0, hfd0])
    have hdiff : Differentiable ℝ (slice g) := fun u =>
      (hasDerivAt_slice_integral g hg hgc u).differentiableAt
    have hder : deriv (slice g) = slice (deriv0 g) := by
      ext u; exact (hasDerivAt_slice_integral g hg hgc u).deriv
    exact ⟨hg', hgc', hdiff, hder⟩
  obtain ⟨hcd1, hcs1, hdiff0, hder0⟩ := hstep h hcd hcs
  obtain ⟨hcd2, hcs2, hdiff1, hder1⟩ := hstep (deriv0 h) hcd1 hcs1
  obtain ⟨_, _, hdiff2, _⟩ := hstep (deriv0 (deriv0 h)) hcd2 hcs2
  have h1 : ContDiff ℝ (1 : ℕ∞ω) (slice (deriv0 h)) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hdiff1, by simp, by rw [hder1]; exact contDiff_zero.mpr hdiff2.continuous⟩
  have h2 : ContDiff ℝ (2 : ℕ∞ω) (slice h) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hdiff0, by simp, by rw [hder0]; exact h1⟩
  exact h2

/- ### Section 5: Main theorem — local regular-level `C²` density -/

theorem regular_level_density :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n hn q a ha hq _htotal
  dsimp only
  intro t ht_ne ht_reg
  let V : E → ℝ := potential q a
  let w : E → ℝ := fun x => ‖fderiv ℝ V x‖ ^ 3
  let I : ℝ → ℝ := fun s => ∫ x : E, slabIntegrand q a s x
  let ε₀ : ℝ := |t| / 4
  have hε₀_pos : 0 < ε₀ := by positivity
  -- Compactness of the pole-free slab `{x ∉ range a | |V x - t| ≤ ε₀}`
  obtain ⟨R₀, hR₀_pos, hR₀_prop⟩ := exists_radius_potential_small q a (c := |t| / 2) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := exists_pole_potential_large hn q a ha hq (|t| + ε₀ + 1)
  let K₀ : Set E := Metric.closedBall (0 : E) R₀ ∩ ⋂ j : Fin n, {x : E | δ₀ ≤ dist x (a j)}
  have hK₀_closed : IsClosed K₀ :=
    Metric.isClosed_closedBall.inter (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : E) R₀).of_isClosed_subset hK₀_closed Set.inter_subset_left
  have hK₀_nopole : ∀ x ∈ K₀, x ∉ Set.range a := by
    intro x hx ⟨j, hj⟩
    have h1 : δ₀ ≤ dist x (a j) := (Set.mem_iInter.mp hx.2) j
    rw [hj, dist_self] at h1
    linarith
  have hV_cont_K₀ : ContinuousOn V K₀ := fun x hx =>
    (contDiffAt_potential q a (hK₀_nopole x hx)).continuousAt.continuousWithinAt
  have hslab_sub_K₀ : ∀ x : E, x ∉ Set.range a → |V x - t| ≤ ε₀ → x ∈ K₀ := by
    intro x hx hVt
    have hε₀_eq : ε₀ = |t| / 4 := rfl
    have h1 : |t| / 2 < |V x| := by
      have := abs_sub_abs_le_abs_sub t (V x)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |V x| < |t| + ε₀ + 1 := by
      have := abs_sub_abs_le_abs_sub (V x) t
      linarith
    refine ⟨?_, Set.mem_iInter.mpr fun j => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      linarith [hR₀_prop x hgt]
    · show δ₀ ≤ dist x (a j)
      by_contra hlt
      push Not at hlt
      linarith [hδ₀_prop x hx ⟨j, hlt⟩]
  -- Pole-free level set `S_t = {x ∉ range a | V x = t}` is compact
  let S_t : Set E := {x : E | x ∉ Set.range a ∧ V x = t}
  have hSt_eq : S_t = K₀ ∩ V ⁻¹' {t} := by
    ext x
    constructor
    · rintro ⟨hx, hVt⟩
      exact ⟨hslab_sub_K₀ x hx (by simp [hVt, hε₀_pos.le]), hVt⟩
    · rintro ⟨hxK, hVt⟩
      exact ⟨hK₀_nopole x hxK, hVt⟩
  have hSt_closed : IsClosed S_t := by
    rw [hSt_eq]
    exact hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_singleton
  have hSt_comp : IsCompact S_t :=
    hK₀_comp.of_isClosed_subset hSt_closed (by rw [hSt_eq]; exact Set.inter_subset_left)
  -- Pole-free thick slab `T₀ = {x ∉ range a | |V x - t| ≤ ε₀}` is compact
  let T₀ : Set E := {x : E | x ∉ Set.range a ∧ |V x - t| ≤ ε₀}
  have hT₀_eq : T₀ = K₀ ∩ V ⁻¹' Set.Icc (t - ε₀) (t + ε₀) := by
    ext x
    constructor
    · rintro ⟨hx, hVt⟩
      exact ⟨hslab_sub_K₀ x hx hVt, by rw [Set.mem_preimage, Set.mem_Icc]; rw [abs_le] at hVt; constructor <;> linarith⟩
    · rintro ⟨hxK, hVt⟩
      rw [Set.mem_preimage, Set.mem_Icc] at hVt
      exact ⟨hK₀_nopole x hxK, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hT₀_closed : IsClosed T₀ := by
    rw [hT₀_eq]
    exact hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_Icc
  have hT₀_comp : IsCompact T₀ :=
    hK₀_comp.of_isClosed_subset hT₀_closed (by rw [hT₀_eq]; exact Set.inter_subset_left)
  -- At every point `p ∈ S_t`, `coulombGrad q a p ≠ 0`, so construct a straightening chart + bump
  have hchart_ex : ∀ p : S_t,
      ∃ (j : Fin 3) (e : OpenPartialHomeomorph E E) (U : Set E) (β : ContDiffBump (p : E)),
        IsOpen U ∧ (p : E) ∈ U ∧ U ⊆ e.source ∧ U ⊆ (Set.range a)ᶜ ∧
        (∀ x ∈ U, e x = straightenMap q a j x) ∧
        (∀ x ∈ U, (coulombGrad q a x).ofLp j ≠ 0) ∧
        (∀ x ∈ U, coulombGrad q a x ≠ 0) ∧
        Metric.closedBall (p : E) β.rOut ⊆ U := by
    intro ⟨p, hp⟩
    have hgrad_ne : coulombGrad q a p ≠ 0 := by
      intro h0
      have heq : p ∈ equilibria q a := ⟨hp.1, by rw [gradient_potential q a hp.1, h0]⟩
      exact ht_reg ⟨p, heq, hp.2⟩
    have hj_ex : ∃ j : Fin 3, (coulombGrad q a p).ofLp j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hgrad_ne
      ext i
      exact hall i
    obtain ⟨j, hgj⟩ := hj_ex
    let L : E ≃L[ℝ] E := straightenCLE (coulombGrad q a p) j hgj
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (straightenMap q a j) p := contDiffAt_straightenMap q a j hp.1
    have hfd : HasFDerivAt (straightenMap q a j) (L : E →L[ℝ] E) p := by
      rw [coe_straightenCLE]
      exact hasFDerivAt_straightenMap q a j hp.1
    let e : OpenPartialHomeomorph E E := hcd.toOpenPartialHomeomorph (straightenMap q a j) hfd (by simp)
    have hp_src : p ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
    have hcont_g : ContinuousAt (coulombGrad q a) p := (contDiffAt_coulombGrad q a hp.1).continuousAt
    have hcont_gj : ContinuousAt (fun z : E => (coulombGrad q a z).ofLp j) p :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.comp hcont_g
    have hev : ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ x ∉ Set.range a ∧ (coulombGrad q a x).ofLp j ≠ 0 :=
      Filter.Eventually.and (e.open_source.mem_nhds hp_src)
        (Filter.Eventually.and (hopen_pole.mem_nhds hp.1)
          (hcont_gj.eventually (isOpen_ne.mem_nhds hgj)))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let U : Set E := Metric.ball p r
    let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
    refine ⟨j, e, U, β, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
      fun x hx => (hr_ball x hx).1,
      fun x hx => (hr_ball x hx).2.1,
      fun _ _ => rfl,
      fun x hx => (hr_ball x hx).2.2,
      fun x hx h0 => (hr_ball x hx).2.2 (by simp [h0]),
      Metric.closedBall_subset_ball (by change r / 2 < r; linarith)⟩
  choose jChart eChart UChart βChart hU_open hU_mem hU_src hU_nopole hU_eq hU_gj hU_g hβ_sub
    using hchart_ex
  -- Extract a finite subcover of compact `S_t` by `Metric.ball p (βChart p).rIn`
  obtain ⟨ι, hι_cover⟩ := hSt_comp.elim_finite_subcover
    (fun p : S_t => Metric.ball (p : E) (βChart p).rIn)
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (βChart ⟨x, hx⟩).rIn_pos⟩)
  -- Sum of bumps `G = ∑ k ∈ ι, β_k` is smooth and ≥ 1 on `S_t`
  let G : E → ℝ := fun x => ∑ k ∈ ι, βChart k x
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G :=
    ContDiff.sum fun k _ => (βChart k).contDiff
  have hG_nonneg : ∀ x : E, 0 ≤ G x := fun x =>
    Finset.sum_nonneg fun k _ => (βChart k).nonneg
  have hG_ge_one : ∀ x ∈ S_t, 1 ≤ G x := by
    intro x hx
    obtain ⟨k, hkι, hxk⟩ := Set.mem_iUnion₂.mp (hι_cover hx)
    have h1 : βChart k x = 1 := (βChart k).one_of_mem_closedBall (Metric.ball_subset_closedBall hxk)
    calc (1 : ℝ) = βChart k x := h1.symm
      _ ≤ ∑ m ∈ ι, βChart m x :=
          Finset.single_le_sum (fun m _ => (βChart m).nonneg) hkι
  -- Find `0 < ε ≤ ε₀ / 2` such that `1 / 2 ≤ G x` for all `x ∈ T₀` with `|V x - t| ≤ 2 * ε`
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ ε₀ ∧
      ∀ x : E, x ∉ Set.range a → |V x - t| ≤ 2 * ε → (1 / 2 : ℝ) ≤ G x := by
    let B : Set E := T₀ ∩ {x : E | G x ≤ 1 / 2}
    have hB_closed : IsClosed B := hT₀_closed.inter (isClosed_le hG_cd.continuous continuous_const)
    have hB_comp : IsCompact B := hT₀_comp.of_isClosed_subset hB_closed Set.inter_subset_left
    by_cases hBne : B.Nonempty
    · have hV_cont_B : ContinuousOn (fun x : E => |V x - t|) B := fun x hx =>
        (((contDiffAt_potential q a hx.1.1).continuousAt.sub continuousAt_const).abs).continuousWithinAt
      obtain ⟨x₀, hx₀B, hx₀min⟩ := hB_comp.exists_isMinOn hBne hV_cont_B
      have hpos : 0 < |V x₀ - t| := by
        rw [abs_pos, sub_ne_zero]
        intro hEq
        have hG1 : 1 ≤ G x₀ := hG_ge_one x₀ ⟨hx₀B.1.1, hEq⟩
        have hG2 : G x₀ ≤ 1 / 2 := hx₀B.2
        linarith
      refine ⟨min (ε₀ / 2) (|V x₀ - t| / 4), lt_min (half_pos hε₀_pos) (by positivity),
        by linarith [min_le_left (ε₀ / 2) (|V x₀ - t| / 4)], ?_⟩
      intro x hx hVt
      by_contra hlt
      push Not at hlt
      have hxT₀ : x ∈ T₀ := ⟨hx, hVt.trans (by linarith [min_le_left (ε₀ / 2) (|V x₀ - t| / 4)])⟩
      have hxB : x ∈ B := ⟨hxT₀, hlt.le⟩
      have hle : |V x₀ - t| ≤ |V x - t| := hx₀min hxB
      have h2 : 2 * min (ε₀ / 2) (|V x₀ - t| / 4) ≤ |V x₀ - t| / 2 := by
        linarith [min_le_right (ε₀ / 2) (|V x₀ - t| / 4)]
      linarith
    · refine ⟨ε₀ / 2, half_pos hε₀_pos, by linarith, ?_⟩
      intro x hx hVt
      by_contra hlt
      push Not at hlt
      exact hBne ⟨x, ⟨hx, by linarith⟩, hlt.le⟩
  obtain ⟨ε, hε_pos, h2ε_le, hG_half⟩ := hε_ex
  -- 1D cutoff bump `θ` around `t` with `rIn = ε`, `rOut = 2 * ε`
  let θ : ContDiffBump t := ⟨ε, 2 * ε, hε_pos, by linarith⟩
  -- For each chart `k ∈ ι`, define the chart density `h k : E → ℝ`
  let WChart (k : S_t) : Set E := eChart k '' UChart k
  let hChart (k : S_t) (w₀ : E) : ℝ :=
    if w₀ ∈ WChart k then
      let x := (eChart k).symm w₀
      θ (V x) * (βChart k x / G x) * w x * |((coulombGrad q a x).ofLp (jChart k))|⁻¹
    else 0
  -- Key chart properties for each `k ∈ ι`
  have hChart_props : ∀ k : S_t,
      ContDiff ℝ (⊤ : ℕ∞) (hChart k) ∧ HasCompactSupport (hChart k) ∧
      ∀ w₀ ∈ WChart k,
        HasFDerivAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) w₀ ∧
        |(fderiv ℝ (eChart k).symm w₀).det| = |((coulombGrad q a ((eChart k).symm w₀)).ofLp (jChart k))|⁻¹ := by
    intro k
    have hW_open : IsOpen (WChart k) :=
      (eChart k).isOpen_image_of_subset_source (hU_open k) (hU_src k)
    have hW_sub_tgt : WChart k ⊆ (eChart k).target := by
      rintro _ ⟨x, hxU, rfl⟩
      exact (eChart k).map_source (hU_src k hxU)
    have hsymm_mem : ∀ w₀ ∈ WChart k, (eChart k).symm w₀ ∈ UChart k := by
      rintro _ ⟨x, hxU, rfl⟩
      rw [(eChart k).left_inv (hU_src k hxU)]
      exact hxU
    have hsymm_fderiv : ∀ w₀ ∈ WChart k,
        HasFDerivAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) w₀ ∧
        |(fderiv ℝ (eChart k).symm w₀).det| = |((coulombGrad q a ((eChart k).symm w₀)).ofLp (jChart k))|⁻¹ := by
      intro w₀ hw₀
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hw₀
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      let Lx : E ≃L[ℝ] E := straightenCLE (coulombGrad q a ((eChart k).symm w₀)) (jChart k)
        (hU_gj k _ hxU)
      have heq_e : (eChart k : E → E) =ᶠ[𝓝 ((eChart k).symm w₀)] straightenMap q a (jChart k) := by
        filter_upwards [(hU_open k).mem_nhds hxU] with x hx
        exact hU_eq k x hx
      have hfd_e : HasFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) := by
        rw [coe_straightenCLE]
        exact (hasFDerivAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hcd_e : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k) ((eChart k).symm w₀) :=
        (contDiffAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hstr : HasStrictFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) :=
        hcd_e.hasStrictFDerivAt' hfd_e (by simp)
      have hfd_s : HasFDerivAt (eChart k).symm (Lx.symm : E →L[ℝ] E) w₀ :=
        ((eChart k).hasStrictFDerivAt_symm (hW_sub_tgt hw₀) hstr).hasFDerivAt
      refine ⟨hfd_s.fderiv.symm ▸ hfd_s, ?_⟩
      rw [hfd_s.fderiv]
      exact abs_det_straightenCLE_symm _ _ _
    have hsymm_cd : ∀ w₀ ∈ WChart k, ContDiffAt ℝ (⊤ : ℕ∞) (eChart k).symm w₀ := by
      intro w₀ hw₀
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hw₀
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      let Lx : E ≃L[ℝ] E := straightenCLE (coulombGrad q a ((eChart k).symm w₀)) (jChart k)
        (hU_gj k _ hxU)
      have heq_e : (eChart k : E → E) =ᶠ[𝓝 ((eChart k).symm w₀)] straightenMap q a (jChart k) := by
        filter_upwards [(hU_open k).mem_nhds hxU] with x hx
        exact hU_eq k x hx
      have hfd_e : HasFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) := by
        rw [coe_straightenCLE]
        exact (hasFDerivAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hcd_e : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k) ((eChart k).symm w₀) :=
        (contDiffAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      exact (eChart k).contDiffAt_symm (hW_sub_tgt hw₀) hfd_e hcd_e
    -- Compact support container `C_k` inside `WChart k`
    let C_k : Set E := (eChart k) '' (T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut)
    have hCk_comp : IsCompact C_k := by
      have hsub : T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut ⊆ (eChart k).source :=
        fun x hx => hU_src k (hβ_sub k hx.2)
      have hcomp_dom : IsCompact (T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut) :=
        hT₀_comp.inter_right Metric.isClosed_closedBall
      exact hcomp_dom.image_of_continuousOn ((eChart k).continuousOn.mono hsub)
    have hsupp_sub : Function.support (hChart k) ⊆ C_k := by
      intro w₀ hw₀
      have hwW : w₀ ∈ WChart k := by
        by_contra hnot
        exact hw₀ (by dsimp only [hChart]; rw [if_neg hnot])
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hwW
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      have hθ_ne : θ (V ((eChart k).symm w₀)) ≠ 0 := by
        intro h0
        exact hw₀ (by dsimp only [hChart]; rw [if_pos hwW, h0]; simp)
      have hβ_ne : βChart k ((eChart k).symm w₀) ≠ 0 := by
        intro h0
        exact hw₀ (by dsimp only [hChart]; rw [if_pos hwW, h0]; simp)
      have hV_le : |V ((eChart k).symm w₀) - t| ≤ 2 * ε := by
        have hmem := (θ.support_eq ▸ hθ_ne : V ((eChart k).symm w₀) ∈ Metric.ball t (2 * ε))
        rw [Metric.mem_ball, Real.dist_eq] at hmem
        exact hmem.le
      have hxT₀ : (eChart k).symm w₀ ∈ T₀ := ⟨hnp, hV_le.trans h2ε_le⟩
      have hxB : (eChart k).symm w₀ ∈ Metric.closedBall (k : E) (βChart k).rOut := by
        rw [← (βChart k).tsupport_eq]
        exact subset_tsupport _ hβ_ne
      exact ⟨(eChart k).symm w₀, ⟨hxT₀, hxB⟩, (eChart k).right_inv (hW_sub_tgt hwW)⟩
    have hcs : HasCompactSupport (hChart k) :=
      HasCompactSupport.of_support_subset_isCompact hCk_comp hsupp_sub
    have hcd_all : ContDiff ℝ (⊤ : ℕ∞) (hChart k) := by
      rw [contDiff_iff_contDiffAt]
      intro w₀
      by_cases hwC : w₀ ∈ C_k
      · rcases hwC with ⟨x, ⟨hxT₀, hxB⟩, rfl⟩
        have hxU : x ∈ UChart k := hβ_sub k hxB
        have hwW : eChart k x ∈ WChart k := ⟨x, hxU, rfl⟩
        have hx_inv : (eChart k).symm (eChart k x) = x := (eChart k).left_inv (hU_src k hxU)
        by_cases hGpos : 0 < G x
        · have hsymm_at : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k).symm (eChart k x) :=
            hsymm_cd (eChart k x) hwW
          have hV_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => V ((eChart k).symm z)) (eChart k x) := by
            have := contDiffAt_potential q a hxT₀.1
            rw [← hx_inv] at this
            simpa [Function.comp_def] using this.comp (eChart k x) hsymm_at
          have hθ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => θ (V ((eChart k).symm z))) (eChart k x) := by
            simpa [Function.comp_def] using θ.contDiff.contDiffAt.comp (eChart k x) hV_at
          have hβ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => βChart k ((eChart k).symm z)) (eChart k x) := by
            simpa [Function.comp_def] using (βChart k).contDiff.contDiffAt.comp (eChart k x) hsymm_at
          have hG_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => G ((eChart k).symm z)) (eChart k x) := by
            simpa [Function.comp_def] using hG_cd.contDiffAt.comp (eChart k x) hsymm_at
          have hG_ne : G ((eChart k).symm (eChart k x)) ≠ 0 := by rw [hx_inv]; exact hGpos.ne'
          have hw_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => w ((eChart k).symm z)) (eChart k x) := by
            have := contDiffAt_norm_fderiv_cube q a hxT₀.1 (hU_g k x hxU)
            rw [← hx_inv] at this
            simpa [Function.comp_def] using this.comp (eChart k x) hsymm_at
          have hgj_at : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z => (coulombGrad q a ((eChart k).symm z)).ofLp (jChart k)) (eChart k x) := by
            have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E => z.ofLp (jChart k)) := by
              have heq : (fun z : E => z.ofLp (jChart k)) = fun z => innerSL ℝ (eb (jChart k)) z := by
                ext z; simp [inner_eb_left]
              rw [heq]
              exact (innerSL ℝ (eb (jChart k))).contDiff
            have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (coulombGrad q a z).ofLp (jChart k)) x := by
              simpa [Function.comp_def] using h2.contDiffAt.comp x (contDiffAt_coulombGrad q a hxT₀.1)
            rw [← hx_inv] at h3
            simpa [Function.comp_def] using h3.comp (eChart k x) hsymm_at
          have hgj_ne : (coulombGrad q a ((eChart k).symm (eChart k x))).ofLp (jChart k) ≠ 0 := by
            rw [hx_inv]; exact hU_gj k x hxU
          have habs_gj_at : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z => |(coulombGrad q a ((eChart k).symm z)).ofLp (jChart k)|⁻¹) (eChart k x) := by
            have habs_inv : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => |r|⁻¹)
                ((coulombGrad q a ((eChart k).symm (eChart k x))).ofLp (jChart k)) := by
              rcases lt_or_gt_of_ne hgj_ne with hlt | hgt
              · refine ((contDiffAt_id.neg).inv (neg_ne_zero.mpr hgj_ne)).congr_of_eventuallyEq ?_
                filter_upwards [isOpen_Iio.mem_nhds hlt] with r hr
                simp [abs_of_neg (Set.mem_Iio.mp hr)]
              · refine (contDiffAt_id.inv hgj_ne).congr_of_eventuallyEq ?_
                filter_upwards [isOpen_Ioi.mem_nhds hgt] with r hr
                simp [abs_of_pos (Set.mem_Ioi.mp hr)]
            simpa [Function.comp_def] using habs_inv.comp (eChart k x) hgj_at
          have hprod := ((hθ_at.mul (hβ_at.div hG_at hG_ne)).mul hw_at).mul habs_gj_at
          refine hprod.congr_of_eventuallyEq ?_
          filter_upwards [hW_open.mem_nhds hwW] with z hz
          dsimp only [hChart, Pi.mul_apply, Pi.div_apply]
          rw [if_pos hz]
        · -- `G x = 0`, so `|V x - t| > 2 * ε`, hence `θ (V z) = 0` near `eChart k x`!
          have hgt : 2 * ε < |V x - t| := by
            by_contra hle
            push Not at hle
            have hhalf := hG_half x hxT₀.1 hle
            linarith
          have hV_cont_w : ContinuousAt (fun z => |V ((eChart k).symm z) - t|) (eChart k x) := by
            have h1 : ContinuousAt (fun y => |V y - t|) ((eChart k).symm (eChart k x)) := by
              rw [hx_inv]
              exact ((contDiffAt_potential q a hxT₀.1).continuousAt.sub continuousAt_const).abs
            exact h1.comp (hsymm_cd (eChart k x) hwW).continuousAt
          have hev_gt : ∀ᶠ z in 𝓝 (eChart k x), 2 * ε < |V ((eChart k).symm z) - t| :=
            hV_cont_w.eventually (isOpen_Ioi.mem_nhds (by simpa [hx_inv] using hgt))
          refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [hev_gt] with z hz
          by_cases hzW : z ∈ WChart k
          · have hθ0 : θ (V ((eChart k).symm z)) = 0 := by
              rw [← Function.notMem_support, θ.support_eq, Metric.mem_ball, Real.dist_eq]
              exact not_lt.mpr hz.le
            simp only [hChart, if_pos hzW, hθ0, zero_mul]
          · simp only [hChart, if_neg hzW]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hCk_comp.isClosed.isOpen_compl.mem_nhds hwC] with z hz
        by_contra hne
        exact hz (hsupp_sub hne)
    exact ⟨hcd_all, hcs, hsymm_fderiv⟩
  -- Define the `C²` density `f : ℝ → ℝ`
  let fChart (k : S_t) (u : ℝ) : ℝ :=
    ∫ y : ℝ × ℝ, hChart k (coordEquiv.symm (u, y)) ∂(volume.prod volume)
  let f : ℝ → ℝ := fun u => ∑ k ∈ ι, fChart k u
  have hf_cd : ContDiff ℝ 2 f :=
    ContDiff.sum fun k _ => contDiff_slice_integral (hChart k) (hChart_props k).1 (hChart_props k).2.1
  -- Key integral identity on any subinterval `[u, v] ⊆ [t - ε, t + ε]`
  have hslab_eq : ∀ u v : ℝ, t - ε ≤ u → u ≤ v → v ≤ t + ε →
      ∫ x in {y : E | u < V y ∧ V y ≤ v}, w x = ∫ z in u..v, f z := by
    intro u v hu huv hv
    -- Remove the measure-zero pole set `Set.range a`
    let S_uv : Set E := {y : E | u < V y ∧ V y ≤ v}
    let S_uv' : Set E := {y : E | y ∉ Set.range a ∧ u < V y ∧ V y ≤ v}
    have hS_ae : (S_uv : Set E) =ᵐ[volume] S_uv' := by
      have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
      have hx' : x ∉ Set.range a := hx
      change (x ∈ S_uv) = (x ∈ S_uv')
      exact propext ⟨fun h => ⟨hx', h⟩, fun h => h.2⟩
    rw [MeasureTheory.setIntegral_congr_set hS_ae]
    -- On `S_uv'`, `∑ k ∈ ι, θ (V x) * (βChart k x / G x) = 1`
    have hpart : ∀ x ∈ S_uv',
        w x = ∑ k ∈ ι, (θ (V x) * (βChart k x / G x) * w x) := by
      intro x hx
      have hVt : |V x - t| ≤ ε := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      have hθ1 : θ (V x) = 1 :=
        θ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hVt)
      have hGpos : 0 < G x := by linarith [hG_half x hx.1 (by linarith)]
      rw [hθ1]
      have hsum1 : ∑ k ∈ ι, (βChart k x / G x) = 1 := by
        rw [← Finset.sum_div, div_self hGpos.ne']
      calc w x = 1 * w x := (one_mul _).symm
        _ = (∑ k ∈ ι, βChart k x / G x) * w x := by rw [hsum1]
        _ = ∑ k ∈ ι, (1 * (βChart k x / G x) * w x) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have hS_uv'_meas : MeasurableSet S_uv' := by
      have hV_meas : Measurable V := by unfold V potential; fun_prop
      exact (Set.finite_range a).isClosed.isOpen_compl.measurableSet.inter
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
    -- Each summand is integrable on `S_uv'` (since `S_uv' ⊆ T₀` compact and bounded)
    have hterm_int : ∀ k ∈ ι,
        IntegrableOn (fun x => θ (V x) * (βChart k x / G x) * w x) S_uv' volume := by
      intro k _
      have hsub : S_uv' ⊆ T₀ := fun x hx =>
        ⟨hx.1, abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
      have hcont : ContinuousOn (fun x => θ (V x) * (βChart k x / G x) * w x)
          (K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε)) := by
        intro x hx
        have hnp : x ∉ Set.range a := hK₀_nopole x hx.1
        have hVt : |V x - t| ≤ ε := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
        have hGpos : 0 < G x := by linarith [hG_half x hnp (by linarith)]
        have hV_c : ContinuousAt V x := (contDiffAt_potential q a hnp).continuousAt
        have hw_c : ContinuousAt w x := by
          have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
          have heq : w =ᶠ[𝓝 x] fun z => ‖coulombGrad q a z‖ ^ 3 := by
            filter_upwards [hopen_pole.mem_nhds hnp] with z hz
            exact congrArg (· ^ 3) (norm_fderiv_potential q a hz)
          exact ((((contDiffAt_coulombGrad q a hnp).continuousAt.norm).pow 3).congr heq.symm)
        exact (((θ.continuous.continuousAt.comp hV_c).mul
          ((βChart k).continuous.continuousAt.div hG_cd.continuous.continuousAt hGpos.ne')).mul
          hw_c).continuousWithinAt
      have hcomp_Icc : IsCompact (K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε)) :=
        hK₀_comp.of_isClosed_subset
          (hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_Icc) Set.inter_subset_left
      have hsub_Icc : S_uv' ⊆ K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε) := fun x hx =>
        ⟨hslab_sub_K₀ x hx.1 (abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩),
          by rw [Set.mem_preimage, Set.mem_Icc]; constructor <;> linarith [hx.2.1, hx.2.2]⟩
      exact (hcont.integrableOn_compact hcomp_Icc).mono_set hsub_Icc
    rw [MeasureTheory.setIntegral_congr_fun hS_uv'_meas hpart,
      MeasureTheory.integral_finsetSum _ hterm_int]
    have hfChart_int : ∀ k ∈ ι, IntervalIntegrable (fChart k) volume u v := fun k _ =>
      (contDiff_slice_integral (hChart k) (hChart_props k).1 (hChart_props k).2.1).continuous.intervalIntegrable u v
    rw [intervalIntegral.integral_finsetSum hfChart_int]
    refine Finset.sum_congr rfl fun k _ => ?_
    -- Change of variables on chart `k` followed by Fubini!
    let g_k : E → ℝ := fun x => θ (V x) * (βChart k x / G x) * w x
    let A_k : Set E := WChart k ∩ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}
    have hW_open : IsOpen (WChart k) :=
      (eChart k).isOpen_image_of_subset_source (hU_open k) (hU_src k)
    have hW_sub_tgt : WChart k ⊆ (eChart k).target := by
      rintro _ ⟨x, hxU, rfl⟩; exact (eChart k).map_source (hU_src k hxU)
    have hAk_meas : MeasurableSet A_k := by
      have h0 : Measurable (fun w₀ : E => w₀.ofLp 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
      exact hW_open.measurableSet.inter
        ((measurableSet_lt measurable_const h0).inter (measurableSet_le h0 measurable_const))
    have himg_eq : (eChart k).symm '' A_k = UChart k ∩ S_uv' := by
      ext x
      constructor
      · rintro ⟨w₀, ⟨⟨y, hyU, rfl⟩, hw_u, hw_v⟩, rfl⟩
        rw [(eChart k).left_inv (hU_src k hyU)]
        rw [hU_eq k y hyU, straightenMap_ofLp_zero] at hw_u hw_v
        exact ⟨hyU, hU_nopole k hyU, hw_u, hw_v⟩
      · rintro ⟨hxU, _, hxu, hxv⟩
        refine ⟨eChart k x, ⟨⟨x, hxU, rfl⟩, ?_, ?_⟩, (eChart k).left_inv (hU_src k hxU)⟩
        · rw [hU_eq k x hxU, straightenMap_ofLp_zero]; exact hxu
        · rw [hU_eq k x hxU, straightenMap_ofLp_zero]; exact hxv
    -- Outside `UChart k`, `g_k x = 0` because `βChart k x = 0`
    have hrestrict : ∫ x in S_uv', g_k x = ∫ x in UChart k ∩ S_uv', g_k x := by
      rw [← MeasureTheory.integral_indicator hS_uv'_meas,
        ← MeasureTheory.integral_indicator ((hU_open k).measurableSet.inter hS_uv'_meas)]
      congr 1; ext x
      by_cases hxS : x ∈ S_uv'
      · by_cases hxU : x ∈ UChart k
        · simp [hxS, hxU]
        · have hβ0 : βChart k x = 0 := by
            rw [← Function.notMem_support, (βChart k).support_eq]
            exact fun h => hxU (hβ_sub k (Metric.ball_subset_closedBall h))
          simp [hxS, hxU, g_k, hβ0]
      · simp [hxS]
    rw [hrestrict, ← himg_eq]
    have hsymm_inj : Set.InjOn (eChart k).symm A_k :=
      (eChart k).symm.injOn.mono (fun w₀ hw₀ => hW_sub_tgt hw₀.1)
    have hsymm_fd : ∀ w₀ ∈ A_k,
        HasFDerivWithinAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) A_k w₀ :=
      fun w₀ hw₀ => ((hChart_props k).2.2 w₀ hw₀.1).1.hasFDerivWithinAt
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hAk_meas hsymm_fd hsymm_inj g_k]
    have hrewrite : ∫ w₀ in A_k,
        |(fderiv ℝ (eChart k).symm w₀).det| • g_k ((eChart k).symm w₀) =
        ∫ w₀ in {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}, hChart k w₀ := by
      have hSlab0_meas : MeasurableSet {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := by
        have h0 : Measurable (fun w₀ : E => w₀.ofLp 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
        exact (measurableSet_lt measurable_const h0).inter (measurableSet_le h0 measurable_const)
      rw [← MeasureTheory.integral_indicator hAk_meas,
        ← MeasureTheory.integral_indicator hSlab0_meas]
      congr 1; ext w₀
      by_cases hwS : u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v
      · have hwS' : w₀ ∈ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := hwS
        by_cases hwW : w₀ ∈ WChart k
        · have hwA : w₀ ∈ A_k := ⟨hwW, hwS⟩
          have hdet_eq := ((hChart_props k).2.2 w₀ hwW).2
          rw [Set.indicator_of_mem hwA, Set.indicator_of_mem hwS']
          simp only [hChart, if_pos hwW, g_k, smul_eq_mul, hdet_eq]
          ring
        · have hwA : w₀ ∉ A_k := fun h => hwW h.1
          rw [Set.indicator_of_notMem hwA, Set.indicator_of_mem hwS']
          simp only [hChart, if_neg hwW]
      · have hwS' : w₀ ∉ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := hwS
        have hwA : w₀ ∉ A_k := fun h => hwS h.2
        rw [Set.indicator_of_notMem hwA, Set.indicator_of_notMem hwS']
    rw [hrewrite]
    -- Apply `coordEquiv` + Fubini to convert the 3D integral over `u < w₀ 0 ≤ v` to `∫ z in u..v, fChart k z`
    have hmp := measurePreserving_coordEquiv
    have hpre : coordEquiv ⁻¹' (Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ))) =
        {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := by
      ext w₀; simp [coordEquiv_apply, Set.mem_Ioc]
    have hcomp_eq : ∫ w₀ in {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}, hChart k w₀ =
        ∫ p in Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ)),
          hChart k (coordEquiv.symm p) ∂(volume.prod (volume.prod volume)) := by
      rw [← hpre, ← hmp.setIntegral_preimage_emb coordEquiv.measurableEmbedding]
      congr 1; ext w₀; simp
    rw [hcomp_eq]
    have hInt_prod : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => hChart k (coordEquiv.symm p))
        (Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ))) (volume.prod (volume.prod volume)) := by
      have hInt_E : Integrable (hChart k) volume :=
        (hChart_props k).1.continuous.integrable_of_hasCompactSupport (hChart_props k).2.1
      have hInt_P : Integrable (fun p : ℝ × (ℝ × ℝ) => hChart k (coordEquiv.symm p))
          (volume.prod (volume.prod volume)) := by
        rw [← hmp.integrable_comp_emb coordEquiv.measurableEmbedding]
        simpa [Function.comp_def] using hInt_E
      exact hInt_P.integrableOn
    rw [MeasureTheory.setIntegral_prod _ hInt_prod]
    simp only [MeasureTheory.Measure.restrict_univ]
    rw [intervalIntegral.integral_of_le huv]
  -- Conclude on the neighborhood `Set.Ioo (t - ε) (t + ε)` of `t`
  refine ⟨f, hf_cd, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)] with s hs
  change I s = I t + ∫ z in t..s, f z
  have hε₀_eq : ε₀ = |t| / 4 := rfl
  have hsame : (0 < t ∧ 0 < s) ∨ (t < 0 ∧ s < 0) := by
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · right
      have hε_small : ε < -t / 2 := by
        have : |t| = -t := abs_of_neg hlt
        linarith
      exact ⟨hlt, by linarith [hs.2]⟩
    · left
      have hε_small : ε < t / 2 := by
        have : |t| = t := abs_of_pos hgt
        linarith
      exact ⟨hgt, by linarith [hs.1]⟩
  have hint_s := integrable_slabIntegrand hn q a ha hq s
  have hint_t := integrable_slabIntegrand hn q a ha hq t
  have hsub_int : I s - I t = ∫ x : E, (slabIntegrand q a s x - slabIntegrand q a t x) :=
    (MeasureTheory.integral_sub hint_s hint_t).symm
  have hV_meas : Measurable V := by unfold V potential; fun_prop
  rcases le_total t s with hle | hle
  · have hmeas_ts : MeasurableSet {y : E | t < V y ∧ V y ≤ s} :=
      (measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const)
    have hdiff : I s - I t = ∫ x in {y : E | t < V y ∧ V y ≤ s}, w x := by
      rw [hsub_int]
      have hcongr : (fun x : E => slabIntegrand q a s x - slabIntegrand q a t x) =
          Set.indicator {y : E | t < V y ∧ V y ≤ s} w := by
        ext x; exact slabIntegrand_sub_of_le q a hsame hle x
      rw [hcongr, MeasureTheory.integral_indicator hmeas_ts]
    have hval := hslab_eq t s (by linarith) hle hs.2.le
    linarith
  · have hsame' : (0 < s ∧ 0 < t) ∨ (s < 0 ∧ t < 0) := by
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    have hmeas_st : MeasurableSet {y : E | s < V y ∧ V y ≤ t} :=
      (measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const)
    have hdiff : I t - I s = ∫ x in {y : E | s < V y ∧ V y ≤ t}, w x := by
      rw [← MeasureTheory.integral_sub hint_t hint_s]
      have hcongr : (fun x : E => slabIntegrand q a t x - slabIntegrand q a s x) =
          Set.indicator {y : E | s < V y ∧ V y ≤ t} w := by
        ext x; exact slabIntegrand_sub_of_le q a hsame' hle x
      rw [hcongr, MeasureTheory.integral_indicator hmeas_st]
    have hval := hslab_eq s t hs.1.le hle (by linarith)
    rw [intervalIntegral.integral_symm s t]
    linarith

end MaxwellRegularDensity

private theorem maxwellSublemma2 :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.H2 :=
  MaxwellRegularDensity.regular_level_density

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.H1 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.main maxwellSublemma1 maxwellSublemma2
