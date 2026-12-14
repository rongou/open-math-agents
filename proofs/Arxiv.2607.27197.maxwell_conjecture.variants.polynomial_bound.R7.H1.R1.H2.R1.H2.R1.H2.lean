-- Credit: @longvvy
import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Local Morse-saddle lower bound for Δ‖∇V‖ on disjoint dyadic boxes

At a nondegenerate equilibrium `x` of a 3D Coulomb potential `V = potential q a`, the Hessian
`H₀ = D²V(x)` is symmetric, invertible, and traceless (`ΔV = 0`), so it has a positive eigenvalue
`μ₊ > 0` and a negative eigenvalue `μ₋ < 0`.

1. Using the harmonicity `Δ(∇V) = 0` away from the poles, Kato's identity gives
   `Δ‖∇V‖(y) = (∑ j, ‖H(y) e_j‖² - ‖H(y) (∇V(y)/‖∇V(y)‖)‖²) / ‖∇V(y)‖`,
   which blows up like `c₀ / ‖y - x‖` near `x` because all three eigenvalues of `H₀` are nonzero.
2. Pick a unit vector `ω₀` on the null cone `⟨ω₀, H₀ ω₀⟩ = 0` in the `(e₊, e₋)`-plane, set
   `v₀ = H₀ ω₀ / ‖H₀ ω₀‖` (automatically orthogonal to `ω₀`), and complete to the orthonormal basis
   `{v₀, ω₀, e₃}`.
3. For dyadic scales `r_j = r_max · 2⁻ʲ`, place pairwise disjoint boxes `A_j` centered at
   `x + r_j ω₀` of dimensions `(2 δ r_j) × (2 δ' r_j) × (2 δ' r_j)` aligned with `{v₀, ω₀, e₃}`.
   On `A_j`, `∂_{v₀} V ≍ r_j`, `D(y) ≳ r_j⁻¹`, and every 1D `v₀`-line crosses the slab
   `{u < V ≤ v}` in an interval of length `≳ (v - u) / r_j`.
4. By Fubini in the rotated coordinates, the scale factors cancel:
   `r_j⁻¹ · (2 δ' r_j)² · ((v - u) / r_j) = η (v - u)`, giving a uniform constant `η > 0`
   independent of `m` and `j`.
-/

namespace MaxwellLocalKato

open Arxiv.«2607.27197» MeasureTheory Set Filter
open scoped BigOperators Topology Gradient

abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def eb (j : Fin 3) : E :=
  EuclideanSpace.single j (1 : ℝ)

private lemma inner_eb_right (v : E) (j : Fin 3) : inner ℝ v (eb j) = v.ofLp j := by
  simp [eb, EuclideanSpace.inner_single_right]

private lemma inner_eb_left (v : E) (j : Fin 3) : inner ℝ (eb j) v = v.ofLp j := by
  rw [real_inner_comm, inner_eb_right]

private lemma sum_sq_coord (v : E) : ∑ j : Fin 3, (v.ofLp j) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma sum_coord_smul_eb (v : E) : ∑ j : Fin 3, (v.ofLp j) • eb j = v := by
  ext i
  simp [eb, Pi.single_apply]

private lemma norm_eb (j : Fin 3) : ‖eb j‖ = 1 := by
  simp [eb]

/- ### Section 1: Explicit Coulomb gradient, Hessian, and harmonicity -/

private noncomputable def gradTerm (p y : E) : E :=
  -(‖y - p‖ ^ 3)⁻¹ • (y - p)

private noncomputable def hessTerm (p y : E) : E →L[ℝ] E :=
  (3 / ‖y - p‖ ^ 5) • ((innerSL ℝ (y - p)).smulRight (y - p)) -
    (‖y - p‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E

private noncomputable def coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E :=
  ∑ k, q k • gradTerm (a k) y

private noncomputable def coulombHess {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E →L[ℝ] E :=
  ∑ k, q k • hessTerm (a k) y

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

private lemma hasDerivAt_rpow_neg_three_halves {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num

private lemma hasDerivAt_rpow_neg_five_halves {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(5 / 2 : ℝ))) (-(5 / 2 : ℝ) * s ^ (-(7 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hs.ne')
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

private lemma sq_rpow_neg_five_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(5 / 2 : ℝ)) = (r ^ 5)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num

private lemma sq_rpow_neg_seven_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(7 / 2 : ℝ)) = (r ^ 7)⁻¹ := by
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

private lemma hasFDerivAt_gradTerm {p y : E} (h : y ≠ p) :
    HasFDerivAt (gradTerm p) (hessTerm p y) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp : HasFDerivAt (fun z : E => (‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ) * (‖y - p‖ ^ 2) ^ (-(5 / 2 : ℝ))) • ((2 : ℝ) • innerSL ℝ (y - p))) y := by
    simpa [Function.comp_def] using
      (hasDerivAt_rpow_neg_three_halves hsq).comp_hasFDerivAt y (hasFDerivAt_norm_sq_sub p y)
  have hscalar : HasFDerivAt (fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))))
      (-((-(3 / 2 : ℝ) * (‖y - p‖ ^ 2) ^ (-(5 / 2 : ℝ))) • ((2 : ℝ) • innerSL ℝ (y - p)))) y :=
    hcomp.fun_neg
  have hvec : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const p
  have hsmul := hscalar.fun_smul hvec
  have heq : gradTerm p =ᶠ[𝓝 y] fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))) • (z - p) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    simp only [gradTerm, sq_rpow_neg_three_halves hzpos]
  refine (hsmul.congr_of_eventuallyEq heq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [hessTerm, FunLike.coe_sub, FunLike.coe_smul,
    FunLike.coe_add, FunLike.coe_neg, ContinuousLinearMap.coe_id',
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [sq_rpow_neg_three_halves hpos, sq_rpow_neg_five_halves hpos]
  simp only [neg_smul, smul_eq_mul, neg_mul, neg_neg, sub_eq_add_neg]
  rw [add_comm]
  congr 1
  rw [← smul_assoc]
  congr 1
  simp only [smul_eq_mul]
  ring

private lemma hasFDerivAt_coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (coulombGrad q a) (coulombHess q a y) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  exact HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_gradTerm (hne k)).const_smul (q k)

private lemma continuousAt_coulombHess {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContinuousAt (coulombHess q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hhess : ∀ k : Fin n, ContinuousAt (hessTerm (a k)) y := by
    intro k
    unfold hessTerm
    have hsub : ContinuousAt (fun z : E => z - a k) y := continuousAt_id.sub continuousAt_const
    have hnorm : ContinuousAt (fun z : E => ‖z - a k‖) y := hsub.norm
    have hnz : ‖y - a k‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k))
    have h1 : ContinuousAt (fun z : E => 3 / ‖z - a k‖ ^ 5) y :=
      continuousAt_const.div (hnorm.pow 5) (pow_ne_zero 5 hnz)
    have h2 : ContinuousAt (fun z : E => (innerSL ℝ (z - a k)).smulRight (z - a k)) y := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      set v : E := y - a k
      set δ₀ : ℝ := min 1 (ε / (2 * ‖v‖ + 2))
      have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (div_pos hε (by linarith only [norm_nonneg v]))
      refine ⟨δ₀, hδ₀, fun z hz => ?_⟩
      rw [dist_eq_norm] at hz ⊢
      set u : E := z - a k
      have huv : u - v = z - y := by dsimp [u, v]; abel
      have hu_le : ‖u‖ ≤ ‖v‖ + 1 := by
        have h1 : ‖z - y‖ < 1 := hz.trans_le (min_le_left _ _)
        calc ‖u‖ = ‖(u - v) + v‖ := by congr 1; abel
          _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
          _ = ‖z - y‖ + ‖v‖ := by rw [huv]
          _ ≤ ‖v‖ + 1 := by linarith only [h1]
      have hop : ‖(innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v‖ ≤
          (‖u‖ + ‖v‖) * ‖z - y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        have hde : ((innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v) w =
            inner ℝ u w • (u - v) + inner ℝ (u - v) w • v := by
          simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, smul_sub, inner_sub_left, sub_smul]
          abel
        rw [hde]
        calc ‖inner ℝ u w • (u - v) + inner ℝ (u - v) w • v‖
            ≤ ‖inner ℝ u w • (u - v)‖ + ‖inner ℝ (u - v) w • v‖ := norm_add_le _ _
          _ = |inner ℝ u w| * ‖u - v‖ + |inner ℝ (u - v) w| * ‖v‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
          _ ≤ (‖u‖ * ‖w‖) * ‖u - v‖ + (‖u - v‖ * ‖w‖) * ‖v‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u w) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (u - v) w) (norm_nonneg _))
          _ = (‖u‖ + ‖v‖) * ‖z - y‖ * ‖w‖ := by rw [huv]; ring
      have hsum_le : ‖u‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith only [hu_le]
      have hlt : ‖z - y‖ < ε / (2 * ‖v‖ + 2) := hz.trans_le (min_le_right _ _)
      have hpos : 0 < 2 * ‖v‖ + 2 := by linarith only [norm_nonneg v]
      have hmul : (2 * ‖v‖ + 2) * ‖z - y‖ < ε := by
        have := (lt_div_iff₀ hpos).mp hlt
        linarith only [this]
      calc ‖(innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v‖
          ≤ (‖u‖ + ‖v‖) * ‖z - y‖ := hop
        _ ≤ (2 * ‖v‖ + 2) * ‖z - y‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [hsum_le]) (norm_nonneg _)
        _ < ε := hmul
    have h3 : ContinuousAt (fun z : E => (‖z - a k‖ ^ 3)⁻¹) y :=
      (hnorm.pow 3).inv₀ (pow_ne_zero 3 hnz)
    exact (h1.smul h2).sub (h3.smul continuousAt_const)
  have hsum : ∀ s : Finset (Fin n),
      ContinuousAt (fun z : E => ∑ k ∈ s, q k • hessTerm (a k) z) y := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuousAt_const
    | cons k s _ ih =>
      simp_rw [Finset.sum_cons]
      exact ((hhess k).const_smul (q k)).add ih
  exact hsum Finset.univ

private lemma coulombHess_isSymmetric {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) :
    (coulombHess q a y).toLinearMap.IsSymmetric := by
  intro v w
  simp only [coulombHess, ContinuousLinearMap.coe_coe, FunLike.coe_sum,
    FunLike.coe_smul, hessTerm, FunLike.coe_sub,
    ContinuousLinearMap.coe_id', Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm v y, real_inner_comm v (a k)]
  ring

private lemma coulombHess_trace_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ∑ j : Fin 3, inner ℝ (coulombHess q a y (eb j)) (eb j) = 0 := by
  have hne : ∀ k : Fin n, ‖y - a k‖ ≠ 0 := fun k =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun hk => hy ⟨k, hk.symm⟩)
  simp only [coulombHess, FunLike.coe_sum, FunLike.coe_smul,
    hessTerm, FunLike.coe_sub, ContinuousLinearMap.coe_id',
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, inner_smul_left,
    inner_sub_left, RCLike.conj_to_real, inner_eb_right, real_inner_self_eq_norm_sq,
    norm_eb, one_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : ∑ i : Fin 3, (y.ofLp i - (a k).ofLp i) * (y.ofLp i - (a k).ofLp i) =
      ‖y - a k‖ ^ 2 := by
    simpa only [sq, PiLp.sub_apply] using sum_sq_coord (y - a k)
  rw [hsq]
  have hk := hne k
  field_simp [hk]
  ring

private lemma iteratedFDeriv_two_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (v w : E) :
    iteratedFDeriv ℝ 2 (potential q a) y ![v, w] = inner ℝ (coulombHess q a y v) w := by
  rw [iteratedFDeriv_two_apply]
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have heq : fderiv ℝ (potential q a) =ᶠ[𝓝 y] fun z => innerSL ℝ (coulombGrad q a z) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact fderiv_potential q a hz
  have hcomp : HasFDerivAt (fun z => innerSL ℝ (coulombGrad q a z))
      ((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.comp (coulombHess q a y)) y :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.hasFDerivAt.comp y
      (hasFDerivAt_coulombGrad q a hy)
  have hf := (hcomp.congr_of_eventuallyEq heq).fderiv
  rw [hf]
  simp

/- ### Explicit harmonicity of `coulombGrad` along coordinate axes -/

private lemma hasDerivAt_gradTerm_line {p y : E} (h : y ≠ p) (j : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => gradTerm p (y + s • eb j))
        (hessTerm p (y + t • eb j) (eb j)) t := by
  have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
  have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • eb j ≠ p :=
    hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h))
  filter_upwards [hmem] with t ht
  have hline : HasDerivAt (fun s : ℝ => y + s • eb j) (eb j) t := by
    simpa using ((hasDerivAt_id t).smul_const (eb j)).const_add y
  exact (hasFDerivAt_gradTerm ht).comp_hasDerivAt t hline

private lemma hasDerivAt_hessTerm_line {p y : E} (h : y ≠ p) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => hessTerm p (y + t • eb j) (eb j))
      ((-15 * (‖y - p‖ ^ 7)⁻¹ * ((y - p).ofLp j) ^ 2 + 3 * (‖y - p‖ ^ 5)⁻¹) • (y - p) +
        (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j) 0 := by
  set z : E := y - p with hz_def
  have hz : z ≠ 0 := sub_ne_zero.mpr h
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hr
  have hev : (fun t : ℝ => hessTerm p (y + t • eb j) (eb j)) =ᶠ[𝓝 0]
      fun t : ℝ =>
        (3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ))) * (z.ofLp j + t)) •
            (z + t • eb j) -
          ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(3 / 2 : ℝ))) • eb j := by
    have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • eb j ≠ p :=
      hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h))
    filter_upwards [hmem] with t ht
    have htpos : 0 < ‖y + t • eb j - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
    have heq1 : y + t • eb j - p = z + t • eb j := by dsimp [z]; abel
    have hnormsq : ‖y + t • eb j - p‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2 := by
      rw [heq1, norm_add_sq_real, norm_smul, norm_eb, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, inner_eb_right]
      ring
    have hinner : inner ℝ (y + t • eb j - p) (eb j) = z.ofLp j + t := by
      rw [heq1, inner_add_left, inner_eb_right, inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eb]
      simp
    simp only [hessTerm, FunLike.coe_sub, FunLike.coe_smul,
      ContinuousLinearMap.coe_id', Pi.sub_apply, Pi.smul_apply, id_eq,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [hinner, ← hnormsq, sq_rpow_neg_five_halves htpos, sq_rpow_neg_three_halves htpos,
      heq1, div_eq_mul_inv, smul_smul]
  -- Differentiate the explicit smooth function at 0
  have hpoly : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) (2 * z.ofLp j) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * z.ofLp j * t) (2 * z.ofLp j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * z.ofLp j)).const_add (‖z‖ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    simpa using h1.fun_add h2
  have hval0 : ‖z‖ ^ 2 + 2 * z.ofLp j * (0 : ℝ) + (0 : ℝ) ^ 2 = ‖z‖ ^ 2 := by ring
  have hpow5 : HasDerivAt (fun t : ℝ => (‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ)))
      (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ)) * (2 * z.ofLp j)) 0 := by
    have houter : HasDerivAt (fun s : ℝ => s ^ (-(5 / 2 : ℝ)))
        (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ))) (‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) := by
      rw [hval0]; exact hasDerivAt_rpow_neg_five_halves hsq
    exact houter.comp 0 hpoly
  have hpow3 : HasDerivAt (fun t : ℝ => (‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) * (2 * z.ofLp j)) 0 := by
    have houter : HasDerivAt (fun s : ℝ => s ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))) (‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) := by
      rw [hval0]; exact hasDerivAt_rpow_neg_three_halves hsq
    exact houter.comp 0 hpoly
  have hlin : HasDerivAt (fun t : ℝ => z.ofLp j + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.ofLp j)
  have hcoeff1 : HasDerivAt
      (fun t : ℝ => 3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ))) * (z.ofLp j + t))
      (3 * (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ)) * (2 * z.ofLp j)) * (z.ofLp j + 0) +
        3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) ^ (-(5 / 2 : ℝ))) * 1) 0 :=
    (hpow5.const_mul 3).fun_mul hlin
  have hvec : HasDerivAt (fun t : ℝ => z + t • eb j) (eb j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb j)).const_add z
  have hfull := (hcoeff1.fun_smul hvec).fun_sub (hpow3.smul_const (eb j))
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [hval0, zero_smul, add_zero, sq_rpow_neg_seven_halves hr, sq_rpow_neg_five_halves hr]
  rw [sub_eq_add_neg, ← neg_smul]
  have hrear : ∀ (a b c : ℝ) (u v : E), a • v + b • u + c • v = b • u + (a + c) • v := by
    intro a b c u v; rw [add_smul]; abel
  rw [hrear]
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma sum_deriv_hessTerm_zero {p y : E} (h : y ≠ p) :
    ∑ j : Fin 3,
      ((-15 * (‖y - p‖ ^ 7)⁻¹ * ((y - p).ofLp j) ^ 2 + 3 * (‖y - p‖ ^ 5)⁻¹) • (y - p) +
        (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j) = 0 := by
  have hr : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  have h1 : (∑ j : Fin 3, (-15 * (‖y - p‖ ^ 7)⁻¹ * (y - p).ofLp j ^ 2 +
      3 * (‖y - p‖ ^ 5)⁻¹)) = -(6 * (‖y - p‖ ^ 5)⁻¹) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_coord, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr]
    ring
  have h2 : ∑ j : Fin 3, (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j =
      (6 * (‖y - p‖ ^ 5)⁻¹) • (y - p) := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, sum_coord_smul_eb]
  rw [h1, h2, neg_smul, neg_add_cancel]

private lemma hasDerivAt_coulombGrad_line {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (j : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => coulombGrad q a (y + s • eb j))
        (coulombHess q a (y + t • eb j) (eb j)) t := by
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
  filter_upwards [hcont.continuousAt.eventually (hopen.mem_nhds (by simpa using hy))] with t ht
  have hline : HasDerivAt (fun s : ℝ => y + s • eb j) (eb j) t := by
    simpa using ((hasDerivAt_id t).smul_const (eb j)).const_add y
  exact (hasFDerivAt_coulombGrad q a ht).comp_hasDerivAt t hline

private lemma hasDerivAt_coulombHess_line {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => coulombHess q a (y + t • eb j) (eb j))
      (∑ k : Fin n, q k •
        ((-15 * (‖y - a k‖ ^ 7)⁻¹ * ((y - a k).ofLp j) ^ 2 + 3 * (‖y - a k‖ ^ 5)⁻¹) • (y - a k) +
          (6 * (‖y - a k‖ ^ 5)⁻¹ * (y - a k).ofLp j) • eb j)) 0 := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
    (hasDerivAt_hessTerm_line (hne k) j).const_smul (q k)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [coulombHess]

/- ### Section 2: Kato's identity for Δ‖∇V‖ -/

private lemma second_deriv_norm_curve {γ γ' : ℝ → E} {γ'' : E}
    (hγ : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' γ'' 0)
    (h0 : γ 0 ≠ 0) :
    deriv (deriv (fun t : ℝ => ‖γ t‖)) 0 =
      (inner ℝ (γ 0) γ'' + ‖γ' 0‖ ^ 2) / ‖γ 0‖ -
        (inner ℝ (γ 0) (γ' 0)) ^ 2 / ‖γ 0‖ ^ 3 := by
  have hdγ0 : HasDerivAt γ (γ' 0) 0 := hγ.self_of_nhds
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 0 :=
    hdγ0.continuousAt.eventually (isOpen_ne.mem_nhds h0)
  have h1ev : deriv (fun t : ℝ => ‖γ t‖) =ᶠ[𝓝 0]
      fun t => inner ℝ (γ t) (γ' t) / ‖γ t‖ := by
    filter_upwards [hγ, hne] with t hdt hnt
    have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t := by
      simpa [mul_comm, real_inner_comm] using hdt.norm_sq
    have hpos : 0 < ‖γ t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnt)
    have hsqrt : HasDerivAt (fun s => Real.sqrt (‖γ s‖ ^ 2))
        ((2 * inner ℝ (γ t) (γ' t)) / (2 * Real.sqrt (‖γ t‖ ^ 2))) t :=
      hnsq.sqrt hpos.ne'
    have heq : (fun s => ‖γ s‖) = (fun s => Real.sqrt (‖γ s‖ ^ 2)) := by
      ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq, hsqrt.deriv, Real.sqrt_sq (norm_nonneg _)]
    have hnt' : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hnt
    field_simp [hnt']
  rw [h1ev.deriv_eq]
  have hnum : HasDerivAt (fun t => inner ℝ (γ t) (γ' t))
      (inner ℝ (γ 0) γ'' + inner ℝ (γ' 0) (γ' 0)) 0 := by
    simpa [add_comm] using hdγ0.inner ℝ hγ'
  have hden : HasDerivAt (fun t => ‖γ t‖) (inner ℝ (γ 0) (γ' 0) / ‖γ 0‖) 0 := by
    have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ 0) (γ' 0)) 0 := by
      simpa [mul_comm, real_inner_comm] using hdγ0.norm_sq
    have hpos : 0 < ‖γ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hsqrt := hnsq.sqrt hpos.ne'
    have heq : (fun s => ‖γ s‖) = (fun s => Real.sqrt (‖γ s‖ ^ 2)) := by
      ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    refine hsqrt.congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg _)]
    have h0' : ‖γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp [h0']
  have h0' : ‖γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hdiv := hnum.fun_div hden h0'
  rw [hdiv.deriv, real_inner_self_eq_norm_sq]
  field_simp [h0']

private lemma kato_identity {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (hg : coulombGrad q a y ≠ 0) :
    (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • eb j)‖)) 0) =
      ((∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2) -
        ‖coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)‖ ^ 2) /
          ‖coulombGrad q a y‖ := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  let G2 : Fin 3 → E := fun j =>
    ∑ k : Fin n, q k •
      ((-15 * (‖y - a k‖ ^ 7)⁻¹ * ((y - a k).ofLp j) ^ 2 + 3 * (‖y - a k‖ ^ 5)⁻¹) • (y - a k) +
        (6 * (‖y - a k‖ ^ 5)⁻¹ * (y - a k).ofLp j) • eb j)
  have hG2_sum : ∑ j : Fin 3, G2 j = 0 := by
    simp only [G2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.smul_sum, sum_deriv_hessTerm_zero (hne k), smul_zero]
  have hterm : ∀ j : Fin 3,
      deriv (deriv (fun t : ℝ => ‖fderiv ℝ (potential q a) (y + t • eb j)‖)) 0 =
        (inner ℝ (coulombGrad q a y) (G2 j) +
          ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ -
          (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 / ‖coulombGrad q a y‖ ^ 3 := by
    intro j
    have heq : (fun t : ℝ => ‖fderiv ℝ (potential q a) (y + t • eb j)‖) =ᶠ[𝓝 0]
        (fun t : ℝ => ‖coulombGrad q a (y + t • eb j)‖) := by
      have hcont : Continuous (fun t : ℝ => y + t • eb j) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (hopen.mem_nhds (by simpa using hy))] with t ht
      exact norm_fderiv_potential q a ht
    rw [heq.deriv.deriv_eq]
    have h0 : coulombGrad q a (y + (0 : ℝ) • eb j) ≠ 0 := by simpa using hg
    have hsec := second_deriv_norm_curve
      (hasDerivAt_coulombGrad_line q a hy j)
      (hasDerivAt_coulombHess_line q a hy j)
      h0
    simpa [G2] using hsec
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hsum1 :
      ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (G2 j) +
        ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ =
      (∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← inner_sum, hG2_sum, inner_zero_right, zero_add]
  have hsum2 :
      ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 /
          ‖coulombGrad q a y‖ ^ 3 =
        ‖coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)‖ ^ 2 /
          ‖coulombGrad q a y‖ := by
    rw [← Finset.sum_div]
    have hparseval :
        ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 =
          ‖coulombHess q a y (coulombGrad q a y)‖ ^ 2 := by
      rw [← sum_sq_coord (coulombHess q a y (coulombGrad q a y))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inner_eb_right]
      exact congrArg (· ^ 2) (coulombHess_isSymmetric q a y (coulombGrad q a y) (eb j)).symm
    rw [hparseval, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow]
    have hg' : ‖coulombGrad q a y‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    field_simp [hg']
  rw [hsum1, hsum2, sub_div]

/- ### Section 3: Spectral geometry of `H₀ = coulombHess q a x` -/

private lemma finrank_E : Module.finrank ℝ E = 3 := by
  simp [E, finrank_euclideanSpace]

private lemma frobenius_orthonormal_eq (T : E →L[ℝ] E) (hT : T.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin 3) ℝ E) :
    ∑ j : Fin 3, ‖T (eb j)‖ ^ 2 = ∑ i : Fin 3, ‖T (b i)‖ ^ 2 := by
  have expand_norm : ∀ v : E, ‖v‖ ^ 2 = ∑ j : Fin 3, (inner ℝ v (eb j)) ^ 2 := by
    intro v; simp_rw [inner_eb_right]; exact (sum_sq_coord v).symm
  have expand_b : ∀ v : E, ‖v‖ ^ 2 = ∑ i : Fin 3, (inner ℝ (b i) v) ^ 2 := by
    intro v
    have h := b.sum_sq_norm_inner_right v
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  calc ∑ j : Fin 3, ‖T (eb j)‖ ^ 2
      = ∑ j : Fin 3, ∑ i : Fin 3, (inner ℝ (b i) (T (eb j))) ^ 2 :=
        Finset.sum_congr rfl fun j _ => expand_b (T (eb j))
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (inner ℝ (b i) (T (eb j))) ^ 2 := Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (inner ℝ (T (b i)) (eb j)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hs := hT (b i) (eb j)
        exact congrArg (· ^ 2) hs.symm
    _ = ∑ i : Fin 3, ‖T (b i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => (expand_norm (T (b i))).symm

private lemma trace_eigenvalues_eq (T : E →L[ℝ] E) (b : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Fin 3 → ℝ) (heig : ∀ i, T (b i) = μ i • b i) :
    ∑ j : Fin 3, inner ℝ (T (eb j)) (eb j) = ∑ i : Fin 3, μ i := by
  have hterm : ∀ j : Fin 3,
      inner ℝ (T (eb j)) (eb j) = ∑ i : Fin 3, μ i * (inner ℝ (b i) (eb j)) ^ 2 := by
    intro j
    have hrepr : ∑ i : Fin 3, inner ℝ (b i) (eb j) • b i = eb j := b.sum_repr' (eb j)
    have hTeb : T (eb j) = ∑ i : Fin 3, (inner ℝ (b i) (eb j) * μ i) • b i := by
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, heig i, smul_smul]
    rw [hTeb, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  have hnorm : ∑ j : Fin 3, (inner ℝ (b i) (eb j)) ^ 2 = 1 := by
    simp_rw [inner_eb_right]
    rw [sum_sq_coord, b.orthonormal.1 i, one_pow]
  rw [hnorm, mul_one]

private lemma spectral_gap_lower_bound (T : E →L[ℝ] E) (hT : T.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin 3) ℝ E) (μ : Fin 3 → ℝ) (heig : ∀ i, T (b i) = μ i • b i)
    (u : E) (hu : ‖u‖ = 1) :
    2 * min ((μ 0) ^ 2) (min ((μ 1) ^ 2) ((μ 2) ^ 2)) ≤
      (∑ j : Fin 3, ‖T (eb j)‖ ^ 2) - ‖T u‖ ^ 2 := by
  set msq := min ((μ 0) ^ 2) (min ((μ 1) ^ 2) ((μ 2) ^ 2))
  have hmsq : ∀ i : Fin 3, msq ≤ (μ i) ^ 2 := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hfrob : ∑ j : Fin 3, ‖T (eb j)‖ ^ 2 = ∑ i : Fin 3, (μ i) ^ 2 := by
    rw [frobenius_orthonormal_eq T hT b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heig i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  have hcsum : ∑ i : Fin 3, (inner ℝ (b i) u) ^ 2 = 1 := by
    have h := b.sum_sq_norm_inner_right u
    simpa [Real.norm_eq_abs, sq_abs, hu] using h
  have hTu : ‖T u‖ ^ 2 = ∑ i : Fin 3, (inner ℝ (b i) u) ^ 2 * (μ i) ^ 2 := by
    have hrepr : ∑ i : Fin 3, inner ℝ (b i) u • b i = u := b.sum_repr' u
    have hTu_eq : T u = ∑ i : Fin 3, (inner ℝ (b i) u * μ i) • b i := by
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, heig i, smul_smul]
    have h := b.sum_sq_norm_inner_right (T u)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hTu_eq, inner_sum]
    have hinner : ∑ k : Fin 3, inner ℝ (b i) ((inner ℝ (b k) u * μ k) • b k) =
        inner ℝ (b i) u * μ i := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      · intro k _ hki
        rw [inner_smul_right, b.orthonormal.2 hki.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hinner, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hfrob, hTu, ← Finset.sum_sub_distrib]
  have hle : ∑ i : Fin 3, (1 - (inner ℝ (b i) u) ^ 2) * msq ≤
      ∑ i : Fin 3, ((μ i) ^ 2 - (inner ℝ (b i) u) ^ 2 * (μ i) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hci : (inner ℝ (b i) u) ^ 2 ≤ 1 := by
      rw [← hcsum]
      exact Finset.single_le_sum (f := fun k : Fin 3 => (inner ℝ (b k) u) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : 0 ≤ 1 - (inner ℝ (b i) u) ^ 2 := sub_nonneg.mpr hci
    calc (1 - (inner ℝ (b i) u) ^ 2) * msq
        ≤ (1 - (inner ℝ (b i) u) ^ 2) * (μ i) ^ 2 := mul_le_mul_of_nonneg_left (hmsq i) h1
      _ = (μ i) ^ 2 - (inner ℝ (b i) u) ^ 2 * (μ i) ^ 2 := by ring
  refine le_trans ?_ hle
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hcsum]
  norm_num

private lemma exists_pos_neg_third {μ : Fin 3 → ℝ} (hne : ∀ i, μ i ≠ 0)
    (hsum : ∑ i : Fin 3, μ i = 0) :
    ∃ (ip im i3 : Fin 3), ip ≠ im ∧ ip ≠ i3 ∧ im ≠ i3 ∧ 0 < μ ip ∧ μ im < 0 := by
  have h3 : μ 0 + μ 1 + μ 2 = 0 := by
    simpa [Fin.sum_univ_three] using hsum
  have hpos : ∃ ip : Fin 3, 0 < μ ip := by
    by_contra hall
    push Not at hall
    have hlt : ∀ i : Fin 3, μ i < 0 := fun i => lt_of_le_of_ne (hall i) (hne i)
    linarith [hlt 0, hlt 1, hlt 2]
  have hneg : ∃ im : Fin 3, μ im < 0 := by
    by_contra hall
    push Not at hall
    have hgt : ∀ i : Fin 3, 0 < μ i := fun i => lt_of_le_of_ne (hall i) (hne i).symm
    linarith [hgt 0, hgt 1, hgt 2]
  obtain ⟨ip, hip⟩ := hpos
  obtain ⟨im, him⟩ := hneg
  have hpm : ip ≠ im := fun h => by subst h; linarith
  have hex3 : ∃ i3 : Fin 3, i3 ≠ ip ∧ i3 ≠ im := by
    have hcard : ({ip, im} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_pair hpm, Finset.card_univ, Fintype.card_fin]
      norm_num
    obtain ⟨i3, -, hi3⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi3
    exact ⟨i3, hi3.1, hi3.2⟩
  obtain ⟨i3, h3p, h3m⟩ := hex3
  exact ⟨ip, im, i3, hpm, h3p.symm, h3m.symm, hip, him⟩

private lemma exists_null_frame (H₀ : E →L[ℝ] E) (b : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Fin 3 → ℝ) (heig : ∀ i, H₀ (b i) = μ i • b i)
    {ip im i3 : Fin 3} (hpm : ip ≠ im) (hp3 : ip ≠ i3) (hm3 : im ≠ i3)
    (hip : 0 < μ ip) (him : μ im < 0) :
    ∃ (α : ℝ) (Φ : E ≃ₗᵢ[ℝ] E), 0 < α ∧
      H₀ (Φ (eb 1)) = α • Φ (eb 0) ∧
      inner ℝ (H₀ (Φ (eb 1))) (Φ (eb 1)) = 0 ∧
      inner ℝ (H₀ (Φ (eb 1))) (Φ (eb 2)) = 0 ∧
      inner ℝ (H₀ (Φ (eb 2))) (Φ (eb 1)) = 0 ∧
      inner ℝ (H₀ (Φ (eb 2))) (Φ (eb 2)) = μ i3 := by
  set μp := μ ip
  set μm := μ im
  have hdenom : 0 < μp - μm := by linarith
  have hprod : 0 < -μp * μm := by nlinarith
  set α := Real.sqrt (-μp * μm)
  have hα : 0 < α := Real.sqrt_pos.mpr hprod
  have hα_sq : α ^ 2 = -μp * μm := Real.sq_sqrt hprod.le
  set cp := Real.sqrt (-μm / (μp - μm))
  set cm := Real.sqrt (μp / (μp - μm))
  have hcp_sq : cp ^ 2 = -μm / (μp - μm) := Real.sq_sqrt (div_nonneg (by linarith) hdenom.le)
  have hcm_sq : cm ^ 2 = μp / (μp - μm) := Real.sq_sqrt (div_nonneg hip.le hdenom.le)
  have hsum_sq : cp ^ 2 + cm ^ 2 = 1 := by
    rw [hcp_sq, hcm_sq]; field_simp [hdenom.ne']; ring
  have hnull_eq : μp * cp ^ 2 + μm * cm ^ 2 = 0 := by
    rw [hcp_sq, hcm_sq]; field_simp [hdenom.ne']; ring
  have hnorm_Hω_sq : (μp * cp) ^ 2 + (μm * cm) ^ 2 = α ^ 2 := by
    rw [mul_pow, mul_pow, hcp_sq, hcm_sq, hα_sq]; field_simp [hdenom.ne']; ring
  set ω₀ : E := cp • b ip + cm • b im
  set e₃ : E := b i3
  have hHω : H₀ ω₀ = (μp * cp) • b ip + (μm * cm) • b im := by
    simp only [ω₀, map_add, map_smul, heig, smul_smul]
    congr 1 <;> congr 1 <;> ring
  set v₀ : E := α⁻¹ • H₀ ω₀
  have hbip : inner ℝ (b ip) (b ip) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 ip, one_pow]
  have hbim : inner ℝ (b im) (b im) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 im, one_pow]
  have hbi3 : inner ℝ (b i3) (b i3) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i3, one_pow]
  have hpm0 : inner ℝ (b ip) (b im) = 0 := b.orthonormal.2 hpm
  have hmp0 : inner ℝ (b im) (b ip) = 0 := b.orthonormal.2 hpm.symm
  have hp30 : inner ℝ (b ip) (b i3) = 0 := b.orthonormal.2 hp3
  have hm30 : inner ℝ (b im) (b i3) = 0 := b.orthonormal.2 hm3
  have hωω : inner ℝ ω₀ ω₀ = 1 := by
    simp only [ω₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hbip, hbim, hpm0, hmp0]
    nlinarith only [hsum_sq]
  have hHω_ω : inner ℝ (H₀ ω₀) ω₀ = 0 := by
    simp only [hHω, ω₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hbip, hbim, hpm0, hmp0]
    nlinarith only [hnull_eq]
  have hHω_Hω : inner ℝ (H₀ ω₀) (H₀ ω₀) = α ^ 2 := by
    simp only [hHω, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hbip, hbim, hpm0, hmp0]
    nlinarith only [hnorm_Hω_sq]
  have hv₀v₀ : inner ℝ v₀ v₀ = 1 := by
    simp only [v₀, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hHω_Hω]
    field_simp [hα.ne']
  have hv₀ω : inner ℝ v₀ ω₀ = 0 := by
    simp only [v₀, inner_smul_left, RCLike.conj_to_real, hHω_ω, mul_zero]
  have hωv₀ : inner ℝ ω₀ v₀ = 0 := by rw [real_inner_comm, hv₀ω]
  have hHω_e3 : inner ℝ (H₀ ω₀) e₃ = 0 := by
    simp only [hHω, e₃, inner_add_left, inner_smul_left, RCLike.conj_to_real, hp30, hm30,
      mul_zero, add_zero]
  have hv₀e3 : inner ℝ v₀ e₃ = 0 := by
    simp only [v₀, inner_smul_left, RCLike.conj_to_real, hHω_e3, mul_zero]
  have he3v₀ : inner ℝ e₃ v₀ = 0 := by rw [real_inner_comm, hv₀e3]
  have hωe3 : inner ℝ ω₀ e₃ = 0 := by
    simp only [ω₀, e₃, inner_add_left, inner_smul_left, RCLike.conj_to_real, hp30, hm30,
      mul_zero, add_zero]
  have he3ω : inner ℝ e₃ ω₀ = 0 := by rw [real_inner_comm, hωe3]
  have he3e3 : inner ℝ e₃ e₃ = 1 := hbi3
  let L : E →ₗ[ℝ] E :=
    { toFun := fun t => t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃
      map_add' := fun s t => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c t => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hnormL : ∀ t : E, ‖L t‖ = ‖t‖ := by
    intro t
    have hsq : ‖L t‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← sum_sq_coord t, Fin.sum_univ_three]
      change inner ℝ (t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃)
          (t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃) = _
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hv₀v₀, hωω, he3e3, hv₀ω, hωv₀, hv₀e3, he3v₀, hωe3, he3ω]
      ring
    nlinarith only [hsq, norm_nonneg (L t), norm_nonneg t]
  have hinjL : Function.Injective L := by
    intro s t hst
    have h0 : L (s - t) = 0 := by rw [map_sub, hst, sub_self]
    have hn : ‖s - t‖ = 0 := by rw [← hnormL (s - t), h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hsurjL : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinjL
  let Φ : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := LinearEquiv.ofBijective L ⟨hinjL, hsurjL⟩
      norm_map' := hnormL }
  have hΦ_apply : ∀ t : E, Φ t = t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃ :=
    fun _ => rfl
  have hΦ0 : Φ (eb 0) = v₀ := by
    rw [hΦ_apply]
    simp [eb, EuclideanSpace.single]
  have hΦ1 : Φ (eb 1) = ω₀ := by
    rw [hΦ_apply]
    simp [eb, EuclideanSpace.single]
  have hΦ2 : Φ (eb 2) = e₃ := by
    rw [hΦ_apply]
    simp [eb, EuclideanSpace.single]
  refine ⟨α, Φ, hα, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΦ0, hΦ1]
    simp only [v₀, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  · rw [hΦ1]; exact hHω_ω
  · rw [hΦ1, hΦ2]; exact hHω_e3
  · rw [hΦ1, hΦ2]
    simp only [e₃, heig i3, inner_smul_left, RCLike.conj_to_real, he3ω, mul_zero]
  · rw [hΦ2]
    simp only [e₃, heig i3, inner_smul_left, RCLike.conj_to_real, hbi3, mul_one]

/- ### Section 4: Local Taylor and Kato bounds on a pole-free ball -/

private lemma grad_taylor_bound {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} {r₁ ε₁ : ℝ} (_hε₁ : 0 ≤ ε₁)
    (hdisj : Metric.ball x r₁ ⊆ (Set.range a)ᶜ)
    (hgrad0 : coulombGrad q a x = 0)
    (hHbound : ∀ y ∈ Metric.ball x r₁, ‖coulombHess q a y - coulombHess q a x‖ ≤ ε₁)
    {w : E} (hw : ‖w‖ < r₁) :
    ‖coulombGrad q a (x + w) - coulombHess q a x w‖ ≤ ε₁ * ‖w‖ := by
  set H₀ := coulombHess q a x
  let f : ℝ → E := fun s => coulombGrad q a (x + s • w) - s • H₀ w
  have hball : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • w ∈ Metric.ball x r₁ := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f ((coulombHess q a (x + s • w) - H₀) w) s := by
    intro s hs
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have h1 := (hasFDerivAt_coulombGrad q a (hdisj (hball s hs))).comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun t : ℝ => t • H₀ w) (H₀ w) s := by
      simpa using (hasDerivAt_id s).smul_const (H₀ w)
    exact (h1.fun_sub h2).congr_deriv rfl
  have hnorm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(coulombHess q a (x + s • w) - H₀) w‖ ≤ ε₁ * ‖w‖ := by
    intro s hs
    calc ‖(coulombHess q a (x + s • w) - H₀) w‖
        ≤ ‖coulombHess q a (x + s • w) - H₀‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε₁ * ‖w‖ := mul_le_mul_of_nonneg_right (hHbound _ (hball s hs)) (norm_nonneg w)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s hs).hasDerivWithinAt)
    (fun s hs => hnorm_deriv s hs)
    (convex_Icc (0 : ℝ) 1)
    (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  have hf0 : f 0 = 0 := by simp [f, hgrad0]
  have hf1 : f 1 = coulombGrad q a (x + w) - H₀ w := by simp [f]
  rw [hf1, hf0, sub_zero, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

private lemma potential_taylor_bound {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} {r₁ ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hdisj : Metric.ball x r₁ ⊆ (Set.range a)ᶜ)
    (hgrad0 : coulombGrad q a x = 0)
    (hHbound : ∀ y ∈ Metric.ball x r₁, ‖coulombHess q a y - coulombHess q a x‖ ≤ ε₁)
    {w : E} (hw : ‖w‖ < r₁) :
    |potential q a (x + w) - potential q a x - (1 / 2 : ℝ) * inner ℝ (coulombHess q a x w) w| ≤
      ε₁ * ‖w‖ ^ 2 := by
  set H₀ := coulombHess q a x
  let φ : ℝ → ℝ := fun s =>
    potential q a (x + s • w) - potential q a x - (s ^ 2 / 2) * inner ℝ (H₀ w) w
  have hball : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • w ∈ Metric.ball x r₁ := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (inner ℝ (coulombGrad q a (x + s • w) - H₀ (s • w)) w) s := by
    intro s hs
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have h1 := (hasFDerivAt_potential q a (hdisj (hball s hs))).comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) * inner ℝ (H₀ w) w)
        (s * inner ℝ (H₀ w) w) s := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by
        refine ((hasDerivAt_pow 2 s).div_const 2).congr_deriv ?_
        norm_num
      simpa using hsq.mul_const (inner ℝ (H₀ w) w)
    refine ((h1.sub_const (potential q a x)).fun_sub h2).congr_deriv ?_
    simp only [innerSL_apply_apply, map_smul, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
  have hnorm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖inner ℝ (coulombGrad q a (x + s • w) - H₀ (s • w)) w‖ ≤ ε₁ * ‖w‖ ^ 2 := by
    intro s hs
    have hsw : ‖s • w‖ < r₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw
    have hg := grad_taylor_bound q a hε₁ hdisj hgrad0 hHbound hsw
    calc ‖inner ℝ (coulombGrad q a (x + s • w) - H₀ (s • w)) w‖
        ≤ ‖coulombGrad q a (x + s • w) - H₀ (s • w)‖ * ‖w‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (ε₁ * ‖s • w‖) * ‖w‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg w)
      _ ≤ (ε₁ * ‖w‖) * ‖w‖ := by
          have : ‖s • w‖ ≤ ‖w‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg w) hs.2
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hε₁) (norm_nonneg w)
      _ = ε₁ * ‖w‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s hs).hasDerivWithinAt)
    (fun s hs => hnorm_deriv s hs)
    (convex_Icc (0 : ℝ) 1)
    (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = potential q a (x + w) - potential q a x -
      (1 / 2 : ℝ) * inner ℝ (H₀ w) w := by
    simp [φ]
  rw [hφ1, hφ0, sub_zero, sub_zero, Real.norm_eq_abs, norm_one, mul_one] at hmvt
  exact hmvt

private lemma kato_num_perturb {H₀ H' : E →L[ℝ] E} {ε₁ c₀ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₁_le : ε₁ ≤ 1)
    (hH : ‖H' - H₀‖ ≤ ε₁)
    (hgap : ∀ u : E, ‖u‖ = 1 → c₀ ≤ (∑ j : Fin 3, ‖H₀ (eb j)‖ ^ 2) - ‖H₀ u‖ ^ 2)
    (hsmall : 4 * ε₁ * (2 * ‖H₀‖ + 1) ≤ c₀ / 2)
    {u : E} (hu : ‖u‖ = 1) :
    c₀ / 2 ≤ (∑ j : Fin 3, ‖H' (eb j)‖ ^ 2) - ‖H' u‖ ^ 2 := by
  have hdiff : ∀ v : E, ‖v‖ = 1 →
      |‖H' v‖ ^ 2 - ‖H₀ v‖ ^ 2| ≤ ε₁ * (2 * ‖H₀‖ + 1) := by
    intro v hv
    have h1 : |‖H' v‖ - ‖H₀ v‖| ≤ ε₁ := by
      calc |‖H' v‖ - ‖H₀ v‖|
          ≤ ‖H' v - H₀ v‖ := abs_norm_sub_norm_le _ _
        _ = ‖(H' - H₀) v‖ := rfl
        _ ≤ ‖H' - H₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε₁ * 1 := by rw [hv]; exact mul_le_mul_of_nonneg_right hH zero_le_one
        _ = ε₁ := mul_one ε₁
    have hH0v : ‖H₀ v‖ ≤ ‖H₀‖ := by
      simpa [hv] using ContinuousLinearMap.le_opNorm H₀ v
    have hH'v : ‖H' v‖ ≤ ‖H₀‖ + ε₁ := by
      linarith [(abs_le.mp h1).2]
    have hsum : ‖H' v‖ + ‖H₀ v‖ ≤ 2 * ‖H₀‖ + 1 := by linarith
    have heq : ‖H' v‖ ^ 2 - ‖H₀ v‖ ^ 2 = (‖H' v‖ - ‖H₀ v‖) * (‖H' v‖ + ‖H₀ v‖) := by ring
    rw [heq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul h1 hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) hε₁
  have hj : ∀ j : Fin 3, ‖H₀ (eb j)‖ ^ 2 - ε₁ * (2 * ‖H₀‖ + 1) ≤ ‖H' (eb j)‖ ^ 2 := by
    intro j
    linarith [(abs_le.mp (hdiff (eb j) (norm_eb j))).1]
  have hu' : ‖H' u‖ ^ 2 ≤ ‖H₀ u‖ ^ 2 + ε₁ * (2 * ‖H₀‖ + 1) := by
    linarith [(abs_le.mp (hdiff u hu)).2]
  have hsum_j : (∑ j : Fin 3, ‖H₀ (eb j)‖ ^ 2) - 3 * (ε₁ * (2 * ‖H₀‖ + 1)) ≤
      ∑ j : Fin 3, ‖H' (eb j)‖ ^ 2 := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hj j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith
  linarith [hgap u hu]

/- ### Section 5: Disjoint dyadic boxes, 1D slicing, and Fubini lower bound -/

private lemma norm_le_sum_abs_coords (t : E) :
    ‖t‖ ≤ |t.ofLp 0| + |t.ofLp 1| + |t.ofLp 2| := by
  have hsq : ‖t‖ ^ 2 ≤ (|t.ofLp 0| + |t.ofLp 1| + |t.ofLp 2|) ^ 2 := by
    rw [← sum_sq_coord t, Fin.sum_univ_three]
    have h0 : (t.ofLp 0) ^ 2 = |t.ofLp 0| ^ 2 := (sq_abs _).symm
    have h1 : (t.ofLp 1) ^ 2 = |t.ofLp 1| ^ 2 := (sq_abs _).symm
    have h2 : (t.ofLp 2) ^ 2 = |t.ofLp 2| ^ 2 := (sq_abs _).symm
    rw [h0, h1, h2]
    nlinarith only [abs_nonneg (t.ofLp 0), abs_nonneg (t.ofLp 1), abs_nonneg (t.ofLp 2)]
  nlinarith only [hsq, norm_nonneg t, abs_nonneg (t.ofLp 0), abs_nonneg (t.ofLp 1),
    abs_nonneg (t.ofLp 2)]

private lemma slice_measure_lower_bound {ψ : ℝ → ℝ} {L m_lo m_hi u v : ℝ}
    (hL : 0 < L) (hm_lo : 0 < m_lo) (hm_hi : 0 < m_hi) (huv : u < v)
    (hderiv : ∀ s ∈ Set.Icc (-L) L, ∃ d, HasDerivAt ψ d s ∧ m_lo ≤ d ∧ d ≤ m_hi)
    (hlo : ψ (-L) < u) (hhi : v < ψ L) :
    ENNReal.ofReal ((v - u) / m_hi) ≤
      volume {s : ℝ | s ∈ Set.Icc (-L) L ∧ u < ψ s ∧ ψ s ≤ v} := by
  have hcont : ContinuousOn ψ (Set.Icc (-L) L) := fun s hs => by
    obtain ⟨d, hd, _, _⟩ := hderiv s hs
    exact hd.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn ψ (Set.Icc (-L) L) := by
    intro a ha b hb hab
    have hsub : Set.Icc a b ⊆ Set.Icc (-L) L :=
      Set.Icc_subset_Icc ha.1 hb.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
      (fun s => if hs : s ∈ Set.Icc (-L) L then (hderiv s hs).choose else 0)
      hab (hcont.mono hsub) (fun s hs => by
        have hs' : s ∈ Set.Icc (-L) L := hsub (Set.Ioo_subset_Icc_self hs)
        simp only [dif_pos hs']
        exact (hderiv s hs').choose_spec.1)
    have hc' : c ∈ Set.Icc (-L) L := hsub (Set.Ioo_subset_Icc_self hc)
    have hc_pos : 0 < (hderiv c hc').choose :=
      lt_of_lt_of_le hm_lo (hderiv c hc').choose_spec.2.1
    have hpos : 0 < (ψ b - ψ a) / (b - a) := by
      rw [← hslope, dif_pos hc']
      exact hc_pos
    have hba : 0 < b - a := sub_pos.mpr hab
    linarith [(div_pos_iff_of_pos_right hba).mp hpos]
  have hu_mem : u ∈ Set.Icc (ψ (-L)) (ψ L) := ⟨hlo.le, (huv.trans hhi).le⟩
  have hv_mem : v ∈ Set.Icc (ψ (-L)) (ψ L) := ⟨(hlo.trans huv).le, hhi.le⟩
  obtain ⟨su, hsu, hψu⟩ := intermediate_value_Icc (by linarith : -L ≤ L) hcont hu_mem
  obtain ⟨sv, hsv, hψv⟩ := intermediate_value_Icc (by linarith : -L ≤ L) hcont hv_mem
  have hsu_lt_sv : su < sv := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hmono hsv hsu hlt
      linarith
  have hsub_slice : Set.Ioc su sv ⊆ {s : ℝ | s ∈ Set.Icc (-L) L ∧ u < ψ s ∧ ψ s ≤ v} := by
    intro s hs
    have hs_mem : s ∈ Set.Icc (-L) L := ⟨hsu.1.trans hs.1.le, hs.2.trans hsv.2⟩
    refine ⟨hs_mem, ?_, ?_⟩
    · rw [← hψu]; exact hmono hsu hs_mem hs.1
    · rw [← hψv]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (hmono hs_mem hsv hlt).le
  have hsub_uv : Set.Icc su sv ⊆ Set.Icc (-L) L := Set.Icc_subset_Icc hsu.1 hsv.2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun s => if hs : s ∈ Set.Icc (-L) L then (hderiv s hs).choose else 0)
    hsu_lt_sv (hcont.mono hsub_uv) (fun s hs => by
      have hs' : s ∈ Set.Icc (-L) L := hsub_uv (Set.Ioo_subset_Icc_self hs)
      simp only [dif_pos hs']
      exact (hderiv s hs').choose_spec.1)
  have hc' : c ∈ Set.Icc (-L) L := hsub_uv (Set.Ioo_subset_Icc_self hc)
  have hslope_le : (v - u) / (sv - su) ≤ m_hi := by
    rw [← hψv, ← hψu, ← hslope, dif_pos hc']
    exact (hderiv c hc').choose_spec.2.2
  have hdiff : (v - u) / m_hi ≤ sv - su := by
    have hpos : 0 < sv - su := sub_pos.mpr hsu_lt_sv
    have h1 : v - u ≤ m_hi * (sv - su) := (div_le_iff₀ hpos).mp hslope_le
    exact (div_le_iff₀ hm_hi).mpr (by linarith)
  calc ENNReal.ofReal ((v - u) / m_hi)
      ≤ ENNReal.ofReal (sv - su) := ENNReal.ofReal_le_ofReal hdiff
    _ = volume (Set.Ioc su sv) := (Real.volume_Ioc (a := su) (b := sv)).symm
    _ ≤ volume {s : ℝ | s ∈ Set.Icc (-L) L ∧ u < ψ s ∧ ψ s ≤ v} :=
        measure_mono hsub_slice

private noncomputable def coordEquiv : E ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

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

private lemma coordEquiv_apply (t : E) :
    coordEquiv t = (t.ofLp 0, (t.ofLp 1, t.ofLp 2)) := rfl

private lemma coordEquiv_symm_apply (s t₁ t₂ : ℝ) :
    coordEquiv.symm (s, (t₁, t₂)) = WithLp.toLp 2 ![s, t₁, t₂] := by
  apply coordEquiv.injective
  rw [coordEquiv.apply_symm_apply, coordEquiv_apply]
  simp

private lemma volume_box_slice_lower_bound {S : Set E} (hS : MeasurableSet S)
    {a₁ b₁ a₂ b₂ c : ℝ} (hab₁ : a₁ ≤ b₁) (_hab₂ : a₂ ≤ b₂) (hc : 0 ≤ c)
    (hslice : ∀ t₁ ∈ Set.Icc a₁ b₁, ∀ t₂ ∈ Set.Icc a₂ b₂,
      ENNReal.ofReal c ≤ volume {s : ℝ | WithLp.toLp 2 ![s, t₁, t₂] ∈ S}) :
    ENNReal.ofReal (c * (b₁ - a₁) * (b₂ - a₂)) ≤ volume S := by
  let T : Set (ℝ × (ℝ × ℝ)) := coordEquiv.symm ⁻¹' S
  have hT : MeasurableSet T := coordEquiv.symm.measurable hS
  have hvolS : volume S = (volume.prod (volume.prod volume)) T := by
    have hpre : coordEquiv ⁻¹' T = S := by
      ext t; simp [T]
    rw [← hpre, measurePreserving_coordEquiv.measure_preimage hT.nullMeasurableSet]
  rw [hvolS, MeasureTheory.Measure.prod_apply_symm hT]
  let B : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hBmeas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hge : ∫⁻ _ in B, ENNReal.ofReal c ≤
      ∫⁻ p : ℝ × ℝ, volume ((fun s => (s, p)) ⁻¹' T) := by
    refine le_trans ?_ (setLIntegral_le_lintegral B _)
    refine setLIntegral_mono' hBmeas fun p hp => ?_
    rcases p with ⟨t₁, t₂⟩
    have heq : ((fun s => (s, (t₁, t₂))) ⁻¹' T) = {s : ℝ | WithLp.toLp 2 ![s, t₁, t₂] ∈ S} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, coordEquiv_symm_apply]
    rw [heq]
    exact hslice t₁ hp.1 t₂ hp.2
  refine le_trans ?_ hge
  rw [setLIntegral_const]
  dsimp only [B]
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hab₁), ← ENNReal.ofReal_mul hc]
  ring_nf
  exact le_rfl

private lemma dyadic_boxes_for_m {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} {ρ r₁ c₀ α μ3 δ δ' ε₁ : ℝ} {Φ : E ≃ₗᵢ[ℝ] E}
    (hr₁_pos : 0 < r₁) (hc₀ : 0 < c₀) (hα : 0 < α)
    (hδ_pos : 0 < δ) (hδ_le_eighth : δ ≤ 1 / 8)
    (hδ_H₀ : 2 * δ * ‖coulombHess q a x‖ ≤ α / 4)
    (hδ'_pos : 0 < δ') (hδ'_le_δ : δ' ≤ δ)
    (hδ'_quad : (1 / 2 : ℝ) * |μ3| * δ' ^ 2 ≤ α * δ / 8)
    (hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1)
    (hε₁_grad : 2 * ε₁ ≤ α / 4) (hε₁_pot : 4 * ε₁ ≤ α * δ / 8)
    (hε₁_kato : 4 * ε₁ * (2 * ‖coulombHess q a x‖ + 1) ≤ c₀ / 2)
    (hgrad0 : coulombGrad q a x = 0)
    (hgap : ∀ u : E, ‖u‖ = 1 → c₀ ≤ (∑ j : Fin 3, ‖coulombHess q a x (eb j)‖ ^ 2) - ‖coulombHess q a x u‖ ^ 2)
    (hHω : coulombHess q a x (Φ (eb 1)) = α • Φ (eb 0))
    (hHωω : inner ℝ (coulombHess q a x (Φ (eb 1))) (Φ (eb 1)) = 0)
    (hHωe3 : inner ℝ (coulombHess q a x (Φ (eb 1))) (Φ (eb 2)) = 0)
    (hHe3ω : inner ℝ (coulombHess q a x (Φ (eb 2))) (Φ (eb 1)) = 0)
    (hHe3e3 : inner ℝ (coulombHess q a x (Φ (eb 2))) (Φ (eb 2)) = μ3)
    (hr₁_disj : Metric.ball x r₁ ⊆ (Set.range a)ᶜ)
    (hr₁_rho : Metric.ball x r₁ ⊆ Metric.ball x ρ)
    (hr₁_H : ∀ y ∈ Metric.ball x r₁, ‖coulombHess q a y - coulombHess q a x‖ ≤ ε₁)
    (m : ℕ) :
    ∃ (b : ℝ) (A : Fin m → Set E),
      potential q a x < b ∧ (∀ j, MeasurableSet (A j)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ j, A j ⊆ Metric.ball x ρ) ∧
      ∀ u v : ℝ, potential q a x < u → u < v → v < b → ∀ j,
        ENNReal.ofReal ((2 * c₀ * δ' ^ 2 / (3 * α * (‖coulombHess q a x‖ + ε₁))) * (v - u)) ≤
          ∫⁻ y in A j ∩ {y | u < potential q a y ∧ potential q a y ≤ v},
            ENNReal.ofReal (∑ k : Fin 3, deriv (deriv (fun s : ℝ =>
              ‖fderiv ℝ (potential q a) (y + s • EuclideanSpace.single k (1 : ℝ))‖)) 0) := by
  set H₀ := coulombHess q a x
  set v₀ := Φ (eb 0)
  set ω₀ := Φ (eb 1)
  set e₃ := Φ (eb 2)
  set M₁ : ℝ := ‖H₀‖ + ε₁
  have hM₁_pos : 0 < M₁ := by linarith only [norm_nonneg H₀, hε₁_pos]
  have hδ'_le_eighth : δ' ≤ 1 / 8 := hδ'_le_δ.trans hδ_le_eighth
  have hΦ_expand : ∀ t : E, Φ t = t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃ := by
    intro t
    have ht := sum_coord_smul_eb t
    rw [Fin.sum_univ_three] at ht
    conv_lhs => rw [← ht]
    simp [v₀, ω₀, e₃, map_add, map_smul]
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, norm_eb]
  set rmax : ℝ := r₁ / 2
  have hrmax_pos : 0 < rmax := by positivity
  let r : Fin m → ℝ := fun j => rmax * (2 : ℝ)⁻¹ ^ (j : ℕ)
  have hr_pos : ∀ j : Fin m, 0 < r j := fun j => by positivity
  have hr_le : ∀ j : Fin m, r j ≤ rmax := fun j => by
    have hpow : (2 : ℝ)⁻¹ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_right hrmax_pos.le hpow
  have hr_ge_min : ∀ j : Fin m, rmax * (2 : ℝ)⁻¹ ^ m ≤ r j := fun j => by
    refine mul_le_mul_of_nonneg_left ?_ hrmax_pos.le
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt j.isLt)
  let Ψ : E → E := fun t => x + Φ t
  let hΨ_homeo : E ≃ₜ E := Φ.toHomeomorph.trans (Homeomorph.addLeft x)
  have hΨ_eq : (hΨ_homeo : E → E) = Ψ := by
    funext t
    simp [hΨ_homeo, Ψ]
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (measurePreserving_add_left volume x).comp Φ.measurePreserving
  let Q : Fin m → Set E := fun j =>
    {t : E | t.ofLp 0 ∈ Set.Icc (-δ * r j) (δ * r j) ∧
      t.ofLp 1 ∈ Set.Icc (r j - δ' * r j) (r j + δ' * r j) ∧
      t.ofLp 2 ∈ Set.Icc (-δ' * r j) (δ' * r j)}
  let A : Fin m → Set E := fun j => Ψ '' Q j
  set b_val : ℝ := potential q a x + (α * δ / 4) * (rmax * (2 : ℝ)⁻¹ ^ m) ^ 2
  have hb_gt : potential q a x < b_val := by
    have hpos : 0 < (α * δ / 4) * (rmax * (2 : ℝ)⁻¹ ^ m) ^ 2 := by positivity
    dsimp [b_val]; linarith only [hpos]
  have hQ_norm : ∀ j : Fin m, ∀ t ∈ Q j, ‖t‖ < 2 * r j := by
    intro j t ht
    have hrj := hr_pos j
    have h0 : |t.ofLp 0| ≤ δ * r j := abs_le.mpr ⟨by linarith only [ht.1.1], ht.1.2⟩
    have h1 : |t.ofLp 1| ≤ (1 + δ') * r j := by
      have hδr : 0 ≤ δ' * r j := mul_nonneg hδ'_pos.le hrj.le
      have hδ8 : δ' * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ'_le_eighth hrj.le
      rw [abs_le]
      constructor <;> linarith only [ht.2.1.1, ht.2.1.2, hrj, hδr, hδ8]
    have h2 : |t.ofLp 2| ≤ δ' * r j := abs_le.mpr ⟨by linarith only [ht.2.2.1], ht.2.2.2⟩
    have hsum := norm_le_sum_abs_coords t
    have hδr : δ * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ_le_eighth hrj.le
    have hδ'r : δ' * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ'_le_eighth hrj.le
    linarith only [hsum, h0, h1, h2, hδr, hδ'r, hrj]
  have hQ_ball : ∀ j : Fin m, ∀ t ∈ Q j, Ψ t ∈ Metric.ball x r₁ := by
    intro j t ht
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [Ψ, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    calc ‖t‖ < 2 * r j := hQ_norm j t ht
      _ ≤ 2 * rmax := by linarith only [hr_le j]
      _ = r₁ := by dsimp [rmax]; ring
  have hQ_closed : ∀ j : Fin m, IsClosed (Q j) := by
    intro j
    have hc0 : Continuous (fun t : E => t.ofLp 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
    have hc1 : Continuous (fun t : E => t.ofLp 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
    have hc2 : Continuous (fun t : E => t.ofLp 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact (isClosed_Icc.preimage hc0).inter
      ((isClosed_Icc.preimage hc1).inter (isClosed_Icc.preimage hc2))
  have hA_meas : ∀ j : Fin m, MeasurableSet (A j) := by
    intro j
    have hcl : IsClosed (A j) := by
      simpa [A, hΨ_eq] using hΨ_homeo.isClosed_image.mpr (hQ_closed j)
    exact hcl.measurableSet
  have hA_disj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    have hQ_disj : Disjoint (Q i) (Q j) := by
      rw [Set.disjoint_left]
      intro t hti htj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hstep : r j ≤ r i / 2 := by
          have hpow : (2 : ℝ)⁻¹ ^ (j : ℕ) ≤ (2 : ℝ)⁻¹ ^ ((i : ℕ) + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
          simp only [r]
          calc rmax * (2 : ℝ)⁻¹ ^ (j : ℕ)
              ≤ rmax * (2 : ℝ)⁻¹ ^ ((i : ℕ) + 1) := mul_le_mul_of_nonneg_left hpow hrmax_pos.le
            _ = rmax * (2 : ℝ)⁻¹ ^ (i : ℕ) / 2 := by rw [pow_succ]; ring
        have hdi : δ' * r i ≤ (1 / 8) * r i := mul_le_mul_of_nonneg_right hδ'_le_eighth (hr_pos i).le
        have hdj : δ' * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ'_le_eighth (hr_pos j).le
        linarith only [hti.2.1.1, htj.2.1.2, hstep, hdi, hdj, hr_pos i, hr_pos j]
      · have hstep : r i ≤ r j / 2 := by
          have hpow : (2 : ℝ)⁻¹ ^ (i : ℕ) ≤ (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
          simp only [r]
          calc rmax * (2 : ℝ)⁻¹ ^ (i : ℕ)
              ≤ rmax * (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) := mul_le_mul_of_nonneg_left hpow hrmax_pos.le
            _ = rmax * (2 : ℝ)⁻¹ ^ (j : ℕ) / 2 := by rw [pow_succ]; ring
        have hdi : δ' * r i ≤ (1 / 8) * r i := mul_le_mul_of_nonneg_right hδ'_le_eighth (hr_pos i).le
        have hdj : δ' * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ'_le_eighth (hr_pos j).le
        linarith only [htj.2.1.1, hti.2.1.2, hstep, hdi, hdj, hr_pos i, hr_pos j]
    rw [Set.disjoint_left]
    rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h2⟩
    have h12 : t₁ = t₂ := hΨ_homeo.injective (by simpa [hΨ_eq] using h2.symm)
    exact Set.disjoint_left.mp hQ_disj ht₁ (h12 ▸ ht₂)
  have hA_sub : ∀ j : Fin m, A j ⊆ Metric.ball x ρ := by
    intro j y hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact hr₁_rho (hQ_ball j t ht)
  have hgrad_v0 : ∀ j : Fin m, ∀ t ∈ Q j,
      (α / 2) * r j ≤ inner ℝ (coulombGrad q a (Ψ t)) v₀ ∧
      inner ℝ (coulombGrad q a (Ψ t)) v₀ ≤ (3 * α / 2) * r j := by
    intro j t ht
    have hrj := hr_pos j
    have htnorm : ‖Φ t‖ < r₁ := by
      rw [LinearIsometryEquiv.norm_map]
      exact (hQ_norm j t ht).trans_le (by linarith only [hr_le j, show 2 * rmax = r₁ by dsimp [rmax]; ring])
    have hg1 : ‖coulombGrad q a (Ψ t) - H₀ (Φ t)‖ ≤ (α / 4) * r j := by
      have h := grad_taylor_bound q a hε₁_pos.le hr₁_disj hgrad0 hr₁_H htnorm
      rw [LinearIsometryEquiv.norm_map] at h
      calc ‖coulombGrad q a (Ψ t) - H₀ (Φ t)‖
          ≤ ε₁ * ‖t‖ := h
        _ ≤ ε₁ * (2 * r j) := mul_le_mul_of_nonneg_left (hQ_norm j t ht).le hε₁_pos.le
        _ = (2 * ε₁) * r j := by ring
        _ ≤ (α / 4) * r j := mul_le_mul_of_nonneg_right hε₁_grad hrj.le
    let Δt : E := t - r j • eb 1
    have hΔt_norm : ‖Δt‖ ≤ 2 * δ * r j := by
      have hsq : ‖Δt‖ ^ 2 ≤ (2 * δ * r j) ^ 2 := by
        rw [← sum_sq_coord Δt, Fin.sum_univ_three]
        have hd0 : Δt.ofLp 0 = t.ofLp 0 := by simp [Δt, eb, EuclideanSpace.single]
        have hd1 : Δt.ofLp 1 = t.ofLp 1 - r j := by simp [Δt, eb, EuclideanSpace.single]
        have hd2 : Δt.ofLp 2 = t.ofLp 2 := by simp [Δt, eb, EuclideanSpace.single]
        rw [hd0, hd1, hd2]
        have hδr_nn : 0 ≤ δ * r j := mul_nonneg hδ_pos.le hrj.le
        have ha0 : (t.ofLp 0) ^ 2 ≤ (δ * r j) ^ 2 := by
          have habs : |t.ofLp 0| ≤ δ * r j := abs_le.mpr ⟨by linarith only [ht.1.1], ht.1.2⟩
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg (t.ofLp 0), hδr_nn]
        have ha1 : (t.ofLp 1 - r j) ^ 2 ≤ (δ * r j) ^ 2 := by
          have hδ'le : δ' * r j ≤ δ * r j := mul_le_mul_of_nonneg_right hδ'_le_δ hrj.le
          have habs : |t.ofLp 1 - r j| ≤ δ * r j :=
            abs_le.mpr ⟨by linarith only [ht.2.1.1, hδ'le], by linarith only [ht.2.1.2, hδ'le]⟩
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg (t.ofLp 1 - r j), hδr_nn]
        have ha2 : (t.ofLp 2) ^ 2 ≤ (δ * r j) ^ 2 := by
          have hδ'le : δ' * r j ≤ δ * r j := mul_le_mul_of_nonneg_right hδ'_le_δ hrj.le
          have habs : |t.ofLp 2| ≤ δ * r j :=
            abs_le.mpr ⟨by linarith only [ht.2.2.1, hδ'le], by linarith only [ht.2.2.2, hδ'le]⟩
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg (t.ofLp 2), hδr_nn]
        nlinarith only [ha0, ha1, ha2, sq_nonneg (δ * r j)]
      nlinarith only [hsq, norm_nonneg Δt, mul_pos hδ_pos hrj]
    have hg2 : ‖H₀ (Φ t) - (α * r j) • v₀‖ ≤ (α / 4) * r j := by
      have heq : H₀ (Φ t) - (α * r j) • v₀ = H₀ (Φ Δt) := by
        simp only [Δt, map_sub, map_smul, ω₀, hHω, smul_smul]
        congr 1; congr 1; ring
      rw [heq]
      calc ‖H₀ (Φ Δt)‖ ≤ ‖H₀‖ * ‖Φ Δt‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖H₀‖ * ‖Δt‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖H₀‖ * (2 * δ * r j) := mul_le_mul_of_nonneg_left hΔt_norm (norm_nonneg H₀)
        _ = (2 * δ * ‖H₀‖) * r j := by ring
        _ ≤ (α / 4) * r j := mul_le_mul_of_nonneg_right hδ_H₀ hrj.le
    have hdiff_norm : ‖coulombGrad q a (Ψ t) - (α * r j) • v₀‖ ≤ (α / 2) * r j := by
      calc ‖coulombGrad q a (Ψ t) - (α * r j) • v₀‖
          = ‖(coulombGrad q a (Ψ t) - H₀ (Φ t)) + (H₀ (Φ t) - (α * r j) • v₀)‖ := by
            congr 1; abel
        _ ≤ ‖coulombGrad q a (Ψ t) - H₀ (Φ t)‖ + ‖H₀ (Φ t) - (α * r j) • v₀‖ := norm_add_le _ _
        _ ≤ (α / 4) * r j + (α / 4) * r j := add_le_add hg1 hg2
        _ = (α / 2) * r j := by ring
    have hinner_diff : |inner ℝ (coulombGrad q a (Ψ t)) v₀ - α * r j| ≤ (α / 2) * r j := by
      have heq : inner ℝ (coulombGrad q a (Ψ t)) v₀ - α * r j =
          inner ℝ (coulombGrad q a (Ψ t) - (α * r j) • v₀) v₀ := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hv₀_norm, one_pow, mul_one]
      rw [heq]
      calc |inner ℝ (coulombGrad q a (Ψ t) - (α * r j) • v₀) v₀|
          ≤ ‖coulombGrad q a (Ψ t) - (α * r j) • v₀‖ * ‖v₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (α / 2) * r j * 1 := by
            rw [hv₀_norm]; exact mul_le_mul_of_nonneg_right hdiff_norm zero_le_one
        _ = (α / 2) * r j := mul_one _
    constructor <;> linarith only [(abs_le.mp hinner_diff).1, (abs_le.mp hinner_diff).2]
  have hD_lower : ∀ j : Fin m, ∀ y ∈ A j,
      ENNReal.ofReal (c₀ / (4 * M₁ * r j)) ≤
        ENNReal.ofReal (∑ k : Fin 3, deriv (deriv (fun s : ℝ =>
          ‖fderiv ℝ (potential q a) (y + s • EuclideanSpace.single k (1 : ℝ))‖)) 0) := by
    intro j y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hball : Ψ t ∈ Metric.ball x r₁ := hQ_ball j t ht
    have hnotpole : Ψ t ∉ Set.range a := hr₁_disj hball
    have hgv0 := (hgrad_v0 j t ht).1
    have hgnz : coulombGrad q a (Ψ t) ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hgv0
      have hpos : 0 < (α / 2) * r j := mul_pos (half_pos hα) (hr_pos j)
      linarith only [hgv0, hpos]
    have hkato := kato_identity q a hnotpole hgnz
    change ENNReal.ofReal (c₀ / (4 * M₁ * r j)) ≤ ENNReal.ofReal (∑ k : Fin 3,
      deriv (deriv (fun s : ℝ => ‖fderiv ℝ (potential q a) (Ψ t + s • eb k)‖)) 0)
    rw [hkato]
    refine ENNReal.ofReal_le_ofReal ?_
    set u : E := (‖coulombGrad q a (Ψ t)‖)⁻¹ • coulombGrad q a (Ψ t)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgnz)]
    have hnum : c₀ / 2 ≤ (∑ k : Fin 3, ‖coulombHess q a (Ψ t) (eb k)‖ ^ 2) -
        ‖coulombHess q a (Ψ t) u‖ ^ 2 :=
      kato_num_perturb hε₁_pos.le hε₁_le1 (hr₁_H _ hball) hgap hε₁_kato hu_norm
    have hgnorm_pos : 0 < ‖coulombGrad q a (Ψ t)‖ := norm_pos_iff.mpr hgnz
    have hgnorm_le : ‖coulombGrad q a (Ψ t)‖ ≤ 2 * M₁ * r j := by
      have htnorm : ‖Φ t‖ < r₁ := by
        rw [LinearIsometryEquiv.norm_map]
        exact (hQ_norm j t ht).trans_le (by linarith only [hr_le j, show 2 * rmax = r₁ by dsimp [rmax]; ring])
      have hg := grad_taylor_bound q a hε₁_pos.le hr₁_disj hgrad0 hr₁_H htnorm
      have h1 : ‖coulombGrad q a (Ψ t)‖ ≤ ‖H₀ (Φ t)‖ + ε₁ * ‖Φ t‖ := by
        calc ‖coulombGrad q a (Ψ t)‖
            = ‖(coulombGrad q a (Ψ t) - H₀ (Φ t)) + H₀ (Φ t)‖ := by congr 1; abel
          _ ≤ ‖coulombGrad q a (Ψ t) - H₀ (Φ t)‖ + ‖H₀ (Φ t)‖ := norm_add_le _ _
          _ ≤ ε₁ * ‖Φ t‖ + ‖H₀ (Φ t)‖ := by linarith only [hg]
          _ = ‖H₀ (Φ t)‖ + ε₁ * ‖Φ t‖ := by ring
      have h2 : ‖H₀ (Φ t)‖ ≤ ‖H₀‖ * ‖Φ t‖ := ContinuousLinearMap.le_opNorm _ _
      rw [LinearIsometryEquiv.norm_map] at h1 h2
      calc ‖coulombGrad q a (Ψ t)‖ ≤ M₁ * ‖t‖ := by dsimp [M₁]; linarith only [h1, h2]
        _ ≤ M₁ * (2 * r j) := mul_le_mul_of_nonneg_left (hQ_norm j t ht).le hM₁_pos.le
        _ = 2 * M₁ * r j := by ring
    calc c₀ / (4 * M₁ * r j)
        = (c₀ / 2) / (2 * M₁ * r j) := by ring
      _ ≤ (c₀ / 2) / ‖coulombGrad q a (Ψ t)‖ :=
          div_le_div_of_nonneg_left (by linarith only [hc₀]) hgnorm_pos hgnorm_le
      _ ≤ ((∑ k : Fin 3, ‖coulombHess q a (Ψ t) (eb k)‖ ^ 2) - ‖coulombHess q a (Ψ t) u‖ ^ 2) /
            ‖coulombGrad q a (Ψ t)‖ :=
          div_le_div_of_nonneg_right hnum hgnorm_pos.le
  refine ⟨b_val, A, hb_gt, hA_meas, hA_disj, hA_sub, ?_⟩
  intro u v hu huv hv j
  have hrj := hr_pos j
  let slab : Set E := {y | u < potential q a y ∧ potential q a y ≤ v}
  have hU_meas : Measurable (potential q a) := by
    unfold potential
    fun_prop
  have hslab_meas : MeasurableSet slab :=
    (measurableSet_lt measurable_const hU_meas).inter (measurableSet_le hU_meas measurable_const)
  have hAS_meas : MeasurableSet (A j ∩ slab) := (hA_meas j).inter hslab_meas
  have hint_lower : ENNReal.ofReal (c₀ / (4 * M₁ * r j)) * volume (A j ∩ slab) ≤
      ∫⁻ y in A j ∩ slab, ENNReal.ofReal (∑ k : Fin 3, deriv (deriv (fun s : ℝ =>
        ‖fderiv ℝ (potential q a) (y + s • EuclideanSpace.single k (1 : ℝ))‖)) 0) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hAS_meas fun y hy => hD_lower j y hy.1
  have hvol_eq : volume (A j ∩ slab) = volume (Q j ∩ Ψ ⁻¹' slab) := by
    have hpre : Ψ ⁻¹' (A j ∩ slab) = Q j ∩ Ψ ⁻¹' slab := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, A]
      constructor
      · rintro ⟨⟨s, hs, hst⟩, hsl⟩
        have : s = t := hΨ_homeo.injective (by simpa [hΨ_eq] using hst)
        exact ⟨this ▸ hs, hsl⟩
      · rintro ⟨ht, hsl⟩
        exact ⟨⟨t, ht, rfl⟩, hsl⟩
    rw [← hpre, hΨ_mp.measure_preimage hAS_meas.nullMeasurableSet]
  have hΨ_meas : Measurable Ψ := hΨ_eq ▸ hΨ_homeo.continuous.measurable
  have hQslab_meas : MeasurableSet (Q j ∩ Ψ ⁻¹' slab) :=
    (hQ_closed j).measurableSet.inter (hΨ_meas hslab_meas)
  have hvol_lower :
      ENNReal.ofReal ((2 * (v - u) / (3 * α * r j)) * (2 * δ' * r j) * (2 * δ' * r j)) ≤
        volume (Q j ∩ Ψ ⁻¹' slab) := by
    have hδ'r_pos : 0 < δ' * r j := mul_pos hδ'_pos hrj
    have hvol := volume_box_slice_lower_bound hQslab_meas
      (a₁ := r j - δ' * r j) (b₁ := r j + δ' * r j)
      (a₂ := -δ' * r j) (b₂ := δ' * r j)
      (c := (v - u) / ((3 * α / 2) * r j))
      (by linarith only [hδ'r_pos])
      (by linarith only [hδ'r_pos])
      (by positivity)
      (fun t₁ ht₁ t₂ ht₂ => by
        let ψ : ℝ → ℝ := fun s => potential q a (Ψ (WithLp.toLp 2 ![s, t₁, t₂]))
        have hmemQ : ∀ s ∈ Set.Icc (-δ * r j) (δ * r j), WithLp.toLp 2 ![s, t₁, t₂] ∈ Q j := by
          intro s hs; exact ⟨hs, ht₁, ht₂⟩
        have hderiv_ψ : ∀ s ∈ Set.Icc (-δ * r j) (δ * r j),
            ∃ d, HasDerivAt ψ d s ∧ (α / 2) * r j ≤ d ∧ d ≤ (3 * α / 2) * r j := by
          intro s hs
          have htQ := hmemQ s hs
          refine ⟨inner ℝ (coulombGrad q a (Ψ (WithLp.toLp 2 ![s, t₁, t₂]))) v₀, ?_,
            (hgrad_v0 j _ htQ).1, (hgrad_v0 j _ htQ).2⟩
          have hcurve : (fun z : ℝ => Ψ (WithLp.toLp 2 ![z, t₁, t₂])) =
              fun z : ℝ => (x + t₁ • ω₀ + t₂ • e₃) + z • v₀ := by
            ext z
            simp only [Ψ, hΦ_expand]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            abel
          have hline : HasDerivAt (fun z : ℝ => Ψ (WithLp.toLp 2 ![z, t₁, t₂])) v₀ s := by
            rw [hcurve]
            simpa using ((hasDerivAt_id s).smul_const v₀).const_add (x + t₁ • ω₀ + t₂ • e₃)
          have hpot := (hasFDerivAt_potential q a (hr₁_disj (hQ_ball j _ htQ))).comp_hasDerivAt s hline
          simpa [ψ, Function.comp_def, innerSL_apply_apply] using hpot
        have hδr_pos : 0 < δ * r j := mul_pos hδ_pos hrj
        have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ * r j) (δ * r j) :=
          ⟨by linarith only [hδr_pos], hδr_pos.le⟩
        have hψ0_bound : |ψ 0 - potential q a x| ≤ (α * δ / 4) * r j ^ 2 := by
          set t0 : E := WithLp.toLp 2 ![(0 : ℝ), t₁, t₂]
          have ht0Q : t0 ∈ Q j := hmemQ 0 h0_mem
          have ht0norm : ‖Φ t0‖ < r₁ := by
            rw [LinearIsometryEquiv.norm_map]
            exact (hQ_norm j t0 ht0Q).trans_le (by linarith only [hr_le j, show 2 * rmax = r₁ by dsimp [rmax]; ring])
          have htay := potential_taylor_bound q a hε₁_pos.le hr₁_disj hgrad0 hr₁_H ht0norm
          have hquad : inner ℝ (H₀ (Φ t0)) (Φ t0) = μ3 * t₂ ^ 2 := by
            have hΦt0 : Φ t0 = t₁ • ω₀ + t₂ • e₃ := by
              rw [hΦ_expand t0]; simp [t0]
            rw [hΦt0, map_add, map_smul, map_smul]
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, hHωω, hHωe3, hHe3ω, hHe3e3]
            ring
          have hq_abs : |(1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0)| ≤ (α * δ / 8) * r j ^ 2 := by
            rw [hquad, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (sq_nonneg t₂), ← mul_assoc]
            have ht2_abs : |t₂| ≤ δ' * r j := abs_le.mpr ⟨by linarith only [ht₂.1], ht₂.2⟩
            have ht2_sq : t₂ ^ 2 ≤ (δ' * r j) ^ 2 := by
              rw [← sq_abs]; nlinarith only [ht2_abs, abs_nonneg t₂, hδ'r_pos]
            calc (1 / 2 : ℝ) * |μ3| * t₂ ^ 2
                ≤ (1 / 2 : ℝ) * |μ3| * (δ' * r j) ^ 2 :=
                  mul_le_mul_of_nonneg_left ht2_sq (by positivity)
              _ = ((1 / 2 : ℝ) * |μ3| * δ' ^ 2) * r j ^ 2 := by ring
              _ ≤ (α * δ / 8) * r j ^ 2 :=
                  mul_le_mul_of_nonneg_right hδ'_quad (sq_nonneg _)
          have herr : ε₁ * ‖Φ t0‖ ^ 2 ≤ (α * δ / 8) * r j ^ 2 := by
            rw [LinearIsometryEquiv.norm_map]
            have hnsq : ‖t0‖ ^ 2 ≤ (2 * r j) ^ 2 :=
              by nlinarith only [hQ_norm j t0 ht0Q, norm_nonneg t0, hrj]
            calc ε₁ * ‖t0‖ ^ 2 ≤ ε₁ * (2 * r j) ^ 2 := mul_le_mul_of_nonneg_left hnsq hε₁_pos.le
              _ = (4 * ε₁) * r j ^ 2 := by ring
              _ ≤ (α * δ / 8) * r j ^ 2 := mul_le_mul_of_nonneg_right hε₁_pot (sq_nonneg _)
          have hψ0_eq : ψ 0 = potential q a (x + Φ t0) := rfl
          rw [hψ0_eq]
          have htri : |potential q a (x + Φ t0) - potential q a x| ≤
              |potential q a (x + Φ t0) - potential q a x - (1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0)| +
                |(1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0)| := by
            have := abs_add_le (potential q a (x + Φ t0) - potential q a x -
              (1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0)) ((1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0))
            simpa [sub_add_cancel] using this
          linarith only [htri, htay, hq_abs, herr]
        have hcont_ψ : ContinuousOn ψ (Set.Icc (-δ * r j) (δ * r j)) := fun s hs => by
          obtain ⟨d, hd, _, _⟩ := hderiv_ψ s hs
          exact hd.continuousAt.continuousWithinAt
        have hlo : ψ (-δ * r j) < u := by
          have hsub : Set.Icc (-δ * r j) 0 ⊆ Set.Icc (-δ * r j) (δ * r j) :=
            Set.Icc_subset_Icc le_rfl hδr_pos.le
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
            (fun s => if hs : s ∈ Set.Icc (-δ * r j) (δ * r j) then (hderiv_ψ s hs).choose else 0)
            (by linarith only [hδr_pos] : -δ * r j < 0)
            (hcont_ψ.mono hsub)
            (fun s hs => by
              have hs' := hsub (Set.Ioo_subset_Icc_self hs)
              simp only [dif_pos hs']
              exact (hderiv_ψ s hs').choose_spec.1)
          have hc' := hsub (Set.Ioo_subset_Icc_self hc)
          have hge : (α / 2) * r j ≤ (ψ 0 - ψ (-δ * r j)) / (0 - (-δ * r j)) := by
            rw [← hslope, dif_pos hc']
            exact (hderiv_ψ c hc').choose_spec.2.1
          have hpos : 0 < 0 - (-δ * r j) := by linarith only [hδr_pos]
          have hinc : (α * δ / 2) * r j ^ 2 ≤ ψ 0 - ψ (-δ * r j) := by
            have h1 := (le_div_iff₀ hpos).mp hge
            have h2 : (α / 2) * r j * (0 - (-δ * r j)) = (α * δ / 2) * r j ^ 2 := by ring
            linarith only [h1, h2]
          have hψ0_le : ψ 0 ≤ potential q a x + (α * δ / 4) * r j ^ 2 := by
            linarith only [(abs_le.mp hψ0_bound).2]
          have hqpos : 0 < (α * δ / 4) * r j ^ 2 := by positivity
          linarith only [hu, hinc, hψ0_le, hqpos]
        have hhi : v < ψ (δ * r j) := by
          have hsub : Set.Icc 0 (δ * r j) ⊆ Set.Icc (-δ * r j) (δ * r j) :=
            Set.Icc_subset_Icc (by linarith only [hδr_pos]) le_rfl
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
            (fun s => if hs : s ∈ Set.Icc (-δ * r j) (δ * r j) then (hderiv_ψ s hs).choose else 0)
            hδr_pos
            (hcont_ψ.mono hsub)
            (fun s hs => by
              have hs' := hsub (Set.Ioo_subset_Icc_self hs)
              simp only [dif_pos hs']
              exact (hderiv_ψ s hs').choose_spec.1)
          have hc' := hsub (Set.Ioo_subset_Icc_self hc)
          have hge : (α / 2) * r j ≤ (ψ (δ * r j) - ψ 0) / (δ * r j - 0) := by
            rw [← hslope, dif_pos hc']
            exact (hderiv_ψ c hc').choose_spec.2.1
          have hinc : (α * δ / 2) * r j ^ 2 ≤ ψ (δ * r j) - ψ 0 := by
            have h1 := (le_div_iff₀ (by linarith only [hδr_pos] : 0 < δ * r j - 0)).mp hge
            have h2 : (α / 2) * r j * (δ * r j - 0) = (α * δ / 2) * r j ^ 2 := by ring
            linarith only [h1, h2]
          have hψ0_ge : potential q a x - (α * δ / 4) * r j ^ 2 ≤ ψ 0 := by
            linarith only [(abs_le.mp hψ0_bound).1]
          have hrj_sq : (rmax * (2 : ℝ)⁻¹ ^ m) ^ 2 ≤ r j ^ 2 := by
            have hmin_nn : 0 ≤ rmax * (2 : ℝ)⁻¹ ^ m := by positivity
            nlinarith only [hr_ge_min j, hmin_nn, hrj]
          have hmul : (α * δ / 4) * (rmax * (2 : ℝ)⁻¹ ^ m) ^ 2 ≤ (α * δ / 4) * r j ^ 2 :=
            mul_le_mul_of_nonneg_left hrj_sq (by positivity)
          dsimp [b_val] at hv
          linarith only [hv, hinc, hψ0_ge, hmul]
        have hslice := slice_measure_lower_bound (m_lo := (α / 2) * r j) (m_hi := (3 * α / 2) * r j)
          hδr_pos (by positivity) (by positivity) huv
          (by simpa [neg_mul] using hderiv_ψ)
          (by simpa [neg_mul] using hlo) hhi
        refine hslice.trans (measure_mono fun s hs => ?_)
        exact ⟨hmemQ s (by simpa [neg_mul] using hs.1), hs.2⟩)
    convert hvol using 2
    ring
  refine le_trans ?_ hint_lower
  rw [hvol_eq]
  calc ENNReal.ofReal ((2 * c₀ * δ' ^ 2 / (3 * α * M₁)) * (v - u))
      = ENNReal.ofReal ((c₀ / (4 * M₁ * r j)) *
          ((2 * (v - u) / (3 * α * r j)) * (2 * δ' * r j) * (2 * δ' * r j))) := by
        congr 1
        have hrj' : r j ≠ 0 := hrj.ne'
        field_simp [hrj', hα.ne', hM₁_pos.ne']
        ring
    _ = ENNReal.ofReal (c₀ / (4 * M₁ * r j)) *
          ENNReal.ofReal ((2 * (v - u) / (3 * α * r j)) * (2 * δ' * r j) * (2 * δ' * r j)) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (c₀ / (4 * M₁ * r j)) * volume (Q j ∩ Ψ ⁻¹' slab) :=
        mul_le_mul_of_nonneg_left hvol_lower zero_le

private theorem local_kato_bound :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.H2 := by
  intro n _hn q a _ha _hq _htotal hmorse _hdistinct
  dsimp only
  intro x hx ρ hρ
  have hx_not_pole : x ∉ Set.range a := hx.1
  have hgrad0 : coulombGrad q a x = 0 := by
    rw [← gradient_potential q a hx_not_pole]
    exact hx.2
  have hnondeg : HasNondegenerateHessianAt (potential q a) x := hmorse x hx
  set H₀ := coulombHess q a x
  have hsym : H₀.toLinearMap.IsSymmetric := coulombHess_isSymmetric q a x
  let b : OrthonormalBasis (Fin 3) ℝ E := hsym.eigenvectorBasis finrank_E
  let μ : Fin 3 → ℝ := hsym.eigenvalues finrank_E
  have heig : ∀ i : Fin 3, H₀ (b i) = μ i • b i := fun i =>
    hsym.apply_eigenvectorBasis finrank_E i
  have hμ_ne : ∀ i : Fin 3, μ i ≠ 0 := by
    intro i h0
    have hbi_ne : b i ≠ 0 := by
      intro hbi0
      have := b.orthonormal.1 i
      rw [hbi0, norm_zero] at this
      norm_num at this
    obtain ⟨w, hw⟩ := hnondeg (b i) hbi_ne
    rw [iteratedFDeriv_two_potential q a hx_not_pole, heig i, h0, zero_smul, inner_zero_left] at hw
    exact hw rfl
  have hμ_sum : ∑ i : Fin 3, μ i = 0 := by
    rw [← trace_eigenvalues_eq H₀ b μ heig]
    exact coulombHess_trace_zero q a hx_not_pole
  obtain ⟨ip, im, i3, hpm, hp3, hm3, hip, him⟩ := exists_pos_neg_third hμ_ne hμ_sum
  obtain ⟨α, Φ, hα, hHω, hHωω, hHωe3, hHe3ω, hHe3e3⟩ :=
    exists_null_frame H₀ b μ heig hpm hp3 hm3 hip him
  set c₀ : ℝ := 2 * min ((μ 0) ^ 2) (min ((μ 1) ^ 2) ((μ 2) ^ 2))
  have hc₀ : 0 < c₀ := by
    have h0 : 0 < (μ 0) ^ 2 := sq_pos_of_ne_zero (hμ_ne 0)
    have h1 : 0 < (μ 1) ^ 2 := sq_pos_of_ne_zero (hμ_ne 1)
    have h2 : 0 < (μ 2) ^ 2 := sq_pos_of_ne_zero (hμ_ne 2)
    have hm : 0 < min ((μ 0) ^ 2) (min ((μ 1) ^ 2) ((μ 2) ^ 2)) :=
      lt_min h0 (lt_min h1 h2)
    dsimp [c₀]; linarith only [hm]
  have hgap : ∀ u : E, ‖u‖ = 1 → c₀ ≤ (∑ j : Fin 3, ‖H₀ (eb j)‖ ^ 2) - ‖H₀ u‖ ^ 2 :=
    fun u hu => spectral_gap_lower_bound H₀ hsym b μ heig u hu
  set δ : ℝ := min (1 / 8 : ℝ) (α / (8 * (‖H₀‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hα (by linarith only [norm_nonneg H₀]))
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_H₀ : 2 * δ * ‖H₀‖ ≤ α / 4 := by
    have h1 : δ ≤ α / (8 * (‖H₀‖ + 1)) := min_le_right _ _
    have h3 : δ * (8 * (‖H₀‖ + 1)) ≤ α := (le_div_iff₀ (by linarith only [norm_nonneg H₀])).mp h1
    nlinarith only [h3, hδ_pos]
  set δ' : ℝ := min δ (Real.sqrt (α * δ / (4 * (|μ i3| + 1))))
  have hδ'_pos : 0 < δ' := by
    refine lt_min hδ_pos (Real.sqrt_pos.mpr (div_pos (mul_pos hα hδ_pos) ?_))
    linarith only [abs_nonneg (μ i3)]
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_quad : (1 / 2 : ℝ) * |μ i3| * δ' ^ 2 ≤ α * δ / 8 := by
    have h1 : δ' ≤ Real.sqrt (α * δ / (4 * (|μ i3| + 1))) := min_le_right _ _
    have hpos_d : 0 < 4 * (|μ i3| + 1) := by linarith only [abs_nonneg (μ i3)]
    have hsq_rt : (Real.sqrt (α * δ / (4 * (|μ i3| + 1)))) ^ 2 = α * δ / (4 * (|μ i3| + 1)) :=
      Real.sq_sqrt (div_nonneg (mul_pos hα hδ_pos).le hpos_d.le)
    have hsq : δ' ^ 2 ≤ α * δ / (4 * (|μ i3| + 1)) := by
      nlinarith only [h1, hδ'_pos, Real.sqrt_nonneg (α * δ / (4 * (|μ i3| + 1))), hsq_rt]
    have h2 : δ' ^ 2 * (4 * (|μ i3| + 1)) ≤ α * δ := (le_div_iff₀ hpos_d).mp hsq
    nlinarith only [h2, sq_nonneg δ']
  set ε₁ : ℝ := min 1 (min (α / 8) (min (α * δ / 32) (c₀ / (8 * (2 * ‖H₀‖ + 1)))))
  have hε₁_pos : 0 < ε₁ := by
    refine lt_min zero_lt_one (lt_min (by linarith only [hα]) (lt_min (by positivity) ?_))
    exact div_pos hc₀ (by linarith only [norm_nonneg H₀])
  have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁_grad : 2 * ε₁ ≤ α / 4 := by
    have h : ε₁ ≤ α / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  have hε₁_pot : 4 * ε₁ ≤ α * δ / 8 := by
    have h : ε₁ ≤ α * δ / 32 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h]
  have hε₁_kato : 4 * ε₁ * (2 * ‖H₀‖ + 1) ≤ c₀ / 2 := by
    have h1 : ε₁ ≤ c₀ / (8 * (2 * ‖H₀‖ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ε₁ * (8 * (2 * ‖H₀‖ + 1)) ≤ c₀ :=
      (le_div_iff₀ (by linarith only [norm_nonneg H₀])).mp h1
    linarith only [h2]
  have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have hcontH : ContinuousAt (coulombHess q a) x := continuousAt_coulombHess q a hx_not_pole
  have hev_ball : ∀ᶠ y in 𝓝 x, y ∈ (Set.range a)ᶜ ∧ y ∈ Metric.ball x ρ ∧
      ‖coulombHess q a y - H₀‖ < ε₁ := by
    refine Filter.Eventually.and (hopen_pole.mem_nhds hx_not_pole)
      (Filter.Eventually.and (Metric.ball_mem_nhds x hρ) ?_)
    have hnhds := Metric.ball_mem_nhds H₀ hε₁_pos
    filter_upwards [hcontH hnhds] with y hy
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev_ball
  have hr₁_disj : Metric.ball x r₁ ⊆ (Set.range a)ᶜ := fun y hy => (hr₁_prop y hy).1
  have hr₁_rho : Metric.ball x r₁ ⊆ Metric.ball x ρ := fun y hy => (hr₁_prop y hy).2.1
  have hr₁_H : ∀ y ∈ Metric.ball x r₁, ‖coulombHess q a y - H₀‖ ≤ ε₁ :=
    fun y hy => (hr₁_prop y hy).2.2.le
  have hM₁_pos : 0 < ‖H₀‖ + ε₁ := by linarith only [norm_nonneg H₀, hε₁_pos]
  refine ⟨2 * c₀ * δ' ^ 2 / (3 * α * (‖H₀‖ + ε₁)), by positivity, fun m => ?_⟩
  exact dyadic_boxes_for_m q a hr₁_pos hc₀ hα hδ_pos hδ_le_eighth hδ_H₀
    hδ'_pos hδ'_le_δ hδ'_quad hε₁_pos hε₁_le1 hε₁_grad hε₁_pot hε₁_kato
    hgrad0 hgap hHω hHωω hHωe3 hHe3ω hHe3e3 hr₁_disj hr₁_rho hr₁_H m

end MaxwellLocalKato

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.H2 :=
  MaxwellLocalKato.local_kato_bound
