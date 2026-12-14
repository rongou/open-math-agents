-- Credit: @longvvy
import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1
import Mathlib

/-!
# Transfer of Finite Morse Samples to Vertical Sheet Maxima

Proves `OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1.H1`:
1. Perturb `(q, a)` inside the implicit-function persistence neighborhood of `T` to a
   nonneutral Morse configuration `(q₁, a')` using the moving-site source map and 3D Sard.
2. Each equilibrium Hessian of the harmonic Coulomb potential is symmetric, traceless, and
   nondegenerate, hence has Morse index 1 or 2; a global sign flip `q' = ±q₁` yields at least
   half the equilibria with Morse index 2.
3. Seven explicit unit directions (coordinate axes and cube diagonals) cover the unit sphere
   with `|⟪e, v⟫|² > 1/2`, guaranteeing `⟪H_x e₀, e₀⟫ > 0` for at least `1/14 ≥ 1/16` of `T`.
4. Perturb `e` near `e₀` off the finitely many charge-hitting rays and off the 2D-null set of
   non-Morse line directions (via harmonicity of `g(y) = ⟪∇V(y), y - x⟫`, 2D Sard on regular
   tangencies, Fubini on higher vanishing strata, and real-analytic unique continuation).
5. Apply the 1D implicit function theorem and Sylvester negative-definiteness of the index-2
   Schur complement to obtain the strict local sheet maximum around each `x ∈ S`.
-/

namespace OMA.MaxwellSheetTransfer

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory Set
open scoped Topology Gradient BigOperators RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ
abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

/-! ### Section 1: Coulomb Force, Hessian, Symmetry, and Harmonicity -/

lemma grad_zero {V : E → ℝ} {x : E} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A, hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x - a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x - a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x :=
  (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹) ^ 2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]

lemma coulomb_undo (v : E) : coulomb (undo v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
  have hn : ‖undo v‖ = (Real.sqrt ‖v‖)⁻¹ := by
    rw [undo, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (norm_nonneg v)]
  rw [coulomb, hn, undo, smul_smul]
  simp [hs.ne']

lemma coulomb_contDiffAt {v : E} (h : v ≠ 0) (m : WithTop ℕ∞) : ContDiffAt ℝ m coulomb v := by
  have hn : ContDiffAt ℝ m (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma undo_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 undo v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  have hp := norm_pos_iff.mpr h
  exact (((hn.sqrt hp.ne').pow 3).inv (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')).smul contDiffAt_id

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, q j • coulomb (x - a j)

lemma force_contDiffAt {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) (m : WithTop ℕ∞) : ContDiffAt ℝ m (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ m (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hc : ContDiffAt ℝ m (coulomb ∘ fun y : E => y - a j) x :=
    (coulomb_contDiffAt (sub_ne_zero.mpr (hx j)) m).comp x hs
  exact (contDiffAt_const (c := q j)).smul hc

lemma potential_contDiffAt {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) (m : WithTop ℕ∞) : ContDiffAt ℝ m (potential q a) x := by
  unfold potential
  apply ContDiffAt.sum
  intro j _
  simp only [dist_eq_norm]
  exact contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr (hx j)))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx j)))

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_contDiffAt q a hx 1).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

/-- Explicit derivative of `coulomb v = ‖v‖⁻³ • v` at `v ≠ 0`. -/
noncomputable def dcoulomb (v : E) : E →L[ℝ] E :=
  (‖v‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E -
    (3 * (‖v‖ ^ 5)⁻¹) • (innerSL ℝ v).smulRight v

lemma hasFDerivAt_coulomb {v : E} (hv : v ≠ 0) :
    HasFDerivAt coulomb (dcoulomb v) v := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnorm : HasFDerivAt (fun z : E => ‖z‖) ((‖v‖)⁻¹ • innerSL ℝ v) v := by
    have h := dist_derivative 0 v hv
    simpa [dist_zero_right, sub_zero] using h
  have hpow3 : HasFDerivAt (fun z : E => ‖z‖ ^ 3) ((3 * ‖v‖ ^ 2) • ((‖v‖)⁻¹ • innerSL ℝ v)) v := by
    refine (hnorm.pow 3).congr_fderiv ?_
    ext u
    simp [smul_smul]
  have hinv3 : HasFDerivAt (fun z : E => (‖z‖ ^ 3)⁻¹)
      ((-((‖v‖ ^ 3) ^ 2)⁻¹) • ((3 * ‖v‖ ^ 2) • ((‖v‖)⁻¹ • innerSL ℝ v))) v := by
    refine ((hasDerivAt_inv (pow_ne_zero 3 hnv)).comp_hasFDerivAt v hpow3).congr_fderiv ?_
    ext u
    simp [smul_smul]
  have hmul : HasFDerivAt coulomb
      ((‖v‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E +
        ((-((‖v‖ ^ 3) ^ 2)⁻¹) • ((3 * ‖v‖ ^ 2) • ((‖v‖)⁻¹ • innerSL ℝ v))).smulRight v) v :=
    hinv3.smul (hasFDerivAt_id v)
  refine hmul.congr_fderiv ?_
  ext u
  simp only [dcoulomb, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  have hcoeff : -((‖v‖ ^ 3) ^ 2)⁻¹ * (3 * ‖v‖ ^ 2 * ‖v‖⁻¹) = -(3 * (‖v‖ ^ 5)⁻¹) := by
    field_simp [hnv]
  have hsmul : -((‖v‖ ^ 3) ^ 2)⁻¹ * (3 * ‖v‖ ^ 2 * (‖v‖⁻¹ * ⟪v, u⟫_ℝ)) =
      -(3 * (‖v‖ ^ 5)⁻¹ * ⟪v, u⟫_ℝ) := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (-((‖v‖ ^ 3) ^ 2)⁻¹), hcoeff]
    ring
  rw [smul_smul, hsmul, neg_smul, sub_eq_add_neg]

lemma dcoulomb_symm (v u w : E) :
    ⟪dcoulomb v u, w⟫_ℝ = ⟪u, dcoulomb v w⟫_ℝ := by
  simp only [dcoulomb, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_comm]
  ring

lemma dcoulomb_trace {v : E} (hv : v ≠ 0) :
    ∑ i : Fin 3, ⟪dcoulomb v (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ = 0 := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsq : ∑ i : Fin 3, (v i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin 3,
      ⟪dcoulomb v (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ =
        (‖v‖ ^ 3)⁻¹ - 3 * (‖v‖ ^ 5)⁻¹ * (v i) ^ 2 := by
    intro i
    simp only [dcoulomb, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sub_left, inner_smul_left, conj_trivial, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_left, PiLp.toLp_apply]
    simp only [EuclideanSpace.single_apply, ↓reduceIte, one_mul, mul_one]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hsq]
  field_simp [hnv]
  ring

noncomputable def hessOp {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E →L[ℝ] E :=
  -fderiv ℝ (force q a) x

lemma hessOp_eq_sum {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    hessOp q a x = -∑ j, q j • dcoulomb (x - a j) := by
  have hfd : HasFDerivAt (force q a) (∑ j, q j • dcoulomb (x - a j)) x := by
    apply HasFDerivAt.fun_sum
    intro j _
    have h1 := (hasFDerivAt_coulomb (sub_ne_zero.mpr (hx j))).comp x
      ((hasFDerivAt_id x).sub_const (a j))
    exact (h1.const_smul (q j)).congr_fderiv (by ext u; simp)
  rw [hessOp, hfd.fderiv]

lemma hessOp_symm {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    (hessOp q a x).toLinearMap.IsSymmetric := by
  intro u w
  rw [hessOp_eq_sum q a hx]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    inner_neg_left, inner_neg_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    conj_trivial]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [dcoulomb_symm]

lemma hessOp_trace {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    ∑ i : Fin 3, ⟪hessOp q a x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ = 0 := by
  rw [hessOp_eq_sum q a hx]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, inner_neg_left, sum_inner, inner_smul_left, conj_trivial,
    Finset.sum_neg_distrib, neg_eq_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum, dcoulomb_trace (sub_ne_zero.mpr (hx j)), mul_zero]

lemma hessOp_neg_q {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    hessOp (-q) a x = -hessOp q a x := by
  rw [hessOp_eq_sum (-q) a hx, hessOp_eq_sum q a hx]
  have h1 : (∑ j, (-q) j • dcoulomb (x - a j)) = -∑ j, q j • dcoulomb (x - a j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact neg_smul (q j) (dcoulomb (x - a j))
  rw [h1]

lemma line_first_deriv {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x e : E) (s : ℝ)
    (hxs : ∀ j, x + s • e ≠ a j) :
    HasDerivAt (fun t : ℝ => potential q a (x + t • e)) (-⟪force q a (x + s • e), e⟫_ℝ) s := by
  have h1 : HasFDerivAt (potential q a) (innerSL ℝ (-force q a (x + s • e))) (x + s • e) := by
    rw [← deriv_force q a hxs]
    exact ((potential_contDiffAt q a hxs 1).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => x + t • e) e s := by
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  have h3 := h1.comp_hasDerivAt s h2
  have hval : (innerSL ℝ (-force q a (x + s • e))) e = -⟪force q a (x + s • e), e⟫_ℝ := by
    simp [innerSL_apply_apply, inner_neg_left]
  rw [hval] at h3
  exact h3

lemma line_second_deriv {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x e : E) (s : ℝ)
    (hxs : ∀ j, x + s • e ≠ a j) :
    HasDerivAt (deriv (fun t : ℝ => potential q a (x + t • e)))
      (⟪hessOp q a (x + s • e) e, e⟫_ℝ) s := by
  have hev : deriv (fun t : ℝ => potential q a (x + t • e)) =ᶠ[𝓝 s]
      fun t => -⟪force q a (x + t • e), e⟫_ℝ := by
    have hcont : Continuous (fun t : ℝ => x + t • e) := by fun_prop
    have hopen : ∀ j, {t : ℝ | x + t • e ≠ a j} ∈ 𝓝 s := fun j =>
      hcont.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (hxs j))
    filter_upwards [eventually_all.mpr hopen] with t ht
    exact (line_first_deriv q a x e t ht).deriv
  have hfd : HasDerivAt (fun t : ℝ => -⟪force q a (x + t • e), e⟫_ℝ)
      (⟪hessOp q a (x + s • e) e, e⟫_ℝ) s := by
    have h1 := ((force_contDiffAt q a hxs 1).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => x + t • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    have h3 := (((innerSL ℝ (E := E)).flip e).hasFDerivAt.comp_hasDerivAt s
      (h1.comp_hasDerivAt s h2)).neg
    have hval : -(((innerSL ℝ (E := E)).flip e) ((fderiv ℝ (force q a) (x + s • e)) e)) =
        ⟪hessOp q a (x + s • e) e, e⟫_ℝ := by
      simp only [hessOp, ContinuousLinearMap.neg_apply, inner_neg_left]
      rw [ContinuousLinearMap.flip_apply, innerSL_apply_apply]
    rw [hval] at h3
    exact h3
  exact hfd.congr_of_eventuallyEq hev

/-! ### Section 2: Stage 1 — Nonneutral Morse Perturbation and Persistence -/

section Persistence

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

private lemma spatialDeriv {F : P × E → Dual} {p : P × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ P E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

private theorem fieldBranch {F : P × E → Dual} {p₀ : P} {x : E}
    (hs : ContDiffAt ℝ 1 F (p₀, x)) (hzero : F (p₀, x) = 0)
    (hinv : (fderiv ℝ (fun y => F (p₀, y)) x).IsInvertible) :
    ∃ g : P → E, Tendsto g (𝓝 p₀) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 p₀, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t, y)) (g t)).IsInvertible := by
  let p : P × E := (p₀, x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 p₀) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : P × E =>
      (fderiv ℝ F q).comp (.inr ℝ P E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    exact hf.clm_comp continuousAt_const
  have hopen : IsOpen {L : E →L[ℝ] Dual | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t, g t)) (𝓝 p₀) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩

private theorem pointBranch {n : ℕ} (p : Params n) {x : E}
    (hx : x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ g : Params n → E, Tendsto g (𝓝 p) (𝓝 x) ∧
      ∀ᶠ z in 𝓝 p, g z ∈ nondegenerateEquilibria z.1 z.2 := by
  let F := fun z : Params n × E => fderiv ℝ (potential z.1.1 z.1.2) z.2
  have haway : ∀ j, x ≠ p.2 j := fun j h => hx.1.1 ⟨j, h.symm⟩
  have hs : ContDiffAt ℝ 1 F (p, x) := by
    apply ContDiffAt.fderiv (g := fun z : Params n × E => z.2) (n := 2)
    · change ContDiffAt ℝ 2 (fun z : (Params n × E) × E =>
        ∑ j, z.1.1.1 j / dist z.2 (z.1.1.2 j)) ((p, x), x)
      apply ContDiffAt.sum
      intro j _
      simp only [dist_eq_norm]
      apply ContDiffAt.div
      · fun_prop
      · apply ContDiffAt.norm (𝕜 := ℝ)
        · fun_prop
        · exact sub_ne_zero.mpr (haway j)
      · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (haway j))
    · exact contDiffAt_snd
    · norm_num
  have hz : F (p, x) = 0 := grad_zero.mp hx.1.2
  obtain ⟨g, hg, he⟩ := fieldBranch hs hz ((hessian_iff _ _).mp hx.2)
  refine ⟨g, hg, ?_⟩
  have hav : ∀ᶠ z in 𝓝 p, ∀ j, g z ≠ z.2 j := by
    apply eventually_all.mpr
    intro j
    have hv : Continuous (fun z : Params n => z.2 j) :=
      (continuous_apply j).comp continuous_snd
    exact (hg.prodMk_nhds hv.continuousAt) (isClosed_diagonal.isOpen_compl.mem_nhds (haway j))
  filter_upwards [he, hav] with z he hz
  exact ⟨⟨fun ⟨j, hj⟩ => hz j hj.symm, grad_zero.mpr he.1⟩, (hessian_iff _ _).mpr he.2⟩

private theorem sampleEventually {n : ℕ} (p : Params n) (T : Finset E)
    (hs : ∀ x ∈ T, x ∈ nondegenerateEquilibria p.1 p.2) :
    ∀ᶠ z in 𝓝 p, ∃ S : Finset E, (∀ x ∈ S, x ∈ nondegenerateEquilibria z.1 z.2) ∧ T.card ≤ S.card := by
  classical
  choose g hg hm using fun i : T => pointBranch p (hs i.1 i.2)
  have hinj : ∀ᶠ z in 𝓝 p, Function.Injective (fun i : T => g i z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val, j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun he => (hz he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with z hinj hmem
  refine ⟨Finset.univ.image (fun i : T => g i z), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]

end Persistence

section MovingSite

variable {m : ℕ} (q : Fin m → ℝ) (a : Fin m → E)

noncomputable def sourceMap (x : E) : E := x + undo (force q a x)

def domain : Set E := {x | (∀ i, x ≠ a i) ∧ force q a x ≠ 0}

lemma source_smooth {x : E} (hx : x ∈ domain q a) : ContDiffAt ℝ 1 (sourceMap q a) x :=
  contDiffAt_id.add ((undo_smooth hx.2).comp x (force_contDiffAt q a hx.1 1))

lemma coulomb_neg (v : E) : coulomb (-v) = -coulomb v := by simp [coulomb]

lemma source_force (b x : E) :
    force (Fin.cons 1 q) (Fin.cons b a) x =
      coulomb (sourceMap q a x - x) - coulomb (b - x) := by
  have ho : coulomb (x - b) = -coulomb (b - x) := by rw [← neg_sub b x, coulomb_neg]
  simp only [force, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_smul, sourceMap,
    add_sub_cancel_left, coulomb_undo, ho]
  abel

lemma equilibrium_param (b x : E) :
    x ∈ equilibria (Fin.cons 1 q) (Fin.cons b a) ↔ x ∈ domain q a ∧ sourceMap q a x = b := by
  rw [mem_eq, source_force, sub_eq_zero, (Function.LeftInverse.injective undo_coulomb).eq_iff]
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h0 : undo (0 : E) = 0 := by simp [undo]
  constructor
  · rintro ⟨⟨hb, ha⟩, he⟩
    have hmap : sourceMap q a x = b := sub_left_injective he
    refine ⟨⟨ha, ?_⟩, hmap⟩
    intro hz
    simp [sourceMap, hz, h0, hb] at hmap
  · rintro ⟨h, rfl⟩
    refine ⟨⟨?_, h.1⟩, rfl⟩
    intro he
    have hu : undo (force q a x) = 0 := by
      have := congrArg (fun y => y - x) he
      simpa [sourceMap] using this.symm
    apply h.2
    rw [← coulomb_undo (force q a x), hu]
    simp [coulomb]

lemma kernel_injective {v : E} (hv : v ≠ 0) : Function.Injective (fderiv ℝ coulomb v) := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hd := ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt.comp v
    ((coulomb_contDiffAt hv 1).differentiableAt one_ne_zero).hasFDerivAt
  have he : undo ∘ coulomb = id := funext undo_coulomb
  rw [he] at hd
  have hid := hd.unique (hasFDerivAt_id v)
  intro x y h
  have hvv := congrArg (fun L : E →L[ℝ] E => L x) hid
  have hww := congrArg (fun L : E →L[ℝ] E => L y) hid
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h] using hvv.symm.trans
    (show ((fderiv ℝ undo (coulomb v)).comp (fderiv ℝ coulomb v)) x = y by
      simpa only [ContinuousLinearMap.comp_apply, h, ContinuousLinearMap.id_apply] using hww)

lemma regular_iff {b x : E} (he : x ∈ equilibria (Fin.cons 1 q) (Fin.cons b a)) :
    HasNondegenerateHessianAt (potential (Fin.cons 1 q) (Fin.cons b a)) x ↔
      Function.Injective (fderiv ℝ (sourceMap q a) x) := by
  obtain ⟨hdom, hm⟩ := (equilibrium_param q a b x).mp he
  obtain ⟨ha, _⟩ := (mem_eq _ _ _).mp he
  have hbx : b - x ≠ 0 := sub_ne_zero.mpr (ha 0).symm
  let K := fderiv ℝ coulomb (b - x)
  let T := fderiv ℝ (sourceMap q a) x
  have hC : HasFDerivAt coulomb K (b - x) :=
    ((coulomb_contDiffAt hbx 1).differentiableAt one_ne_zero).hasFDerivAt
  have hT : HasFDerivAt (sourceMap q a) T x :=
    ((source_smooth q a hdom).differentiableAt one_ne_zero).hasFDerivAt
  have hC' : HasFDerivAt coulomb K (sourceMap q a x - x) := hm ▸ hC
  have h1 := hC'.comp (f := sourceMap q a - id) x (hT.sub (hasFDerivAt_id x))
  have h2 := hC.comp (f := (fun _ : E => b) - id) x ((hasFDerivAt_const b x).sub (hasFDerivAt_id x))
  have hh : HasFDerivAt (force (Fin.cons 1 q) (Fin.cons b a)) (K.comp T) x := by
    convert! h1.sub h2 using 1
    · funext y
      exact source_force q a b y
    · ext v : 1
      simp
  rw [hessian_iff_inj _ _ ha, hh.fderiv]
  exact ⟨fun h u v huv => h (congrArg K huv), (kernel_injective hbx).comp⟩

lemma force_scale {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => r * q j) a x = r • force q a x := by
  simp only [force, Finset.smul_sum, mul_smul]

lemma equilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    equilibria (fun j => r * q j) a = equilibria q a := by
  ext x
  rw [mem_eq, mem_eq, force_scale]
  simp [hr]

lemma hessian_scale_iff {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ)
    (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential (fun j => r * q j) a) x ↔
      HasNondegenerateHessianAt (potential q a) x := by
  rw [hessian_iff_inj _ _ hx, hessian_iff_inj _ _ hx]
  have hfun : force (fun j => r * q j) a = r • force q a :=
    funext (force_scale r q a)
  rw [hfun, (((force_contDiffAt q a hx 1).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

lemma bad_sources_null (t : ℝ) (ht : t ≠ 0) :
    volume {b : E | ∃ x ∈ equilibria (Fin.cons t q) (Fin.cons b a),
      ¬ HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) x} = 0 := by
  let q' := fun j => t⁻¹ * q j
  let T := sourceMap q' a
  let bad := {x ∈ domain q' a | ¬ Function.Injective (fderiv ℝ T x)}
  have hnull : volume (T '' bad) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ T x)
    · exact fun x hx =>
        ((source_smooth q' a hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (fun hk => hx.2 (LinearMap.ker_eq_bot.mp hk))
  refine measure_mono_null ?_ hnull
  rintro b ⟨x, hx, hdeg⟩
  have he : (fun j : Fin (m + 1) => t⁻¹ * (Fin.cons t q : Fin (m + 1) → ℝ) j) =
      Fin.cons 1 q' := by
    ext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [ht]
    · simp [q']
  have hx' : x ∈ equilibria (Fin.cons 1 q') (Fin.cons b a) := by
    rwa [← he, equilibria_scale _ (inv_ne_zero ht)]
  have hdeg' : ¬ HasNondegenerateHessianAt (potential (Fin.cons 1 q') (Fin.cons b a)) x := by
    simpa only [← he, hessian_scale_iff _ (inv_ne_zero ht) _ _ ((mem_eq _ _ _).mp hx).1] using hdeg
  obtain ⟨hd, hmap⟩ := (equilibrium_param q' a b x).mp hx'
  exact ⟨x, ⟨hd, fun hi => hdeg' ((regular_iff q' a hx').mpr hi)⟩, hmap⟩

end MovingSite

theorem exists_nonneutral_morse_sample {n : ℕ} (hn : 0 < n)
    (q₀ : Fin n → ℝ) (a₀ : Fin n → E) (ha₀ : Function.Injective a₀) (hq₀ : ∀ j, q₀ j ≠ 0)
    (T : Finset E) (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q₀ a₀) :
    ∃ (q₁ : Fin n → ℝ) (a' : Fin n → E) (S₀ : Finset E),
      Function.Injective a' ∧ (∀ j, q₁ j ≠ 0) ∧ (∑ j, q₁ j) ≠ 0 ∧
      (∀ x ∈ equilibria q₁ a', HasNondegenerateHessianAt (potential q₁ a') x) ∧
      (∀ x ∈ S₀, x ∈ equilibria q₁ a') ∧ T.card ≤ S₀.card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpers := sampleEventually (q₀, a₀) T hT
  have hq_open : ∀ᶠ p : Params (m + 1) in 𝓝 (q₀, a₀), ∀ j, p.1 j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    exact ((continuous_apply j).comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (hq₀ j))
  have ha_open : ∀ᶠ p : Params (m + 1) in 𝓝 (q₀, a₀), Function.Injective p.2 := by
    have hpair : ∀ᶠ p : Params (m + 1) in 𝓝 (q₀, a₀), ∀ i j : Fin (m + 1), i ≠ j → p.2 i ≠ p.2 j := by
      apply eventually_all.mpr; intro i
      apply eventually_all.mpr; intro j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have hc : Continuous (fun p : Params (m + 1) => (p.2 i, p.2 j)) :=
          ((continuous_apply i).comp continuous_snd).prodMk ((continuous_apply j).comp continuous_snd)
        have hne : (a₀ i, a₀ j) ∈ (Set.diagonal E)ᶜ := fun h => hij (ha₀ h)
        filter_upwards [hc.continuousAt.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
          with p hp _ hEq
        exact hp hEq
    filter_upwards [hpair] with p hp i j hij
    by_contra hne
    exact hp i j hne hij
  have hall := (hpers.and (hq_open.and ha_open))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall
  obtain ⟨P_q, hPq, P_a, hPa, hcombine⟩ := hall
  -- Choose q₁ near q₀ with ∑ j, q₁ j ≠ 0
  obtain ⟨ε, hε, hball_q⟩ := Metric.mem_nhds_iff.mp hPq
  let δq : ℝ := if (∑ j, q₀ j) = 0 then ε / 2 else 0
  let q₁ : Fin (m + 1) → ℝ := Function.update q₀ 0 (q₀ 0 + δq)
  have hq₁_mem : P_q q₁ := by
    apply hball_q
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [q₁, Function.update_self, Real.dist_eq, add_sub_cancel_left]
      by_cases hsum : (∑ i, q₀ i) = 0
      · simp [δq, hsum, abs_of_pos (half_pos hε)]; linarith
      · simp [δq, hsum, hε]
    · simp [q₁, Function.update_of_ne hj, hε]
  have hsum_ne : (∑ j, q₁ j) ≠ 0 := by
    have hsum_eq : ∑ j, q₁ j = (∑ j, q₀ j) + δq := by
      rw [← Finset.add_sum_erase Finset.univ q₁ (Finset.mem_univ (0 : Fin (m + 1))),
          ← Finset.add_sum_erase Finset.univ q₀ (Finset.mem_univ (0 : Fin (m + 1)))]
      have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), q₁ j =
          ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), q₀ j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hrest, show q₁ 0 = q₀ 0 + δq from Function.update_self 0 _ q₀]
      ring
    rw [hsum_eq]
    by_cases hsum : (∑ j, q₀ j) = 0
    · simp [δq, hsum]; linarith
    · simp [δq, hsum]
  -- Now move a 0 inside an open ball around a₀ 0, keeping a ∘ Fin.succ fixed
  let a_rest : Fin m → E := fun j => a₀ j.succ
  let q_rest : Fin m → ℝ := fun j => q₁ j.succ
  have hcons_cont : Continuous (fun b : E => Fin.cons (α := fun _ => E) b a_rest) := by
    rw [continuous_pi_iff]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_id
    · exact continuous_const
  have hcons_at : Fin.cons (α := fun _ => E) (a₀ 0) a_rest = a₀ := by
    ext j
    refine Fin.cases rfl (fun i => rfl) j
  have hb_nhds : {b : E | P_a (Fin.cons (α := fun _ => E) b a_rest)} ∈ 𝓝 (a₀ 0) :=
    hcons_cont.continuousAt.preimage_mem_nhds (by rwa [hcons_at])
  obtain ⟨ρ, hρ, hball_b⟩ := Metric.mem_nhds_iff.mp hb_nhds
  have hq₁_valid : ∀ j, q₁ j ≠ 0 := (hcombine hq₁_mem (mem_of_mem_nhds hPa)).2.1
  have hbad_null := bad_sources_null q_rest a_rest (q₁ 0) (hq₁_valid 0)
  have hball_pos : 0 < volume (Metric.ball (a₀ 0) ρ) :=
    Measure.measure_pos_of_mem_nhds volume (Metric.ball_mem_nhds _ hρ)
  have hdiff_ne : (Metric.ball (a₀ 0) ρ \
      {b : E | ∃ x ∈ equilibria (Fin.cons (q₁ 0) q_rest) (Fin.cons b a_rest),
        ¬ HasNondegenerateHessianAt (potential (Fin.cons (q₁ 0) q_rest) (Fin.cons b a_rest)) x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hball_pos.not_ge (hbad_null ▸ measure_mono hemp)
  obtain ⟨b, hb_ball, hb_good⟩ := hdiff_ne
  have hq₁_cons : Fin.cons (q₁ 0) q_rest = q₁ := by
    ext j
    refine Fin.cases rfl (fun i => rfl) j
  have hres := hcombine hq₁_mem (hball_b hb_ball)
  obtain ⟨⟨S₀, hS₀, hcard⟩, hq₁_nz, ha'_inj⟩ := hres
  refine ⟨q₁, Fin.cons b a_rest, S₀, ha'_inj, hq₁_nz, hsum_ne, ?_,
    fun x hx => (hS₀ x hx).1, hcard⟩
  intro x hx
  by_contra hdeg
  exact hb_good ⟨x, hq₁_cons.symm ▸ hx, hq₁_cons.symm ▸ hdeg⟩

/-! ### Section 3: Stages 2 & 3 — Index-2 Classification, Sign Flip, and 7-Direction Pigeonhole -/

def HasIndexTwo (H : E →L[ℝ] E) : Prop :=
  ∃ (b : OrthonormalBasis (Fin 3) ℝ E) (μ : Fin 3 → ℝ),
    (∀ i, H (b i) = μ i • b i) ∧ 0 < μ 0 ∧ μ 1 < 0 ∧ μ 2 < 0 ∧ μ 0 + μ 1 + μ 2 = 0

lemma trace_eq_onb (H : E →L[ℝ] E) (b : OrthonormalBasis (Fin 3) ℝ E) :
    ∑ i : Fin 3, ⟪H (b i), b i⟫_ℝ =
      ∑ j : Fin 3, ⟪H (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsingle : ∀ j : Fin 3, e j = EuclideanSpace.single j 1 := by
    intro j; ext k; simp [e, EuclideanSpace.basisFun_apply]
  have h1 : ∀ i : Fin 3, ⟪H (b i), b i⟫_ℝ =
      ∑ j : Fin 3, ∑ k : Fin 3, ⟪e j, b i⟫_ℝ * ⟪e k, b i⟫_ℝ * ⟪H (e j), e k⟫_ℝ := by
    intro i
    have hbi : b i = ∑ j : Fin 3, ⟪e j, b i⟫_ℝ • e j := (e.sum_repr' (b i)).symm
    conv_lhs => rw [hbi]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans ∑ j : Fin 3, ∑ k : Fin 3, (∑ i : Fin 3, ⟪e j, b i⟫_ℝ * ⟪e k, b i⟫_ℝ) * ⟪H (e j), e k⟫_ℝ
  · apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_mul]
  · apply Finset.sum_congr rfl; intro j _
    have hparse : ∀ k : Fin 3, ∑ i : Fin 3, ⟪e j, b i⟫_ℝ * ⟪e k, b i⟫_ℝ = ⟪e j, e k⟫_ℝ := by
      intro k
      have h := b.sum_inner_mul_inner (e j) (e k)
      simpa only [real_inner_comm (b _)] using h
    simp_rw [hparse]
    rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, one_mul, hsingle]
    · intro k _ hkj
      rw [e.orthonormal.2 hkj.symm, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj

lemma indexTwo_or_neg {H : E →L[ℝ] E} (hsym : H.toLinearMap.IsSymmetric)
    (htr : ∑ i : Fin 3, ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ = 0)
    (hinj : Function.Injective H) :
    HasIndexTwo H ∨ HasIndexTwo (-H) := by
  have hfin : Module.finrank ℝ E = 3 := by simp [E]
  let b := hsym.eigenvectorBasis hfin
  let μ := hsym.eigenvalues hfin
  have heig : ∀ i, H (b i) = μ i • b i := fun i =>
    (hsym.hasEigenvector_eigenvectorBasis hfin i).apply_eq_smul
  have hanti : Antitone μ := hsym.eigenvalues_antitone hfin
  have hnz : ∀ i, μ i ≠ 0 := by
    intro i hi
    have h0 : H (b i) = 0 := by rw [heig i, hi, zero_smul]
    have hbi0 : b i = 0 := hinj (h0.trans (map_zero H).symm)
    exact b.orthonormal.ne_zero i hbi0
  have hsum : μ 0 + μ 1 + μ 2 = 0 := by
    have h := trace_eq_onb H b
    rw [htr] at h
    have hval : ∀ i, ⟪H (b i), b i⟫_ℝ = μ i := by
      intro i
      rw [heig i, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simp
    simp_rw [hval] at h
    simpa [Fin.sum_univ_three] using h
  have h01 : μ 1 ≤ μ 0 := hanti (by decide)
  have h12 : μ 2 ≤ μ 1 := hanti (by decide)
  rcases lt_or_gt_of_ne (hnz 1) with h1neg | h1pos
  · left
    refine ⟨b, μ, heig, ?_, h1neg, by linarith, hsum⟩
    linarith
  · right
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let b' := b.reindex σ
    let μ' : Fin 3 → ℝ := fun i => -μ (σ.symm i)
    refine ⟨b', μ', ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [b', μ', OrthonormalBasis.reindex_apply, ContinuousLinearMap.neg_apply, heig,
        neg_smul]
    · simp only [μ', σ, Equiv.symm_swap, Equiv.swap_apply_left]
      linarith
    · simp only [μ', σ, Equiv.symm_swap]
      have : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      rw [this]
      linarith
    · simp only [μ', σ, Equiv.symm_swap, Equiv.swap_apply_right]
      linarith
    · simp only [μ', σ, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      rw [this]
      linarith

noncomputable def sevenDirs : Fin 7 → E
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 2 1
  | 3 => (Real.sqrt 3)⁻¹ • !₂[1, 1, 1]
  | 4 => (Real.sqrt 3)⁻¹ • !₂[1, 1, -1]
  | 5 => (Real.sqrt 3)⁻¹ • !₂[1, -1, 1]
  | 6 => (Real.sqrt 3)⁻¹ • !₂[1, -1, -1]

lemma sevenDirs_norm (k : Fin 7) : ‖sevenDirs k‖ = 1 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k
  · simp [sevenDirs]
  · simp [sevenDirs]
  · simp [sevenDirs]
  · change ‖(Real.sqrt 3)⁻¹ • !₂[(1 : ℝ), 1, 1]‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hn : ‖(!₂[(1 : ℝ), 1, 1] : E)‖ = Real.sqrt 3 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]; norm_num
    rw [hn, inv_mul_cancel₀ hs3.ne']
  · change ‖(Real.sqrt 3)⁻¹ • !₂[(1 : ℝ), 1, -1]‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hn : ‖(!₂[(1 : ℝ), 1, -1] : E)‖ = Real.sqrt 3 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]; norm_num
    rw [hn, inv_mul_cancel₀ hs3.ne']
  · change ‖(Real.sqrt 3)⁻¹ • !₂[(1 : ℝ), -1, 1]‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hn : ‖(!₂[(1 : ℝ), -1, 1] : E)‖ = Real.sqrt 3 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]; norm_num
    rw [hn, inv_mul_cancel₀ hs3.ne']
  · change ‖(Real.sqrt 3)⁻¹ • !₂[(1 : ℝ), -1, -1]‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hn : ‖(!₂[(1 : ℝ), -1, -1] : E)‖ = Real.sqrt 3 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]; norm_num
    rw [hn, inv_mul_cancel₀ hs3.ne']

lemma sevenDirs_cover {v : E} (hv : ‖v‖ = 1) :
    ∃ k : Fin 7, (1 / 2 : ℝ) < (⟪sevenDirs k, v⟫_ℝ) ^ 2 := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_three] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  by_cases h0 : (1 / 2 : ℝ) < v 0 ^ 2
  · exact ⟨0, by simpa [sevenDirs, EuclideanSpace.inner_single_left] using h0⟩
  by_cases h1 : (1 / 2 : ℝ) < v 1 ^ 2
  · exact ⟨1, by simpa [sevenDirs, EuclideanSpace.inner_single_left] using h1⟩
  by_cases h2 : (1 / 2 : ℝ) < v 2 ^ 2
  · exact ⟨2, by simpa [sevenDirs, EuclideanSpace.inner_single_left] using h2⟩
  push Not at h0 h1 h2
  have habs_sum : (|v 0| + |v 1| + |v 2|) ^ 2 ≥ 2 := by
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : ∀ t : ℝ, t ^ 2 ≤ 1 / 2 → Real.sqrt 2 * t ^ 2 ≤ |t| := by
      intro t ht
      have ha : |t| ^ 2 ≤ 1 / 2 := by simpa [sq_abs] using ht
      have h1 : |t| ≤ (Real.sqrt 2)⁻¹ := by
        have hsq' : |t| ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
          rw [inv_pow, hr2]; linarith
        nlinarith [abs_nonneg t, inv_pos.mpr hpos2]
      have h2 : Real.sqrt 2 * |t| ≤ 1 := by
        calc Real.sqrt 2 * |t| ≤ Real.sqrt 2 * (Real.sqrt 2)⁻¹ :=
              mul_le_mul_of_nonneg_left h1 hpos2.le
          _ = 1 := mul_inv_cancel₀ hpos2.ne'
      have h3 : Real.sqrt 2 * |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
      simpa [sq_abs] using h3
    have hsum_ge : Real.sqrt 2 ≤ |v 0| + |v 1| + |v 2| := by
      have := add_le_add (add_le_add (hle (v 0) h0) (hle (v 1) h1)) (hle (v 2) h2)
      nlinarith
    nlinarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinner_d : ∀ (s1 s2 : ℝ) (u : E),
      ⟪(Real.sqrt 3)⁻¹ • !₂[1, s1, s2], u⟫_ℝ = (Real.sqrt 3)⁻¹ * (u 0 + s1 * u 1 + s2 * u 2) := by
    intro s1 s2 u
    rw [inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [star_trivial, conj_trivial]
    ring
  have hchoose : ∃ k : Fin 7, (⟪sevenDirs k, v⟫_ℝ) ^ 2 = (|v 0| + |v 1| + |v 2|) ^ 2 / 3 := by
    rcases le_total 0 (v 0) with hv0 | hv0 <;>
    rcases le_total 0 (v 1) with hv1 | hv1 <;>
    rcases le_total 0 (v 2) with hv2 | hv2
    · refine ⟨3, ?_⟩
      rw [sevenDirs, hinner_d, mul_pow, inv_pow, hsq3, abs_of_nonneg hv0, abs_of_nonneg hv1, abs_of_nonneg hv2]; ring
    · refine ⟨4, ?_⟩
      rw [sevenDirs, hinner_d, mul_pow, inv_pow, hsq3, abs_of_nonneg hv0, abs_of_nonneg hv1, abs_of_nonpos hv2]; ring
    · refine ⟨5, ?_⟩
      rw [sevenDirs, hinner_d, mul_pow, inv_pow, hsq3, abs_of_nonneg hv0, abs_of_nonpos hv1, abs_of_nonneg hv2]; ring
    · refine ⟨6, ?_⟩
      rw [sevenDirs, hinner_d, mul_pow, inv_pow, hsq3, abs_of_nonneg hv0, abs_of_nonpos hv1, abs_of_nonpos hv2]; ring
    · refine ⟨6, ?_⟩
      rw [sevenDirs, hinner_d, mul_pow, inv_pow, hsq3, abs_of_nonpos hv0, abs_of_nonneg hv1, abs_of_nonneg hv2]; ring
    · refine ⟨5, ?_⟩
      rw [sevenDirs, hinner_d, mul_pow, inv_pow, hsq3, abs_of_nonpos hv0, abs_of_nonneg hv1, abs_of_nonpos hv2]; ring
    · refine ⟨4, ?_⟩
      rw [sevenDirs, hinner_d, mul_pow, inv_pow, hsq3, abs_of_nonpos hv0, abs_of_nonpos hv1, abs_of_nonneg hv2]; ring
    · refine ⟨3, ?_⟩
      rw [sevenDirs, hinner_d, mul_pow, inv_pow, hsq3, abs_of_nonpos hv0, abs_of_nonpos hv1, abs_of_nonpos hv2]; ring
  obtain ⟨k, hk⟩ := hchoose
  exact ⟨k, by rw [hk]; linarith⟩

lemma pos_quad_of_indexTwo {H : E →L[ℝ] E} {b : OrthonormalBasis (Fin 3) ℝ E} {μ : Fin 3 → ℝ}
    (heig : ∀ i, H (b i) = μ i • b i) (h0 : 0 < μ 0) (h1 : μ 1 < 0) (h2 : μ 2 < 0)
    (htr : μ 0 + μ 1 + μ 2 = 0) {e : E} (he : ‖e‖ = 1) (hproj : (1 / 2 : ℝ) < (⟪e, b 0⟫_ℝ) ^ 2) :
    0 < ⟪H e, e⟫_ℝ := by
  have hexp : e = ∑ i : Fin 3, ⟪b i, e⟫_ℝ • b i := (b.sum_repr' e).symm
  have hnorm : ⟪b 0, e⟫_ℝ ^ 2 + ⟪b 1, e⟫_ℝ ^ 2 + ⟪b 2, e⟫_ℝ ^ 2 = 1 := by
    have := b.sum_sq_inner_right e
    rw [he, one_pow, Fin.sum_univ_three] at this
    simpa only [real_inner_comm] using this
  have hquad : ⟪H e, e⟫_ℝ =
      μ 0 * ⟪b 0, e⟫_ℝ ^ 2 + μ 1 * ⟪b 1, e⟫_ℝ ^ 2 + μ 2 * ⟪b 2, e⟫_ℝ ^ 2 := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, heig, smul_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, conj_trivial, Finset.mul_sum]
    have hdiag : ∀ i : Fin 3,
        ∑ j : Fin 3, ⟪b j, e⟫_ℝ * (⟪b i, e⟫_ℝ * μ i * ⟪b i, b j⟫_ℝ) = μ i * ⟪b i, e⟫_ℝ ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
      · intro j _ hji; rw [b.orthonormal.2 hji.symm]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Finset.sum_comm]
    simp_rw [hdiag, Fin.sum_univ_three]
  rw [hquad]
  have hc0 : (1 / 2 : ℝ) < ⟪b 0, e⟫_ℝ ^ 2 := by rwa [real_inner_comm]
  have hc1 : ⟪b 1, e⟫_ℝ ^ 2 < ⟪b 0, e⟫_ℝ ^ 2 := by nlinarith
  have hc2 : ⟪b 2, e⟫_ℝ ^ 2 < ⟪b 0, e⟫_ℝ ^ 2 := by nlinarith
  have hμ0 : μ 0 = -μ 1 + -μ 2 := by linarith
  rw [hμ0]
  nlinarith

theorem pigeonhole_direction {n : ℕ} (q₁ : Fin n → ℝ) (a' : Fin n → E)
    (hmorse : ∀ x ∈ equilibria q₁ a', HasNondegenerateHessianAt (potential q₁ a') x)
    (S₀ : Finset E) (hS₀ : ∀ x ∈ S₀, x ∈ equilibria q₁ a') :
    ∃ (q' : Fin n → ℝ) (e₀ : E) (S : Finset E),
      (q' = q₁ ∨ q' = -q₁) ∧ ‖e₀‖ = 1 ∧ S ⊆ S₀ ∧ S₀.card ≤ 14 * S.card ∧
      ∀ x ∈ S, HasIndexTwo (hessOp q' a' x) ∧ 0 < ⟪hessOp q' a' x e₀, e₀⟫_ℝ := by
  classical
  let Apos := S₀.filter (fun x => HasIndexTwo (hessOp q₁ a' x))
  let Aneg := S₀.filter (fun x => HasIndexTwo (hessOp (-q₁) a' x))
  have hcov : S₀ ⊆ Apos ∪ Aneg := by
    intro x hx
    have heq := hS₀ x hx
    have haway := ((mem_eq q₁ a' x).mp heq).1
    have hinj := (hessian_iff_inj q₁ a' haway).mp (hmorse x heq)
    have hHinj : Function.Injective (hessOp q₁ a' x) := by
      intro u v huv
      apply hinj
      simpa [hessOp] using huv
    rcases indexTwo_or_neg (hessOp_symm q₁ a' haway) (hessOp_trace q₁ a' haway) hHinj with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · rw [← hessOp_neg_q q₁ a' haway] at h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  have hhalf : ∃ (q' : Fin n → ℝ) (S₁ : Finset E),
      (q' = q₁ ∨ q' = -q₁) ∧ S₁ ⊆ S₀ ∧ S₀.card ≤ 2 * S₁.card ∧
      ∀ x ∈ S₁, HasIndexTwo (hessOp q' a' x) := by
    have hle : S₀.card ≤ Apos.card + Aneg.card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le Apos Aneg)
    by_cases hcmp : Aneg.card ≤ Apos.card
    · exact ⟨q₁, Apos, Or.inl rfl, Finset.filter_subset _ _, by omega,
        fun x hx => (Finset.mem_filter.mp hx).2⟩
    · exact ⟨-q₁, Aneg, Or.inr rfl, Finset.filter_subset _ _, by omega,
        fun x hx => (Finset.mem_filter.mp hx).2⟩
  obtain ⟨q', S₁, hq', hS₁sub, hS₁card, hS₁idx⟩ := hhalf
  let bucket : Fin 7 → Finset E := fun k =>
    S₁.filter (fun x => 0 < ⟪hessOp q' a' x (sevenDirs k), sevenDirs k⟫_ℝ)
  have hcov7 : S₁ ⊆ Finset.univ.biUnion bucket := by
    intro x hx
    obtain ⟨b, μ, heig, h0, h1, h2, htr⟩ := hS₁idx x hx
    obtain ⟨k, hk⟩ := sevenDirs_cover (b.orthonormal.1 0)
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    exact pos_quad_of_indexTwo heig h0 h1 h2 htr (sevenDirs_norm k) hk
  have hsum7 : S₁.card ≤ ∑ k : Fin 7, (bucket k).card :=
    (Finset.card_le_card hcov7).trans Finset.card_biUnion_le
  have hex7 : ∃ k : Fin 7, S₁.card ≤ 7 * (bucket k).card := by
    by_contra! hlt
    have hlt' : ∑ k : Fin 7, 7 * (bucket k).card < ∑ _k : Fin 7, S₁.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hlt k)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hlt'
    omega
  obtain ⟨k, hk⟩ := hex7
  refine ⟨q', sevenDirs k, bucket k, hq', sevenDirs_norm k,
    (Finset.filter_subset _ _).trans hS₁sub, by omega, ?_⟩
  intro x hx
  exact ⟨hS₁idx x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

/-! ### Section 5: Stage 5 — Local Vertical Sheet Maximum -/

lemma sylvester_neg_def {H : E →L[ℝ] E} (hidx : HasIndexTwo H) {e v : E}
    (he : 0 < ⟪H e, e⟫_ℝ) (hv : v ≠ 0) (horth : ⟪H e, v⟫_ℝ = 0) :
    ⟪H v, v⟫_ℝ < 0 := by
  obtain ⟨b, μ, heig, h0, h1, h2, _⟩ := hidx
  have hquad : ∀ u w : E, ⟪H u, w⟫_ℝ =
      μ 0 * ⟪b 0, u⟫_ℝ * ⟪b 0, w⟫_ℝ +
      μ 1 * ⟪b 1, u⟫_ℝ * ⟪b 1, w⟫_ℝ +
      μ 2 * ⟪b 2, u⟫_ℝ * ⟪b 2, w⟫_ℝ := by
    intro u w
    have hu : u = ∑ i : Fin 3, ⟪b i, u⟫_ℝ • b i := (b.sum_repr' u).symm
    have hw : w = ∑ j : Fin 3, ⟪b j, w⟫_ℝ • b j := (b.sum_repr' w).symm
    conv_lhs => rw [hu, hw]
    simp only [map_sum, map_smul, heig, smul_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, conj_trivial, Finset.mul_sum]
    have hdiag : ∀ i : Fin 3,
        ∑ j : Fin 3, ⟪b j, w⟫_ℝ * (⟪b i, u⟫_ℝ * μ i * ⟪b i, b j⟫_ℝ) =
          μ i * ⟪b i, u⟫_ℝ * ⟪b i, w⟫_ℝ := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
      · intro j _ hji; rw [b.orthonormal.2 hji.symm]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Finset.sum_comm]
    simp_rw [hdiag, Fin.sum_univ_three]
  rw [hquad] at he horth ⊢
  set α0 := ⟪b 0, e⟫_ℝ
  set α1 := ⟪b 1, e⟫_ℝ
  set α2 := ⟪b 2, e⟫_ℝ
  set β0 := ⟪b 0, v⟫_ℝ
  set β1 := ⟪b 1, v⟫_ℝ
  set β2 := ⟪b 2, v⟫_ℝ
  have hpos_neg : 0 < (-μ 1) * β1 ^ 2 + (-μ 2) * β2 ^ 2 := by
    by_contra hle
    push Not at hle
    have h1nn : 0 ≤ (-μ 1) * β1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg β1)
    have h2nn : 0 ≤ (-μ 2) * β2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg β2)
    have hβ1_sq : (-μ 1) * β1 ^ 2 = 0 := by linarith
    have hβ2_sq : (-μ 2) * β2 ^ 2 = 0 := by linarith
    have hβ1 : β1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hβ1_sq).resolve_left (by linarith))
    have hβ2 : β2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hβ2_sq).resolve_left (by linarith))
    have hα0_ne : α0 ≠ 0 := by
      intro ha0
      have ha1 : μ 1 * α1 * α1 ≤ 0 := by
        have : μ 1 * α1 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1.le (sq_nonneg α1)
        linarith
      have ha2 : μ 2 * α2 * α2 ≤ 0 := by
        have : μ 2 * α2 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2.le (sq_nonneg α2)
        linarith
      rw [ha0] at he
      linarith
    have hβ0 : β0 = 0 := by
      have : μ 0 * α0 * β0 = 0 := by
        rw [hβ1, hβ2] at horth
        linarith
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · linarith
        · exact absurd h' hα0_ne
      · exact h
    apply hv
    have hv_eq := (b.sum_repr' v).symm
    rw [Fin.sum_univ_three] at hv_eq
    change v = β0 • b 0 + β1 • b 1 + β2 • b 2 at hv_eq
    rw [hv_eq, hβ0, hβ1, hβ2]
    simp
  have hcs : (μ 0 * α0 * β0) ^ 2 ≤
      ((-μ 1) * α1 ^ 2 + (-μ 2) * α2 ^ 2) * ((-μ 1) * β1 ^ 2 + (-μ 2) * β2 ^ 2) := by
    have heq : μ 0 * α0 * β0 = (-μ 1) * α1 * β1 + (-μ 2) * α2 * β2 := by linarith
    rw [heq]
    have hdiff : ((-μ 1) * α1 ^ 2 + (-μ 2) * α2 ^ 2) * ((-μ 1) * β1 ^ 2 + (-μ 2) * β2 ^ 2) -
        ((-μ 1) * α1 * β1 + (-μ 2) * α2 * β2) ^ 2 =
        (-μ 1) * (-μ 2) * (α1 * β2 - α2 * β1) ^ 2 := by ring
    have hnn : 0 ≤ (-μ 1) * (-μ 2) * (α1 * β2 - α2 * β1) ^ 2 := by
      have : 0 ≤ (-μ 1) * (-μ 2) := by nlinarith
      exact mul_nonneg this (sq_nonneg _)
    linarith
  have hstrict : ((-μ 1) * α1 ^ 2 + (-μ 2) * α2 ^ 2) < μ 0 * α0 ^ 2 := by nlinarith
  have hlt : (μ 0 * α0 * β0) ^ 2 < (μ 0 * α0 ^ 2) * ((-μ 1) * β1 ^ 2 + (-μ 2) * β2 ^ 2) :=
    lt_of_le_of_lt hcs (mul_lt_mul_of_pos_right hstrict hpos_neg)
  have hα0_sq : 0 < μ 0 * α0 ^ 2 := by nlinarith
  have hfin : μ 0 * β0 ^ 2 < (-μ 1) * β1 ^ 2 + (-μ 2) * β2 ^ 2 := by
    have h1' : (μ 0 * α0 ^ 2) * (μ 0 * β0 ^ 2) <
        (μ 0 * α0 ^ 2) * ((-μ 1) * β1 ^ 2 + (-μ 2) * β2 ^ 2) := by
      calc (μ 0 * α0 ^ 2) * (μ 0 * β0 ^ 2) = (μ 0 * α0 * β0) ^ 2 := by ring
        _ < _ := hlt
    exact lt_of_mul_lt_mul_left h1' hα0_sq.le
  nlinarith

lemma clm_smul_id_isInvertible {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  let R : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  refine ⟨ContinuousLinearEquiv.equivOfInverse L R ?_ ?_, rfl⟩
  · intro t; simp [L, R, hc]
  · intro t; simp [L, R, hc]

theorem exists_sheet_max {n : ℕ} (q' : Fin n → ℝ) (a' : Fin n → E)
    {x e : E} (hx : x ∈ equilibria q' a') (he_norm : ‖e‖ = 1)
    (hidx : HasIndexTwo (hessOp q' a' x)) (hpos : 0 < ⟪hessOp q' a' x e, e⟫_ℝ) :
    ∃ (r : ℝ) (g : E → ℝ), 0 < r ∧ g 0 = 0 ∧
      ContinuousOn g (Metric.ball (0 : E) r ∩ {y : E | ⟪e, y⟫_ℝ = 0}) ∧
      ∀ y : E, ‖y‖ < r → ⟪e, y⟫_ℝ = 0 →
        x + y + g y • e ∉ Set.range a' ∧
        deriv (fun s : ℝ => potential q' a' (x + y + s • e)) (g y) = 0 ∧
        (y ≠ 0 → potential q' a' (x + y + g y • e) < potential q' a' x) := by
  have haway : ∀ j, x ≠ a' j := ((mem_eq q' a' x).mp hx).1
  have hforce0 : force q' a' x = 0 := ((mem_eq q' a' x).mp hx).2
  let F : E × ℝ → ℝ := fun p => -⟪force q' a' (x + p.1 + p.2 • e), e⟫_ℝ
  have hF_smooth : ContDiffAt ℝ 2 F (0, 0) := by
    have hpos_pt : x + (0 : E) + (0 : ℝ) • e = x := by simp
    have hmap : ContDiffAt ℝ 2 (fun p : E × ℝ => x + p.1 + p.2 • e) (0, 0) := by fun_prop
    have hf : ContDiffAt ℝ 2 (fun p : E × ℝ => force q' a' (x + p.1 + p.2 • e)) (0, 0) :=
      (force_contDiffAt q' a' (by simpa [hpos_pt] using haway) 2).comp (0, 0) hmap
    exact (hf.inner ℝ contDiffAt_const).neg
  have hF0 : F (0, 0) = 0 := by simp [F, hforce0]
  have hF_deriv_s : HasFDerivAt (fun s : ℝ => F (0, s))
      (⟪hessOp q' a' x e, e⟫_ℝ • ContinuousLinearMap.id ℝ ℝ) 0 := by
    have h1 : HasFDerivAt (force q' a') (fderiv ℝ (force q' a') x) (x + (0 : E) + (0 : ℝ) • e) := by
      simpa using ((force_contDiffAt q' a' haway 1).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun s : ℝ => x + (0 : E) + s • e)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight e) 0 := by
      have := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e
      simpa using this.const_add (x + 0)
    have h3 := (((innerSL ℝ (E := E)).flip e).hasFDerivAt.comp (0 : ℝ)
      (h1.comp (0 : ℝ) h2)).neg
    refine h3.congr_fderiv ?_
    ext s
    simp only [hessOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_smul, inner_neg_left]
    rw [ContinuousLinearMap.flip_apply, innerSL_apply_apply]
    ring
  have hF_inr : fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      ⟪hessOp q' a' x e, e⟫_ℝ • ContinuousLinearMap.id ℝ ℝ := by
    have hcomp := (hF_smooth.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℝ)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : E) (0 : ℝ))
    exact hcomp.unique hF_deriv_s
  have hinv_s : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [hF_inr]
    exact clm_smul_id_isInvertible hpos.ne'
  obtain ⟨g, hg0, hg_smooth, hg_ev⟩ :
      ∃ g : E → ℝ, g 0 = 0 ∧ ContDiffAt ℝ 2 g 0 ∧ ∀ᶠ y in 𝓝 (0 : E), F (y, g y) = 0 := by
    refine ⟨hF_smooth.implicitFunction (by norm_num) hinv_s,
      hF_smooth.implicitFunction_apply_self (by norm_num) hinv_s,
      hF_smooth.contDiffAt_implicitFunction (by norm_num) hinv_s, ?_⟩
    filter_upwards [hF_smooth.eventually_apply_implicitFunction (by norm_num) hinv_s] with y hy
    exact hy.trans hF0
  let γ : E → E := fun y => x + y + g y • e
  have hγ0 : γ 0 = x := by simp [γ, hg0]
  have hγ_smooth : ContDiffAt ℝ 2 γ 0 := by
    have h1 : ContDiffAt ℝ 2 (fun y : E => x + y) 0 := contDiffAt_const.add contDiffAt_id
    exact h1.add (hg_smooth.smul contDiffAt_const)
  have hγ_away : ∀ᶠ y in 𝓝 (0 : E), ∀ j, γ y ≠ a' j := by
    apply eventually_all.mpr
    intro j
    exact hγ_smooth.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (by simpa [hγ0] using haway j))
  let φ : E → ℝ := fun y => potential q' a' (γ y)
  have hφ0 : φ 0 = potential q' a' x := by simp [φ, hγ0]
  have hφ_smooth : ContDiffAt ℝ 2 φ 0 :=
    (potential_contDiffAt q' a' (by simpa [hγ0] using haway) 2).comp 0 hγ_smooth
  let dg : E →L[ℝ] ℝ := fderiv ℝ g 0
  let dγ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + dg.smulRight e
  have hdγ : HasFDerivAt γ dγ 0 := by
    have h1 : HasFDerivAt (fun y : E => x + y) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (0 : E)).const_add x
    have h2 : HasFDerivAt (fun y : E => g y • e) (dg.smulRight e) 0 :=
      ((hg_smooth.differentiableAt (by norm_num)).hasFDerivAt).smul_const e
    exact h1.add h2
  have horth : ∀ y : E, ⟪hessOp q' a' x e, dγ y⟫_ℝ = 0 := by
    have hF_comp : HasFDerivAt (fun y : E => F (y, g y))
        ((innerSL ℝ (hessOp q' a' x e)).comp dγ) 0 := by
      have h1 := ((force_contDiffAt q' a' (by simpa [hγ0] using haway) 1).differentiableAt
        one_ne_zero).hasFDerivAt.comp 0 hdγ
      have h2 := (((innerSL ℝ (E := E)).flip e).hasFDerivAt.comp 0 h1).neg
      refine h2.congr_fderiv ?_
      ext y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.flip_apply, innerSL_apply_apply, hγ0]
      have hsym := hessOp_symm q' a' haway (dγ y) e
      simpa [hessOp, ContinuousLinearMap.coe_coe, inner_neg_left, real_inner_comm] using hsym
    have hzero : HasFDerivAt (fun y : E => F (y, g y)) 0 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : E)).congr_of_eventuallyEq hg_ev
    have heq := hF_comp.unique hzero
    intro y
    have := congrArg (fun L : E →L[ℝ] ℝ => L y) heq
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using this
  have hfderiv_φ_ev : fderiv ℝ φ =ᶠ[𝓝 (0 : E)]
      fun y => (innerSL ℝ (-force q' a' (γ y))).comp (fderiv ℝ γ y) := by
    filter_upwards [hγ_away, hγ_smooth.eventually (by norm_num)] with y hy_away hy_cd
    have h1 : HasFDerivAt (potential q' a') (innerSL ℝ (-force q' a' (γ y))) (γ y) := by
      rw [← deriv_force q' a' hy_away]
      exact ((potential_contDiffAt q' a' hy_away 1).differentiableAt one_ne_zero).hasFDerivAt
    exact (h1.comp y (hy_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hfderiv_φ0 : fderiv ℝ φ 0 = 0 := by
    rw [hfderiv_φ_ev.eq_of_nhds, hγ0, hforce0]
    simp
  have hD2φ_apply : ∀ u w : E,
      fderiv ℝ (fderiv ℝ φ) 0 u w = ⟪hessOp q' a' x (dγ u), dγ w⟫_ℝ := by
    intro u w
    have hcomp_deriv : HasFDerivAt (fun y : E => fderiv ℝ φ y w)
        ((innerSL ℝ (E := E) (dγ w)).comp ((hessOp q' a' x).comp dγ)) 0 := by
      have hev_w : (fun y : E => fderiv ℝ φ y w) =ᶠ[𝓝 (0 : E)]
          fun y => ⟪-force q' a' (γ y), fderiv ℝ γ y w⟫_ℝ := by
        filter_upwards [hfderiv_φ_ev] with y hy
        simp [hy, innerSL_apply_apply]
      have h1 : HasFDerivAt (fun y : E => -force q' a' (γ y)) ((hessOp q' a' x).comp dγ) 0 := by
        have hf := ((force_contDiffAt q' a' (by simpa [hγ0] using haway) 1).differentiableAt
          one_ne_zero).hasFDerivAt.comp 0 hdγ
        refine hf.neg.congr_fderiv ?_
        ext v
        simp [hessOp, hγ0]
      have h2 : DifferentiableAt ℝ (fun y : E => fderiv ℝ γ y w) 0 := by
        have hfd_γ := (hγ_smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        exact (ContinuousLinearMap.apply ℝ E w).differentiableAt.comp 0 hfd_γ
      have hinner := h1.inner ℝ h2.hasFDerivAt
      have hneg0 : -force q' a' (γ 0) = 0 := by simp [hγ0, hforce0]
      refine (hinner.congr_of_eventuallyEq hev_w).congr_fderiv ?_
      ext v
      simp [hneg0, hdγ.fderiv, real_inner_comm]
    have hdirect : HasFDerivAt (fun y : E => fderiv ℝ φ y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) 0)) 0 := by
      have h1 := ((hφ_smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt
      exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp 0 h1
    have heq := hdirect.unique hcomp_deriv
    have := congrArg (fun L : E →L[ℝ] ℝ => L u) heq
    simpa [real_inner_comm] using this
  -- Strictly negative quadratic form on {y | ⟪e, y⟫ = 0}
  have hneg_on_orth : ∀ y : E, ⟪e, y⟫_ℝ = 0 → y ≠ 0 →
      fderiv ℝ (fderiv ℝ φ) 0 y y < 0 := by
    intro y hy_orth hy_ne
    rw [hD2φ_apply y y]
    have hdγ_ne : dγ y ≠ 0 := by
      intro h0
      have hinner_e : ⟪e, dγ y⟫_ℝ = 0 := by rw [h0, inner_zero_right]
      have hdgy : dg y = 0 := by
        simp only [dγ, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, inner_add_right, hy_orth, zero_add,
          inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one] at hinner_e
        exact hinner_e
      apply hy_ne
      simpa [dγ, hdgy] using h0
    exact sylvester_neg_def hidx hpos hdγ_ne (horth y)
  -- Obtain uniform negative constant c > 0 on the unit circle in e^⊥
  have hex_c : ∃ c : ℝ, 0 < c ∧ ∀ y : E, ⟪e, y⟫_ℝ = 0 →
      fderiv ℝ (fderiv ℝ φ) 0 y y ≤ -c * ‖y‖ ^ 2 := by
    let K : Set E := Metric.sphere (0 : E) 1 ∩ {y : E | ⟪e, y⟫_ℝ = 0}
    by_cases hK : K.Nonempty
    · have hK_comp : IsCompact K :=
        (isCompact_sphere (0 : E) 1).inter_right
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      have hcont_q : Continuous (fun y : E => fderiv ℝ (fderiv ℝ φ) 0 y y) := by
        have h1 : Continuous (fun y : E => fderiv ℝ (fderiv ℝ φ) 0 y) :=
          (fderiv ℝ (fderiv ℝ φ) 0).continuous
        exact isBoundedBilinearMap_apply.continuous.comp (h1.prodMk continuous_id)
      obtain ⟨y₀, hy₀K, hy₀_max⟩ := hK_comp.exists_isMaxOn hK hcont_q.continuousOn
      have hy₀_ne : y₀ ≠ 0 := by
        intro h0; have := hy₀K.1; simp [h0] at this
      have hlt0 : fderiv ℝ (fderiv ℝ φ) 0 y₀ y₀ < 0 := hneg_on_orth y₀ hy₀K.2 hy₀_ne
      refine ⟨-fderiv ℝ (fderiv ℝ φ) 0 y₀ y₀, by linarith, ?_⟩
      intro y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let u := ‖y‖⁻¹ • y
        have huK : u ∈ K := by
          refine ⟨?_, ?_⟩
          · simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
              inv_mul_cancel₀ hny.ne']
          · simp [u, inner_smul_right, hy]
        have hle := hy₀_max huK
        have hscale : fderiv ℝ (fderiv ℝ φ) 0 y y = ‖y‖ ^ 2 * fderiv ℝ (fderiv ℝ φ) 0 u u := by
          have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, hny.ne']
          conv_lhs => rw [hy_eq]
          simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          ring
        rw [hscale]
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖y‖)
        linarith
    · refine ⟨1, one_pos, ?_⟩
      intro y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      · exfalso
        apply hK
        refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
        · simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
        · simp [inner_smul_right, hy]
  obtain ⟨c, hc, hquad_le⟩ := hex_c
  -- Use differentiability of fderiv φ at 0 to bound remainder
  have hrem_ev : ∀ᶠ w in 𝓝 (0 : E),
      ‖fderiv ℝ φ w - fderiv ℝ (fderiv ℝ φ) 0 w‖ ≤ (c / 2) * ‖w‖ := by
    have hfd := ((hφ_smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.isLittleO
    have hbound := hfd.bound (show (0 : ℝ) < c / 2 by linarith)
    filter_upwards [hbound] with w hw
    simpa [hfderiv_φ0, sub_zero] using hw
  have hall_ev : ∀ᶠ y in 𝓝 (0 : E),
      (∀ j, γ y ≠ a' j) ∧ F (y, g y) = 0 ∧ ContinuousAt g y ∧
        DifferentiableAt ℝ φ y ∧ ‖fderiv ℝ φ y - fderiv ℝ (fderiv ℝ φ) 0 y‖ ≤ (c / 2) * ‖y‖ := by
    have hgc : ∀ᶠ y in 𝓝 (0 : E), ContinuousAt g y :=
      (hg_smooth.eventually (by norm_num)).mono fun y hy => hy.continuousAt
    have hφd : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℝ φ y :=
      (hφ_smooth.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
    exact hγ_away.and (hg_ev.and (hgc.and (hφd.and hrem_ev)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall_ev
  refine ⟨r, g, hr, hg0, ?_, ?_⟩
  · intro y hy
    exact (hball hy.1).2.2.1.continuousWithinAt
  · intro y hy_norm hy_orth
    have hy_ball : y ∈ Metric.ball (0 : E) r := by simpa [Metric.mem_ball, dist_zero_right] using hy_norm
    have hprop := hball hy_ball
    refine ⟨fun ⟨j, hj⟩ => hprop.1 j hj.symm, ?_, ?_⟩
    · have h1 := line_first_deriv q' a' (x + y) e (g y) hprop.1
      rw [h1.deriv]
      exact hprop.2.1
    · intro hy_ne
      -- Apply strictAntiOn_of_deriv_neg to t ↦ φ (t • y) on [0, 1]
      let ψ : ℝ → ℝ := fun t => φ (t • y)
      have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt ψ (fderiv ℝ φ (t • y) y) t := by
        intro t ht
        have htb : t • y ∈ Metric.ball (0 : E) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
            _ = ‖y‖ := one_mul _
            _ < r := hy_norm
        have hd := (hball htb).2.2.2.1.hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ => s • y) y t := by
          simpa using (hasDerivAt_id t).smul_const y
        exact hd.comp_hasDerivAt t hline
      have hψ_cont : ContinuousOn ψ (Icc 0 1) := fun t ht =>
        (hψ_deriv t ht).continuousAt.continuousWithinAt
      have hψ_neg : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv ψ t < 0 := by
        intro t ht
        rw [interior_Icc] at ht
        have htb : t • y ∈ Metric.ball (0 : E) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
          calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg y)
            _ = ‖y‖ := one_mul _
            _ < r := hy_norm
        rw [(hψ_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        have hrem := (hball htb).2.2.2.2
        have hdiff_bound : |fderiv ℝ φ (t • y) y - fderiv ℝ (fderiv ℝ φ) 0 (t • y) y| ≤
            (c / 2) * (t * ‖y‖ ^ 2) := by
          have h1 : |fderiv ℝ φ (t • y) y - fderiv ℝ (fderiv ℝ φ) 0 (t • y) y| =
              ‖(fderiv ℝ φ (t • y) - fderiv ℝ (fderiv ℝ φ) 0 (t • y)) y‖ := by
            simp [Real.norm_eq_abs]
          rw [h1]
          calc ‖(fderiv ℝ φ (t • y) - fderiv ℝ (fderiv ℝ φ) 0 (t • y)) y‖
              ≤ ‖fderiv ℝ φ (t • y) - fderiv ℝ (fderiv ℝ φ) 0 (t • y)‖ * ‖y‖ :=
                ContinuousLinearMap.le_opNorm _ y
            _ ≤ ((c / 2) * ‖t • y‖) * ‖y‖ := mul_le_mul_of_nonneg_right hrem (norm_nonneg y)
            _ = (c / 2) * (t * ‖y‖ ^ 2) := by
                rw [norm_smul, Real.norm_of_nonneg ht.1.le]; ring
        have hlin : fderiv ℝ (fderiv ℝ φ) 0 (t • y) y = t * fderiv ℝ (fderiv ℝ φ) 0 y y := by
          simp
        have hq := hquad_le y hy_orth
        have hny_pos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy_ne) 2
        have hle_abs := (abs_le.mp hdiff_bound).2
        rw [hlin] at hle_abs
        have h1' : t * fderiv ℝ (fderiv ℝ φ) 0 y y ≤ t * (-c * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hq ht.1.le
        have hpos_term : 0 < (c / 2) * (t * ‖y‖ ^ 2) := by
          have htpos : 0 < t := ht.1
          positivity
        linarith
      have hanti : StrictAntiOn ψ (Icc 0 1) :=
        strictAntiOn_of_deriv_neg (convex_Icc 0 1) hψ_cont hψ_neg
      have hlt : ψ 1 < ψ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
      have hψ1 : ψ 1 = potential q' a' (x + y + g y • e) := by
        dsimp only [ψ, φ, γ]; rw [one_smul]
      have hψ0 : ψ 0 = potential q' a' x := by
        dsimp only [ψ]; rw [zero_smul, hφ0]
      rw [hψ1, hψ0] at hlt
      exact hlt

/-! ### Section 4: Stage 4 — Generic Direction Perturbation -/

section GenericDirection

lemma exists_orthonormal_frame {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    ∃ u₁ u₂ : E, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
      ⟪e₀, u₁⟫_ℝ = 0 ∧ ⟪e₀, u₂⟫_ℝ = 0 ∧ ⟪u₁, u₂⟫_ℝ = 0 := by
  have hfin : Module.finrank ℝ E = Fintype.card (Fin 3) := by simp [E]
  have horth : Orthonormal ℝ
      ((({0} : Finset (Fin 3)) : Set (Fin 3)).restrict (fun i => if i = 0 then e₀ else 0)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Finset.mem_coe, Finset.mem_singleton] at hi hj
    subst hi; subst hj
    dsimp [Set.restrict]
    simp [real_inner_self_eq_norm_sq, he₀]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hfin
  have hb0 : b 0 = e₀ := by
    have := hb 0 (Finset.mem_singleton_self (0 : Fin 3))
    simpa [Set.restrict_apply] using this
  refine ⟨b 1, b 2, b.orthonormal.1 1, b.orthonormal.1 2, ?_, ?_, ?_⟩
  · rw [← hb0]; exact b.orthonormal.2 (by decide)
  · rw [← hb0]; exact b.orthonormal.2 (by decide)
  · exact b.orthonormal.2 (by decide)

noncomputable def dirParam (e₀ u₁ u₂ : E) (t : ℝ × ℝ) : E :=
  (Real.sqrt (1 + t.1 ^ 2 + t.2 ^ 2))⁻¹ • (e₀ + t.1 • u₁ + t.2 • u₂)

noncomputable def projParam (e₀ u₁ u₂ x : E) (y : E) : ℝ × ℝ :=
  (⟪u₁, y - x⟫_ℝ / ⟪e₀, y - x⟫_ℝ, ⟪u₂, y - x⟫_ℝ / ⟪e₀, y - x⟫_ℝ)

lemma dirParam_norm {e₀ u₁ u₂ : E} (he₀ : ‖e₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h01 : ⟪e₀, u₁⟫_ℝ = 0) (h02 : ⟪e₀, u₂⟫_ℝ = 0) (h12 : ⟪u₁, u₂⟫_ℝ = 0) (t : ℝ × ℝ) :
    ‖dirParam e₀ u₁ u₂ t‖ = 1 := by
  have hpos : 0 < 1 + t.1 ^ 2 + t.2 ^ 2 := by positivity
  have h10 : ⟪u₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪u₂, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
  have hsq : ‖e₀ + t.1 • u₁ + t.2 • u₂‖ ^ 2 = 1 + t.1 ^ 2 + t.2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, he₀, hu₁, hu₂, h01, h02, h12, h10, h20, h21]
    ring
  have hnorm : ‖e₀ + t.1 • u₁ + t.2 • u₂‖ = Real.sqrt (1 + t.1 ^ 2 + t.2 ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [dirParam, norm_smul, Real.norm_of_nonneg (by positivity), hnorm,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

lemma dirParam_zero (e₀ u₁ u₂ : E) : dirParam e₀ u₁ u₂ (0, 0) = e₀ := by
  simp [dirParam]

lemma dirParam_continuous (e₀ u₁ u₂ : E) : Continuous (dirParam e₀ u₁ u₂) := by
  unfold dirParam
  fun_prop (disch := intro t; exact (Real.sqrt_pos.mpr (by positivity)).ne')

lemma projParam_dirParam {e₀ u₁ u₂ : E} (he₀ : ‖e₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (h01 : ⟪e₀, u₁⟫_ℝ = 0) (h02 : ⟪e₀, u₂⟫_ℝ = 0) (h12 : ⟪u₁, u₂⟫_ℝ = 0)
    (x : E) {s : ℝ} (hs : s ≠ 0) (t : ℝ × ℝ) :
    ⟪e₀, (x + s • dirParam e₀ u₁ u₂ t) - x⟫_ℝ ≠ 0 ∧
      projParam e₀ u₁ u₂ x (x + s • dirParam e₀ u₁ u₂ t) = t := by
  have hpos : 0 < 1 + t.1 ^ 2 + t.2 ^ 2 := by positivity
  have hsr : Real.sqrt (1 + t.1 ^ 2 + t.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h10 : ⟪u₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪u₂, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
  have hsub : (x + s • dirParam e₀ u₁ u₂ t) - x =
      (s * (Real.sqrt (1 + t.1 ^ 2 + t.2 ^ 2))⁻¹) • (e₀ + t.1 • u₁ + t.2 • u₂) := by
    rw [add_sub_cancel_left, dirParam, smul_smul]
  have h0 : ⟪e₀, (x + s • dirParam e₀ u₁ u₂ t) - x⟫_ℝ =
      s * (Real.sqrt (1 + t.1 ^ 2 + t.2 ^ 2))⁻¹ := by
    rw [hsub, inner_smul_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀, h01, h02]
    ring
  have h1 : ⟪u₁, (x + s • dirParam e₀ u₁ u₂ t) - x⟫_ℝ =
      s * (Real.sqrt (1 + t.1 ^ 2 + t.2 ^ 2))⁻¹ * t.1 := by
    rw [hsub, inner_smul_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      h10, real_inner_self_eq_norm_sq, hu₁, h12]
    ring
  have h2 : ⟪u₂, (x + s • dirParam e₀ u₁ u₂ t) - x⟫_ℝ =
      s * (Real.sqrt (1 + t.1 ^ 2 + t.2 ^ 2))⁻¹ * t.2 := by
    rw [hsub, inner_smul_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      h20, h21, real_inner_self_eq_norm_sq, hu₂]
    ring
  have hnz : s * (Real.sqrt (1 + t.1 ^ 2 + t.2 ^ 2))⁻¹ ≠ 0 := mul_ne_zero hs (inv_ne_zero hsr)
  refine ⟨by rw [h0]; exact hnz, ?_⟩
  ext
  · dsimp only [projParam]; rw [h0, h1, mul_div_cancel_left₀ _ hnz]
  · dsimp only [projParam]; rw [h0, h2, mul_div_cancel_left₀ _ hnz]

lemma projParam_contDiffAt (e₀ u₁ u₂ x : E) {y : E} (hy : ⟪e₀, y - x⟫_ℝ ≠ 0) :
    ContDiffAt ℝ 2 (projParam e₀ u₁ u₂ x) y := by
  unfold projParam
  have h0 : ContDiffAt ℝ 2 (fun z : E => ⟪e₀, z - x⟫_ℝ) y :=
    contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const)
  have h1 : ContDiffAt ℝ 2 (fun z : E => ⟪u₁, z - x⟫_ℝ) y :=
    contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const)
  have h2 : ContDiffAt ℝ 2 (fun z : E => ⟪u₂, z - x⟫_ℝ) y :=
    contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const)
  exact (h1.div h0 hy).prodMk (h2.div h0 hy)

lemma fderiv_projParam_radial (e₀ u₁ u₂ x : E) {y : E} (hy : ⟪e₀, y - x⟫_ℝ ≠ 0) :
    fderiv ℝ (projParam e₀ u₁ u₂ x) y (y - x) = 0 := by
  have hconst : (fun r : ℝ => projParam e₀ u₁ u₂ x (x + r • (y - x))) =ᶠ[𝓝 (1 : ℝ)]
      fun _ => projParam e₀ u₁ u₂ x y := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one)] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hsub : x + r • (y - x) - x = r • (y - x) := by abel
    simp only [projParam, hsub, inner_smul_right]
    ext <;> simp [mul_div_mul_left _ _ hr0]
  have hd1 : HasDerivAt (fun r : ℝ => projParam e₀ u₁ u₂ x (x + r • (y - x)))
      (fderiv ℝ (projParam e₀ u₁ u₂ x) y (y - x)) 1 := by
    have h1 : HasFDerivAt (projParam e₀ u₁ u₂ x) (fderiv ℝ (projParam e₀ u₁ u₂ x) y) (x + (1 : ℝ) • (y - x)) := by
      simpa [one_smul, add_sub_cancel] using
        ((projParam_contDiffAt e₀ u₁ u₂ x hy).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ => x + r • (y - x)) (y - x) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (y - x)).const_add x
    exact h1.comp_hasDerivAt 1 h2
  have hd2 : HasDerivAt (fun r : ℝ => projParam e₀ u₁ u₂ x (x + r • (y - x))) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (projParam e₀ u₁ u₂ x y)).congr_of_eventuallyEq hconst
  exact hd1.unique hd2

/-- `Real.sqrt` is real-analytic on `(0, ∞)`. -/
lemma analyticAt_sqrt {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ Real.sqrt t := by
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := fun s => s ^ 2
      invFun := Real.sqrt
      source := Ioi 0
      target := Ioi 0
      map_source' := fun s hs => by simp only [mem_Ioi] at hs ⊢; positivity
      map_target' := fun s hs => by simp only [mem_Ioi] at hs ⊢; exact Real.sqrt_pos.mpr hs
      left_inv' := fun s hs => by simp only [mem_Ioi] at hs; exact Real.sqrt_sq hs.le
      right_inv' := fun s hs => by simp only [mem_Ioi] at hs; exact Real.sq_sqrt hs.le
      open_source := isOpen_Ioi
      open_target := isOpen_Ioi
      continuousOn_toFun := by fun_prop
      continuousOn_invFun := Real.continuous_sqrt.continuousOn }
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have han : AnalyticAt ℝ (fun s : ℝ => s ^ 2) (Real.sqrt t) := by fun_prop
  have hfd : HasFDerivAt (fun s : ℝ => s ^ 2)
      ((2 * Real.sqrt t) • ContinuousLinearMap.id ℝ ℝ) (Real.sqrt t) := by
    have h := (hasDerivAt_pow 2 (Real.sqrt t)).hasFDerivAt
    refine h.congr_fderiv ?_
    ext s; simp [mul_comm]
  obtain ⟨I, hI⟩ := clm_smul_id_isInvertible (show 2 * Real.sqrt t ≠ 0 by positivity)
  exact e.analyticAt_symm (a := t) (i := I) ht han (hfd.fderiv.trans hI.symm)

lemma analyticOnNhd_potential {n : ℕ} (q' : Fin n → ℝ) (a' : Fin n → E) :
    AnalyticOnNhd ℝ (potential q' a') (Set.range a')ᶜ := by
  intro y hy
  have haway : ∀ j, y ≠ a' j := fun j h => hy ⟨j, h.symm⟩
  have hpot_eq : potential q' a' = ∑ j : Fin n, fun z : E => q' j / dist z (a' j) := by
    ext z; simp [potential, Finset.sum_apply]
  rw [hpot_eq]
  apply Finset.analyticAt_sum
  intro j _
  have hsq_pos : 0 < ‖y - a' j‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr (haway j))
    positivity
  have hsq_an : AnalyticAt ℝ (fun z : E => ‖z - a' j‖ ^ 2) y := by
    have heq : (fun z : E => ‖z - a' j‖ ^ 2) = ∑ i : Fin 3, fun z : E => (z i - a' j i) ^ 2 := by
      ext z
      rw [Finset.sum_apply, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    apply Finset.analyticAt_sum
    intro i _
    have hcoord : AnalyticAt ℝ (fun z : E => z i) y :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).analyticAt y
    exact (hcoord.sub analyticAt_const).pow 2
  have hdist_an : AnalyticAt ℝ (fun z : E => dist z (a' j)) y := by
    have heq : (fun z : E => dist z (a' j)) = fun z => Real.sqrt (‖z - a' j‖ ^ 2) := by
      ext z; rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact AnalyticAt.comp (g := Real.sqrt) (f := fun z : E => ‖z - a' j‖ ^ 2)
      (analyticAt_sqrt hsq_pos) hsq_an
  exact analyticAt_const.div hdist_an (dist_ne_zero.mpr (haway j))

lemma isPreconnected_compl_finset (S : Finset E) : IsPreconnected ((S : Set E)ᶜ) := by
  have hpath : IsPathConnected ((S : Set E)ᶜ) := by
    have hne : ((S : Set E)ᶜ).Nonempty := by
      let r : ℝ := (∑ s ∈ S, ‖s‖) + 1
      have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun s _ => norm_nonneg s) one_pos
      refine ⟨r • EuclideanSpace.single 0 1, ?_⟩
      intro hmem
      have hle : ‖r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ≤ ∑ s ∈ S, ‖s‖ :=
        Finset.single_le_sum (fun s _ => norm_nonneg s) hmem
      have hnorm : ‖r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; simp
      linarith
    obtain ⟨p₀, hp₀⟩ := hne
    refine ⟨p₀, hp₀, ?_⟩
    intro q hq
    by_cases hpq : p₀ = q
    · subst hpq; exact JoinedIn.refl hp₀
    have hex_m : ∃ m : E, (∀ t ∈ Icc (0 : ℝ) 1, p₀ + t • (m - p₀) ∉ S) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, m + t • (q - m) ∉ S) := by
      let d := q - p₀
      have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
      let e₀ := ‖d‖⁻¹ • d
      have he₀ : ‖e₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
      obtain ⟨u₁, u₂, hu₁, hu₂, h01, h02, h12⟩ := exists_orthonormal_frame he₀
      have h10 : ⟪u₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
      have h20 : ⟪u₂, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h02
      have h21 : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
      let badC : Set ℝ := {c : ℝ | ∃ s ∈ S, ⟪u₁, s - p₀⟫_ℝ * c = ⟪u₂, s - p₀⟫_ℝ ∧
        (⟪u₁, s - p₀⟫_ℝ ≠ 0 ∨ ⟪u₂, s - p₀⟫_ℝ ≠ 0)}
      have hbad_fin : badC.Finite := by
        have hsub : badC ⊆ ⋃ s ∈ (S : Set E), {c : ℝ | ⟪u₁, s - p₀⟫_ℝ * c = ⟪u₂, s - p₀⟫_ℝ ∧
            (⟪u₁, s - p₀⟫_ℝ ≠ 0 ∨ ⟪u₂, s - p₀⟫_ℝ ≠ 0)} := by
          rintro c ⟨s, hs, h1, h2⟩
          exact mem_biUnion hs ⟨h1, h2⟩
        refine Set.Finite.subset (S.finite_toSet.biUnion fun s _ => ?_) hsub
        by_cases h1 : ⟪u₁, s - p₀⟫_ℝ = 0
        · refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ => ?_
          rcases hc₁.2 with h | h
          · exact absurd h1 h
          · exact absurd (by simpa [h1] using hc₁.1.symm) h
        · refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ => ?_
          exact mul_left_cancel₀ h1 (hc₁.1.trans hc₂.1.symm)
      obtain ⟨c, hc⟩ := (Set.infinite_univ.diff hbad_fin).nonempty
      let w := u₁ + c • u₂
      let m := p₀ + w
      have hmem_avoid : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, p₀ + t • (m - p₀) ≠ s ∧ m + t • (q - m) ≠ s := by
        intro s hs t ht
        constructor
        · intro heq
          have hsub : s - p₀ = t • w := by rw [← heq]; simp [m]
          have hu1 : ⟪u₁, s - p₀⟫_ℝ = t := by
            rw [hsub, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hu₁,
              inner_smul_right, h12]; ring
          have hu2 : ⟪u₂, s - p₀⟫_ℝ = t * c := by
            rw [hsub, inner_smul_right, inner_add_right, h21,
              inner_smul_right, real_inner_self_eq_norm_sq, hu₂]; ring
          by_cases ht0 : t = 0
          · rw [ht0, zero_smul, add_zero] at heq; exact hp₀ (heq ▸ hs)
          · exact hc.2 ⟨s, hs, by rw [hu1, hu2], Or.inl (by rw [hu1]; exact ht0)⟩
        · intro heq
          have hsub : s - p₀ = (1 - t) • w + t • d := by
            have h1 : m + t • (q - m) - p₀ = (1 - t) • w + t • d := by
              simp only [m, d]; module
            rw [← heq]; exact h1
          have hu1 : ⟪u₁, s - p₀⟫_ℝ = 1 - t := by
            have hd1 : ⟪u₁, d⟫_ℝ = 0 := by
              have hd_eq : d = ‖d‖ • e₀ := by simp [e₀, smul_smul, norm_ne_zero_iff.mpr hd]
              rw [hd_eq, inner_smul_right, h10, mul_zero]
            rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, hd1,
              inner_add_right, real_inner_self_eq_norm_sq, hu₁, inner_smul_right, h12]; ring
          have hu2 : ⟪u₂, s - p₀⟫_ℝ = (1 - t) * c := by
            have hd2 : ⟪u₂, d⟫_ℝ = 0 := by
              have hd_eq : d = ‖d‖ • e₀ := by simp [e₀, smul_smul, norm_ne_zero_iff.mpr hd]
              rw [hd_eq, inner_smul_right, h20, mul_zero]
            rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, hd2,
              inner_add_right, h21, inner_smul_right,
              real_inner_self_eq_norm_sq, hu₂]; ring
          by_cases ht1 : t = 1
          · rw [ht1, one_smul, add_sub_cancel] at heq; exact hq (heq ▸ hs)
          · exact hc.2 ⟨s, hs, by rw [hu1, hu2], Or.inl (by rw [hu1]; exact sub_ne_zero.mpr (Ne.symm ht1))⟩
      exact ⟨m, fun t ht hs => (hmem_avoid _ hs t ht).1 rfl,
        fun t ht hs => (hmem_avoid _ hs t ht).2 rfl⟩
    obtain ⟨m, hm1, hm2⟩ := hex_m
    have hjoin1 : JoinedIn ((S : Set E)ᶜ) p₀ m := by
      refine ⟨⟨⟨fun t => p₀ + (t : ℝ) • (m - p₀), by fun_prop⟩, by simp, by simp⟩, ?_⟩
      intro t; exact hm1 t t.2
    have hjoin2 : JoinedIn ((S : Set E)ᶜ) m q := by
      refine ⟨⟨⟨fun t => m + (t : ℝ) • (q - m), by fun_prop⟩, by simp, by simp⟩, ?_⟩
      intro t; exact hm2 t t.2
    exact hjoin1.trans hjoin2
  exact (IsPathConnected.isConnected hpath).isPreconnected

/-- Coordinate partial derivative on `E = EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def pderiv (i : Fin 3) (f : E → ℝ) (y : E) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single i 1)

/-- Iterated coordinate partial derivative indexed by a word `l : List (Fin 3)`. -/
noncomputable def mderiv : List (Fin 3) → (E → ℝ) → E → ℝ
  | [], f => f
  | i :: l, f => pderiv i (mderiv l f)

def IsHarmonicOn (f : E → ℝ) (Ω : Set E) : Prop :=
  ∀ y ∈ Ω, ∑ i : Fin 3, pderiv i (pderiv i f) y = 0

lemma analyticOnNhd_pderiv {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    (i : Fin 3) : AnalyticOnNhd ℝ (pderiv i f) Ω := by
  intro y hy
  have h1 := (hf.fderiv_of_isOpen hΩ y hy)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).analyticAt _ |>.comp h1

lemma analyticOnNhd_mderiv {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    (l : List (Fin 3)) : AnalyticOnNhd ℝ (mderiv l f) Ω := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact analyticOnNhd_pderiv hΩ ih i

lemma pderiv_comm {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (i j : Fin 3) :
    pderiv i (pderiv j f) y = pderiv j (pderiv i f) y := by
  have heq : ∀ a b : Fin 3, pderiv a (pderiv b f) y =
      fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hfd : HasFDerivAt (pderiv b f)
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).comp
          (fderiv ℝ (fderiv ℝ f) y)) y := by
      have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).hasFDerivAt.comp y h1
    simp [pderiv, hfd.fderiv]
  rw [heq i j, heq j i]
  exact hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma isHarmonicOn_pderiv {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 3 f Ω) (hharm : IsHarmonicOn f Ω) (k : Fin 3) :
    IsHarmonicOn (pderiv k f) Ω := by
  intro y hy
  have hcd3 : ContDiffAt ℝ 3 f y := hf.contDiffAt (hΩ.mem_nhds hy)
  have hcd2_p : ∀ i : Fin 3, ContDiffAt ℝ 2 (pderiv i f) y := fun i => by
    have := hcd3.fderiv_right (m := 2) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp y this
  have hcomm : ∀ i : Fin 3, pderiv i (pderiv i (pderiv k f)) y =
      pderiv k (pderiv i (pderiv i f)) y := by
    intro i
    have hev1 : pderiv i (pderiv k f) =ᶠ[𝓝 y] pderiv k (pderiv i f) := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      exact pderiv_comm ((hf.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_num)) i k
    rw [show pderiv i (pderiv i (pderiv k f)) y = pderiv i (pderiv k (pderiv i f)) y by
      simp [pderiv, hev1.fderiv_eq]]
    exact pderiv_comm (hcd2_p i) i k
  simp_rw [hcomm]
  have hsum_zero : (fun z => ∑ i : Fin 3, pderiv i (pderiv i f) z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    exact hharm z hz
  have hsum_diff : ∀ i : Fin 3, DifferentiableAt ℝ (pderiv i (pderiv i f)) y := fun i => by
    change DifferentiableAt ℝ
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ (pderiv i f)) y
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp y
      ((hcd2_p i).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hfd_sum : fderiv ℝ (fun z => ∑ i : Fin 3, pderiv i (pderiv i f) z) y =
      ∑ i : Fin 3, fderiv ℝ (pderiv i (pderiv i f)) y :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hsum_diff i).hasFDerivAt).fderiv
  have hzero_fd : fderiv ℝ (fun z => ∑ i : Fin 3, pderiv i (pderiv i f) z) y = 0 := by
    rw [hsum_zero.fderiv_eq]; simp
  have := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) (hfd_sum.symm.trans hzero_fd)
  simpa [pderiv] using this

lemma isHarmonicOn_mderiv {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : AnalyticOnNhd ℝ f Ω) (hharm : IsHarmonicOn f Ω) (l : List (Fin 3)) :
    IsHarmonicOn (mderiv l f) Ω := by
  induction l with
  | nil => exact hharm
  | cons k l ih =>
    exact isHarmonicOn_pderiv hΩ
      (((analyticOnNhd_mderiv hΩ hf l).contDiffOn hΩ.uniqueDiffOn).of_le le_top) ih k

lemma isHarmonicOn_potential {n : ℕ} (q' : Fin n → ℝ) (a' : Fin n → E) :
    IsHarmonicOn (potential q' a') (Set.range a')ᶜ := by
  intro y hy
  have haway : ∀ j, y ≠ a' j := fun j h => hy ⟨j, h.symm⟩
  have hterm : ∀ i : Fin 3, pderiv i (pderiv i (potential q' a')) y =
      ⟪hessOp q' a' y (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
    intro i
    have hev : pderiv i (potential q' a') =ᶠ[𝓝 y]
        fun z => -⟪force q' a' z, EuclideanSpace.single i 1⟫_ℝ := by
      filter_upwards [eventually_all.mpr fun j => isOpen_compl_singleton.mem_nhds (haway j)] with z hz
      simp [pderiv, deriv_force q' a' hz, innerSL_apply_apply, inner_neg_left]
    have hfd : HasFDerivAt (fun z => -⟪force q' a' z, EuclideanSpace.single i 1⟫_ℝ)
        (((innerSL ℝ (E := E)).flip (EuclideanSpace.single i 1)).comp (hessOp q' a' y)) y := by
      have h1 := ((force_contDiffAt q' a' haway 1).differentiableAt one_ne_zero).hasFDerivAt
      have h2 := (((innerSL ℝ (E := E)).flip (EuclideanSpace.single i 1)).hasFDerivAt.comp y h1).neg
      refine h2.congr_fderiv ?_
      ext v
      simp [hessOp, ContinuousLinearMap.flip_apply, innerSL_apply_apply, inner_neg_left]
    simp only [pderiv, hev.fderiv_eq, hfd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  simp_rw [hterm]
  exact hessOp_trace q' a' haway

lemma analyticOnNhd_radial {n : ℕ} (q' : Fin n → ℝ) (a' : Fin n → E) (x : E) :
    AnalyticOnNhd ℝ (fun y => -⟪force q' a' y, y - x⟫_ℝ) (Set.range a')ᶜ := by
  let Ω : Set E := (Set.range a')ᶜ
  have hΩ : IsOpen Ω := (Set.finite_range a').isClosed.isOpen_compl
  have hV_an : AnalyticOnNhd ℝ (potential q' a') Ω := analyticOnNhd_potential q' a'
  intro y hy
  have hev : (fun z => -⟪force q' a' z, z - x⟫_ℝ) =ᶠ[𝓝 y]
      ∑ k : Fin 3, fun z : E => (z k - x k) * pderiv k (potential q' a') z := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    have haway : ∀ j, z ≠ a' j := fun j h => hz ⟨j, h.symm⟩
    have h1 : -⟪force q' a' z, z - x⟫_ℝ = fderiv ℝ (potential q' a') z (z - x) := by
      simp [deriv_force q' a' haway, innerSL_apply_apply, inner_neg_left]
    rw [h1, Finset.sum_apply]
    have hdecomp : z - x = ∑ k : Fin 3, (z k - x k) • EuclideanSpace.single k 1 := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single_apply]
    conv_lhs => rw [hdecomp]
    simp [pderiv, map_sum, map_smul, smul_eq_mul]
  have hsum_an : AnalyticAt ℝ (∑ k : Fin 3, fun z : E => (z k - x k) * pderiv k (potential q' a') z) y := by
    apply Finset.analyticAt_sum
    intro k _
    have hcoord : AnalyticAt ℝ (fun z : E => z k) y := (EuclideanSpace.proj k : E →L[ℝ] ℝ).analyticAt y
    exact (hcoord.sub analyticAt_const).mul (analyticOnNhd_pderiv hΩ hV_an k y hy)
  exact hsum_an.congr hev.symm

lemma isHarmonicOn_radial {n : ℕ} (q' : Fin n → ℝ) (a' : Fin n → E) (x : E) :
    IsHarmonicOn (fun y => -⟪force q' a' y, y - x⟫_ℝ) (Set.range a')ᶜ := by
  let Ω : Set E := (Set.range a')ᶜ
  have hΩ : IsOpen Ω := (Set.finite_range a').isClosed.isOpen_compl
  let V := potential q' a'
  have hV_an : AnalyticOnNhd ℝ V Ω := analyticOnNhd_potential q' a'
  have hV_harm : IsHarmonicOn V Ω := isHarmonicOn_potential q' a'
  have hg_eq : ∀ y ∈ Ω, -⟪force q' a' y, y - x⟫_ℝ = ∑ k : Fin 3, (y k - x k) * pderiv k V y := by
    intro y hy
    have haway : ∀ j, y ≠ a' j := fun j h => hy ⟨j, h.symm⟩
    have h1 : -⟪force q' a' y, y - x⟫_ℝ = fderiv ℝ V y (y - x) := by
      simp [V, deriv_force q' a' haway, innerSL_apply_apply, inner_neg_left]
    rw [h1]
    have hdecomp : y - x = ∑ k : Fin 3, (y k - x k) • EuclideanSpace.single k 1 := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single_apply]
    conv_lhs => rw [hdecomp]
    simp [pderiv, map_sum, map_smul, smul_eq_mul]
  intro y hy
  have hpV_an : ∀ k : Fin 3, AnalyticOnNhd ℝ (pderiv k V) Ω := fun k =>
    analyticOnNhd_pderiv hΩ hV_an k
  have hp_g : ∀ i : Fin 3, pderiv i (fun z => -⟪force q' a' z, z - x⟫_ℝ) =ᶠ[𝓝 y]
      fun z => pderiv i V z + ∑ k : Fin 3, (z k - x k) * pderiv i (pderiv k V) z := by
    intro i
    filter_upwards [hΩ.mem_nhds hy] with z hz
    have hlocal : (fun w => -⟪force q' a' w, w - x⟫_ℝ) =ᶠ[𝓝 z]
        fun w => ∑ k : Fin 3, (w k - x k) * pderiv k V w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact hg_eq w hw
    have hterm : ∀ k : Fin 3, HasFDerivAt (fun w : E => (w k - x k) * pderiv k V w)
        ((pderiv k V z) • (EuclideanSpace.proj k : E →L[ℝ] ℝ) +
          (z k - x k) • fderiv ℝ (pderiv k V) z) z := fun k => by
      have h1 : HasFDerivAt (fun w : E => w k - x k) (EuclideanSpace.proj k : E →L[ℝ] ℝ) z := by
        simpa using (EuclideanSpace.proj k : E →L[ℝ] ℝ).hasFDerivAt.sub_const (x k)
      have h2 := ((hpV_an k z hz).differentiableAt).hasFDerivAt
      refine (h1.mul h2).congr_fderiv ?_
      ext v; simp; ring
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
    change fderiv ℝ (fun w => -⟪force q' a' w, w - x⟫_ℝ) z (EuclideanSpace.single i 1) = _
    rw [hlocal.fderiv_eq, hsum.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · have hproj : (EuclideanSpace.proj i : E →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
        change (EuclideanSpace.single i (1 : ℝ)) i = 1
        simp [EuclideanSpace.single_apply]
      rw [hproj, mul_one]
    · intro k _ hki
      have hproj : (EuclideanSpace.proj k : E →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
        change (EuclideanSpace.single i (1 : ℝ)) k = 0
        simp [EuclideanSpace.single_apply, hki]
      rw [hproj, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpp_g : ∀ i : Fin 3, pderiv i (pderiv i (fun z => -⟪force q' a' z, z - x⟫_ℝ)) y =
      2 * pderiv i (pderiv i V) y + ∑ k : Fin 3, (y k - x k) * pderiv i (pderiv i (pderiv k V)) y := by
    intro i
    have hterm : ∀ k : Fin 3, HasFDerivAt (fun w : E => (w k - x k) * pderiv i (pderiv k V) w)
        ((pderiv i (pderiv k V) y) • (EuclideanSpace.proj k : E →L[ℝ] ℝ) +
          (y k - x k) • fderiv ℝ (pderiv i (pderiv k V)) y) y := fun k => by
      have h1 : HasFDerivAt (fun w : E => w k - x k) (EuclideanSpace.proj k : E →L[ℝ] ℝ) y := by
        simpa using (EuclideanSpace.proj k : E →L[ℝ] ℝ).hasFDerivAt.sub_const (x k)
      have h2 := ((analyticOnNhd_pderiv hΩ (hpV_an k) i y hy).differentiableAt).hasFDerivAt
      refine (h1.mul h2).congr_fderiv ?_
      ext v; simp; ring
    have h1 := ((hpV_an i y hy).differentiableAt).hasFDerivAt
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
    have hadd := h1.fun_add hsum
    have hdiag : ∑ k : Fin 3, pderiv i (pderiv k V) y * (EuclideanSpace.proj k : E →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)) = pderiv i (pderiv i V) y := by
      rw [Finset.sum_eq_single i]
      · have hproj : (EuclideanSpace.proj i : E →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
          change (EuclideanSpace.single i (1 : ℝ)) i = 1
          simp [EuclideanSpace.single_apply]
        rw [hproj, mul_one]
      · intro k _ hki
        have hproj : (EuclideanSpace.proj k : E →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
          change (EuclideanSpace.single i (1 : ℝ)) k = 0
          simp [EuclideanSpace.single_apply, hki]
        rw [hproj, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hstep : pderiv i (pderiv i (fun z => -⟪force q' a' z, z - x⟫_ℝ)) y =
        pderiv i (pderiv i V) y +
          (∑ k : Fin 3, pderiv i (pderiv k V) y * (EuclideanSpace.proj k : E →L[ℝ] ℝ)
            (EuclideanSpace.single i (1 : ℝ)) +
           ∑ k : Fin 3, (y k - x k) * pderiv i (pderiv i (pderiv k V)) y) := by
      change fderiv ℝ (pderiv i (fun z => -⟪force q' a' z, z - x⟫_ℝ)) y (EuclideanSpace.single i 1) = _
      rw [(hp_g i).fderiv_eq, hadd.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_add_distrib, pderiv]
    rw [hstep, hdiag]
    ring
  simp_rw [hpp_g, Finset.sum_add_distrib, ← Finset.mul_sum, hV_harm y hy, mul_zero, zero_add]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.mul_sum,
    isHarmonicOn_pderiv hΩ ((hV_an.contDiffOn hΩ.uniqueDiffOn).of_le le_top) hV_harm k y hy,
    mul_zero]

lemma iteratedFDeriv_eq_zero_of_mderiv_zero {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : AnalyticOnNhd ℝ f Ω) {y : E} (hy : y ∈ Ω)
    (hall : ∀ l : List (Fin 3), mderiv l f y = 0) :
    ∀ m : ℕ, iteratedFDeriv ℝ m f y = 0 := by
  have hgen : ∀ (m : ℕ) (f : E → ℝ), AnalyticOnNhd ℝ f Ω →
      (∀ l : List (Fin 3), l.length = m → mderiv l f y = 0) →
      iteratedFDeriv ℝ m f y = 0 := by
    intro m
    induction m with
    | zero =>
      intro f _ h0
      ext v
      have h := h0 [] rfl
      simpa [mderiv, iteratedFDeriv_zero_apply] using h
    | succ m ih =>
      intro f hf hm
      ext v
      rw [iteratedFDeriv_succ_apply_right]
      simp only [ContinuousMultilinearMap.zero_apply]
      have hdecomp : v (Fin.last m) = ∑ i : Fin 3, (v (Fin.last m) i) • EuclideanSpace.single i 1 := by
        ext k; fin_cases k <;> simp [Fin.sum_univ_three, EuclideanSpace.single_apply]
      have hlin : (iteratedFDeriv ℝ m (fderiv ℝ f) y (Fin.init v)) (v (Fin.last m)) =
          ∑ i : Fin 3, (v (Fin.last m) i) * ((iteratedFDeriv ℝ m (fderiv ℝ f) y (Fin.init v))
            (EuclideanSpace.single i 1)) := by
        conv_lhs => rw [hdecomp]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [hlin]
      apply Finset.sum_eq_zero
      intro i _
      have hcomp : (iteratedFDeriv ℝ m (fderiv ℝ f) y (Fin.init v)) (EuclideanSpace.single i 1) =
          iteratedFDeriv ℝ m (pderiv i f) y (Fin.init v) := by
        let A : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
        have hcd : ContDiffAt ℝ m (fderiv ℝ f) y :=
          (hf.fderiv_of_isOpen hΩ y hy).contDiffAt.of_le le_top
        have h := A.iteratedFDeriv_comp_left hcd le_rfl
        have hval := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ =>
          M (Fin.init v)) h
        exact hval.symm
      rw [hcomp]
      have hmi : iteratedFDeriv ℝ m (pderiv i f) y = 0 := by
        apply ih (pderiv i f) (analyticOnNhd_pderiv hΩ hf i)
        intro l hl
        have hlen : (l ++ [i]).length = m + 1 := by simp [hl]
        have hcat : ∀ (l : List (Fin 3)) (g : E → ℝ), mderiv (l ++ [i]) g = mderiv l (pderiv i g) := by
          intro l; induction l with
          | nil => intro g; rfl
          | cons j l ih' => intro g; simp [mderiv, ih' g]
        rw [← hcat l f]
        exact hm (l ++ [i]) hlen
      rw [hmi]
      simp
  exact fun m => hgen m f hf (fun l _ => hall l)

lemma radial_not_all_mderiv_zero {n : ℕ} (q' : Fin n → ℝ) (a' : Fin n → E)
    {x e₀ : E} (hx : x ∈ equilibria q' a') (hpos : 0 < ⟪hessOp q' a' x e₀, e₀⟫_ℝ)
    {y : E} (hy : y ∈ (Set.range a')ᶜ) :
    ∃ l : List (Fin 3), mderiv l (fun z => -⟪force q' a' z, z - x⟫_ℝ) y ≠ 0 := by
  by_contra! hall
  let Ω : Set E := (Set.range a')ᶜ
  have hΩ_open : IsOpen Ω := (Set.finite_range a').isClosed.isOpen_compl
  have hΩ_pre : IsPreconnected Ω := by
    have hrange : Set.range a' = ((Finset.univ.image a' : Finset E) : Set E) := by
      ext z; simp
    rw [show Ω = ((Finset.univ.image a' : Finset E) : Set E)ᶜ by dsimp only [Ω]; rw [hrange]]
    exact isPreconnected_compl_finset _
  let g : E → ℝ := fun z => -⟪force q' a' z, z - x⟫_ℝ
  have hg_an : AnalyticOnNhd ℝ g Ω := analyticOnNhd_radial q' a' x
  have hiter0 : ∀ m : ℕ, iteratedFDeriv ℝ m g y = 0 :=
    iteratedFDeriv_eq_zero_of_mderiv_zero hΩ_open hg_an hy hall
  obtain ⟨p, r, hp⟩ := hg_an y hy
  have hzero_nhds : g =ᶠ[𝓝 y] 0 := by
    have hball_mem : Metric.eball y r ∈ 𝓝 y := Metric.eball_mem_nhds y hp.r_pos
    filter_upwards [hball_mem] with z hz
    have hsub : z - y ∈ Metric.eball (0 : E) r := by
      simpa [Metric.mem_eball, edist_eq_enorm_sub] using hz
    have hsum := hp.hasSum_iteratedFDeriv hsub
    rw [add_sub_cancel] at hsum
    have hsum0 : HasSum (fun _ : ℕ => (0 : ℝ)) (g z) := by
      simpa [hiter0] using hsum
    exact hsum0.unique hasSum_zero
  have hzero_all : EqOn g 0 Ω :=
    hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_pre hy hzero_nhds
  -- Contradiction at x along direction e₀: second derivative of s ↦ g (x + s • e₀) at 0 is 2 ⟪H e₀, e₀⟫ > 0
  have hxΩ : x ∈ Ω := hx.1
  have hzero_line : (fun s : ℝ => g (x + s • e₀)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    have hc : Continuous (fun s : ℝ => x + s • e₀) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hΩ_open.mem_nhds hxΩ)] with s hs
    exact hzero_all hs
  have haway : ∀ j, x ≠ a' j := ((mem_eq q' a' x).mp hx).1
  have hforce0 : force q' a' x = 0 := ((mem_eq q' a' x).mp hx).2
  have hzero_f : (fun s : ℝ => -⟪force q' a' (x + s • e₀), e₀⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hzero_line] with s hs
    by_cases hs0 : s = 0
    · simp [hs0, hforce0]
    · have hprod : s * (-⟪force q' a' (x + s • e₀), e₀⟫_ℝ) = 0 := by
        simpa [g, inner_smul_right, mul_neg] using hs
      exact (mul_eq_zero.mp hprod).resolve_left hs0
  have hd1 : HasDerivAt (fun s : ℝ => -⟪force q' a' (x + s • e₀), e₀⟫_ℝ)
      (⟪hessOp q' a' x e₀, e₀⟫_ℝ) 0 := by
    have h1 : HasFDerivAt (force q' a') (fderiv ℝ (force q' a') x) (x + (0 : ℝ) • e₀) := by
      simpa using ((force_contDiffAt q' a' haway 1).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x + s • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add x
    have h3 := (((innerSL ℝ (E := E)).flip e₀).hasFDerivAt.comp_hasDerivAt 0
      (h1.comp_hasDerivAt 0 h2)).neg
    have hval : -(((innerSL ℝ (E := E)).flip e₀) ((fderiv ℝ (force q' a') x) e₀)) =
        ⟪hessOp q' a' x e₀, e₀⟫_ℝ := by
      simp only [hessOp, ContinuousLinearMap.neg_apply, inner_neg_left]
      rw [ContinuousLinearMap.flip_apply, innerSL_apply_apply]
    rw [hval] at h3
    exact h3
  have hd0 : HasDerivAt (fun s : ℝ => -⟪force q' a' (x + s • e₀), e₀⟫_ℝ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero_f
  have heq0 : ⟪hessOp q' a' x e₀, e₀⟫_ℝ = 0 := hd1.unique hd0
  linarith

/-- Coordinate permutation equivalence `(ℝ × ℝ) × ℝ ≃L[ℝ] E` placing `w` in slot `k`. -/
noncomputable def coordEquiv : Fin 3 → (((ℝ × ℝ) × ℝ) ≃L[ℝ] E)
  | 0 =>
    LinearEquiv.toContinuousLinearEquiv
      ({ toFun := fun p => (!₂[p.2, p.1.1, p.1.2] : E)
         invFun := fun y : E => ((y 1, y 2), y 0)
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun r a => by ext i; fin_cases i <;> simp
         left_inv := fun ⟨⟨u, v⟩, w⟩ => by simp
         right_inv := fun y => by ext i; fin_cases i <;> simp } : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] E)
  | 1 =>
    LinearEquiv.toContinuousLinearEquiv
      ({ toFun := fun p => (!₂[p.1.1, p.2, p.1.2] : E)
         invFun := fun y : E => ((y 0, y 2), y 1)
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun r a => by ext i; fin_cases i <;> simp
         left_inv := fun ⟨⟨u, v⟩, w⟩ => by simp
         right_inv := fun y => by ext i; fin_cases i <;> simp } : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] E)
  | 2 =>
    LinearEquiv.toContinuousLinearEquiv
      ({ toFun := fun p => (!₂[p.1.1, p.1.2, p.2] : E)
         invFun := fun y : E => ((y 0, y 1), y 2)
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun r a => by ext i; fin_cases i <;> simp
         left_inv := fun ⟨⟨u, v⟩, w⟩ => by simp
         right_inv := fun y => by ext i; fin_cases i <;> simp } : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] E)

lemma coordEquiv_inr (k : Fin 3) (s : ℝ) :
    coordEquiv k ((0, 0), s) = s • EuclideanSpace.single k (1 : ℝ) := by
  fin_cases k <;> (ext i; fin_cases i <;> simp [coordEquiv, EuclideanSpace.single_apply])

lemma local_graph_chart {f : E → ℝ} {y₀ : E} {k : Fin 3}
    (hf : ContDiffAt ℝ 2 f y₀) (hk : pderiv k f y₀ ≠ 0) :
    ∃ (U₀ : Set E) (W₀ : Set (ℝ × ℝ)) (chart : ℝ × ℝ → E),
      IsOpen U₀ ∧ y₀ ∈ U₀ ∧ IsOpen W₀ ∧
      ContDiffOn ℝ 2 chart W₀ ∧
      (∀ u ∈ W₀, f (chart u) = f y₀) ∧
      (∀ u ∈ W₀, Function.Injective (fderiv ℝ chart u)) ∧
      (∀ y ∈ U₀, f y = f y₀ → ∃ u ∈ W₀, chart u = y) := by
  let e := coordEquiv k
  let ftilde : (ℝ × ℝ) × ℝ → ℝ := f ∘ e
  let p₀ : (ℝ × ℝ) × ℝ := e.symm y₀
  have hftilde : ContDiffAt ℝ 2 ftilde p₀ := by
    have : e p₀ = y₀ := e.apply_symm_apply y₀
    exact (this ▸ hf).comp p₀ e.contDiff.contDiffAt
  have hinr : fderiv ℝ ftilde p₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      pderiv k f y₀ • ContinuousLinearMap.id ℝ ℝ := by
    have hcomp : HasFDerivAt (fun s : ℝ => ftilde (p₀.1, s))
        (pderiv k f y₀ • ContinuousLinearMap.id ℝ ℝ) p₀.2 := by
      have h1 : HasFDerivAt f (fderiv ℝ f y₀) (e p₀) := by
        rw [e.apply_symm_apply]; exact (hf.differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (fun s : ℝ => e (p₀.1, s))
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k 1)) p₀.2 := by
        have hlin : (fun s : ℝ => e (p₀.1, s)) =
            fun s => e (p₀.1, 0) + s • EuclideanSpace.single k 1 := by
          funext s
          rw [← coordEquiv_inr k s, ← map_add]
          congr 1
          exact Prod.ext (by simp) (by simp)
        rw [hlin]
        simpa using ((hasFDerivAt_id p₀.2).smul_const (EuclideanSpace.single k 1)).const_add (e (p₀.1, 0))
      have h3 := h1.comp p₀.2 h2
      refine h3.congr_fderiv ?_
      ext s
      simp [pderiv, mul_comm]
    have hcomp2 := (hftilde.differentiableAt (by norm_num)).hasFDerivAt.comp p₀.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀.1 p₀.2)
    exact hcomp2.unique hcomp
  have hinv : (fderiv ℝ ftilde p₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hinr]
    exact clm_smul_id_isInvertible hk
  let ψ : ℝ × ℝ → ℝ := hftilde.implicitFunction (by norm_num) hinv
  let chart : ℝ × ℝ → E := fun u => e (u, ψ u)
  have hψ_cd : ContDiffAt ℝ 2 ψ p₀.1 := hftilde.contDiffAt_implicitFunction (by norm_num) hinv
  have hψ_ev : ∀ᶠ u in 𝓝 p₀.1, f (chart u) = f y₀ := by
    filter_upwards [hftilde.eventually_apply_implicitFunction (by norm_num) hinv] with u hu
    simpa [ftilde, chart, p₀, e.apply_symm_apply] using hu
  have huniq : ∀ᶠ p in 𝓝 p₀, ftilde p = ftilde p₀ ↔ ψ p.1 = p.2 :=
    hftilde.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
  have hW_mem : {u : ℝ × ℝ | ContDiffAt ℝ 2 ψ u ∧ f (chart u) = f y₀} ∈ 𝓝 p₀.1 :=
    (hψ_cd.eventually (by norm_num)).and hψ_ev
  obtain ⟨W₀, hW₀_sub, hW₀_open, hp₀_W⟩ := mem_nhds_iff.mp hW_mem
  have hU_mem : {y : E | (ftilde (e.symm y) = ftilde p₀ ↔ ψ (e.symm y).1 = (e.symm y).2) ∧
      (e.symm y).1 ∈ W₀} ∈ 𝓝 y₀ := by
    have h1 := e.symm.continuous.continuousAt.preimage_mem_nhds huniq
    have h2 : {y : E | (e.symm y).1 ∈ W₀} ∈ 𝓝 y₀ :=
      (continuous_fst.comp e.symm.continuous).continuousAt.preimage_mem_nhds (hW₀_open.mem_nhds hp₀_W)
    exact Filter.inter_mem h1 h2
  obtain ⟨U₀, hU₀_sub, hU₀_open, hy₀_U⟩ := mem_nhds_iff.mp hU_mem
  refine ⟨U₀, W₀, chart, hU₀_open, hy₀_U, hW₀_open, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact (e.contDiff.contDiffAt.comp u (contDiffAt_id.prodMk (hW₀_sub hu).1)).contDiffWithinAt
  · intro u hu
    exact (hW₀_sub hu).2
  · intro u hu w₁ w₂ hw
    have hcd_c : DifferentiableAt ℝ chart u :=
      (e.contDiff.contDiffAt.comp u (contDiffAt_id.prodMk (hW₀_sub hu).1)).differentiableAt
        (by norm_num)
    let hL := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp e.symm.toContinuousLinearMap
    have hcomp := (hL.hasFDerivAt.comp u hcd_c.hasFDerivAt)
    have hfun_eq : (fun u' : ℝ × ℝ => hL (chart u')) = id := by
      ext u' <;> simp [hL, chart]
    have hid : HasFDerivAt (fun u' : ℝ × ℝ => hL (chart u')) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) u := by
      rw [hfun_eq]; exact hasFDerivAt_id u
    have heq := hcomp.unique hid
    have h1 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => M w₁) heq
    have h2 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => M w₂) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hw, h2]
  · intro y hy hfy
    obtain ⟨hiff, huW⟩ := hU₀_sub hy
    refine ⟨(e.symm y).1, huW, ?_⟩
    have hψ_eq : ψ (e.symm y).1 = (e.symm y).2 :=
      hiff.mp (by simpa [ftilde, p₀, e.apply_symm_apply] using hfy)
    simp only [chart, hψ_eq, Prod.mk.eta, e.apply_symm_apply]

lemma traceless_symm_eq_zero_of_ker_dim_two {H : E →L[ℝ] E}
    (hsym : H.toLinearMap.IsSymmetric)
    (htr : ∑ i : Fin 3, ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ = 0)
    {t₁ t₂ : E} (hli : LinearIndependent ℝ ![t₁, t₂])
    (h1 : H t₁ = 0) (h2 : H t₂ = 0) : H = 0 := by
  have ht1_ne : t₁ ≠ 0 := hli.ne_zero 0
  let w₁ : E := ‖t₁‖⁻¹ • t₁
  have hw₁_norm : ‖w₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht1_ne)]
  have hHw₁ : H w₁ = 0 := by simp [w₁, h1]
  let t₂' : E := t₂ - ⟪w₁, t₂⟫_ℝ • w₁
  have ht2'_ne : t₂' ≠ 0 := by
    intro h0
    set c : ℝ := ⟪w₁, t₂⟫_ℝ * ‖t₁‖⁻¹
    have hdep : t₂ = c • t₁ := by
      have : t₂ = ⟪w₁, t₂⟫_ℝ • w₁ := sub_eq_zero.mp h0
      rw [this, show w₁ = ‖t₁‖⁻¹ • t₁ from rfl, smul_smul]
    have hzero := (linearIndependent_iff'.mp hli) Finset.univ
      (fun i => if i = 0 then c else -1) (by
        rw [Fin.sum_univ_two]; simp [hdep])
    have := hzero 1 (Finset.mem_univ 1)
    norm_num at this
  let w₂ : E := ‖t₂'‖⁻¹ • t₂'
  have hw₂_norm : ‖w₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht2'_ne)]
  have hw12 : ⟪w₁, w₂⟫_ℝ = 0 := by
    simp [w₂, t₂', inner_smul_right, inner_sub_right, hw₁_norm]
  have hHw₂ : H w₂ = 0 := by
    simp [w₂, t₂', map_sub, map_smul, h2, hHw₁]
  have hfin : Module.finrank ℝ E = Fintype.card (Fin 3) := by simp [E]
  have horth : Orthonormal ℝ
      ((({0, 1} : Finset (Fin 3)) : Set (Fin 3)).restrict
        (fun i => if i = 0 then w₁ else if i = 1 then w₂ else 0)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · dsimp [Set.restrict]; simp [real_inner_self_eq_norm_sq, hw₁_norm]
    · dsimp [Set.restrict]; simp [hw12]
    · dsimp [Set.restrict]
      rw [real_inner_comm]
      exact hw12
    · dsimp [Set.restrict]; simp [real_inner_self_eq_norm_sq, hw₂_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hfin
  have hb0 : b 0 = w₁ := by
    have := hb (0 : Fin 3) (by simp)
    simpa [Set.restrict_apply] using this
  have hb1 : b 1 = w₂ := by
    have := hb (1 : Fin 3) (by simp)
    simpa [Set.restrict_apply] using this
  have hHb0 : H (b 0) = 0 := by rw [hb0]; exact hHw₁
  have hHb1 : H (b 1) = 0 := by rw [hb1]; exact hHw₂
  have htr_b := trace_eq_onb H b
  rw [htr, Fin.sum_univ_three, hHb0, hHb1, inner_zero_left, inner_zero_left, zero_add, zero_add] at htr_b
  have hHb2_0 : ⟪b 0, H (b 2)⟫_ℝ = 0 := by
    have h := hsym (b 2) (b 0)
    simpa [ContinuousLinearMap.coe_coe, hHb0, real_inner_comm] using h
  have hHb2_1 : ⟪b 1, H (b 2)⟫_ℝ = 0 := by
    have h := hsym (b 2) (b 1)
    simpa [ContinuousLinearMap.coe_coe, hHb1, real_inner_comm] using h
  have hHb2_2 : ⟪b 2, H (b 2)⟫_ℝ = 0 := by rw [real_inner_comm]; exact htr_b
  have hHb2 : H (b 2) = 0 := by
    have hexp := (b.sum_repr' (H (b 2))).symm
    rw [Fin.sum_univ_three, hHb2_0, hHb2_1, hHb2_2] at hexp
    simpa using hexp
  ext v
  have hv := (b.sum_repr' v).symm
  rw [hv, map_sum]
  simp only [map_smul, Fin.sum_univ_three, hHb0, hHb1, hHb2, smul_zero, add_zero, zero_apply]

private lemma compact_horiz_isolated_null {K : Set (ℝ × ℝ)} (hK : IsCompact K) (q₁ q₂ : ℚ) :
    volume {p : ℝ × ℝ | p ∈ K ∧ (q₁ : ℝ) < p.1 ∧ p.1 < q₂ ∧
      ∀ u : ℝ, (q₁ : ℝ) ≤ u → u ≤ q₂ → (u, p.2) ∈ K → u = p.1} = 0 := by
  let B : Set ℝ := ⋃ n : ℕ, {y : ℝ | ∃ x₁ x₂ : ℝ, (q₁ : ℝ) ≤ x₁ ∧ x₂ ≤ (q₂ : ℝ) ∧
    x₁ + (1 : ℝ) / (n + 1 : ℕ) ≤ x₂ ∧ (x₁, y) ∈ K ∧ (x₂, y) ∈ K}
  have hB_meas : MeasurableSet B := by
    refine MeasurableSet.iUnion fun n => ?_
    have hcomp : IsCompact {t : (ℝ × ℝ) × ℝ | (q₁ : ℝ) ≤ t.1.1 ∧ t.1.2 ≤ (q₂ : ℝ) ∧
        t.1.1 + (1 : ℝ) / (n + 1 : ℕ) ≤ t.1.2 ∧ (t.1.1, t.2) ∈ K ∧ (t.1.2, t.2) ∈ K} := by
      have hbox : IsCompact ((Icc (q₁ : ℝ) (q₂ : ℝ) ×ˢ Icc (q₁ : ℝ) (q₂ : ℝ)) ×ˢ
          (Prod.snd '' K)) :=
        ((isCompact_Icc.prod isCompact_Icc).prod (hK.image continuous_snd))
      refine hbox.of_isClosed_subset ?_ ?_
      · have hc1 : IsClosed {t : (ℝ × ℝ) × ℝ | (q₁ : ℝ) ≤ t.1.1} :=
          isClosed_le continuous_const (continuous_fst.comp continuous_fst)
        have hc2 : IsClosed {t : (ℝ × ℝ) × ℝ | t.1.2 ≤ (q₂ : ℝ)} :=
          isClosed_le (continuous_snd.comp continuous_fst) continuous_const
        have hc3 : IsClosed {t : (ℝ × ℝ) × ℝ | t.1.1 + (1 : ℝ) / (n + 1 : ℕ) ≤ t.1.2} :=
          isClosed_le ((continuous_fst.comp continuous_fst).add continuous_const)
            (continuous_snd.comp continuous_fst)
        have hc4 : IsClosed {t : (ℝ × ℝ) × ℝ | (t.1.1, t.2) ∈ K} :=
          hK.isClosed.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
        have hc5 : IsClosed {t : (ℝ × ℝ) × ℝ | (t.1.2, t.2) ∈ K} :=
          hK.isClosed.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        exact hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))
      · rintro ⟨⟨x₁, x₂⟩, y⟩ ⟨h1, h2, h3, h4, h5⟩
        have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1 : ℕ) := by positivity
        exact ⟨⟨⟨h1, by linarith⟩, ⟨by linarith, h2⟩⟩, ⟨(x₁, y), h4, rfl⟩⟩
    have himg : IsCompact (Prod.snd '' {t : (ℝ × ℝ) × ℝ | (q₁ : ℝ) ≤ t.1.1 ∧ t.1.2 ≤ (q₂ : ℝ) ∧
        t.1.1 + (1 : ℝ) / (n + 1 : ℕ) ≤ t.1.2 ∧ (t.1.1, t.2) ∈ K ∧ (t.1.2, t.2) ∈ K}) :=
      hcomp.image continuous_snd
    convert himg.isClosed.measurableSet using 1
    ext y
    simp only [mem_image, mem_setOf_eq, Prod.exists]
    constructor
    · rintro ⟨x₁, x₂, h1, h2, h3, h4, h5⟩; exact ⟨x₁, x₂, y, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    · rintro ⟨x₁, x₂, y', ⟨h1, h2, h3, h4, h5⟩, rfl⟩; exact ⟨x₁, x₂, h1, h2, h3, h4, h5⟩
  let Eset : Set (ℝ × ℝ) := K ∩ (Ioo (q₁ : ℝ) (q₂ : ℝ) ×ˢ Bᶜ)
  have hE_meas : MeasurableSet Eset :=
    hK.isClosed.measurableSet.inter (measurableSet_Ioo.prod hB_meas.compl)
  have hE_vol : volume Eset = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    rw [Measure.prod_apply_symm hE_meas]
    apply lintegral_eq_zero_iff (_root_.measurable_measure_prodMk_right hE_meas) |>.mpr
    refine Eventually.of_forall fun y => ?_
    have hsub : {x : ℝ | (x, y) ∈ Eset}.Subsingleton := by
      intro x₁ hx₁ x₂ hx₂
      by_contra hne
      wlog hlt : x₁ < x₂ generalizing x₁ x₂
      · exact this hx₂ hx₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      apply hx₁.2.2
      refine mem_iUnion.mpr ⟨n, x₁, x₂, hx₁.2.1.1.le, hx₂.2.1.2.le, ?_, hx₁.1, hx₂.1⟩
      push_cast; linarith
    exact hsub.countable.measure_zero volume
  refine measure_mono_null ?_ hE_vol
  rintro ⟨x, y⟩ ⟨hxK, h1, h2, huniq⟩
  refine ⟨hxK, ⟨h1, h2⟩, ?_⟩
  intro hyB
  obtain ⟨n, x₁, x₂, hq1, hq2, hgap, hx1, hx2⟩ := mem_iUnion.mp hyB
  have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1 : ℕ) := by positivity
  have he1 : x₁ = x := huniq x₁ hq1 (by linarith) hx1
  have he2 : x₂ = x := huniq x₂ (by linarith) hq2 hx2
  linarith

/-- Fubini lemma: a compact subset `K ⊆ ℝ × ℝ` with no point that is a limit point along both
coordinate axes has 2D Lebesgue measure zero. -/
lemma compact_null_of_no_both_limit {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hno : ∀ p ∈ K, ¬ (p.1 ∈ closure ({u : ℝ | (u, p.2) ∈ K} \ {p.1}) ∧
      p.2 ∈ closure ({v : ℝ | (p.1, v) ∈ K} \ {p.2}))) :
    volume K = 0 := by
  have vert_null : ∀ (q₁ q₂ : ℚ),
      volume {p : ℝ × ℝ | p ∈ K ∧ (q₁ : ℝ) < p.2 ∧ p.2 < q₂ ∧
        ∀ v : ℝ, (q₁ : ℝ) ≤ v → v ≤ q₂ → (p.1, v) ∈ K → v = p.2} = 0 := by
    intro q₁ q₂
    let K' : Set (ℝ × ℝ) := Prod.swap '' K
    have hK' : IsCompact K' := hK.image continuous_swap
    have hswap_pres : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
      Measure.measurePreserving_swap
    have hnull' := compact_horiz_isolated_null hK' q₁ q₂
    have hsub : {p : ℝ × ℝ | p ∈ K ∧ (q₁ : ℝ) < p.2 ∧ p.2 < q₂ ∧
        ∀ v : ℝ, (q₁ : ℝ) ≤ v → v ≤ q₂ → (p.1, v) ∈ K → v = p.2} ⊆
        Prod.swap ⁻¹' {p : ℝ × ℝ | p ∈ K' ∧ (q₁ : ℝ) < p.1 ∧ p.1 < q₂ ∧
          ∀ u : ℝ, (q₁ : ℝ) ≤ u → u ≤ q₂ → (u, p.2) ∈ K' → u = p.1} := by
      rintro ⟨x, y⟩ ⟨hxy, h1, h2, hu⟩
      refine ⟨⟨(x, y), hxy, rfl⟩, h1, h2, ?_⟩
      intro u hu1 hu2 huK'
      obtain ⟨⟨a, b⟩, hab, heq⟩ := huK'
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hu b hu1 hu2 hab
    have hpre : volume (Prod.swap ⁻¹' {p : ℝ × ℝ | p ∈ K' ∧ (q₁ : ℝ) < p.1 ∧ p.1 < q₂ ∧
        ∀ u : ℝ, (q₁ : ℝ) ≤ u → u ≤ q₂ → (u, p.2) ∈ K' → u = p.1}) = 0 := by
      rw [hswap_pres.measure_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding]
      exact hnull'
    exact measure_mono_null hsub hpre
  have hcov : K ⊆ (⋃ (q : ℚ × ℚ), {p : ℝ × ℝ | p ∈ K ∧ (q.1 : ℝ) < p.1 ∧ p.1 < q.2 ∧
        ∀ u : ℝ, (q.1 : ℝ) ≤ u → u ≤ q.2 → (u, p.2) ∈ K → u = p.1}) ∪
      (⋃ (q : ℚ × ℚ), {p : ℝ × ℝ | p ∈ K ∧ (q.1 : ℝ) < p.2 ∧ p.2 < q.2 ∧
        ∀ v : ℝ, (q.1 : ℝ) ≤ v → v ≤ q.2 → (p.1, v) ∈ K → v = p.2}) := by
    intro p hp
    have h := hno p hp
    rw [not_and_or] at h
    rcases h with h1 | h2
    · left
      rw [Metric.mem_closure_iff] at h1
      push Not at h1
      obtain ⟨ε, hε, hball⟩ := h1
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show p.1 - ε < p.1 by linarith)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show p.1 < p.1 + ε by linarith)
      refine mem_iUnion.mpr ⟨(q₁, q₂), hp, hq₁b, hq₂a, ?_⟩
      intro u hu1 hu2 huK
      by_contra hne
      have hd : dist p.1 u < ε := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact not_lt_of_ge (hball u ⟨huK, hne⟩) hd
    · right
      rw [Metric.mem_closure_iff] at h2
      push Not at h2
      obtain ⟨ε, hε, hball⟩ := h2
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show p.2 - ε < p.2 by linarith)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show p.2 < p.2 + ε by linarith)
      refine mem_iUnion.mpr ⟨(q₁, q₂), hp, hq₁b, hq₂a, ?_⟩
      intro v hv1 hv2 hvK
      by_contra hne
      have hd : dist p.2 v < ε := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact not_lt_of_ge (hball v ⟨hvK, hne⟩) hd
  refine measure_mono_null hcov (measure_union_null ?_ ?_)
  · exact measure_iUnion_null fun q => compact_horiz_isolated_null hK q.1 q.2
  · exact measure_iUnion_null fun q => vert_null q.1 q.2

lemma deriv_eq_zero_of_mem_closure_zeros {F : ℝ → E →L[ℝ] ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdiff : HasDerivAt F (deriv F t₀) t₀) (hzero : ∀ t ∈ s, F t = 0)
    (ht₀ : t₀ ∈ s) (hlim : t₀ ∈ closure (s \ {t₀})) :
    deriv F t₀ = 0 := by
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, F t = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, ht₀V, hV_sub⟩ := hU
    rw [mem_closure_iff] at hlim
    obtain ⟨t, htV, hts, htne⟩ := hlim V hV_open ht₀V
    exact ⟨t, hV_sub ⟨htV, htne⟩, hzero t hts⟩
  have hslope : Tendsto (fun t => (t - t₀)⁻¹ • (F t - F t₀)) (𝓝[≠] t₀) (𝓝 (deriv F t₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hdiff
  have hfreq0 : ∃ᶠ t in 𝓝[≠] t₀, (t - t₀)⁻¹ • (F t - F t₀) = 0 := by
    refine hfreq.mono fun t ht => ?_
    simp [ht, hzero t₀ ht₀]
  have hlim_eq : deriv F t₀ = 0 := by
    by_contra hne
    have hmem : {L : E →L[ℝ] ℝ | L ≠ 0} ∈ 𝓝 (deriv F t₀) :=
      isOpen_compl_singleton.mem_nhds hne
    have hev := hslope hmem
    exact (hfreq0.and_eventually hev).exists.elim fun t ⟨h1, h2⟩ => h2 h1
  exact hlim_eq

private lemma open_cover_rational_closedBalls {W₁ : Set (ℝ × ℝ)} (hW₁_open : IsOpen W₁) :
    W₁ ⊆ ⋃ q ∈ {q : (ℚ × ℚ) × ℚ |
        0 < q.2 ∧ Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ) ⊆ W₁},
      Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ) := by
  intro u hu
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW₁_open u hu
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show u.1 - r / 4 < u.1 by linarith)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show u.2 - r / 4 < u.2 by linarith)
  obtain ⟨qr, hqra, hqrb⟩ := exists_rat_btwn (show r / 3 < r / 2 by linarith)
  have hqr_pos : (0 : ℚ) < qr := by exact_mod_cast (show (0 : ℝ) < (qr : ℝ) by linarith)
  have hdist_u : dist u ((q₁ : ℝ), (q₂ : ℝ)) < (qr : ℝ) := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
  have hcb_sub : Metric.closedBall ((q₁ : ℝ), (q₂ : ℝ)) (qr : ℝ) ⊆ W₁ := by
    intro v hv
    apply hball
    rw [Metric.mem_ball]
    calc dist v u ≤ dist v ((q₁ : ℝ), (q₂ : ℝ)) + dist ((q₁ : ℝ), (q₂ : ℝ)) u := dist_triangle ..
      _ ≤ (qr : ℝ) + dist u ((q₁ : ℝ), (q₂ : ℝ)) := by
          rw [dist_comm u]; linarith [Metric.mem_closedBall.mp hv]
      _ < r := by linarith
  exact mem_biUnion (show ((q₁, q₂), qr) ∈ _ from ⟨hqr_pos, hcb_sub⟩)
    (Metric.mem_closedBall.mpr hdist_u.le)

lemma local_stratum_null {h : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hh_an : AnalyticOnNhd ℝ h Ω) (hh_harm : IsHarmonicOn h Ω)
    (e₀ u₁ u₂ x : E) (i j : Fin 3) {y₀ : E}
    (hy₀Ω : y₀ ∈ Ω) (hy₀e : ⟪e₀, y₀ - x⟫_ℝ ≠ 0)
    (hzero_y₀ : pderiv j h y₀ = 0)
    (hdiff_nz : pderiv i (pderiv j h) y₀ ≠ 0) :
    ∃ U₁ : Set E, IsOpen U₁ ∧ y₀ ∈ U₁ ∧
      volume (projParam e₀ u₁ u₂ x ''
        (U₁ ∩ {y ∈ Ω | ⟪e₀, y - x⟫_ℝ ≠ 0 ∧ ∀ r : Fin 3, pderiv r h y = 0})) = 0 := by
  let f : E → ℝ := pderiv j h
  have hf_an : AnalyticOnNhd ℝ f Ω := analyticOnNhd_pderiv hΩ hh_an j
  have hf_cd2 : ContDiffAt ℝ 2 f y₀ := (hf_an y₀ hy₀Ω).contDiffAt.of_le le_top
  obtain ⟨U₀, W₀, chart, hU₀_open, hy₀_U₀, hW₀_open, hchart_cd, hchart_f, hchart_inj, hchart_cov⟩ :=
    local_graph_chart hf_cd2 hdiff_nz
  have hpi_open : IsOpen {y ∈ Ω | pderiv i f y ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyΩ, hynz⟩
    have hc : ContinuousAt (pderiv i f) y := (analyticOnNhd_pderiv hΩ hf_an i y hyΩ).continuousAt
    exact Filter.inter_mem (hΩ.mem_nhds hyΩ) (hc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hynz))
  let U₁ : Set E := U₀ ∩ Ω ∩ {y : E | ⟪e₀, y - x⟫_ℝ ≠ 0} ∩ {y ∈ Ω | pderiv i f y ≠ 0}
  have hU₁_open : IsOpen U₁ :=
    ((hU₀_open.inter hΩ).inter
      (isOpen_compl_singleton.preimage (continuous_const.inner (continuous_id.sub continuous_const)))).inter hpi_open
  have hy₀_U₁ : y₀ ∈ U₁ := ⟨⟨⟨hy₀_U₀, hy₀Ω⟩, hy₀e⟩, hy₀Ω, hdiff_nz⟩
  -- Shrink W₀ to W₁ = W₀ ∩ chart ⁻¹' U₁
  let W₁ : Set (ℝ × ℝ) := W₀ ∩ chart ⁻¹' U₁
  have hW₁_open : IsOpen W₁ := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨huW, huU⟩
    have hc : ContinuousAt chart u := ((hchart_cd u huW).contDiffAt (hW₀_open.mem_nhds huW)).continuousAt
    exact Filter.inter_mem (hW₀_open.mem_nhds huW) (hc.preimage_mem_nhds (hU₁_open.mem_nhds huU))
  let A : Set (ℝ × ℝ) := {u ∈ W₁ | ∀ r : Fin 3, pderiv r h (chart u) = 0}
  -- First show A has 2D measure zero by covering with compact subsets K ⊆ A
  have hA_vol : volume A = 0 := by
    let balls : Set ((ℚ × ℚ) × ℚ) :=
      {q | 0 < q.2 ∧ Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ) ⊆ W₁}
    have hA_sub : A ⊆ ⋃ q ∈ balls, A ∩ Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ) := by
      intro u hu
      obtain ⟨q, hq, huq⟩ := mem_iUnion₂.mp (open_cover_rational_closedBalls hW₁_open hu.1)
      exact mem_biUnion hq ⟨hu, huq⟩
    refine measure_mono_null hA_sub ((measure_biUnion_null_iff (Set.to_countable balls)).mpr fun q hq => ?_)
    let K : Set (ℝ × ℝ) := A ∩ Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)
    have hK_comp : IsCompact K := by
      refine (isCompact_closedBall _ _).of_isClosed_subset ?_ inter_subset_right
      have hcb_eq : K = Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ) ∩
          ⋂ r : Fin 3, {u | pderiv r h (chart u) = 0} := by
        ext u
        simp only [K, A, mem_inter_iff, mem_ofPred_eq, mem_iInter]
        constructor
        · rintro ⟨⟨_, hall⟩, hcb⟩; exact ⟨hcb, hall⟩
        · rintro ⟨hcb, hall⟩; exact ⟨⟨hq.2 hcb, hall⟩, hcb⟩
      rw [hcb_eq]
      have hclosed_each : ∀ r : Fin 3, IsClosed (Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ) ∩
          {u | pderiv r h (chart u) = 0}) := by
        intro r
        have hcont : ContinuousOn (fun u => pderiv r h (chart u))
            (Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)) := by
          intro u hu
          have huW₁ := hq.2 hu
          have h1 : ContinuousAt (pderiv r h) (chart u) :=
            (analyticOnNhd_pderiv hΩ hh_an r (chart u) huW₁.2.1.1.2).continuousAt
          have h2 : ContinuousAt chart u :=
            ((hchart_cd u huW₁.1).contDiffAt (hW₀_open.mem_nhds huW₁.1)).continuousAt
          exact (h1.comp h2).continuousWithinAt
        exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
      have heq_inter : Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ) ∩
          ⋂ r : Fin 3, {u | pderiv r h (chart u) = 0} =
          ⋂ r : Fin 3, (Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ) ∩
            {u | pderiv r h (chart u) = 0}) := by
        ext u
        simp only [mem_inter_iff, mem_iInter]
        exact ⟨fun ⟨h1, h2⟩ r => ⟨h1, h2 r⟩, fun h => ⟨(h 0).1, fun r => (h r).2⟩⟩
      rw [heq_inter]
      exact isClosed_iInter hclosed_each
    apply compact_null_of_no_both_limit hK_comp
    rintro u huK ⟨hlim1, hlim2⟩
    have huW₁ : u ∈ W₁ := huK.1.1
    have hcu_Ω : chart u ∈ Ω := huW₁.2.1.1.2
    have hfd_zero_K : ∀ u' ∈ K, fderiv ℝ h (chart u') = 0 := by
      intro u' hu'
      ext v
      have hdecomp : v = ∑ r : Fin 3, (v r) • EuclideanSpace.single r 1 := by
        ext k; fin_cases k <;> simp [Fin.sum_univ_three, EuclideanSpace.single_apply]
      rw [hdecomp, map_sum]
      simp only [map_smul, smul_eq_mul, ContinuousLinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro r _
      have hr0 := hu'.1.2 r
      simp [pderiv] at hr0
      rw [hr0, mul_zero]
    have hcd_h : ContDiffAt ℝ 2 h (chart u) := (hh_an (chart u) hcu_Ω).contDiffAt.of_le le_top
    have hcd_chart : ContDiffAt ℝ 2 chart u := (hchart_cd u huW₁.1).contDiffAt (hW₀_open.mem_nhds huW₁.1)
    have hF_fd : HasFDerivAt (fun u' : ℝ × ℝ => fderiv ℝ h (chart u'))
        ((fderiv ℝ (fderiv ℝ h) (chart u)).comp (fderiv ℝ chart u)) u :=
      ((hcd_h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp u
        (hcd_chart.differentiableAt (by norm_num)).hasFDerivAt
    -- Differentiate along axis 1 and axis 2
    have haxis1 : HasDerivAt (fun s : ℝ => fderiv ℝ h (chart (s, u.2)))
        (fderiv ℝ (fderiv ℝ h) (chart u) (fderiv ℝ chart u (1, 0))) u.1 := by
      have hl : HasDerivAt (fun s : ℝ => (s, u.2)) ((1 : ℝ), (0 : ℝ)) u.1 :=
        (hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2)
      have hF_fd' : HasFDerivAt (fun u' : ℝ × ℝ => fderiv ℝ h (chart u'))
          ((fderiv ℝ (fderiv ℝ h) (chart u)).comp (fderiv ℝ chart u)) (u.1, u.2) := hF_fd
      exact HasFDerivAt.comp_hasDerivAt (l := fun u' : ℝ × ℝ => fderiv ℝ h (chart u')) u.1 hF_fd' hl
    have haxis2 : HasDerivAt (fun s : ℝ => fderiv ℝ h (chart (u.1, s)))
        (fderiv ℝ (fderiv ℝ h) (chart u) (fderiv ℝ chart u (0, 1))) u.2 := by
      have hl : HasDerivAt (fun s : ℝ => (u.1, s)) ((0 : ℝ), (1 : ℝ)) u.2 :=
        (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2)
      have hF_fd' : HasFDerivAt (fun u' : ℝ × ℝ => fderiv ℝ h (chart u'))
          ((fderiv ℝ (fderiv ℝ h) (chart u)).comp (fderiv ℝ chart u)) (u.1, u.2) := hF_fd
      exact HasFDerivAt.comp_hasDerivAt (l := fun u' : ℝ × ℝ => fderiv ℝ h (chart u')) u.2 hF_fd' hl
    have hk1 : fderiv ℝ (fderiv ℝ h) (chart u) (fderiv ℝ chart u (1, 0)) = 0 := by
      rw [← haxis1.deriv]
      exact deriv_eq_zero_of_mem_closure_zeros (haxis1.deriv ▸ haxis1)
        (fun s hs => hfd_zero_K (s, u.2) hs) huK hlim1
    have hk2 : fderiv ℝ (fderiv ℝ h) (chart u) (fderiv ℝ chart u (0, 1)) = 0 := by
      rw [← haxis2.deriv]
      exact deriv_eq_zero_of_mem_closure_zeros (haxis2.deriv ▸ haxis2)
        (fun s hs => hfd_zero_K (u.1, s) hs) huK hlim2
    -- Convert fderiv (fderiv h) (chart u) : E →L[ℝ] Dual to symmetric traceless H : E →L[ℝ] E
    let H : E →L[ℝ] E := ((toDual ℝ E).symm.toContinuousLinearMap).comp (fderiv ℝ (fderiv ℝ h) (chart u))
    have hH_inner : ∀ v w : E, ⟪H v, w⟫_ℝ = fderiv ℝ (fderiv ℝ h) (chart u) v w := by
      intro v w
      simp [H, real_inner_comm]
    have hH_symm : H.toLinearMap.IsSymmetric := by
      intro v w
      simp only [ContinuousLinearMap.coe_coe, hH_inner]
      rw [real_inner_comm, hH_inner]
      exact hcd_h.isSymmSndFDerivAt (by simp) v w
    have hH_trace : ∑ r : Fin 3, ⟪H (EuclideanSpace.single r 1), EuclideanSpace.single r 1⟫_ℝ = 0 := by
      have hterm : ∀ r : Fin 3, ⟪H (EuclideanSpace.single r 1), EuclideanSpace.single r 1⟫_ℝ =
          pderiv r (pderiv r h) (chart u) := by
        intro r
        rw [hH_inner]
        have hfd : HasFDerivAt (pderiv r h)
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)).comp
              (fderiv ℝ (fderiv ℝ h) (chart u))) (chart u) := by
          change HasFDerivAt
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)) ∘ fderiv ℝ h) _ (chart u)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)).hasFDerivAt.comp (chart u)
            ((hcd_h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        simp [pderiv, hfd.fderiv]
      simp_rw [hterm]
      exact hh_harm (chart u) hcu_Ω
    have hli : LinearIndependent ℝ ![fderiv ℝ chart u (1, 0), fderiv ℝ chart u (0, 1)] := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum
      have hsum2 : c 0 • fderiv ℝ chart u (1, 0) + c 1 • fderiv ℝ chart u (0, 1) = 0 := by
        simpa [Fin.sum_univ_two] using hsum
      have hlin : fderiv ℝ chart u (c 0, c 1) = 0 := by
        have hpair : ((c 0, c 1) : ℝ × ℝ) = c 0 • ((1 : ℝ), (0 : ℝ)) + c 1 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hpair, map_add, map_smul, map_smul]
        exact hsum2
      have h0 := hchart_inj u huW₁.1 (hlin.trans (map_zero _).symm)
      intro k
      fin_cases k
      · exact congrArg Prod.fst h0
      · exact congrArg Prod.snd h0
    have hH_zero : H = 0 := traceless_symm_eq_zero_of_ker_dim_two hH_symm hH_trace hli
      (by simp [H, hk1]) (by simp [H, hk2])
    -- Contradiction with pderiv i f (chart u) ≠ 0!
    have hne_ij : pderiv i f (chart u) ≠ 0 := huW₁.2.2.2
    apply hne_ij
    have hfd_f : HasFDerivAt f
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ h) (chart u))) (chart u) := by
      change HasFDerivAt
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ h) _ (chart u)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp (chart u)
        ((hcd_h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have heq_p : pderiv i f (chart u) = ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
      rw [hH_inner]; simp [pderiv, hfd_f.fderiv]
    rw [heq_p, hH_zero]; simp
  -- Map A under P = projParam ∘ chart
  refine ⟨U₁, hU₁_open, hy₀_U₁, ?_⟩
  let P : ℝ × ℝ → ℝ × ℝ := projParam e₀ u₁ u₂ x ∘ chart
  have hP_diff : DifferentiableOn ℝ P A := by
    intro u hu
    have huW₁ := hu.1
    have h1 := ((projParam_contDiffAt e₀ u₁ u₂ x huW₁.2.1.2).differentiableAt (by norm_num))
    have h2 := ((hchart_cd u huW₁.1).contDiffAt (hW₀_open.mem_nhds huW₁.1)).differentiableAt
      (by norm_num)
    exact (h1.comp u h2).differentiableWithinAt
  have hP_null : volume (P '' A) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hP_diff hA_vol
  refine measure_mono_null ?_ hP_null
  rintro t ⟨y, ⟨hyU₁, hyΩ, hye, hallr⟩, rfl⟩
  have hfy : f y = f y₀ := by
    simp [f, hallr j, hzero_y₀]
  obtain ⟨u, huW₀, hcu⟩ := hchart_cov y hyU₁.1.1.1 hfy
  refine ⟨u, ⟨⟨huW₀, show chart u ∈ U₁ by rw [hcu]; exact hyU₁⟩,
    fun r => by rw [hcu]; exact hallr r⟩, ?_⟩
  simp [P, hcu]

lemma local_regular_tangency_null {g : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hg_an : AnalyticOnNhd ℝ g Ω) (e₀ u₁ u₂ x : E) {y₀ : E}
    (hy₀Ω : y₀ ∈ Ω) (hy₀e : ⟪e₀, y₀ - x⟫_ℝ ≠ 0) (hg0 : g y₀ = 0)
    (hfd_nz : fderiv ℝ g y₀ ≠ 0) :
    ∃ U₁ : Set E, IsOpen U₁ ∧ y₀ ∈ U₁ ∧
      volume (projParam e₀ u₁ u₂ x ''
        (U₁ ∩ {y ∈ Ω | ⟪e₀, y - x⟫_ℝ ≠ 0 ∧ g y = 0 ∧ fderiv ℝ g y ≠ 0 ∧
          fderiv ℝ g y (y - x) = 0})) = 0 := by
  have hk_ex : ∃ k : Fin 3, pderiv k g y₀ ≠ 0 := by
    by_contra! hall
    apply hfd_nz
    ext v
    have hdecomp : v = ∑ k : Fin 3, (v k) • EuclideanSpace.single k 1 := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single_apply]
    rw [hdecomp, map_sum]
    simp only [map_smul, smul_eq_mul, ContinuousLinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hk0 := hall k
    simp [pderiv] at hk0
    rw [hk0, mul_zero]
  obtain ⟨k, hk⟩ := hk_ex
  have hg_cd2 : ContDiffAt ℝ 2 g y₀ := (hg_an y₀ hy₀Ω).contDiffAt.of_le le_top
  obtain ⟨U₀, W₀, chart, hU₀_open, hy₀_U₀, hW₀_open, hchart_cd, hchart_g, hchart_inj, hchart_cov⟩ :=
    local_graph_chart hg_cd2 hk
  let U₁ : Set E := U₀ ∩ Ω ∩ {y : E | ⟪e₀, y - x⟫_ℝ ≠ 0}
  have hU₁_open : IsOpen U₁ :=
    (hU₀_open.inter hΩ).inter
      (isOpen_compl_singleton.preimage (continuous_const.inner (continuous_id.sub continuous_const)))
  have hy₀_U₁ : y₀ ∈ U₁ := ⟨⟨hy₀_U₀, hy₀Ω⟩, hy₀e⟩
  let W₁ : Set (ℝ × ℝ) := W₀ ∩ chart ⁻¹' U₁
  let P : ℝ × ℝ → ℝ × ℝ := projParam e₀ u₁ u₂ x ∘ chart
  let badW : Set (ℝ × ℝ) := {u ∈ W₁ | fderiv ℝ g (chart u) ≠ 0 ∧
    fderiv ℝ g (chart u) (chart u - x) = 0}
  have hP_null : volume (P '' badW) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun u => fderiv ℝ P u)
    · intro u hu
      have huW₁ := hu.1
      have h1 := ((projParam_contDiffAt e₀ u₁ u₂ x huW₁.2.2).differentiableAt (by norm_num))
      have h2 := ((hchart_cd u huW₁.1).contDiffAt (hW₀_open.mem_nhds huW₁.1)).differentiableAt
        (by norm_num)
      exact (h1.comp u h2).hasFDerivAt.hasFDerivWithinAt
    · intro u hu
      have huW₁ := hu.1
      have hy_Ω : chart u ∈ Ω := huW₁.2.1.2
      have hy_e : ⟪e₀, chart u - x⟫_ℝ ≠ 0 := huW₁.2.2
      have hcd_c : DifferentiableAt ℝ chart u :=
        ((hchart_cd u huW₁.1).contDiffAt (hW₀_open.mem_nhds huW₁.1)).differentiableAt (by norm_num)
      have hcd_g : DifferentiableAt ℝ g (chart u) := (hg_an (chart u) hy_Ω).differentiableAt
      have hcd_p : DifferentiableAt ℝ (projParam e₀ u₁ u₂ x) (chart u) :=
        (projParam_contDiffAt e₀ u₁ u₂ x hy_e).differentiableAt (by norm_num)
      -- Show range(fderiv chart u) ⊆ ker(fderiv g (chart u))
      have hsub_ker : LinearMap.range (fderiv ℝ chart u).toLinearMap ≤
          LinearMap.ker (fderiv ℝ g (chart u)).toLinearMap := by
        rintro v ⟨w, rfl⟩
        rw [LinearMap.mem_ker]
        have hcomp_const : (g ∘ chart) =ᶠ[𝓝 u] fun _ => g y₀ := by
          filter_upwards [hW₀_open.mem_nhds huW₁.1] with u' hu'
          exact hchart_g u' hu'
        have h1 := hcd_g.hasFDerivAt.comp u hcd_c.hasFDerivAt
        have h2 : HasFDerivAt (g ∘ chart) 0 u :=
          (hasFDerivAt_const (𝕜 := ℝ) (g y₀) u).congr_of_eventuallyEq hcomp_const
        have h0 := h1.unique h2
        simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) h0
      -- Both have dimension 2, so range(fderiv chart u) = ker(fderiv g (chart u))!
      have hdim_range : Module.finrank ℝ (LinearMap.range (fderiv ℝ chart u).toLinearMap) = 2 := by
        rw [LinearMap.finrank_range_of_inj (hchart_inj u huW₁.1), Module.finrank_prod,
          Module.finrank_self ℝ]
      have hdim_ker : Module.finrank ℝ (LinearMap.ker (fderiv ℝ g (chart u)).toLinearMap) = 2 := by
        have hsurj : Function.Surjective (fderiv ℝ g (chart u)).toLinearMap := by
          obtain ⟨z, hz⟩ : ∃ z : E, fderiv ℝ g (chart u) z ≠ 0 := by
            by_contra! h0; exact hu.2.1 (by ext z; exact h0 z)
          intro r
          refine ⟨(r / fderiv ℝ g (chart u) z) • z, ?_⟩
          simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
          exact div_mul_cancel₀ r hz
        have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ g (chart u)).toLinearMap
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top ℝ ℝ] at hrk
        have hE : Module.finrank ℝ E = 3 := by simp [E]
        have hR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
        omega
      have heq_sub : LinearMap.range (fderiv ℝ chart u).toLinearMap =
          LinearMap.ker (fderiv ℝ g (chart u)).toLinearMap :=
        Submodule.eq_of_le_of_finrank_eq hsub_ker (hdim_range.trans hdim_ker.symm)
      have hrad_mem : chart u - x ∈ LinearMap.range (fderiv ℝ chart u).toLinearMap := by
        rw [heq_sub, LinearMap.mem_ker]
        exact hu.2.2
      obtain ⟨w, hw⟩ := hrad_mem
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hsub0 : chart u - x = 0 := by rw [← hw, hw0, map_zero]
        apply hy_e
        rw [hsub0, inner_zero_right]
      have hPw : fderiv ℝ P u w = 0 := by
        have hcomp := (hcd_p.hasFDerivAt.comp u hcd_c.hasFDerivAt).fderiv
        rw [show P = projParam e₀ u₁ u₂ x ∘ chart from rfl, hcomp, ContinuousLinearMap.comp_apply]
        change fderiv ℝ (projParam e₀ u₁ u₂ x) (chart u) ((fderiv ℝ chart u).toLinearMap w) = 0
        rw [hw]
        exact fderiv_projParam_radial e₀ u₁ u₂ x hy_e
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr fun hker =>
        hw_ne ((LinearMap.ker_eq_bot.mp hker) (hPw.trans (map_zero _).symm))
  refine ⟨U₁, hU₁_open, hy₀_U₁, measure_mono_null ?_ hP_null⟩
  rintro t ⟨y, ⟨hyU₁, hyΩ, hye, hgy, hfd_y, hrad_y⟩, rfl⟩
  obtain ⟨u, huW₀, hcu⟩ := hchart_cov y hyU₁.1.1 (hgy.trans hg0.symm)
  refine ⟨u, ⟨⟨huW₀, show chart u ∈ U₁ by rw [hcu]; exact hyU₁⟩,
    by rw [hcu]; exact hfd_y, by rw [hcu]; exact hrad_y⟩, ?_⟩
  simp [P, hcu]

end GenericDirection

theorem exists_generic_direction {n : ℕ} (q' : Fin n → ℝ) (a' : Fin n → E)
    (S : Finset E) (hS : ∀ x ∈ S, x ∈ equilibria q' a')
    (e₀ : E) (he₀ : ‖e₀‖ = 1) (hpos : ∀ x ∈ S, 0 < ⟪hessOp q' a' x e₀, e₀⟫_ℝ) :
    ∃ e : E, ‖e‖ = 1 ∧
      ∀ x ∈ S, 0 < ⟪hessOp q' a' x e, e⟫_ℝ ∧
        (∀ s : ℝ, x + s • e ∉ Set.range a') ∧
        (∀ s : ℝ, deriv (fun t => potential q' a' (x + t • e)) s = 0 →
          deriv (deriv (fun t => potential q' a' (x + t • e))) s ≠ 0) := by
  classical
  obtain ⟨u₁, u₂, hu₁, hu₂, h01, h02, h12⟩ := exists_orthonormal_frame he₀
  let eOf : ℝ × ℝ → E := dirParam e₀ u₁ u₂
  have heOf_norm : ∀ t, ‖eOf t‖ = 1 := dirParam_norm he₀ hu₁ hu₂ h01 h02 h12
  have heOf_cont : Continuous eOf := dirParam_continuous e₀ u₁ u₂
  -- Neighborhood of (0, 0) where 0 < ⟪hessOp q' a' x (eOf t), eOf t⟫ for all x ∈ S
  have hpos_ev : ∀ᶠ t in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ x ∈ S, 0 < ⟪hessOp q' a' x (eOf t), eOf t⟫_ℝ := by
    rw [Filter.eventually_all_finset S]
    intro x hx
    have hcont : Continuous (fun t : ℝ × ℝ => ⟪hessOp q' a' x (eOf t), eOf t⟫_ℝ) :=
      ((hessOp q' a' x).continuous.comp heOf_cont).inner heOf_cont
    exact hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by
      simpa [eOf, dirParam_zero] using hpos x hx))
  obtain ⟨δ, hδ, hball_pos⟩ := Metric.mem_nhds_iff.mp hpos_ev
  let Ω : Set E := (Set.range a')ᶜ
  have hΩ_open : IsOpen Ω := (Set.finite_range a').isClosed.isOpen_compl
  -- For each x ∈ S, show the set of bad t ∈ ℝ × ℝ has 2D Lebesgue measure zero
  have hbad_x_null : ∀ x ∈ S, volume {t : ℝ × ℝ |
      (∃ s : ℝ, x + s • eOf t ∈ Set.range a') ∨
      ((∀ s : ℝ, x + s • eOf t ∉ Set.range a') ∧
        ∃ s : ℝ, s ≠ 0 ∧ deriv (fun r => potential q' a' (x + r • eOf t)) s = 0 ∧
          deriv (deriv (fun r => potential q' a' (x + r • eOf t))) s = 0)} = 0 := by
    intro x hx
    have hx_eq : x ∈ equilibria q' a' := hS x hx
    have haway_x : ∀ j, x ≠ a' j := ((mem_eq q' a' x).mp hx_eq).1
    -- Part A: rays hitting Set.range a'
    have hhit_null : volume {t : ℝ × ℝ | ∃ s : ℝ, x + s • eOf t ∈ Set.range a'} = 0 := by
      have hsub : {t : ℝ × ℝ | ∃ s : ℝ, x + s • eOf t ∈ Set.range a'} ⊆
          Set.range (fun j : Fin n => projParam e₀ u₁ u₂ x (a' j)) := by
        rintro t ⟨s, j, hj⟩
        have hs0 : s ≠ 0 := by
          intro h0; rw [h0, zero_smul, add_zero] at hj; exact haway_x j hj.symm
        refine ⟨j, ?_⟩
        dsimp only
        rw [hj]
        exact (projParam_dirParam he₀ hu₁ hu₂ h01 h02 h12 x hs0 t).2
      exact measure_mono_null hsub ((Set.finite_range _).countable.measure_zero volume)
    -- Part B: rays with a degenerate critical point at some s ≠ 0
    let g : E → ℝ := fun y => -⟪force q' a' y, y - x⟫_ℝ
    have hg_an : AnalyticOnNhd ℝ g Ω := analyticOnNhd_radial q' a' x
    have hg_harm : IsHarmonicOn g Ω := isHarmonicOn_radial q' a' x
    let R_x : Set E := {y ∈ Ω | ⟪e₀, y - x⟫_ℝ ≠ 0 ∧ g y = 0 ∧ fderiv ℝ g y ≠ 0 ∧
      fderiv ℝ g y (y - x) = 0}
    let Stratum (i j : Fin 3) (l : List (Fin 3)) : Set E :=
      {y ∈ Ω | ⟪e₀, y - x⟫_ℝ ≠ 0 ∧ pderiv j (mderiv l g) y = 0 ∧
        pderiv i (pderiv j (mderiv l g)) y ≠ 0 ∧ ∀ r : Fin 3, pderiv r (mderiv l g) y = 0}
    have hR_null : volume (projParam e₀ u₁ u₂ x '' R_x) = 0 := by
      have hcov : ∀ y ∈ R_x, ∃ U : Set E, IsOpen U ∧ y ∈ U ∧
          volume (projParam e₀ u₁ u₂ x '' (U ∩ R_x)) = 0 :=
        fun y hy => local_regular_tangency_null hΩ_open hg_an e₀ u₁ u₂ x hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1
      choose U hU_open hyU hU_null using hcov
      have hsub_u : R_x ⊆ ⋃ y : R_x, U y.1 y.2 := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyU y hy⟩
      obtain ⟨c, hc_cnt, hc_eq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y : R_x => U y.1 y.2)
        (fun y => hU_open y.1 y.2)
      have hR_eq : projParam e₀ u₁ u₂ x '' R_x ⊆
          ⋃ y ∈ c, projParam e₀ u₁ u₂ x '' (U y.1 y.2 ∩ R_x) := by
        rintro t ⟨z, hzR, rfl⟩
        have hzU : z ∈ ⋃ y ∈ c, U y.1 y.2 := hc_eq.symm ▸ hsub_u hzR
        obtain ⟨y, hyc, hzUy⟩ := mem_iUnion₂.mp hzU
        exact mem_biUnion hyc ⟨z, ⟨hzUy, hzR⟩, rfl⟩
      exact measure_mono_null hR_eq ((measure_biUnion_null_iff hc_cnt).mpr fun y _ => hU_null y.1 y.2)
    have hS_null : ∀ (i j : Fin 3) (l : List (Fin 3)),
        volume (projParam e₀ u₁ u₂ x '' Stratum i j l) = 0 := by
      intro i j l
      have hh_an := analyticOnNhd_mderiv hΩ_open hg_an l
      have hh_harm := isHarmonicOn_mderiv hΩ_open hg_an hg_harm l
      have hcov : ∀ y ∈ Stratum i j l, ∃ U : Set E, IsOpen U ∧ y ∈ U ∧
          volume (projParam e₀ u₁ u₂ x '' (U ∩ Stratum i j l)) = 0 := by
        intro y hy
        obtain ⟨U₁, hU₁_open, hyU₁, hU₁_null⟩ :=
          local_stratum_null hΩ_open hh_an hh_harm e₀ u₁ u₂ x i j hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1
        refine ⟨U₁, hU₁_open, hyU₁, measure_mono_null ?_ hU₁_null⟩
        exact image_mono (inter_subset_inter_right U₁ fun z hz => ⟨hz.1, hz.2.1, hz.2.2.2.2⟩)
      choose U hU_open hyU hU_null using hcov
      have hsub_u : Stratum i j l ⊆ ⋃ y : Stratum i j l, U y.1 y.2 :=
        fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyU y hy⟩
      obtain ⟨c, hc_cnt, hc_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun y : Stratum i j l => U y.1 y.2) (fun y => hU_open y.1 y.2)
      have hS_eq : projParam e₀ u₁ u₂ x '' Stratum i j l ⊆
          ⋃ y ∈ c, projParam e₀ u₁ u₂ x '' (U y.1 y.2 ∩ Stratum i j l) := by
        rintro t ⟨z, hzS, rfl⟩
        have hzU : z ∈ ⋃ y ∈ c, U y.1 y.2 := hc_eq.symm ▸ hsub_u hzS
        obtain ⟨y, hyc, hzUy⟩ := mem_iUnion₂.mp hzU
        exact mem_biUnion hyc ⟨z, ⟨hzUy, hzS⟩, rfl⟩
      exact measure_mono_null hS_eq ((measure_biUnion_null_iff hc_cnt).mpr fun y _ => hU_null y.1 y.2)
    have hdeg_null : volume {t : ℝ × ℝ | (∀ s : ℝ, x + s • eOf t ∉ Set.range a') ∧
        ∃ s : ℝ, s ≠ 0 ∧ deriv (fun r => potential q' a' (x + r • eOf t)) s = 0 ∧
          deriv (deriv (fun r => potential q' a' (x + r • eOf t))) s = 0} = 0 := by
      have hsub : {t : ℝ × ℝ | (∀ s : ℝ, x + s • eOf t ∉ Set.range a') ∧
          ∃ s : ℝ, s ≠ 0 ∧ deriv (fun r => potential q' a' (x + r • eOf t)) s = 0 ∧
            deriv (deriv (fun r => potential q' a' (x + r • eOf t))) s = 0} ⊆
          (projParam e₀ u₁ u₂ x '' R_x) ∪
          ⋃ (p : Fin 3 × Fin 3 × List (Fin 3)), projParam e₀ u₁ u₂ x '' Stratum p.1 p.2.1 p.2.2 := by
        rintro t ⟨havoid, s, hs0, hd1, hd2⟩
        let y : E := x + s • eOf t
        have hyΩ : y ∈ Ω := havoid s
        have hproj := projParam_dirParam he₀ hu₁ hu₂ h01 h02 h12 x hs0 t
        have hye : ⟪e₀, y - x⟫_ℝ ≠ 0 := hproj.1
        have hpt : projParam e₀ u₁ u₂ x y = t := hproj.2
        have haway_line : ∀ r : ℝ, ∀ j, x + r • eOf t ≠ a' j := fun r j h => havoid r ⟨j, h.symm⟩
        have hd1_val : -⟪force q' a' y, eOf t⟫_ℝ = 0 := by
          have := (line_first_deriv q' a' x (eOf t) s (haway_line s)).deriv
          linarith
        have hgy : g y = 0 := by
          simp only [g, y, add_sub_cancel_left, inner_smul_right]
          have : -(s * ⟪force q' a' (x + s • eOf t), eOf t⟫_ℝ) = s * (-⟪force q' a' (x + s • eOf t), eOf t⟫_ℝ) := by ring
          rw [this, hd1_val, mul_zero]
        -- Compute fderiv g y (y - x) = s^2 * deriv (deriv h) s = 0
        have hrad_g : fderiv ℝ g y (y - x) = 0 := by
          have hcomp : HasDerivAt (fun r : ℝ => g (x + r • eOf t))
              (fderiv ℝ g y (eOf t)) s := by
            have h1 := (hg_an y hyΩ).differentiableAt.hasFDerivAt
            have h2 : HasDerivAt (fun r : ℝ => x + r • eOf t) (eOf t) s := by
              simpa using ((hasDerivAt_id s).smul_const (eOf t)).const_add x
            exact h1.comp_hasDerivAt s h2
          have hprod_eq : (fun r : ℝ => g (x + r • eOf t)) =
              fun r => r * deriv (fun u => potential q' a' (x + u • eOf t)) r := by
            ext r
            have hr := (line_first_deriv q' a' x (eOf t) r (haway_line r)).deriv
            simp [g, hr, inner_smul_right, mul_neg]
          have hcomp2 : HasDerivAt (fun r : ℝ => g (x + r • eOf t))
              (1 * deriv (fun u => potential q' a' (x + u • eOf t)) s +
                s * deriv (deriv (fun u => potential q' a' (x + u • eOf t))) s) s := by
            rw [hprod_eq]
            have hdd := line_second_deriv q' a' x (eOf t) s (haway_line s)
            exact (hasDerivAt_id s).mul (hdd.deriv ▸ hdd)
          have heq := hcomp.unique hcomp2
          rw [hd1, hd2, mul_zero, mul_zero, add_zero] at heq
          have hyx : y - x = s • eOf t := by simp [y]
          rw [hyx, map_smul, heq, smul_zero]
        by_cases hfd_nz : fderiv ℝ g y ≠ 0
        · left
          exact ⟨y, ⟨hyΩ, hye, hgy, hfd_nz, hrad_g⟩, hpt⟩
        · right
          push Not at hfd_nz
          -- Find minimal length word l with mderiv l g y ≠ 0
          have hex_n : ∃ m : ℕ, ∃ l : List (Fin 3), l.length = m ∧ mderiv l g y ≠ 0 := by
            obtain ⟨l, hl⟩ := radial_not_all_mderiv_zero q' a' hx_eq (hpos x hx) hyΩ
            exact ⟨l.length, l, rfl, hl⟩
          let m := Nat.find hex_n
          obtain ⟨l, hlen, hl_nz⟩ := Nat.find_spec hex_n
          have hmin : ∀ l' : List (Fin 3), l'.length < m → mderiv l' g y = 0 := by
            intro l' hl'
            by_contra hnz
            exact Nat.find_min hex_n hl' ⟨l', rfl, hnz⟩
          have hm2 : 2 ≤ m := by
            by_contra hm_lt
            have hm_le : m ≤ 1 := by omega
            cases l with
            | nil => exact hl_nz (by simpa [mderiv] using hgy)
            | cons i l' =>
              cases l' with
              | nil =>
                apply hl_nz
                simp [mderiv, pderiv, hfd_nz]
              | cons j l'' =>
                simp at hlen; omega
          cases l with
          | nil => simp at hlen; omega
          | cons i l1 =>
            cases l1 with
            | nil => simp at hlen; omega
            | cons j l' =>
              refine mem_iUnion.mpr ⟨(i, j, l'), ⟨y, ⟨hyΩ, hye, ?_, ?_, ?_⟩, hpt⟩⟩
              · exact hmin (j :: l') (by simp only [List.length_cons] at hlen ⊢; omega)
              · exact hl_nz
              · intro r
                exact hmin (r :: l') (by simp only [List.length_cons] at hlen ⊢; omega)
      exact measure_mono_null hsub (measure_union_null hR_null
        (measure_iUnion_null fun p => hS_null p.1 p.2.1 p.2.2))
    exact measure_mono_null (fun t ht => ht) (measure_union_null hhit_null hdeg_null)
  -- Union over finite set S has 2D measure zero
  let BadAll : Set (ℝ × ℝ) := ⋃ x ∈ (S : Set E), {t : ℝ × ℝ |
      (∃ s : ℝ, x + s • eOf t ∈ Set.range a') ∨
      ((∀ s : ℝ, x + s • eOf t ∉ Set.range a') ∧
        ∃ s : ℝ, s ≠ 0 ∧ deriv (fun r => potential q' a' (x + r • eOf t)) s = 0 ∧
          deriv (deriv (fun r => potential q' a' (x + r • eOf t))) s = 0)}
  have hBadAll_null : volume BadAll = 0 :=
    (measure_biUnion_null_iff S.finite_toSet.countable).mpr hbad_x_null
  have hball_vol : 0 < volume (Metric.ball ((0 : ℝ), (0 : ℝ)) δ) :=
    Measure.measure_pos_of_mem_nhds volume (Metric.ball_mem_nhds _ hδ)
  have hdiff_ne : (Metric.ball ((0 : ℝ), (0 : ℝ)) δ \ BadAll).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hball_vol.not_ge (hBadAll_null ▸ measure_mono hemp)
  obtain ⟨t, ht_ball, ht_good⟩ := hdiff_ne
  refine ⟨eOf t, heOf_norm t, ?_⟩
  intro x hx
  have hpos_t : 0 < ⟪hessOp q' a' x (eOf t), eOf t⟫_ℝ := hball_pos ht_ball x hx
  have hnot_bad : ¬ ((∃ s : ℝ, x + s • eOf t ∈ Set.range a') ∨
      ((∀ s : ℝ, x + s • eOf t ∉ Set.range a') ∧
        ∃ s : ℝ, s ≠ 0 ∧ deriv (fun r => potential q' a' (x + r • eOf t)) s = 0 ∧
          deriv (deriv (fun r => potential q' a' (x + r • eOf t))) s = 0)) :=
    fun h => ht_good (mem_biUnion hx h)
  have havoid : ∀ s : ℝ, x + s • eOf t ∉ Set.range a' := by
    intro s hs
    exact hnot_bad (Or.inl ⟨s, hs⟩)
  refine ⟨hpos_t, havoid, ?_⟩
  intro s hd1 hd2
  by_cases hs0 : s = 0
  · subst hs0
    have haway_x : ∀ j, x ≠ a' j := ((mem_eq q' a' x).mp (hS x hx)).1
    have hdd0 : deriv (deriv (fun r : ℝ => potential q' a' (x + r • eOf t))) (0 : ℝ) =
        ⟪hessOp q' a' x (eOf t), eOf t⟫_ℝ := by
      have := line_second_deriv q' a' x (eOf t) (0 : ℝ) (by simpa using haway_x)
      simpa using this.deriv
    linarith
  · exact hnot_bad (Or.inr ⟨havoid, s, hs0, hd1, hd2⟩)

end OMA.MaxwellSheetTransfer

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1.H1 := by
  intro n hn q a ha hq T hT
  obtain ⟨q₁, a', S₀, ha', hq₁, hsum₁, hmorse₁, hS₀, hcard₀⟩ :=
    OMA.MaxwellSheetTransfer.exists_nonneutral_morse_sample hn q a ha hq T hT
  obtain ⟨q', e₀, S, hq'_sign, he₀, hSsub, hcard₁, hSprop⟩ :=
    OMA.MaxwellSheetTransfer.pigeonhole_direction q₁ a' hmorse₁ S₀ hS₀
  have hq'_nz : ∀ j, q' j ≠ 0 := by
    rcases hq'_sign with rfl | rfl
    · exact hq₁
    · intro j; simp [hq₁ j]
  have hsum' : (∑ j, q' j) ≠ 0 := by
    rcases hq'_sign with rfl | rfl
    · exact hsum₁
    · simp [Finset.sum_neg_distrib, hsum₁]
  have heq_eq : Arxiv.«2607.27197».equilibria q' a' = Arxiv.«2607.27197».equilibria q₁ a' := by
    rcases hq'_sign with rfl | rfl
    · rfl
    · have : -q₁ = fun j => (-1 : ℝ) * q₁ j := by ext j; simp
      rw [this]
      exact OMA.MaxwellSheetTransfer.equilibria_scale (-1) (by norm_num) q₁ a'
  have hmorse' : ∀ x ∈ Arxiv.«2607.27197».equilibria q' a',
      Arxiv.«2607.27197».HasNondegenerateHessianAt (Arxiv.«2607.27197».potential q' a') x := by
    intro x hx
    rcases hq'_sign with rfl | rfl
    · exact hmorse₁ x hx
    · have hx₁ : x ∈ Arxiv.«2607.27197».equilibria q₁ a' := heq_eq ▸ hx
      have haway := ((OMA.MaxwellSheetTransfer.mem_eq q₁ a' x).mp hx₁).1
      have : -q₁ = fun j => (-1 : ℝ) * q₁ j := by ext j; simp
      rw [this, OMA.MaxwellSheetTransfer.hessian_scale_iff (-1) (by norm_num) q₁ a' haway]
      exact hmorse₁ x hx₁
  have hS_eq : ∀ x ∈ S, x ∈ Arxiv.«2607.27197».equilibria q' a' :=
    fun x hx => heq_eq.symm ▸ hS₀ x (hSsub hx)
  obtain ⟨e, he_norm, he_prop⟩ := OMA.MaxwellSheetTransfer.exists_generic_direction q' a' S hS_eq
    e₀ he₀ (fun x hx => (hSprop x hx).2)
  refine ⟨q', a', e, S, ha', hq'_nz, hsum', hmorse', he_norm, by omega, ?_⟩
  intro x hx
  obtain ⟨hpos_e, havoid, hmorse_line⟩ := he_prop x hx
  have haway : ∀ j, x ≠ a' j := ((OMA.MaxwellSheetTransfer.mem_eq q' a' x).mp (hS_eq x hx)).1
  have hdd0 : deriv (deriv (fun s : ℝ => Arxiv.«2607.27197».potential q' a' (x + s • e))) (0 : ℝ) =
      inner ℝ (OMA.MaxwellSheetTransfer.hessOp q' a' x e) e := by
    have := OMA.MaxwellSheetTransfer.line_second_deriv q' a' x e (0 : ℝ) (by simpa using haway)
    simpa using this.deriv
  refine ⟨hS_eq x hx, havoid, hmorse_line, hdd0.symm ▸ hpos_e, ?_⟩
  exact OMA.MaxwellSheetTransfer.exists_sheet_max q' a' (hS_eq x hx) he_norm
    (hSprop x hx).1 hpos_e
