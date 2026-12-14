import OMAStatements.S_mo_158381

namespace OMA.P_mo_158381

open OMA.S_mo_158381

/-!
# Proof of mo-158381: Second Derivative of the Riemannian Exponential Map

We prove all four parts of `OMA.S_mo_158381.main` with zero extra imports.
-/

/-! ## Calculus & Polarization Helpers -/

private lemma hasFDerivAt_clm_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E → E →L[ℝ] F) (x v : E) (hL : DifferentiableAt ℝ L x) :
    HasFDerivAt (fun w => L w v) ((fderiv ℝ L x).flip v) x := by
  have h := hL.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [ContinuousLinearMap.comp_zero, zero_add] at h
  exact h

private lemma fderiv_apply_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x y z : E) (hf : ContDiff ℝ 2 f) :
    fderiv ℝ (fun w => fderiv ℝ f w z) x y = fderiv ℝ (fderiv ℝ f) x y z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [(hasFDerivAt_clm_eval (fderiv ℝ f) x z h1).fderiv]
  rfl

private lemma hasDerivAt_comp_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (X : E) (t : ℝ) (hf : DifferentiableAt ℝ f (t • X)) :
    HasDerivAt (fun s : ℝ => f (s • X)) (fderiv ℝ f (t • X) X) t := by
  have h1 : HasDerivAt (fun s : ℝ => s • X) X t := by
    simpa using (hasDerivAt_id t).smul_const X
  exact hf.hasFDerivAt.comp_hasDerivAt t h1

private lemma deriv_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (expX : E → E) (V : E) (t : ℝ) (hexp : DifferentiableAt ℝ expX (t • V)) :
    deriv (fun s : ℝ => expX (s • V)) t = fderiv ℝ expX (t • V) V :=
  (hasDerivAt_comp_smul expX V t hexp).deriv

private lemma hasDerivAt_clm_apply_vec {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ → E →L[ℝ] F} {L' : E →L[ℝ] F} {u : ℝ → E} {u' : E} {t : ℝ}
    (hL : HasDerivAt L L' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => L s (u s)) (L t u' + L' (u t)) t := by
  simpa [add_comm] using hL.clm_apply hu

private lemma bilinear_polarize_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E → E → E)
    (haddL : ∀ u v w, B (u + v) w = B u w + B v w)
    (haddR : ∀ u v w, B u (v + w) = B u v + B u w)
    (hsym : ∀ u v, B u v = B v u)
    (hdiag : ∀ v, B v v = 0) :
    ∀ u v, B u v = 0 := by
  intro u v
  have h1 : B (u + v) (u + v) = 0 := hdiag (u + v)
  rw [haddL, haddR, haddR, hdiag u, hdiag v, hsym v u, zero_add, add_zero] at h1
  have h2 : (2 : ℝ) • B u v = 0 := by
    rw [two_smul]
    exact h1
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma trilinear_polarize_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E → E → E)
    (h1 : ∀ a b c d, T (a + b) c d = T a c d + T b c d)
    (h2 : ∀ a b c d, T a (b + c) d = T a b d + T a c d)
    (h3 : ∀ a b c d, T a b (c + d) = T a b c + T a b d)
    (hsym : ∀ x y z, T x y z = T x z y)
    (hdiag : ∀ v, T v v v = 0) :
    ∀ x y z, T x y z + T y z x + T z x y = 0 := by
  intro x y z
  have hxyz := hdiag (x + y + z)
  have hxy := hdiag (x + y)
  have hyz := hdiag (y + z)
  have hzx := hdiag (z + x)
  have hx := hdiag x
  have hy := hdiag y
  have hz := hdiag z
  have hexp : T (x + y + z) (x + y + z) (x + y + z) -
      T (x + y) (x + y) (x + y) - T (y + z) (y + z) (y + z) - T (z + x) (z + x) (z + x) +
      T x x x + T y y y + T z z z = 0 := by
    rw [hxyz, hxy, hyz, hzx, hx, hy, hz]
    abel
  simp only [h1, h2, h3] at hexp
  have hsum : (2 : ℝ) • (T x y z + T y z x + T z x y) = 0 := by
    rw [two_smul]
    rw [hsym x z y, hsym y x z, hsym z y x] at hexp
    rw [← hexp]
    abel
  exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)

/-! ## Part 1: Symmetry, Geodesic Radial Vanishing, and Zeroth-Order Vanishing at 0 -/

private lemma part1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E)
    (hΓsym : ∀ p u w : E, Γ p u w = Γ p w u)
    (hexp : ContDiff ℝ 2 expX) :
    (∀ X Y Z : E, covHessExp Γ expX X Y Z = covHessExp Γ expX X Z Y) ∧
    (∀ (V : E) (t : ℝ),
      covDerivAlong Γ (fun s => expX (s • V)) (deriv (fun s => expX (s • V))) t =
        covHessExp Γ expX (t • V) V V) ∧
    (fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E →
      IsRadialGeodesicMap Γ expX →
      ∀ Y Z : E, covHessExp Γ expX 0 Y Z = 0 ∧
        fderiv ℝ (fun W => fderiv ℝ expX W Z) 0 Y = -Γ (expX 0) Y Z) := by
  have hsym : ∀ X Y Z : E, covHessExp Γ expX X Y Z = covHessExp Γ expX X Z Y := by
    intro X Y Z
    unfold covHessExp
    rw [fderiv_apply_eq expX X Y Z hexp, fderiv_apply_eq expX X Z Y hexp]
    rw [(hexp.contDiffAt.isSymmSndFDerivAt (by simp)).eq Y Z, hΓsym]
  have hrad : ∀ (V : E) (t : ℝ),
      covDerivAlong Γ (fun s => expX (s • V)) (deriv (fun s => expX (s • V))) t =
        covHessExp Γ expX (t • V) V V := by
    intro V t
    have h1 : deriv (fun s : ℝ => expX (s • V)) = fun s => fderiv ℝ expX (s • V) V := by
      funext s
      exact deriv_radial expX V s (hexp.differentiable (by norm_num) (s • V))
    unfold covDerivAlong covHessExp
    rw [h1]
    have hd : DifferentiableAt ℝ (fun W => fderiv ℝ expX W V) (t • V) := by
      have hfd := (hexp.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (t • V)
      exact (hasFDerivAt_clm_eval (fderiv ℝ expX) (t • V) V hfd).differentiableAt
    rw [(hasDerivAt_comp_smul (fun W => fderiv ℝ expX W V) V t hd).deriv]
  have hzero : fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E →
      IsRadialGeodesicMap Γ expX →
      ∀ Y Z : E, covHessExp Γ expX 0 Y Z = 0 ∧
        fderiv ℝ (fun W => fderiv ℝ expX W Z) 0 Y = -Γ (expX 0) Y Z := by
    intro hD0 hgeo
    have hdiag : ∀ V : E, covHessExp Γ expX 0 V V = 0 := by
      intro V
      have h := hgeo V 0
      rw [hrad V 0, zero_smul] at h
      exact h
    have hcov0 : ∀ Y Z : E, covHessExp Γ expX 0 Y Z = 0 := by
      refine bilinear_polarize_zero (covHessExp Γ expX 0) ?_ ?_ (hsym 0) hdiag
      · intro u v w
        unfold covHessExp
        rw [map_add, map_add, map_add]
        simp only [FunLike.coe_add, Pi.add_apply]
        abel
      · intro u v w
        rw [hsym 0 u (v + w), hsym 0 u v, hsym 0 u w]
        unfold covHessExp
        rw [map_add, map_add, map_add]
        simp only [FunLike.coe_add, Pi.add_apply]
        abel
    intro Y Z
    refine ⟨hcov0 Y Z, ?_⟩
    have hc := hcov0 Y Z
    unfold covHessExp at hc
    rw [hD0] at hc
    exact eq_neg_of_add_eq_zero_left hc
  exact ⟨hsym, hrad, hzero⟩

/-! ## Part 2: Exact First-Order Taylor Expansion of `∇ d exp_x|_{tX}(Y, Z)` at `t = 0` -/

private lemma part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E)
    (hΓsym : ∀ p u w : E, Γ p u w = Γ p w u)
    (hΓ : ContDiff ℝ 1 Γ)
    (hexp : ContDiff ℝ 3 expX)
    (hD0 : fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E)
    (hgeo : IsRadialGeodesicMap Γ expX) :
    ∀ X Y Z : E,
      deriv (fun t : ℝ => covHessExp Γ expX (t • X) Y Z) 0 =
        ((1 : ℝ) / 3) • (riemannR Γ (expX 0) X Y Z + riemannR Γ (expX 0) X Z Y) ∧
      covDerivAlong Γ (fun t => expX (t • X))
        (covDerivAlong Γ (fun t => expX (t • X)) (fun t => fderiv ℝ expX (t • X) Z)) 0 =
        ((1 : ℝ) / 3) • riemannR Γ (expX 0) X Z X := by
  have hexp2 : ContDiff ℝ 2 expX := hexp.of_le (by norm_num)
  have h1 := part1 E Γ expX hΓsym hexp2
  have hD2_0 : ∀ U V : E, fderiv ℝ (fun W => fderiv ℝ expX W V) 0 U = -Γ (expX 0) U V :=
    fun U V => (h1.2.2 hD0 hgeo U V).2
  have hcov_deriv : ∀ X Y Z : E,
      HasDerivAt (fun t : ℝ => covHessExp Γ expX (t • X) Y Z)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y Z +
          fderiv ℝ Γ (expX 0) X Y Z -
          Γ (expX 0) (Γ (expX 0) X Y) Z -
          Γ (expX 0) Y (Γ (expX 0) X Z)) 0 := by
    intro X Y Z
    have hfd1 : ContDiff ℝ 2 (fderiv ℝ expX) := hexp.fderiv_right (m := 2) (by norm_num)
    have hfd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ expX)) := hfd1.fderiv_right (m := 1) (by norm_num)
    have hterm1 : HasDerivAt (fun t : ℝ => fderiv ℝ (fun W => fderiv ℝ expX W Z) (t • X) Y)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y Z) 0 := by
      have heq : (fun t : ℝ => fderiv ℝ (fun W => fderiv ℝ expX W Z) (t • X) Y) =
          (fun t : ℝ => fderiv ℝ (fderiv ℝ expX) (t • X) Y Z) := by
        funext t
        exact fderiv_apply_eq expX (t • X) Y Z hexp2
      rw [heq]
      have hd1 : HasDerivAt (fun t : ℝ => fderiv ℝ (fderiv ℝ expX) (t • X))
          (fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X) 0 := by
        simpa using hasDerivAt_comp_smul (fderiv ℝ (fderiv ℝ expX)) X 0
          (hfd2.differentiable (by norm_num) ((0 : ℝ) • X))
      have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ (fderiv ℝ expX) (t • X) Y)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y) 0 := by
        simpa using hd1.clm_apply (hasDerivAt_const 0 Y)
      simpa using hd2.clm_apply (hasDerivAt_const 0 Z)
    have hγ : HasDerivAt (fun t : ℝ => expX (t • X)) X 0 := by
      have h := hasDerivAt_comp_smul expX X 0 (hexp2.differentiable (by norm_num) ((0 : ℝ) • X))
      simpa [hD0] using h
    have hΓt := (hΓ.differentiable (by norm_num) (expX ((0 : ℝ) • X))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    rw [zero_smul] at hΓt
    have hdY : HasDerivAt (fun t : ℝ => fderiv ℝ expX (t • X) Y) (-Γ (expX 0) X Y) 0 := by
      have hfd := hfd1.differentiable (by norm_num) ((0 : ℝ) • X)
      have h := hasDerivAt_comp_smul (fun W => fderiv ℝ expX W Y) X 0
        (hasFDerivAt_clm_eval (fderiv ℝ expX) ((0 : ℝ) • X) Y hfd).differentiableAt
      simpa [hD2_0 X Y] using h
    have hdZ : HasDerivAt (fun t : ℝ => fderiv ℝ expX (t • X) Z) (-Γ (expX 0) X Z) 0 := by
      have hfd := hfd1.differentiable (by norm_num) ((0 : ℝ) • X)
      have h := hasDerivAt_comp_smul (fun W => fderiv ℝ expX W Z) X 0
        (hasFDerivAt_clm_eval (fderiv ℝ expX) ((0 : ℝ) • X) Z hfd).differentiableAt
      simpa [hD2_0 X Z] using h
    have hΓY : HasDerivAt (fun t : ℝ => Γ (expX (t • X)) (fderiv ℝ expX (t • X) Y))
        (Γ (expX 0) (-Γ (expX 0) X Y) + fderiv ℝ Γ (expX 0) X Y) 0 := by
      simpa [hD0] using hasDerivAt_clm_apply_vec hΓt hdY
    have hΓYZ : HasDerivAt
        (fun t : ℝ => Γ (expX (t • X)) (fderiv ℝ expX (t • X) Y) (fderiv ℝ expX (t • X) Z))
        (Γ (expX 0) Y (-Γ (expX 0) X Z) +
          (Γ (expX 0) (-Γ (expX 0) X Y) + fderiv ℝ Γ (expX 0) X Y) Z) 0 := by
      simpa [hD0] using hasDerivAt_clm_apply_vec hΓY hdZ
    refine (hterm1.add hΓYZ).congr_deriv ?_
    change fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y Z +
        (Γ (expX 0) Y (-Γ (expX 0) X Z) +
          (Γ (expX 0) (-Γ (expX 0) X Y) Z + fderiv ℝ Γ (expX 0) X Y Z)) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y Z + fderiv ℝ Γ (expX 0) X Y Z -
        Γ (expX 0) (Γ (expX 0) X Y) Z - Γ (expX 0) Y (Γ (expX 0) X Z)
    rw [map_neg, map_neg]
    change fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y Z +
        (-Γ (expX 0) Y (Γ (expX 0) X Z) +
          (-Γ (expX 0) (Γ (expX 0) X Y) Z + fderiv ℝ Γ (expX 0) X Y Z)) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y Z + fderiv ℝ Γ (expX 0) X Y Z -
        Γ (expX 0) (Γ (expX 0) X Y) Z - Γ (expX 0) Y (Γ (expX 0) X Z)
    abel
  let H1 : E → E → E → E := fun X Y Z =>
    fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y Z +
      fderiv ℝ Γ (expX 0) X Y Z -
      Γ (expX 0) (Γ (expX 0) X Y) Z -
      Γ (expX 0) Y (Γ (expX 0) X Z)
  have hH1_eq : ∀ X Y Z, deriv (fun t : ℝ => covHessExp Γ expX (t • X) Y Z) 0 = H1 X Y Z :=
    fun X Y Z => (hcov_deriv X Y Z).deriv
  have hH1_sym : ∀ X Y Z, H1 X Y Z = H1 X Z Y := by
    intro X Y Z
    rw [← hH1_eq, ← hH1_eq]
    congr 1
    funext t
    exact h1.1 (t • X) Y Z
  have hH1_diag : ∀ V, H1 V V V = 0 := by
    intro V
    rw [← hH1_eq]
    have hconst : (fun t : ℝ => covHessExp Γ expX (t • V) V V) = fun _ => 0 := by
      funext t
      rw [← h1.2.1 V t, hgeo V t]
    rw [hconst, deriv_const]
  have hH1_cyc : ∀ X Y Z, H1 X Y Z + H1 Y Z X + H1 Z X Y = 0 := by
    refine trilinear_polarize_zero H1 ?_ ?_ ?_ hH1_sym hH1_diag
    · intro a b c d
      dsimp only [H1]
      simp only [map_add, FunLike.coe_add, Pi.add_apply]
      abel
    · intro a b c d
      dsimp only [H1]
      simp only [map_add, FunLike.coe_add, Pi.add_apply]
      abel
    · intro a b c d
      dsimp only [H1]
      simp only [map_add]
      abel
  have hH1_diff : ∀ X Y Z, H1 X Y Z - H1 Y X Z = riemannR Γ (expX 0) X Y Z := by
    intro X Y Z
    have hfd1 : ContDiff ℝ 2 (fderiv ℝ expX) := hexp.fderiv_right (m := 2) (by norm_num)
    have hD3sym : fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 X Y =
        fderiv ℝ (fderiv ℝ (fderiv ℝ expX)) 0 Y X :=
      (hfd1.contDiffAt.isSymmSndFDerivAt (by simp)).eq X Y
    dsimp only [H1]
    rw [hD3sym, hΓsym (expX 0) Y X]
    unfold riemannR
    abel
  have hH1_formula : ∀ X Y Z,
      H1 X Y Z = ((1 : ℝ) / 3) • (riemannR Γ (expX 0) X Y Z + riemannR Γ (expX 0) X Z Y) := by
    intro X Y Z
    have h3 : (3 : ℝ) • H1 X Y Z = riemannR Γ (expX 0) X Y Z + riemannR Γ (expX 0) X Z Y := by
      have h12 := hH1_diff X Y Z
      have h13 := hH1_diff X Z Y
      have hcyc := hH1_cyc X Y Z
      rw [hH1_sym Y Z X] at hcyc
      rw [hH1_sym X Z Y] at h13
      rw [← h12, ← h13]
      have : (3 : ℝ) • H1 X Y Z =
          (H1 X Y Z - H1 Y X Z) + (H1 X Y Z - H1 Z X Y) + (H1 X Y Z + H1 Y X Z + H1 Z X Y) := by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
        abel
      rw [this, hcyc, add_zero]
    rw [← h3, smul_smul]
    norm_num
  intro X Y Z
  refine ⟨?_, ?_⟩
  · rw [hH1_eq, hH1_formula]
  · have hstep : covDerivAlong Γ (fun t => expX (t • X)) (fun t => fderiv ℝ expX (t • X) Z) =
        fun t => covHessExp Γ expX (t • X) X Z := by
      funext t
      unfold covDerivAlong covHessExp
      rw [deriv_radial expX X t (hexp2.differentiable (by norm_num) (t • X))]
      have hfd := (hexp2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (t • X)
      have hd := hasDerivAt_comp_smul (fun W => fderiv ℝ expX W Z) X t
        (hasFDerivAt_clm_eval (fderiv ℝ expX) (t • X) Z hfd).differentiableAt
      rw [hd.deriv]
    rw [hstep]
    unfold covDerivAlong
    dsimp only
    have h0 : covHessExp Γ expX ((0 : ℝ) • X) X Z = 0 := by
      rw [zero_smul]
      exact (h1.2.2 hD0 hgeo X Z).1
    rw [h0, map_zero, add_zero, hH1_eq, hH1_formula]
    have hR0 : riemannR Γ (expX 0) X X Z = 0 := by
      unfold riemannR
      abel
    rw [hR0, zero_add]

/-! ## Part 3: 2D Variation Calculus, Jacobi Equation, and Inhomogeneous Jacobi ODE -/

private noncomputable def pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun τ => f (τ, p.2)) p.1

private noncomputable def ps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun σ => f (p.1, σ)) p.2

private lemma pt_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    pt f p = fderiv ℝ f p (1, 0) := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

private lemma ps_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    ps f p = fderiv ℝ f p (0, 1) := by
  have h1 : HasDerivAt (fun σ : ℝ => (p.1, σ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 h1).deriv

private lemma contDiff_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : WithTop ℕ∞} (f : ℝ × ℝ → E) (hf : ContDiff ℝ m f) (hm : n + 1 ≤ m) :
    ContDiff ℝ n (pt f) := by
  have h1 : (1 : WithTop ℕ∞) ≤ m := le_trans le_add_self hm
  have heq : pt f = fun p => fderiv ℝ f p (1, 0) := by
    funext p
    exact pt_eq_fderiv f p (hf.differentiable (by
      intro h0; rw [h0] at h1; exact absurd h1 (by decide)) p)
  rw [heq]
  exact (hf.fderiv_right hm).clm_apply contDiff_const

private lemma contDiff_ps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : WithTop ℕ∞} (f : ℝ × ℝ → E) (hf : ContDiff ℝ m f) (hm : n + 1 ≤ m) :
    ContDiff ℝ n (ps f) := by
  have h1 : (1 : WithTop ℕ∞) ≤ m := le_trans le_add_self hm
  have heq : ps f = fun p => fderiv ℝ f p (0, 1) := by
    funext p
    exact ps_eq_fderiv f p (hf.differentiable (by
      intro h0; rw [h0] at h1; exact absurd h1 (by decide)) p)
  rw [heq]
  exact (hf.fderiv_right hm).clm_apply contDiff_const

private lemma ps_pt_eq_pt_ps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) (hf : ContDiff ℝ 2 f) :
    ps (pt f) p = pt (ps f) p := by
  have hpt : pt f = fun q => fderiv ℝ f q (1, 0) := by
    funext q; exact pt_eq_fderiv f q (hf.differentiable (by norm_num) q)
  have hps : ps f = fun q => fderiv ℝ f q (0, 1) := by
    funext q; exact ps_eq_fderiv f q (hf.differentiable (by norm_num) q)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  have h1 : ps (pt f) p = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    rw [ps_eq_fderiv (pt f) p ((contDiff_pt f (n := 1) hf (by norm_num)).differentiable (by norm_num) p)]
    rw [hpt, (hasFDerivAt_clm_eval (fderiv ℝ f) p (1, 0) hfd).fderiv]
    rfl
  have h2 : pt (ps f) p = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    rw [pt_eq_fderiv (ps f) p ((contDiff_ps f (n := 1) hf (by norm_num)).differentiable (by norm_num) p)]
    rw [hps, (hasFDerivAt_clm_eval (fderiv ℝ f) p (0, 1) hfd).fderiv]
    rfl
  rw [h1, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

private noncomputable def Dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c W : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  pt W p + Γ (c p) (pt c p) (W p)

private noncomputable def Ds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c W : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  ps W p + Γ (c p) (ps c p) (W p)

private lemma contDiff_Dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : WithTop ℕ∞} (Γ : E → E →L[ℝ] E →L[ℝ] E) (c W : ℝ × ℝ → E)
    (hΓ : ContDiff ℝ n Γ) (hc : ContDiff ℝ m c) (hW : ContDiff ℝ m W) (hm : n + 1 ≤ m) :
    ContDiff ℝ n (Dt Γ c W) := by
  have hnm : n ≤ m := le_trans le_self_add hm
  exact (contDiff_pt W hW hm).add (((hΓ.comp (hc.of_le hnm)).clm_apply (contDiff_pt c hc hm)).clm_apply (hW.of_le hnm))

private lemma contDiff_Ds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : WithTop ℕ∞} (Γ : E → E →L[ℝ] E →L[ℝ] E) (c W : ℝ × ℝ → E)
    (hΓ : ContDiff ℝ n Γ) (hc : ContDiff ℝ m c) (hW : ContDiff ℝ m W) (hm : n + 1 ≤ m) :
    ContDiff ℝ n (Ds Γ c W) := by
  have hnm : n ≤ m := le_trans le_self_add hm
  exact (contDiff_ps W hW hm).add (((hΓ.comp (hc.of_le hnm)).clm_apply (contDiff_ps c hc hm)).clm_apply (hW.of_le hnm))

private lemma hasDerivAt_pt_s {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun τ => f (τ, p.2)) (pt f p) p.1 := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hd := hf.hasFDerivAt.comp_hasDerivAt p.1 h1
  rwa [← pt_eq_fderiv f p hf] at hd

private lemma hasDerivAt_ps_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun σ => f (p.1, σ)) (ps f p) p.2 := by
  have h1 : HasDerivAt (fun σ : ℝ => (p.1, σ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hd := hf.hasFDerivAt.comp_hasDerivAt p.2 h1
  rwa [← ps_eq_fderiv f p hf] at hd

private lemma hasDerivAt_comp_ps {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f (c p)) (hc : DifferentiableAt ℝ c p) :
    HasDerivAt (fun σ => f (c (p.1, σ))) (fderiv ℝ f (c p) (ps c p)) p.2 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_ps_t c p hc)
  exact h

private lemma hasDerivAt_comp_pt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f (c p)) (hc : DifferentiableAt ℝ c p) :
    HasDerivAt (fun τ => f (c (τ, p.2))) (fderiv ℝ f (c p) (pt c p)) p.1 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_pt_s c p hc)
  exact h

private lemma hasDerivAt_Gamma_ps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c U W : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hΓ : DifferentiableAt ℝ Γ (c p))
    (hc : DifferentiableAt ℝ c p)
    (hU : DifferentiableAt ℝ U p)
    (hW : DifferentiableAt ℝ W p) :
    HasDerivAt (fun σ => Γ (c (p.1, σ)) (U (p.1, σ)) (W (p.1, σ)))
      (fderiv ℝ Γ (c p) (ps c p) (U p) (W p) +
        Γ (c p) (ps U p) (W p) + Γ (c p) (U p) (ps W p)) p.2 := by
  have h1 := hasDerivAt_comp_ps Γ c p hΓ hc
  have h2 := hasDerivAt_clm_apply_vec h1 (hasDerivAt_ps_t U p hU)
  have h3 := hasDerivAt_clm_apply_vec h2 (hasDerivAt_ps_t W p hW)
  convert h3 using 1
  simp only [FunLike.coe_add, Pi.add_apply]
  abel

private lemma hasDerivAt_Gamma_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c U W : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hΓ : DifferentiableAt ℝ Γ (c p))
    (hc : DifferentiableAt ℝ c p)
    (hU : DifferentiableAt ℝ U p)
    (hW : DifferentiableAt ℝ W p) :
    HasDerivAt (fun τ => Γ (c (τ, p.2)) (U (τ, p.2)) (W (τ, p.2)))
      (fderiv ℝ Γ (c p) (pt c p) (U p) (W p) +
        Γ (c p) (pt U p) (W p) + Γ (c p) (U p) (pt W p)) p.1 := by
  have h1 := hasDerivAt_comp_pt Γ c p hΓ hc
  have h2 := hasDerivAt_clm_apply_vec h1 (hasDerivAt_pt_s U p hU)
  have h3 := hasDerivAt_clm_apply_vec h2 (hasDerivAt_pt_s W p hW)
  convert h3 using 1
  simp only [FunLike.coe_add, Pi.add_apply]
  abel

private lemma ricci_comm_2d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c W : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hΓ : ContDiff ℝ 1 Γ) (hc : ContDiff ℝ 2 c) (hW : ContDiff ℝ 2 W) :
    Ds Γ c (Dt Γ c W) p - Dt Γ c (Ds Γ c W) p =
      riemannR Γ (c p) (ps c p) (pt c p) (W p) := by
  have hΓd : DifferentiableAt ℝ Γ (c p) := hΓ.differentiable (by norm_num) (c p)
  have hcd : DifferentiableAt ℝ c p := hc.differentiable (by norm_num) p
  have hWd : DifferentiableAt ℝ W p := hW.differentiable (by norm_num) p
  have hptc : DifferentiableAt ℝ (pt c) p :=
    (contDiff_pt c (n := 1) hc (by norm_num)).differentiable (by norm_num) p
  have hpsc : DifferentiableAt ℝ (ps c) p :=
    (contDiff_ps c (n := 1) hc (by norm_num)).differentiable (by norm_num) p
  have hptW : DifferentiableAt ℝ (pt W) p :=
    (contDiff_pt W (n := 1) hW (by norm_num)).differentiable (by norm_num) p
  have hpsW : DifferentiableAt ℝ (ps W) p :=
    (contDiff_ps W (n := 1) hW (by norm_num)).differentiable (by norm_num) p
  have hDs_Dt : Ds Γ c (Dt Γ c W) p =
      ps (pt W) p + fderiv ℝ Γ (c p) (ps c p) (pt c p) (W p) +
        Γ (c p) (ps (pt c) p) (W p) + Γ (c p) (pt c p) (ps W p) +
        Γ (c p) (ps c p) (pt W p) + Γ (c p) (ps c p) (Γ (c p) (pt c p) (W p)) := by
    unfold Ds Dt
    have h1 := hasDerivAt_ps_t (pt W) p hptW
    have h2 := hasDerivAt_Gamma_ps Γ c (pt c) W p hΓd hcd hptc hWd
    have hps_sum : ps (fun q => pt W q + Γ (c q) (pt c q) (W q)) p =
        ps (pt W) p + (fderiv ℝ Γ (c p) (ps c p) (pt c p) (W p) +
          Γ (c p) (ps (pt c) p) (W p) + Γ (c p) (pt c p) (ps W p)) :=
      (h1.add h2).deriv
    rw [hps_sum, map_add]
    abel
  have hDt_Ds : Dt Γ c (Ds Γ c W) p =
      pt (ps W) p + fderiv ℝ Γ (c p) (pt c p) (ps c p) (W p) +
        Γ (c p) (pt (ps c) p) (W p) + Γ (c p) (ps c p) (pt W p) +
        Γ (c p) (pt c p) (ps W p) + Γ (c p) (pt c p) (Γ (c p) (ps c p) (W p)) := by
    unfold Dt Ds
    have h1 := hasDerivAt_pt_s (ps W) p hpsW
    have h2 := hasDerivAt_Gamma_pt Γ c (ps c) W p hΓd hcd hpsc hWd
    have hpt_sum : pt (fun q => ps W q + Γ (c q) (ps c q) (W q)) p =
        pt (ps W) p + (fderiv ℝ Γ (c p) (pt c p) (ps c p) (W p) +
          Γ (c p) (pt (ps c) p) (W p) + Γ (c p) (ps c p) (pt W p)) :=
      (h1.add h2).deriv
    rw [hpt_sum, map_add]
    abel
  rw [hDs_Dt, hDt_Ds, ps_pt_eq_pt_ps W p hW, ps_pt_eq_pt_ps c p hc]
  unfold riemannR
  abel

private lemma torsion_free_2d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hΓsym : ∀ q u w : E, Γ q u w = Γ q w u) (hc : ContDiff ℝ 2 c) :
    Ds Γ c (pt c) p = Dt Γ c (ps c) p := by
  unfold Ds Dt
  rw [ps_pt_eq_pt_ps c p hc, hΓsym]

private lemma hasDerivAt_riemannR_ps {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c U V W : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hΓ : ContDiff ℝ 2 Γ)
    (hc : ContDiff ℝ 1 c) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) :
    HasDerivAt (fun σ => riemannR Γ (c (p.1, σ)) (U (p.1, σ)) (V (p.1, σ)) (W (p.1, σ)))
      (((fderiv ℝ (fderiv ℝ Γ) (c p) (ps c p) (U p) (V p) (W p) +
          fderiv ℝ Γ (c p) (ps U p) (V p) (W p) +
          fderiv ℝ Γ (c p) (U p) (ps V p) (W p) +
          fderiv ℝ Γ (c p) (U p) (V p) (ps W p)) -
        (fderiv ℝ (fderiv ℝ Γ) (c p) (ps c p) (V p) (U p) (W p) +
          fderiv ℝ Γ (c p) (ps V p) (U p) (W p) +
          fderiv ℝ Γ (c p) (V p) (ps U p) (W p) +
          fderiv ℝ Γ (c p) (V p) (U p) (ps W p)) +
        (fderiv ℝ Γ (c p) (ps c p) (U p) (Γ (c p) (V p) (W p)) +
          Γ (c p) (ps U p) (Γ (c p) (V p) (W p)) +
          Γ (c p) (U p) (fderiv ℝ Γ (c p) (ps c p) (V p) (W p)) +
          Γ (c p) (U p) (Γ (c p) (ps V p) (W p)) +
          Γ (c p) (U p) (Γ (c p) (V p) (ps W p)))) -
        (fderiv ℝ Γ (c p) (ps c p) (V p) (Γ (c p) (U p) (W p)) +
          Γ (c p) (ps V p) (Γ (c p) (U p) (W p)) +
          Γ (c p) (V p) (fderiv ℝ Γ (c p) (ps c p) (U p) (W p)) +
          Γ (c p) (V p) (Γ (c p) (ps U p) (W p)) +
          Γ (c p) (V p) (Γ (c p) (U p) (ps W p)))) p.2 := by
  have hΓ1 : DifferentiableAt ℝ Γ (c p) := hΓ.differentiable (by norm_num) (c p)
  have hDΓ := (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (c p)
  have hc1 : DifferentiableAt ℝ c p := hc.differentiable (by norm_num) p
  have hU1 : DifferentiableAt ℝ U p := hU.differentiable (by norm_num) p
  have hV1 : DifferentiableAt ℝ V p := hV.differentiable (by norm_num) p
  have hW1 : DifferentiableAt ℝ W p := hW.differentiable (by norm_num) p
  have hU_s := hasDerivAt_ps_t U p hU1
  have hV_s := hasDerivAt_ps_t V p hV1
  have hW_s := hasDerivAt_ps_t W p hW1
  have hDΓ_s := hDΓ.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_ps_t c p hc1)
  have hΓ_s := hasDerivAt_comp_ps Γ c p hΓ1 hc1
  have ht1 : HasDerivAt (fun σ => fderiv ℝ Γ (c (p.1, σ)) (U (p.1, σ)) (V (p.1, σ)) (W (p.1, σ)))
      (fderiv ℝ (fderiv ℝ Γ) (c p) (ps c p) (U p) (V p) (W p) +
        fderiv ℝ Γ (c p) (ps U p) (V p) (W p) +
        fderiv ℝ Γ (c p) (U p) (ps V p) (W p) +
        fderiv ℝ Γ (c p) (U p) (V p) (ps W p)) p.2 := by
    have ha := hDΓ_s.clm_apply hU_s
    have hb := ha.clm_apply hV_s
    have hcc := hb.clm_apply hW_s
    refine hcc.congr_deriv ?_
    change ((fderiv ℝ (fderiv ℝ Γ) (c p) (ps c p) (U p) + fderiv ℝ Γ (c p) (ps U p)) (V p) +
          fderiv ℝ Γ (c p) (U p) (ps V p)) (W p) +
        fderiv ℝ Γ (c p) (U p) (V p) (ps W p) = _
    simp only [FunLike.coe_add, Pi.add_apply]
  have ht2 : HasDerivAt (fun σ => fderiv ℝ Γ (c (p.1, σ)) (V (p.1, σ)) (U (p.1, σ)) (W (p.1, σ)))
      (fderiv ℝ (fderiv ℝ Γ) (c p) (ps c p) (V p) (U p) (W p) +
        fderiv ℝ Γ (c p) (ps V p) (U p) (W p) +
        fderiv ℝ Γ (c p) (V p) (ps U p) (W p) +
        fderiv ℝ Γ (c p) (V p) (U p) (ps W p)) p.2 := by
    have ha := hDΓ_s.clm_apply hV_s
    have hb := ha.clm_apply hU_s
    have hcc := hb.clm_apply hW_s
    refine hcc.congr_deriv ?_
    change ((fderiv ℝ (fderiv ℝ Γ) (c p) (ps c p) (V p) + fderiv ℝ Γ (c p) (ps V p)) (U p) +
          fderiv ℝ Γ (c p) (V p) (ps U p)) (W p) +
        fderiv ℝ Γ (c p) (V p) (U p) (ps W p) = _
    simp only [FunLike.coe_add, Pi.add_apply]
  have hΓVW := hasDerivAt_Gamma_ps Γ c V W p hΓ1 hc1 hV1 hW1
  have hΓUW := hasDerivAt_Gamma_ps Γ c U W p hΓ1 hc1 hU1 hW1
  have ht3 : HasDerivAt (fun σ => Γ (c (p.1, σ)) (U (p.1, σ)) (Γ (c (p.1, σ)) (V (p.1, σ)) (W (p.1, σ))))
      (fderiv ℝ Γ (c p) (ps c p) (U p) (Γ (c p) (V p) (W p)) +
        Γ (c p) (ps U p) (Γ (c p) (V p) (W p)) +
        Γ (c p) (U p) (fderiv ℝ Γ (c p) (ps c p) (V p) (W p)) +
        Γ (c p) (U p) (Γ (c p) (ps V p) (W p)) +
        Γ (c p) (U p) (Γ (c p) (V p) (ps W p))) p.2 := by
    have ha := hasDerivAt_clm_apply_vec hΓ_s hU_s
    have hb := hasDerivAt_clm_apply_vec ha hΓVW
    convert hb using 1
    simp only [FunLike.coe_add, Pi.add_apply, map_add]
    abel
  have ht4 : HasDerivAt (fun σ => Γ (c (p.1, σ)) (V (p.1, σ)) (Γ (c (p.1, σ)) (U (p.1, σ)) (W (p.1, σ))))
      (fderiv ℝ Γ (c p) (ps c p) (V p) (Γ (c p) (U p) (W p)) +
        Γ (c p) (ps V p) (Γ (c p) (U p) (W p)) +
        Γ (c p) (V p) (fderiv ℝ Γ (c p) (ps c p) (U p) (W p)) +
        Γ (c p) (V p) (Γ (c p) (ps U p) (W p)) +
        Γ (c p) (V p) (Γ (c p) (U p) (ps W p))) p.2 := by
    have ha := hasDerivAt_clm_apply_vec hΓ_s hV_s
    have hb := hasDerivAt_clm_apply_vec ha hΓUW
    convert hb using 1
    simp only [FunLike.coe_add, Pi.add_apply, map_add]
    abel
  exact ((ht1.sub ht2).add ht3).sub ht4

private lemma differentiableAt_riemannR_pt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c U V W : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hΓ : ContDiff ℝ 2 Γ)
    (hc : ContDiff ℝ 1 c) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) :
    DifferentiableAt ℝ (fun τ => riemannR Γ (c (τ, p.2)) (U (τ, p.2)) (V (τ, p.2)) (W (τ, p.2))) p.1 := by
  have hΓ1 : DifferentiableAt ℝ Γ (c p) := hΓ.differentiable (by norm_num) (c p)
  have hDΓ := (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (c p)
  have hc1 : DifferentiableAt ℝ c p := hc.differentiable (by norm_num) p
  have hU1 : DifferentiableAt ℝ U p := hU.differentiable (by norm_num) p
  have hV1 : DifferentiableAt ℝ V p := hV.differentiable (by norm_num) p
  have hW1 : DifferentiableAt ℝ W p := hW.differentiable (by norm_num) p
  have hU_t := hasDerivAt_pt_s U p hU1
  have hV_t := hasDerivAt_pt_s V p hV1
  have hW_t := hasDerivAt_pt_s W p hW1
  have hDΓ_t := hDΓ.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_pt_s c p hc1)
  have hΓ_t := hasDerivAt_comp_pt Γ c p hΓ1 hc1
  have ht1 := ((hDΓ_t.clm_apply hU_t).clm_apply hV_t).clm_apply hW_t
  have ht2 := ((hDΓ_t.clm_apply hV_t).clm_apply hU_t).clm_apply hW_t
  have ht3 := (hΓ_t.clm_apply hU_t).clm_apply ((hΓ_t.clm_apply hV_t).clm_apply hW_t)
  have ht4 := (hΓ_t.clm_apply hV_t).clm_apply ((hΓ_t.clm_apply hU_t).clm_apply hW_t)
  exact (((ht1.sub ht2).add ht3).sub ht4).differentiableAt

private lemma Ds_riemannR {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c U V W : ℝ × ℝ → E) (p : ℝ × ℝ)
    (hΓ : ContDiff ℝ 2 Γ)
    (hc : ContDiff ℝ 1 c) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) :
    Ds Γ c (fun q => riemannR Γ (c q) (U q) (V q) (W q)) p =
      covDerivR Γ (c p) (ps c p) (U p) (V p) (W p) +
        riemannR Γ (c p) (Ds Γ c U p) (V p) (W p) +
        riemannR Γ (c p) (U p) (Ds Γ c V p) (W p) +
        riemannR Γ (c p) (U p) (V p) (Ds Γ c W p) := by
  have hΓ1 : DifferentiableAt ℝ Γ (c p) := hΓ.differentiable (by norm_num) (c p)
  have hDΓ := (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (c p)
  have hps_R := (hasDerivAt_riemannR_ps Γ c U V W p hΓ hc hU hV hW).deriv
  have hspatial : fderiv ℝ (fun q => riemannR Γ q (U p) (V p) (W p)) (c p) (ps c p) =
      fderiv ℝ (fderiv ℝ Γ) (c p) (ps c p) (U p) (V p) (W p) -
      fderiv ℝ (fderiv ℝ Γ) (c p) (ps c p) (V p) (U p) (W p) +
      fderiv ℝ Γ (c p) (ps c p) (U p) (Γ (c p) (V p) (W p)) +
      Γ (c p) (U p) (fderiv ℝ Γ (c p) (ps c p) (V p) (W p)) -
      fderiv ℝ Γ (c p) (ps c p) (V p) (Γ (c p) (U p) (W p)) -
      Γ (c p) (V p) (fderiv ℝ Γ (c p) (ps c p) (U p) (W p)) := by
    have hs1 := ((hDΓ.hasFDerivAt.clm_apply (hasFDerivAt_const (U p) (c p))).clm_apply
      (hasFDerivAt_const (V p) (c p))).clm_apply (hasFDerivAt_const (W p) (c p))
    have hs2 := ((hDΓ.hasFDerivAt.clm_apply (hasFDerivAt_const (V p) (c p))).clm_apply
      (hasFDerivAt_const (U p) (c p))).clm_apply (hasFDerivAt_const (W p) (c p))
    have hΓUp : HasFDerivAt (fun q => Γ q (U p)) ((fderiv ℝ Γ (c p)).flip (U p)) (c p) :=
      hasFDerivAt_clm_eval Γ (c p) (U p) hΓ1
    have hΓVp : HasFDerivAt (fun q => Γ q (V p)) ((fderiv ℝ Γ (c p)).flip (V p)) (c p) :=
      hasFDerivAt_clm_eval Γ (c p) (V p) hΓ1
    have hΓVpWp : HasFDerivAt (fun q => Γ q (V p) (W p))
        (((fderiv ℝ Γ (c p)).flip (V p)).flip (W p)) (c p) := by
      have h := hasFDerivAt_clm_eval (fun q => Γ q (V p)) (c p) (W p) hΓVp.differentiableAt
      rwa [hΓVp.fderiv] at h
    have hΓUpWp : HasFDerivAt (fun q => Γ q (U p) (W p))
        (((fderiv ℝ Γ (c p)).flip (U p)).flip (W p)) (c p) := by
      have h := hasFDerivAt_clm_eval (fun q => Γ q (U p)) (c p) (W p) hΓUp.differentiableAt
      rwa [hΓUp.fderiv] at h
    have hs3 := hΓUp.clm_apply hΓVpWp
    have hs4 := hΓVp.clm_apply hΓUpWp
    have htot : HasFDerivAt (fun q => riemannR Γ q (U p) (V p) (W p)) _ (c p) :=
      ((hs1.sub hs2).add hs3).sub hs4
    rw [htot.fderiv]
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero]
    abel
  unfold Ds covDerivR
  change deriv (fun σ => riemannR Γ (c (p.1, σ)) (U (p.1, σ)) (V (p.1, σ)) (W (p.1, σ))) p.2 +
      Γ (c p) (ps c p) (riemannR Γ (c p) (U p) (V p) (W p)) = _
  rw [hps_R, hspatial]
  unfold riemannR
  simp only [map_add, FunLike.coe_add, Pi.add_apply]
  abel

private lemma hasDerivAt_radial_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ => τ • (X + σ • Y)) (τ • Y) 0 := by
  have h1 : HasDerivAt (fun σ : ℝ => X + σ • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add X
  exact h1.const_smul τ

private lemma jacobi_eq_for_radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E)
    (hΓsym : ∀ p u w : E, Γ p u w = Γ p w u)
    (hΓ : ContDiff ℝ 1 Γ)
    (hexp : ContDiff ℝ 3 expX)
    (hgeo : IsRadialGeodesicMap Γ expX)
    (X Z : E) (t : ℝ) :
    jacobiOp Γ (fun s => expX (s • X)) (fun s => fderiv ℝ expX (s • X) (s • Z)) t = 0 := by
  let c : ℝ × ℝ → E := fun p => expX (p.1 • (X + p.2 • Z))
  have hc : ContDiff ℝ 3 c :=
    hexp.comp (contDiff_fst.smul (contDiff_const.add (contDiff_snd.smul contDiff_const)))
  have hc2 : ContDiff ℝ 2 c := hc.of_le (by norm_num)
  have hpt_c : ContDiff ℝ 2 (pt c) := contDiff_pt c (n := 2) hc (by norm_num)
  have hgeo_c : ∀ q : ℝ × ℝ, Dt Γ c (pt c) q = 0 := fun q => hgeo (X + q.2 • Z) q.1
  have hDs0 : Ds Γ c (Dt Γ c (pt c)) (t, 0) = 0 := by
    have hfun : Dt Γ c (pt c) = fun _ => 0 := funext hgeo_c
    unfold Ds
    rw [hfun]
    simp [ps]
  have hricci := ricci_comm_2d Γ c (pt c) (t, 0) hΓ hc2 hpt_c
  rw [hDs0, zero_sub] at hricci
  have hDt_eq : Dt Γ c (Ds Γ c (pt c)) (t, 0) = Dt Γ c (Dt Γ c (ps c)) (t, 0) := by
    have heq : Ds Γ c (pt c) = Dt Γ c (ps c) := funext fun q => torsion_free_2d Γ c q hΓsym hc2
    rw [heq]
  have hps_val : ∀ τ : ℝ, ps c (τ, 0) = fderiv ℝ expX (τ • X) (τ • Z) := by
    intro τ
    have h1 := hasDerivAt_radial_variation X Z τ
    have h2 := (hexp.differentiable (by norm_num) (τ • (X + (0 : ℝ) • Z))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    rw [zero_smul, add_zero] at h2
    exact h2.deriv
  have hjac : Dt Γ c (Dt Γ c (ps c)) (t, 0) +
      riemannR Γ (c (t, 0)) (ps c (t, 0)) (pt c (t, 0)) (pt c (t, 0)) = 0 := by
    rw [← hDt_eq]
    have h := congrArg Neg.neg hricci
    simp only [neg_neg] at h
    rw [h]
    abel
  have hps_fun : (fun τ => ps c (τ, 0)) = fun τ => fderiv ℝ expX (τ • X) (τ • Z) :=
    funext hps_val
  have hc_fun : (fun τ => c (τ, 0)) = fun τ => expX (τ • X) := by
    funext τ; simp [c]
  have hDt_fun : (fun τ => Dt Γ c (ps c) (τ, 0)) =
      covDerivAlong Γ (fun s => expX (s • X)) (fun s => fderiv ℝ expX (s • X) (s • Z)) := by
    funext τ
    change deriv (fun s => ps c (s, 0)) τ +
        Γ (c (τ, 0)) (deriv (fun s => c (s, 0)) τ) (ps c (τ, 0)) = _
    rw [hps_fun, hc_fun, congrFun hc_fun τ, hps_val τ]
    rfl
  have hconv : Dt Γ c (Dt Γ c (ps c)) (t, 0) +
      riemannR Γ (c (t, 0)) (ps c (t, 0)) (pt c (t, 0)) (pt c (t, 0)) =
      jacobiOp Γ (fun s => expX (s • X)) (fun s => fderiv ℝ expX (s • X) (s • Z)) t := by
    change deriv (fun τ => Dt Γ c (ps c) (τ, 0)) t +
        Γ (c (t, 0)) (deriv (fun τ => c (τ, 0)) t) (Dt Γ c (ps c) (t, 0)) +
        riemannR Γ (c (t, 0)) (ps c (t, 0)) (deriv (fun τ => c (τ, 0)) t) (deriv (fun τ => c (τ, 0)) t) = _
    rw [hDt_fun, hc_fun, congrFun hc_fun t, congrFun hDt_fun t, hps_val t]
    rfl
  rw [← hconv]
  exact hjac

private lemma part3 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (expX : E → E)
    (hΓsym : ∀ p u w : E, Γ p u w = Γ p w u)
    (hΓ : ContDiff ℝ 2 Γ)
    (hexp : ContDiff ℝ 4 expX)
    (hD0 : fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E)
    (hgeo : IsRadialGeodesicMap Γ expX) :
    ∀ X Y Z : E,
      let γ : ℝ → E := fun t => expX (t • X)
      let J_Y : ℝ → E := fun t => fderiv ℝ expX (t • X) (t • Y)
      let J_Z : ℝ → E := fun t => fderiv ℝ expX (t • X) (t • Z)
      let K : ℝ → E := fun t => (t ^ 2) • covHessExp Γ expX (t • X) Y Z
      J_Z 0 = 0 ∧
      covDerivAlong Γ γ J_Z 0 = Z ∧
      (∀ t : ℝ, jacobiOp Γ γ J_Z t = 0) ∧
      K 0 = 0 ∧
      covDerivAlong Γ γ K 0 = 0 ∧
      K 1 = covHessExp Γ expX X Y Z ∧
      (∀ t : ℝ, jacobiOp Γ γ K t = secondVarForcing Γ γ J_Y J_Z t) := by
  intro X Y Z
  dsimp only
  have hΓ1 : ContDiff ℝ 1 Γ := hΓ.of_le (by norm_num)
  have hexp3 : ContDiff ℝ 3 expX := hexp.of_le (by norm_num)
  have hexp2 : ContDiff ℝ 2 expX := hexp.of_le (by norm_num)
  have hJZ0 : fderiv ℝ expX ((0 : ℝ) • X) ((0 : ℝ) • Z) = 0 := by simp
  have hJZ'0 : covDerivAlong Γ (fun t => expX (t • X))
      (fun t => fderiv ℝ expX (t • X) (t • Z)) 0 = Z := by
    unfold covDerivAlong
    dsimp only
    rw [hJZ0, map_zero, add_zero]
    have hfd : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ expX (t • X)) 0 :=
      ((hexp2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) ((0 : ℝ) • X)).comp 0
        ((hasDerivAt_id (0 : ℝ)).smul_const X).differentiableAt
    have hd : HasDerivAt (fun t : ℝ => fderiv ℝ expX (t • X) (t • Z)) Z 0 := by
      have h := hasDerivAt_clm_apply_vec hfd.hasDerivAt ((hasDerivAt_id (0 : ℝ)).smul_const Z)
      simpa [hD0] using h
    exact hd.deriv
  have hJZ_jac : ∀ t : ℝ, jacobiOp Γ (fun s => expX (s • X))
      (fun s => fderiv ℝ expX (s • X) (s • Z)) t = 0 :=
    fun t => jacobi_eq_for_radial Γ expX hΓsym hΓ1 hexp3 hgeo X Z t
  have hK0 : ((0 : ℝ) ^ 2) • covHessExp Γ expX ((0 : ℝ) • X) Y Z = 0 := by simp
  have hK1 : ((1 : ℝ) ^ 2) • covHessExp Γ expX ((1 : ℝ) • X) Y Z = covHessExp Γ expX X Y Z := by
    simp
  have hK'0 : covDerivAlong Γ (fun t => expX (t • X))
      (fun t => (t ^ 2) • covHessExp Γ expX (t • X) Y Z) 0 = 0 := by
    unfold covDerivAlong
    dsimp only
    rw [hK0, map_zero, add_zero]
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hhess_diff : DifferentiableAt ℝ (fun t : ℝ => covHessExp Γ expX (t • X) Y Z) 0 := by
      have hfd1 : ContDiff ℝ 2 (fderiv ℝ expX) := hexp3.fderiv_right (m := 2) (by norm_num)
      have hfd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ expX)) := hfd1.fderiv_right (m := 1) (by norm_num)
      have hsm : ContDiff ℝ 1 (fun t : ℝ => t • X) := contDiff_id.smul contDiff_const
      have h1 : ContDiff ℝ 1 (fun t : ℝ => fderiv ℝ (fun W => fderiv ℝ expX W Z) (t • X) Y) := by
        have heq : (fun t : ℝ => fderiv ℝ (fun W => fderiv ℝ expX W Z) (t • X) Y) =
            (fun t : ℝ => fderiv ℝ (fderiv ℝ expX) (t • X) Y Z) := by
          funext t; exact fderiv_apply_eq expX (t • X) Y Z hexp2
        rw [heq]
        exact ((hfd2.comp hsm).clm_apply contDiff_const).clm_apply contDiff_const
      have h2 : ContDiff ℝ 1 (fun t : ℝ => Γ (expX (t • X)) (fderiv ℝ expX (t • X) Y) (fderiv ℝ expX (t • X) Z)) :=
        ((hΓ1.comp (hexp2.of_le (by norm_num) |>.comp hsm)).clm_apply
          ((hfd1.of_le (by norm_num) |>.comp hsm).clm_apply contDiff_const)).clm_apply
          ((hfd1.of_le (by norm_num) |>.comp hsm).clm_apply contDiff_const)
      exact (h1.add h2).differentiable (by norm_num) 0
    have hd := hsq.smul hhess_diff.hasDerivAt
    have hderiv : deriv (fun t : ℝ => t ^ 2 • covHessExp Γ expX (t • X) Y Z) 0 =
        ((0 : ℝ) ^ 2) • deriv (fun t : ℝ => covHessExp Γ expX (t • X) Y Z) 0 +
          (0 : ℝ) • covHessExp Γ expX ((0 : ℝ) • X) Y Z := hd.deriv
    rw [hderiv]
    simp
  have hK_ode : ∀ t : ℝ,
      jacobiOp Γ (fun s => expX (s • X)) (fun s => (s ^ 2) • covHessExp Γ expX (s • X) Y Z) t =
        secondVarForcing Γ (fun s => expX (s • X))
          (fun s => fderiv ℝ expX (s • X) (s • Y))
          (fun s => fderiv ℝ expX (s • X) (s • Z)) t := by
    intro t
    let c : ℝ × ℝ → E := fun p => expX (p.1 • (X + p.2 • Y))
    let JZ2 : ℝ × ℝ → E := fun p => fderiv ℝ expX (p.1 • (X + p.2 • Y)) (p.1 • Z)
    have harg : ContDiff ℝ 4 (fun p : ℝ × ℝ => p.1 • (X + p.2 • Y)) :=
      contDiff_fst.smul (contDiff_const.add (contDiff_snd.smul contDiff_const))
    have hc4 : ContDiff ℝ 4 c := hexp.comp harg
    have hc3 : ContDiff ℝ 3 c := hc4.of_le (by norm_num)
    have hc2 : ContDiff ℝ 2 c := hc4.of_le (by norm_num)
    have hc1 : ContDiff ℝ 1 c := hc4.of_le (by norm_num)
    have hJZ3 : ContDiff ℝ 3 JZ2 :=
      ((hexp.fderiv_right (m := 3) (by norm_num)).comp (harg.of_le (by norm_num))).clm_apply
        (contDiff_fst.smul contDiff_const)
    have hJZ2 : ContDiff ℝ 2 JZ2 := hJZ3.of_le (by norm_num)
    have hJZ1 : ContDiff ℝ 1 JZ2 := hJZ3.of_le (by norm_num)
    have hDtJZ2 : ContDiff ℝ 2 (Dt Γ c JZ2) :=
      contDiff_Dt Γ c JZ2 (n := 2) hΓ hc3 hJZ3 (by norm_num)
    have hptc1 : ContDiff ℝ 1 (pt c) := contDiff_pt c (n := 1) hc2 (by norm_num)
    have hpsc1 : ContDiff ℝ 1 (ps c) := contDiff_ps c (n := 1) hc2 (by norm_num)
    have hjac2 : ∀ q : ℝ × ℝ,
        Dt Γ c (Dt Γ c JZ2) q + riemannR Γ (c q) (JZ2 q) (pt c q) (pt c q) = 0 := fun q =>
      jacobi_eq_for_radial Γ expX hΓsym hΓ1 hexp3 hgeo (X + q.2 • Y) Z q.1
    have hDs_sum : Ds Γ c (fun q => Dt Γ c (Dt Γ c JZ2) q +
        riemannR Γ (c q) (JZ2 q) (pt c q) (pt c q)) (t, 0) = 0 := by
      have hfun : (fun q => Dt Γ c (Dt Γ c JZ2) q +
          riemannR Γ (c q) (JZ2 q) (pt c q) (pt c q)) = fun _ => 0 := funext hjac2
      unfold Ds
      rw [hfun]
      simp [ps]
    have hDs_split : Ds Γ c (fun q => Dt Γ c (Dt Γ c JZ2) q +
          riemannR Γ (c q) (JZ2 q) (pt c q) (pt c q)) (t, 0) =
        Ds Γ c (Dt Γ c (Dt Γ c JZ2)) (t, 0) +
          Ds Γ c (fun q => riemannR Γ (c q) (JZ2 q) (pt c q) (pt c q)) (t, 0) := by
      have hA : ContDiff ℝ 1 (Dt Γ c (Dt Γ c JZ2)) :=
        contDiff_Dt Γ c (Dt Γ c JZ2) (n := 1) hΓ1 hc2 hDtJZ2 (by norm_num)
      have hB_diff := (hasDerivAt_riemannR_ps Γ c JZ2 (pt c) (pt c) (t, 0) hΓ hc1 hJZ1 hptc1 hptc1).differentiableAt
      unfold Ds
      have hps_add : ps (fun q => Dt Γ c (Dt Γ c JZ2) q +
            riemannR Γ (c q) (JZ2 q) (pt c q) (pt c q)) (t, 0) =
          ps (Dt Γ c (Dt Γ c JZ2)) (t, 0) +
            ps (fun q => riemannR Γ (c q) (JZ2 q) (pt c q) (pt c q)) (t, 0) :=
        ((hasDerivAt_ps_t _ (t, 0) (hA.differentiable (by norm_num) (t, 0))).add
          hB_diff.hasDerivAt).deriv
      rw [hps_add, map_add]
      abel
    rw [hDs_split] at hDs_sum
    have hcomm1 := ricci_comm_2d Γ c (Dt Γ c JZ2) (t, 0) hΓ1 hc2 hDtJZ2
    have hcomm2 : ∀ τ : ℝ, Ds Γ c (Dt Γ c JZ2) (τ, 0) =
        Dt Γ c (Ds Γ c JZ2) (τ, 0) + riemannR Γ (c (τ, 0)) (ps c (τ, 0)) (pt c (τ, 0)) (JZ2 (τ, 0)) := by
      intro τ
      have h := ricci_comm_2d Γ c JZ2 (τ, 0) hΓ1 hc2 hJZ2
      rw [eq_add_of_sub_eq h, add_comm]
    have hDt_Ds_Dt : Dt Γ c (Ds Γ c (Dt Γ c JZ2)) (t, 0) =
        Dt Γ c (Dt Γ c (Ds Γ c JZ2)) (t, 0) +
          Dt Γ c (fun q => riemannR Γ (c q) (ps c q) (pt c q) (JZ2 q)) (t, 0) := by
      have hA : ContDiff ℝ 1 (Dt Γ c (Ds Γ c JZ2)) :=
        contDiff_Dt Γ c (Ds Γ c JZ2) (n := 1) hΓ1 hc2
          (contDiff_Ds Γ c JZ2 (n := 2) hΓ hc3 hJZ3 (by norm_num)) (by norm_num)
      have hB_diff := differentiableAt_riemannR_pt Γ c (ps c) (pt c) JZ2 (t, 0) hΓ hc1 hpsc1 hptc1 hJZ1
      have hfun_eq : (fun τ => Ds Γ c (Dt Γ c JZ2) (τ, 0)) =
          fun τ => Dt Γ c (Ds Γ c JZ2) (τ, 0) +
            riemannR Γ (c (τ, 0)) (ps c (τ, 0)) (pt c (τ, 0)) (JZ2 (τ, 0)) := funext hcomm2
      change deriv (fun τ => Ds Γ c (Dt Γ c JZ2) (τ, 0)) t +
          Γ (c (t, 0)) (pt c (t, 0)) (Ds Γ c (Dt Γ c JZ2) (t, 0)) =
        (deriv (fun τ => Dt Γ c (Ds Γ c JZ2) (τ, 0)) t +
          Γ (c (t, 0)) (pt c (t, 0)) (Dt Γ c (Ds Γ c JZ2) (t, 0))) +
        (deriv (fun τ => riemannR Γ (c (τ, 0)) (ps c (τ, 0)) (pt c (τ, 0)) (JZ2 (τ, 0))) t +
          Γ (c (t, 0)) (pt c (t, 0)) (riemannR Γ (c (t, 0)) (ps c (t, 0)) (pt c (t, 0)) (JZ2 (t, 0))))
      rw [hfun_eq, hcomm2 t]
      have hd : deriv (fun τ => Dt Γ c (Ds Γ c JZ2) (τ, 0) +
            riemannR Γ (c (τ, 0)) (ps c (τ, 0)) (pt c (τ, 0)) (JZ2 (τ, 0))) t =
          deriv (fun τ => Dt Γ c (Ds Γ c JZ2) (τ, 0)) t +
            deriv (fun τ => riemannR Γ (c (τ, 0)) (ps c (τ, 0)) (pt c (τ, 0)) (JZ2 (τ, 0))) t :=
        ((hasDerivAt_pt_s _ (t, 0) (hA.differentiable (by norm_num) (t, 0))).add
          hB_diff.hasDerivAt).deriv
      rw [hd, map_add]
      abel
    have hDs_Dt_Dt : Ds Γ c (Dt Γ c (Dt Γ c JZ2)) (t, 0) =
        Dt Γ c (Dt Γ c (Ds Γ c JZ2)) (t, 0) +
          Dt Γ c (fun q => riemannR Γ (c q) (ps c q) (pt c q) (JZ2 q)) (t, 0) +
          riemannR Γ (c (t, 0)) (ps c (t, 0)) (pt c (t, 0)) (Dt Γ c JZ2 (t, 0)) := by
      rw [eq_add_of_sub_eq hcomm1, hDt_Ds_Dt]
      abel
    have hDs_R := Ds_riemannR Γ c JZ2 (pt c) (pt c) (t, 0) hΓ hc1 hJZ1 hptc1 hptc1
    rw [torsion_free_2d Γ c (t, 0) hΓsym hc2] at hDs_R
    rw [hDs_Dt_Dt, hDs_R] at hDs_sum
    have hc_slice : (fun τ => c (τ, 0)) = fun τ => expX (τ • X) := by
      funext τ; simp [c]
    have hJZ_slice : (fun τ => JZ2 (τ, 0)) = fun τ => fderiv ℝ expX (τ • X) (τ • Z) := by
      funext τ; simp [JZ2]
    have hps_slice : (fun τ => ps c (τ, 0)) = fun τ => fderiv ℝ expX (τ • X) (τ • Y) := by
      funext τ
      have h1 := hasDerivAt_radial_variation X Y τ
      have h2 := (hexp.differentiable (by norm_num) (τ • (X + (0 : ℝ) • Y))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      rw [zero_smul, add_zero] at h2
      exact h2.deriv
    have hDs_JZ_slice : (fun τ => Ds Γ c JZ2 (τ, 0)) =
        fun τ => (τ ^ 2) • covHessExp Γ expX (τ • X) Y Z := by
      funext τ
      have h1 := hasDerivAt_radial_variation X Y τ
      have hfd := (hexp2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (τ • (X + (0 : ℝ) • Y))
      have h2 := (hasFDerivAt_clm_eval (fderiv ℝ expX) (τ • (X + (0 : ℝ) • Y)) (τ • Z) hfd).comp_hasDerivAt (0 : ℝ) h1
      rw [zero_smul, add_zero] at h2
      have hps_JZ : ps JZ2 (τ, 0) = (τ ^ 2) • fderiv ℝ (fun W => fderiv ℝ expX W Z) (τ • X) Y := by
        have h2d : deriv (fun σ : ℝ => fderiv ℝ expX (τ • (X + σ • Y)) (τ • Z)) (0 : ℝ) =
            ((fderiv ℝ (fderiv ℝ expX) (τ • X)).flip (τ • Z)) (τ • Y) := h2.deriv
        change deriv (fun σ => fderiv ℝ expX (τ • (X + σ • Y)) (τ • Z)) 0 = _
        rw [h2d]
        change fderiv ℝ (fderiv ℝ expX) (τ • X) (τ • Y) (τ • Z) = _
        rw [fderiv_apply_eq expX (τ • X) Y Z hexp2]
        simp [sq, mul_smul]
      unfold Ds covHessExp
      rw [hps_JZ, congrFun hps_slice τ]
      simp only [c, JZ2, zero_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_add]
      simp [sq, mul_smul]
    have hpt_slice : ∀ τ : ℝ, pt c (τ, 0) = deriv (fun s => expX (s • X)) τ := by
      intro τ; change deriv (fun s => c (s, 0)) τ = _; rw [hc_slice]
    have hDt_JZ_slice : Dt Γ c JZ2 (t, 0) =
        covDerivAlong Γ (fun s => expX (s • X)) (fun s => fderiv ℝ expX (s • X) (s • Z)) t := by
      change deriv (fun s => JZ2 (s, 0)) t + Γ (c (t, 0)) (pt c (t, 0)) (JZ2 (t, 0)) = _
      rw [hJZ_slice, hpt_slice t, congrFun hc_slice t, congrFun hJZ_slice t]
      rfl
    have hDt_ps_slice : Dt Γ c (ps c) (t, 0) =
        covDerivAlong Γ (fun s => expX (s • X)) (fun s => fderiv ℝ expX (s • X) (s • Y)) t := by
      change deriv (fun s => ps c (s, 0)) t + Γ (c (t, 0)) (pt c (t, 0)) (ps c (t, 0)) = _
      rw [hps_slice, hpt_slice t, congrFun hc_slice t, congrFun hps_slice t]
      rfl
    have hDt_Ds_JZ_slice : (fun τ => Dt Γ c (Ds Γ c JZ2) (τ, 0)) =
        covDerivAlong Γ (fun s => expX (s • X)) (fun s => (s ^ 2) • covHessExp Γ expX (s • X) Y Z) := by
      funext τ
      change deriv (fun s => Ds Γ c JZ2 (s, 0)) τ + Γ (c (τ, 0)) (pt c (τ, 0)) (Ds Γ c JZ2 (τ, 0)) = _
      rw [hDs_JZ_slice, hpt_slice τ, congrFun hc_slice τ, congrFun hDs_JZ_slice τ]
      rfl
    have hDt_Dt_Ds_JZ : Dt Γ c (Dt Γ c (Ds Γ c JZ2)) (t, 0) =
        covDerivAlong Γ (fun s => expX (s • X))
          (covDerivAlong Γ (fun s => expX (s • X)) (fun s => (s ^ 2) • covHessExp Γ expX (s • X) Y Z)) t := by
      change deriv (fun s => Dt Γ c (Ds Γ c JZ2) (s, 0)) t +
          Γ (c (t, 0)) (pt c (t, 0)) (Dt Γ c (Ds Γ c JZ2) (t, 0)) = _
      rw [hDt_Ds_JZ_slice, hpt_slice t, congrFun hc_slice t, congrFun hDt_Ds_JZ_slice t]
      rfl
    have hDt_R_slice : Dt Γ c (fun q => riemannR Γ (c q) (ps c q) (pt c q) (JZ2 q)) (t, 0) =
        covDerivAlong Γ (fun s => expX (s • X))
          (fun s => riemannR Γ (expX (s • X)) (fderiv ℝ expX (s • X) (s • Y))
            (deriv (fun r => expX (r • X)) s) (fderiv ℝ expX (s • X) (s • Z))) t := by
      have hfun : (fun s => riemannR Γ (c (s, 0)) (ps c (s, 0)) (pt c (s, 0)) (JZ2 (s, 0))) =
          fun s => riemannR Γ (expX (s • X)) (fderiv ℝ expX (s • X) (s • Y))
            (deriv (fun r => expX (r • X)) s) (fderiv ℝ expX (s • X) (s • Z)) := by
        funext s
        rw [congrFun hc_slice s, congrFun hps_slice s, hpt_slice s, congrFun hJZ_slice s]
      change deriv (fun s => riemannR Γ (c (s, 0)) (ps c (s, 0)) (pt c (s, 0)) (JZ2 (s, 0))) t +
          Γ (c (t, 0)) (pt c (t, 0)) (riemannR Γ (c (t, 0)) (ps c (t, 0)) (pt c (t, 0)) (JZ2 (t, 0))) = _
      rw [hfun, hpt_slice t, congrFun hc_slice t, congrFun hps_slice t, congrFun hJZ_slice t]
      rfl
    rw [hDt_Dt_Ds_JZ, hDt_R_slice, hDt_JZ_slice, hDt_ps_slice,
        congrFun hDs_JZ_slice t, congrFun hps_slice t, congrFun hJZ_slice t,
        hpt_slice t, congrFun hc_slice t] at hDs_sum
    unfold jacobiOp secondVarForcing
    apply eq_neg_of_add_eq_zero_left
    rw [← hDs_sum]
    abel
  exact ⟨hJZ0, hJZ'0, hJZ_jac, hK0, hK'0, hK1, hK_ode⟩

/-! ## Part 4: Curvature Symmetries & Green-Function Integral Representation -/

private lemma riemannR_skew_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (p u v w : E) :
    riemannR Γ p u v w = -riemannR Γ p v u w := by
  unfold riemannR
  abel

private lemma first_bianchi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (p u v w : E)
    (hΓsym : ∀ q a b : E, Γ q a b = Γ q b a)
    (hΓ : DifferentiableAt ℝ Γ p) :
    riemannR Γ p u v w + riemannR Γ p v w u + riemannR Γ p w u v = 0 := by
  have hDΓsym : ∀ a b c : E, fderiv ℝ Γ p a b c = fderiv ℝ Γ p a c b := by
    intro a b c
    have h1 : (fun q => Γ q b c) = (fun q => Γ q c b) := funext fun q => hΓsym q b c
    have hd1 : HasFDerivAt (fun q => Γ q b c) (((fderiv ℝ Γ p).flip b).flip c) p := by
      have ha := hasFDerivAt_clm_eval Γ p b hΓ
      have hb := hasFDerivAt_clm_eval (fun q => Γ q b) p c ha.differentiableAt
      rwa [ha.fderiv] at hb
    have hd2 : HasFDerivAt (fun q => Γ q c b) (((fderiv ℝ Γ p).flip c).flip b) p := by
      have ha := hasFDerivAt_clm_eval Γ p c hΓ
      have hb := hasFDerivAt_clm_eval (fun q => Γ q c) p b ha.differentiableAt
      rwa [ha.fderiv] at hb
    rw [h1] at hd1
    have heq := hd1.unique hd2
    exact congrArg (fun L : E →L[ℝ] E => L a) heq
  unfold riemannR
  rw [hDΓsym u w v, hDΓsym v u w, hDΓsym w v u,
      hΓsym p w v, hΓsym p u w, hΓsym p v u]
  abel

private lemma riemannR_skew_last {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (p u v w z : E)
    (hgcompat : IsMetricCompatible Γ g)
    (hΓ : DifferentiableAt ℝ Γ p) (hg : ContDiff ℝ 2 g) :
    g p (riemannR Γ p u v w) z + g p w (riemannR Γ p u v z) = 0 := by
  have hg1 : DifferentiableAt ℝ g p := hg.differentiable (by norm_num) p
  let φ : E → ℝ := fun q => g q w z
  have hφ : ContDiff ℝ 2 φ := (hg.clm_apply contDiff_const).clm_apply contDiff_const
  have hφ_fderiv : ∀ q b : E, fderiv ℝ φ q b = g q (Γ q b w) z + g q w (Γ q b z) := by
    intro q b
    have hgq : DifferentiableAt ℝ g q := hg.differentiable (by norm_num) q
    have ha := hasFDerivAt_clm_eval g q w hgq
    have hb := hasFDerivAt_clm_eval (fun r => g r w) q z ha.differentiableAt
    rw [ha.fderiv] at hb
    rw [hb.fderiv]
    exact hgcompat q b w z
  have hD2φ : ∀ a b : E,
      fderiv ℝ (fderiv ℝ φ) p a b =
        g p (Γ p a (Γ p b w)) z + g p (Γ p b w) (Γ p a z) + g p (fderiv ℝ Γ p a b w) z +
        g p (Γ p a w) (Γ p b z) + g p w (Γ p a (Γ p b z)) + g p w (fderiv ℝ Γ p a b z) := by
    intro a b
    have hfun : (fun q => fderiv ℝ φ q b) =
        fun q => g q (Γ q b w) z + g q w (Γ q b z) := funext fun q => hφ_fderiv q b
    have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) p :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
    have hLHS : HasFDerivAt (fun q => fderiv ℝ φ q b) ((fderiv ℝ (fderiv ℝ φ) p).flip b) p :=
      hasFDerivAt_clm_eval (fderiv ℝ φ) p b hDφ
    have hΓbw : HasFDerivAt (fun q => Γ q b w) (((fderiv ℝ Γ p).flip b).flip w) p := by
      have ha := hasFDerivAt_clm_eval Γ p b hΓ
      have hb := hasFDerivAt_clm_eval (fun q => Γ q b) p w ha.differentiableAt
      rwa [ha.fderiv] at hb
    have hΓbz : HasFDerivAt (fun q => Γ q b z) (((fderiv ℝ Γ p).flip b).flip z) p := by
      have ha := hasFDerivAt_clm_eval Γ p b hΓ
      have hb := hasFDerivAt_clm_eval (fun q => Γ q b) p z ha.differentiableAt
      rwa [ha.fderiv] at hb
    have hR1 : HasFDerivAt (fun q => g q (Γ q b w) z)
        (((g p).comp (((fderiv ℝ Γ p).flip b).flip w) +
            (fderiv ℝ g p).flip (Γ p b w)).flip z) p := by
      have ha := hg1.hasFDerivAt.clm_apply hΓbw
      have hb := hasFDerivAt_clm_eval (fun q => g q (Γ q b w)) p z ha.differentiableAt
      rwa [ha.fderiv] at hb
    have hR2 : HasFDerivAt (fun q => g q w (Γ q b z))
        ((g p w).comp (((fderiv ℝ Γ p).flip b).flip z) +
          ((fderiv ℝ g p).flip w).flip (Γ p b z)) p := by
      have ha := hasFDerivAt_clm_eval g p w hg1
      exact ha.clm_apply hΓbz
    rw [hfun] at hLHS
    have heq := congrArg (fun L : E →L[ℝ] ℝ => L a) (hLHS.unique (hR1.add hR2))
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at heq
    rw [heq, hgcompat p a (Γ p b w) z, hgcompat p a w (Γ p b z)]
    ring
  have hsym : fderiv ℝ (fderiv ℝ φ) p u v = fderiv ℝ (fderiv ℝ φ) p v u :=
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  rw [hD2φ u v, hD2φ v u] at hsym
  unfold riemannR
  simp only [map_sub, map_add, FunLike.coe_sub, FunLike.coe_add,
    Pi.sub_apply, Pi.add_apply]
  linarith

private lemma riemannR_tidal_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (p u v w : E)
    (hΓsym : ∀ q a b : E, Γ q a b = Γ q b a)
    (hgsym : ∀ q a b : E, g q a b = g q b a)
    (hgcompat : IsMetricCompatible Γ g)
    (hΓ : DifferentiableAt ℝ Γ p) (hg : ContDiff ℝ 2 g) :
    g p (riemannR Γ p u v v) w = g p u (riemannR Γ p w v v) := by
  let R4 : E → E → E → E → ℝ := fun a b c d => g p (riemannR Γ p a b c) d
  have hsk1 : ∀ a b c d, R4 a b c d = -R4 b a c d := fun a b c d => by
    dsimp only [R4]
    rw [riemannR_skew_first Γ p a b c, map_neg]
    rfl
  have hsk2 : ∀ a b c d, R4 a b c d = -R4 a b d c := fun a b c d => by
    dsimp only [R4]
    have h := riemannR_skew_last Γ g p a b c d hgcompat hΓ hg
    rw [hgsym p c (riemannR Γ p a b d)] at h
    linarith
  have hbi : ∀ a b c d, R4 a b c d + R4 b c a d + R4 c a b d = 0 := fun a b c d => by
    dsimp only [R4]
    have h := congrArg (fun x => g p x d) (first_bianchi Γ p a b c hΓsym hΓ)
    simpa [map_add, FunLike.coe_add, Pi.add_apply] using h
  have hpair : ∀ a b c d, R4 a b c d = R4 c d a b := by
    intro a b c d
    have e1 := hbi a b c d
    have e2 := hbi b c d a
    have e3 := hbi c d a b
    have e4 := hbi d a b c
    have k1 := hsk2 a b c d
    have k2 := hsk2 b c a d
    have k3 := hsk1 a c d b
    have k4 := hsk2 c a b d
    have k5 := hsk2 c d a b
    have k6 := hsk1 b d a c
    have k7 := hsk2 d b c a
    have k8 := hsk2 d a b c
    linarith
  have h1 : R4 u v v w = R4 v w u v := hpair u v v w
  have h2 : R4 v w u v = -R4 w v u v := hsk1 v w u v
  have h3 : R4 w v u v = -R4 w v v u := hsk2 w v u v
  rw [hgsym p u (riemannR Γ p w v v)]
  change R4 u v v w = R4 w v v u
  linarith

private lemma contDiff_deriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have heq : deriv f = fun t => fderiv ℝ f t 1 := by
    funext t
    exact (hf.differentiable (by norm_num) t).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma continuous_deriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ContDiff ℝ 1 f) : Continuous (deriv f) := by
  have heq : deriv f = fun t => fderiv ℝ f t 1 := by
    funext t
    exact (hf.differentiable (by norm_num) t).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma hasDerivAt_metric_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (γ U V : ℝ → E) (t : ℝ)
    (hgcompat : IsMetricCompatible Γ g)
    (hg : ContDiff ℝ 1 g)
    (hγ : DifferentiableAt ℝ γ t)
    (hU : DifferentiableAt ℝ U t) (hV : DifferentiableAt ℝ V t) :
    HasDerivAt (fun s => g (γ s) (U s) (V s))
      (g (γ t) (covDerivAlong Γ γ U t) (V t) + g (γ t) (U t) (covDerivAlong Γ γ V t)) t := by
  have hgγ := (hg.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h1 := hgγ.clm_apply hU.hasDerivAt
  have h2 := h1.clm_apply hV.hasDerivAt
  refine h2.congr_deriv ?_
  unfold covDerivAlong
  simp only [map_add, FunLike.coe_add, Pi.add_apply, Function.comp_apply,
    hgcompat (γ t) (deriv γ t) (U t) (V t)]
  ring

private lemma part4 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (expX : E → E)
    (hΓsym : ∀ p u w : E, Γ p u w = Γ p w u)
    (hgsym : ∀ p u v : E, g p u v = g p v u)
    (hgcompat : IsMetricCompatible Γ g)
    (hΓ : ContDiff ℝ 2 Γ)
    (hg : ContDiff ℝ 2 g)
    (hexp : ContDiff ℝ 4 expX)
    (hD0 : fderiv ℝ expX 0 = ContinuousLinearMap.id ℝ E)
    (hgeo : IsRadialGeodesicMap Γ expX) :
    ∀ (X Y Z ξ : E) (J_tilde : ℝ → E),
      let γ : ℝ → E := fun t => expX (t • X)
      let J_Y : ℝ → E := fun t => fderiv ℝ expX (t • X) (t • Y)
      let J_Z : ℝ → E := fun t => fderiv ℝ expX (t • X) (t • Z)
      ContDiff ℝ 2 J_tilde →
      (∀ t : ℝ, jacobiOp Γ γ J_tilde t = 0) →
      J_tilde 1 = 0 →
      covDerivAlong Γ γ J_tilde 1 = -ξ →
      g (expX X) (covHessExp Γ expX X Y Z) ξ =
        ∫ t in (0 : ℝ)..1, g (γ t) (secondVarForcing Γ γ J_Y J_Z t) (J_tilde t) := by
  intro X Y Z ξ J_tilde γ J_Y J_Z hJt hJt_eq hJt1 hJt'1
  let K : ℝ → E := fun t => (t ^ 2) • covHessExp Γ expX (t • X) Y Z
  have hp3 := part3 E Γ expX hΓsym hΓ hexp hD0 hgeo X Y Z
  dsimp only at hp3
  rcases hp3 with ⟨_, _, _, hK0, hK'0, hK1, hK_ode⟩
  have hΓ1 : ContDiff ℝ 1 Γ := hΓ.of_le (by norm_num)
  have hexp2 : ContDiff ℝ 2 expX := hexp.of_le (by norm_num)
  have hγ4 : ContDiff ℝ 4 γ := hexp.comp (contDiff_id.smul contDiff_const)
  have hγ2 : ContDiff ℝ 2 γ := hγ4.of_le (by norm_num)
  have hγ1 : ContDiff ℝ 1 γ := hγ4.of_le (by norm_num)
  have hK2 : ContDiff ℝ 2 K := by
    have hsm : ContDiff ℝ 2 (fun t : ℝ => t • X) := contDiff_id.smul contDiff_const
    have hfd2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ expX)) :=
      (hexp.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
    have hfd1 : ContDiff ℝ 2 (fderiv ℝ expX) :=
      (hexp.fderiv_right (m := 3) (by norm_num)).of_le (by norm_num)
    have hhess : ContDiff ℝ 2 (fun t : ℝ => covHessExp Γ expX (t • X) Y Z) := by
      have h1 : ContDiff ℝ 2 (fun t : ℝ => fderiv ℝ (fun W => fderiv ℝ expX W Z) (t • X) Y) := by
        have heq : (fun t : ℝ => fderiv ℝ (fun W => fderiv ℝ expX W Z) (t • X) Y) =
            (fun t : ℝ => fderiv ℝ (fderiv ℝ expX) (t • X) Y Z) := by
          funext t; exact fderiv_apply_eq expX (t • X) Y Z hexp2
        rw [heq]
        exact ((hfd2.comp hsm).clm_apply contDiff_const).clm_apply contDiff_const
      have h2 : ContDiff ℝ 2 (fun t : ℝ => Γ (expX (t • X)) (fderiv ℝ expX (t • X) Y) (fderiv ℝ expX (t • X) Z)) :=
        ((hΓ.comp hγ2).clm_apply ((hfd1.comp hsm).clm_apply contDiff_const)).clm_apply
          ((hfd1.comp hsm).clm_apply contDiff_const)
      exact h1.add h2
    exact (contDiff_id.pow 2).smul hhess
  have hDK1 : ContDiff ℝ 1 (covDerivAlong Γ γ K) := by
    have hderivK : ContDiff ℝ 1 (deriv K) := contDiff_deriv_one K hK2
    have hderivγ : ContDiff ℝ 1 (deriv γ) := contDiff_deriv_one γ hγ2
    exact hderivK.add (((hΓ1.comp hγ1).clm_apply hderivγ).clm_apply (hK2.of_le (by norm_num)))
  have hDJt1 : ContDiff ℝ 1 (covDerivAlong Γ γ J_tilde) := by
    have hderivJ : ContDiff ℝ 1 (deriv J_tilde) := contDiff_deriv_one J_tilde hJt
    have hderivγ : ContDiff ℝ 1 (deriv γ) := contDiff_deriv_one γ hγ2
    exact hderivJ.add (((hΓ1.comp hγ1).clm_apply hderivγ).clm_apply (hJt.of_le (by norm_num)))
  let Φ : ℝ → ℝ := fun t =>
    g (γ t) (covDerivAlong Γ γ K t) (J_tilde t) -
      g (γ t) (K t) (covDerivAlong Γ γ J_tilde t)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (g (γ t) (secondVarForcing Γ γ J_Y J_Z t) (J_tilde t)) t := by
    intro t
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
    have hγ_d := hγ1.differentiable (by norm_num) t
    have h1 := hasDerivAt_metric_along Γ g γ (covDerivAlong Γ γ K) J_tilde t hgcompat hg1 hγ_d
      (hDK1.differentiable (by norm_num) t) (hJt.differentiable (by norm_num) t)
    have h2 := hasDerivAt_metric_along Γ g γ K (covDerivAlong Γ γ J_tilde) t hgcompat hg1 hγ_d
      (hK2.differentiable (by norm_num) t) (hDJt1.differentiable (by norm_num) t)
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    have hjacK := hK_ode t
    have hjacJt := hJt_eq t
    unfold jacobiOp at hjacK hjacJt
    have hD2K : covDerivAlong Γ γ (covDerivAlong Γ γ K) t =
        secondVarForcing Γ γ J_Y J_Z t - riemannR Γ (γ t) (K t) (deriv γ t) (deriv γ t) :=
      eq_sub_of_add_eq hjacK
    have hD2Jt : covDerivAlong Γ γ (covDerivAlong Γ γ J_tilde) t =
        -riemannR Γ (γ t) (J_tilde t) (deriv γ t) (deriv γ t) :=
      eq_neg_of_add_eq_zero_left hjacJt
    have htidal := riemannR_tidal_symm Γ g (γ t) (K t) (deriv γ t) (J_tilde t)
      hΓsym hgsym hgcompat (hΓ1.differentiable (by norm_num) (γ t)) hg
    rw [hD2K, hD2Jt, map_sub, FunLike.coe_sub, Pi.sub_apply, map_neg, htidal]
    ring
  have hcont : Continuous (fun t => g (γ t) (secondVarForcing Γ γ J_Y J_Z t) (J_tilde t)) := by
    have heq : (fun t => g (γ t) (secondVarForcing Γ γ J_Y J_Z t) (J_tilde t)) =
        fun t => g (γ t) (covDerivAlong Γ γ (covDerivAlong Γ γ K) t) (J_tilde t) -
          g (γ t) (K t) (covDerivAlong Γ γ (covDerivAlong Γ γ J_tilde) t) := by
      funext t
      have hjacK := hK_ode t
      have hjacJt := hJt_eq t
      unfold jacobiOp at hjacK hjacJt
      have hD2K : covDerivAlong Γ γ (covDerivAlong Γ γ K) t =
          secondVarForcing Γ γ J_Y J_Z t - riemannR Γ (γ t) (K t) (deriv γ t) (deriv γ t) :=
        eq_sub_of_add_eq hjacK
      have hD2Jt : covDerivAlong Γ γ (covDerivAlong Γ γ J_tilde) t =
          -riemannR Γ (γ t) (J_tilde t) (deriv γ t) (deriv γ t) :=
        eq_neg_of_add_eq_zero_left hjacJt
      have htidal := riemannR_tidal_symm Γ g (γ t) (K t) (deriv γ t) (J_tilde t)
        hΓsym hgsym hgcompat (hΓ1.differentiable (by norm_num) (γ t)) hg
      rw [hD2K, hD2Jt, map_sub, FunLike.coe_sub, Pi.sub_apply, map_neg, htidal]
      ring
    rw [heq]
    have hg0 : Continuous (fun t => g (γ t)) := hg.continuous.comp hγ1.continuous
    have hD2K_c : Continuous (covDerivAlong Γ γ (covDerivAlong Γ γ K)) :=
      (continuous_deriv_one _ hDK1).add
        (((hΓ1.continuous.comp hγ1.continuous).clm_apply (continuous_deriv_one γ hγ1)).clm_apply
          hDK1.continuous)
    have hD2Jt_c : Continuous (covDerivAlong Γ γ (covDerivAlong Γ γ J_tilde)) :=
      (continuous_deriv_one _ hDJt1).add
        (((hΓ1.continuous.comp hγ1.continuous).clm_apply (continuous_deriv_one γ hγ1)).clm_apply
          hDJt1.continuous)
    exact ((hg0.clm_apply hD2K_c).clm_apply hJt.continuous).sub
      ((hg0.clm_apply hK2.continuous).clm_apply hD2Jt_c)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hΦ_deriv t) (hcont.intervalIntegrable 0 1)
  rw [hint]
  dsimp only [Φ, K]
  change g (expX X) (covHessExp Γ expX X Y Z) ξ =
      g (γ 1) (covDerivAlong Γ γ (fun t => t ^ 2 • covHessExp Γ expX (t • X) Y Z) 1) (J_tilde 1) -
        g (γ 1) ((1 : ℝ) ^ 2 • covHessExp Γ expX ((1 : ℝ) • X) Y Z) (covDerivAlong Γ γ J_tilde 1) -
      (g (γ 0) (covDerivAlong Γ γ (fun t => t ^ 2 • covHessExp Γ expX (t • X) Y Z) 0) (J_tilde 0) -
        g (γ 0) ((0 : ℝ) ^ 2 • covHessExp Γ expX ((0 : ℝ) • X) Y Z) (covDerivAlong Γ γ J_tilde 0))
  rw [hK0, hK1, hJt1, hJt'1]
  have hK'0' : covDerivAlong Γ γ (fun t => t ^ 2 • covHessExp Γ expX (t • X) Y Z) 0 = 0 := hK'0
  rw [hK'0']
  simp [γ]

private theorem proof_main : type_of% @OMA.S_mo_158381.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.P_mo_158381

theorem OMA.solution : type_of% @OMA.S_mo_158381.main :=
  OMA.P_mo_158381.proof_main
