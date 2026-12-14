import OMAStatements.S_mo_356872

open OMA.S_mo_356872 SchwartzMap FourierTransform LineDeriv
open scoped FourierTransform LineDeriv ComplexInnerProductSpace ContDiff

namespace OMA

abbrev SW := SchwartzMap R2 ℂ
noncomputable def rate : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
noncomputable def ell (v : R2) : R2 →L[ℝ] ℝ := (innerSL ℝ).flip v
noncomputable def lin (v : R2) : R2 →L[ℝ] ℂ := Complex.ofRealCLM.comp (ell v)
noncomputable def M (v : R2) (f : SW) : SW := rate • smulLeftCLM ℂ (ell v) f
noncomputable def L (v : R2) : SW →L[ℂ] SW := lineDerivOpCLM ℂ SW v
noncomputable def A (D : SW → SW) (f : SW) : SW := 𝓕⁻ (D (𝓕 f))
noncomputable def comm (D : SW → SW) (w : R2) (f : SW) : SW := L w (D f) - D (L w f)

lemma ell_at (v x : R2) : ell v x = inner ℝ x v := rfl
lemma lin_at (v x : R2) : lin v x = (ell v x : ℂ) := rfl
lemma ell_coe (v : R2) : (ell v : R2 → ℝ) = fun x => inner ℝ x v := rfl

@[simp] lemma M_at (v : R2) (f : SW) (x : R2) :
    M v f x = (rate * lin v x) * f x := by
  simp [M, lin_at, (ell v).hasTemperateGrowth, smul_eq_mul, mul_assoc, Complex.real_smul]

lemma L_at (v : R2) (f : SW) (x : R2) :
    L v f x = fderiv ℝ (fun y => f y) x v := rfl

lemma F_M (v : R2) (f : SW) : (𝓕 (M v f) : SW) = L v (𝓕 f) := by
  simpa [M, L, rate, ell_coe] using (SchwartzMap.lineDerivOp_fourier_eq f v).symm

lemma Finv_L (v : R2) (f : SW) : (𝓕⁻ (L v f) : SW) = M v (𝓕⁻ f) := by
  simpa [M, L, rate, ell_coe] using SchwartzMap.fourierInv_lineDerivOp_eq f v

lemma A_comm (D : SW → SW) (w : R2) (f : SW) :
    A (comm D w) f = M w (A D f) - A D (M w f) := by
  unfold A comm
  change (fourierInvₗ ℂ SW) (_ - _) = _
  rw [map_sub]
  change (𝓕⁻ (L w (D (𝓕 f))) : SW) - 𝓕⁻ (D (L w (𝓕 f))) = _
  rw [Finv_L, F_M]

lemma comm_field (X : R2 → R2) (D : SW → SW)
    (hX : ContDiff ℝ ∞ X)
    (hD : ∀ f x, D f x = fderiv ℝ (fun y => f y) x (X x))
    (w : R2) (f : SW) (x : R2) :
    comm D w f x = fderiv ℝ (fun y => f y) x (fderiv ℝ X x w) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ (fun y => f y)) x := by
    exact ((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hX' : DifferentiableAt ℝ X x := hX.differentiable (by simp) x
  have hsym : IsSymmSndFDerivAt ℝ (fun y => f y) x :=
    (f.smooth 2).contDiffAt.isSymmSndFDerivAt (by norm_num)
  simp only [comm, sub_apply, L_at, hD]
  rw [(hf'.hasFDerivAt.clm_apply hX'.hasFDerivAt).fderiv,
    (hf'.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
  rw [hsym w (X x)]
  abel

lemma test (p v : R2) : ∃ f : SW, f p = 1 ∧
    fderiv ℝ (fun y => f y) p = lin v := by
  let b : ContDiffBump p := ⟨1, 2, by norm_num, by norm_num⟩
  let g : R2 → ℂ := fun x => 1 + lin v (x - p)
  have hg : ContDiff ℝ ∞ g := by dsimp [g]; fun_prop
  have hB : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  have hs : HasCompactSupport (fun x => (b x : ℂ) * g x) := hB.mul_right (f' := g)
  have hb : ContDiff ℝ ∞ (fun x => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let f : SW := hs.toSchwartzMap (hb.mul hg)
  have he : (fun y => f y) =ᶠ[nhds p] g := by
    filter_upwards [b.eventuallyEq_one] with y hy
    change (b y : ℂ) * g y = g y
    change b y = 1 at hy
    simp [hy]
  refine ⟨f, ?_, ?_⟩
  · simpa [g] using he.eq_of_nhds
  · rw [he.fderiv_eq]
    have hl := (lin v).hasFDerivAt (x := p)
    have h := (hl.sub_const (lin v p)).const_add 1
    exact (by simpa only [g, map_sub] using h : HasFDerivAt g (lin v) p).fderiv

lemma base (X : R2 → R2) (D : SW → SW) (c : R2 → ℂ)
    (hX : ContDiff ℝ ∞ X)
    (hD : ∀ f x, D f x = fderiv ℝ (fun y => f y) x (X x))
    (hA : ∀ f x, A D f x = c x * f x) : c 0 = 0 := by
  have hcomm (w : R2) (f : SW) : A (comm D w) f = 0 := by
    ext x
    rw [A_comm]
    simp only [sub_apply, M_at, hA, zero_apply]
    ring
  have hz (x w : R2) : fderiv ℝ X x w = 0 := by
    let v := fderiv ℝ X x w
    obtain ⟨f, _, hf⟩ := test x v
    have hzero : comm D w f = 0 := by
      have h := congrArg (fun g : SW => 𝓕 g) (hcomm w (𝓕⁻ f))
      simpa [A] using h
    have h := comm_field X D hX hD w f x
    rw [hzero, hf, zero_apply] at h
    have hv : inner ℝ v v = 0 := by
      have h' : lin v v = 0 := h.symm
      simpa [lin_at, ell_at] using h'
    exact inner_self_eq_zero.mp hv
  have hconst (x : R2) : X x = X 0 := by
    apply (convex_univ : Convex ℝ (Set.univ : Set R2)).is_const_of_fderivWithin_eq_zero
      (hX.differentiable (by simp)).differentiableOn _ (Set.mem_univ x) (Set.mem_univ 0)
    intro y _
    rw [fderivWithin_univ]
    apply ContinuousLinearMap.ext
    intro w
    exact hz y w
  have hL (f : SW) : D f = L (X 0) f := by
    ext x
    rw [hD, L_at, hconst]
  obtain ⟨f, hf, _⟩ := test 0 0
  simpa [A, hL, Finv_L, hf] using (hA f 0).symm

noncomputable def e0 : R2 := EuclideanSpace.single 0 1
noncomputable def e1 : R2 := EuclideanSpace.single 1 1

@[simp] lemma e00 : e0 0 = 1 := by simp [e0]
@[simp] lemma e01 : e0 1 = 0 := by simp [e0]
@[simp] lemma e10 : e1 0 = 0 := by simp [e1]

@[simp] lemma lin00 : lin e0 e0 = 1 := by
  rw [lin_at, ell_at, show e0 = EuclideanSpace.single 0 (1 : ℝ) from rfl,
    EuclideanSpace.inner_single_right]
  simp

@[simp] lemma lin01 : lin e0 e1 = 0 := by
  rw [lin_at, ell_at, show e0 = EuclideanSpace.single 0 (1 : ℝ) from rfl,
    EuclideanSpace.inner_single_right]
  simp

noncomputable def Qone : ℕ → SW → SW
  | 0, f => f
  | b+1, f => L e1 (Qone b f)

noncomputable def Q : ℕ → ℕ → SW → SW
  | 0, b, f => Qone b f
  | a+1, b, f => L e0 (Q a b f)

lemma Q_at (a b : ℕ) (f : SW) :
    (fun x => Q a b f x) = iterPartialDeriv a b (fun x => f x) := by
  induction a with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [iterPartialDeriv, Function.iterate_zero_apply, Function.iterate_succ_apply']
      change (fun x => L e1 (Q 0 b f) x) = _
      simp only [L_at, ih, iterPartialDeriv, Function.iterate_zero_apply, e1]
      rfl
  | succ a ih =>
    rw [iterPartialDeriv, Function.iterate_succ_apply']
    change (fun x => L e0 (Q a b f) x) = _
    simp only [L_at, ih, iterPartialDeriv, e0]
    rfl

lemma L_M (w v : R2) (f : SW) :
    L w (M v f) = M v (L w f) + (rate * lin v w) • f := by
  ext x
  rw [L_at]
  simp only [M_at, add_apply, smul_apply, smul_eq_mul, L_at]
  have hf := f.differentiableAt (x := x)
  have hl := (lin v).hasFDerivAt (x := x)
  have hh := ((hl.const_mul rate).mul hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => rate * lin v y * f y) x = _ at hh
  rw [hh]
  simp
  ring

lemma Q0_M (b : ℕ) (f : SW) : Q 0 b (M e0 f) = M e0 (Q 0 b f) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change L e1 (Q 0 b (M e0 f)) = M e0 (L e1 (Q 0 b f))
    simp [ih, L_M]

lemma Q_M (a b : ℕ) (f : SW) :
    Q (a+1) b (M e0 f) = M e0 (Q (a+1) b f) + (((a+1 : ℕ) : ℂ) * rate) • Q a b f := by
  induction a with
  | zero =>
    change L e0 (Q 0 b (M e0 f)) =
      M e0 (L e0 (Q 0 b f)) + (((0+1 : ℕ) : ℂ) * rate) • Q 0 b f
    rw [Q0_M, L_M]
    simp
  | succ a ih =>
    change L e0 (Q (a+1) b (M e0 f)) = _
    rw [ih, map_add, map_smul, L_M]
    simp only [lin00, mul_one]
    have hq : L e0 (Q a b f) = Q (a+1) b f := rfl
    rw [hq, add_assoc, ← add_smul]
    have hh : rate + (((a+1 : ℕ) : ℂ) * rate) = (((a+1+1 : ℕ) : ℂ) * rate) := by
      push_cast
      ring
    rw [hh]
    rfl

lemma diffOp_Q (m : ℕ) (B : ℕ × ℕ → R2 → ℂ) (f : SW) (x : R2) :
    diffOp m B f x = ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m-a+1),
      B (a,b) x * Q a b f x := by
  unfold diffOp
  rw [Finset.sum_finset_product (multiIndicesLe m) (Finset.range (m+1))
    (fun a => Finset.range (m-a+1)) (by
      rintro ⟨a,b⟩
      simp only [multiIndicesLe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← Q_at]

noncomputable def shift (B : ℕ × ℕ → R2 → ℂ) (ab : ℕ × ℕ) (x : R2) : ℂ :=
  -(B (ab.1+1, ab.2) x * (((ab.1+1 : ℕ) : ℂ) * rate))

lemma reduce (D : SW → SW) (m : ℕ) (B : ℕ × ℕ → R2 → ℂ)
    (hA : ∀ f x, A D f x = diffOp (m+1) B f x) (f : SW) (x : R2) :
    A (comm D e0) f x = diffOp m (shift B) f x := by
  let T (a b : ℕ) := (rate * lin e0 x) * (B (a,b) x * Q a b f x) - B (a,b) x * Q a b (M e0 f) x
  have h0 (b : ℕ) : T 0 b = 0 := by
    simp only [T, Q0_M, M_at]
    ring
  have h1 (a b : ℕ) : T (a+1) b = shift B (a,b) x * Q a b f x := by
    simp only [T, shift, Q_M, add_apply, smul_apply, smul_eq_mul, M_at]
    ring
  rw [A_comm]
  simp only [sub_apply, M_at, hA, diffOp_Q, Finset.mul_sum, ← Finset.sum_sub_distrib]
  change (∑ a ∈ Finset.range (m+2), ∑ b ∈ Finset.range (m+1-a+1), T a b) = _
  rw [Finset.sum_range_succ' (fun a => ∑ b ∈ Finset.range (m+1-a+1), T a b) (m+1)]
  simp only [h0, Finset.sum_const_zero, add_zero, Nat.add_sub_add_right, h1]

lemma rate_ne : rate ≠ 0 := by
  unfold rate
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)

lemma top_zero (m : ℕ) (X : R2 → R2) (D : SW → SW)
    (B : ℕ × ℕ → R2 → ℂ) (hX : ContDiff ℝ ∞ X)
    (hD : ∀ f x, D f x = fderiv ℝ (fun y => f y) x (X x))
    (hA : ∀ f x, A D f x = diffOp m B f x) : B (m,0) 0 = 0 := by
  induction m generalizing X D B with
  | zero => exact base X D (B (0,0)) hX hD (by simpa [diffOp_Q, Q, Qone] using hA)
  | succ m ih =>
    have hX' : ContDiff ℝ ∞ (fun x => fderiv ℝ X x e0) :=
      (hX.fderiv_right (by simp)).clm_apply contDiff_const
    have hz := ih (fun x => fderiv ℝ X x e0) (comm D e0) (shift B) hX'
      (comm_field X D hX hD e0) (reduce D m B hA)
    change -(B (m+1,0) 0 * (((m+1 : ℕ) : ℂ) * rate)) = 0 at hz
    exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_right (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) rate_ne)

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356872.main) := by
  intro h
  rcases h with ⟨X, hX, _, hD, m, c, _, hell, hA⟩
  let D : SW → SW := fun f => Classical.choose (hD f)
  have hf (f : SW) : (D f : R2 → ℂ) = dirDeriv X f := funext (Classical.choose_spec (hD f))
  have he (g : SW) (x : R2) : A D g x = diffOp m c g x := by
    simpa only [A, SchwartzMap.fourierInv_coe, hf, SchwartzMap.fourier_coe] using hA g x
  have hz := top_zero m X D c hX (fun f x => congrFun (hf f) x) he
  have hne : e0 ≠ 0 := by
    intro hh
    have hh' := congrArg (fun z : R2 => z 0) hh
    simp at hh'
  apply hell 0 e0 hne
  unfold principalSymbol
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  simp only [e00, e01, Complex.ofReal_one, Complex.ofReal_zero, one_pow, mul_one]
  by_cases hb : b = 0
  · subst b
    have ha : a = m := by simpa using (Finset.mem_filter.mp hab).2
    subst a
    simp [hz]
  · rw [zero_pow hb, mul_zero]
