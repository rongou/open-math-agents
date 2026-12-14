import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1
import Mathlib

/-!
# Weighted Landau–Page estimate for the second AGP averaging step

The effective Landau–Page theorem below is reproduced from the merged
Green46 proof by @carterleffen, blob 041757c888df38b9699605cccd7348df165d3c29.
https://github.com/lefttosolve2/open-math-agents/blob/129ae869e380452e591087c72266e7f467b7ec8a/proofs/Green46.green_46.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean
The remaining character orthogonality and conductor arguments retain their
separate credit below.
-/

-- Port of proofs/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean by its author onto the identical hypothesis statement of this step.

-- Proof of Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @carterleffen
-- The Perron contour-integral and character-block infrastructure is adapted from
-- Jonas Whidden (kimihiro64/bombieri-vinogradov, commit
-- 7a1748306e026825ed6a5555516cc2f28989b2ac), PrimeNumberTheoremAnd
-- (commit 0f15a38c619298b5cd786d39a84dd4bb8997324c), Robin1984
-- (commit bfa72aec0c25c8ee29cefe4449d778ff30412bee), and openai/math
-- (commit 3344da59991ed94f9ba711217b29c1d760badfa6), all Apache-2.0.
-- The Borel-Caratheodory, Blaschke-factorization, Landau logarithmic-derivative, and
-- Euler-Maclaurin zeta regularization lemmas are adapted from nil-commits
-- Arithmetica4 (commit 023f6441c22a9ca0db1670e351e8ac44f00555ea, Apache-2.0), via
-- open-math-agents PR 5370 (commit 3476a8ef).

/-
# Effective Landau-Page estimate for primitive Dirichlet characters

Proves `OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1`:
there exist absolute constants `0 < c_1 < c_2` and `C > 0` such that for all sufficiently large
`x`, there is an exceptional modulus `B` with `B = 1` or `B` prime and
`B <= exp(c_1 sqrt(log x))` such that for every modulus `1 <= d <= exp(c_1 sqrt(log x))` coprime
to `B`, every nonprincipal primitive Dirichlet character `chi` mod `d`, and every `y <= x`,
the twisted Chebyshev sum satisfies
`‖sum_{n = 1}^y Lambda(n) chi(n)‖ <= C x exp(-c_2 sqrt(log x))`.

## Proof outline

1. **Zero-free region (`LandauPage.landau_page_zeroFree`)**: Using the de la Vallee Poussin
   3-4-1 inequality together with Blaschke factorization and Borel-Caratheodory (`landau_negLogDeriv_full`),
   polynomial upper bounds on `L(s, chi)` via `BVHeight.characterLBlockSeries`, and Euler-Maclaurin
   regularization of `riemannZeta`, every complex character and every non-real zero of a real
   character is excluded from `Re s >= 1 - lpC / log(Q (T + 4))`, `|Im s| <= T + 1`. For real zeros
   of two distinct primitive real characters, Landau two-zero repulsion on
   `zeta(s) L(s, chi_1) L(s, chi_2) L(s, chi_1 chi_2)` excludes at most one primitive real character
   of level `d_0 <= Q`; choosing `B = d_0.minFac` (or `B = 1` if none exists) eliminates it via
   `Nat.Coprime d B`.
2. **Logarithmic derivative bound (`LandauPage.logDeriv_bound_of_zeroFree`)**: On the shrunken
   zero-free rectangle `1 - lpC_zf / L <= Re s <= 2`, `|Im s| <= T`, applying
   `borelCaratheodory_deriv_le` to a holomorphic logarithm of `L(s, chi)` yields
   `‖L'/L(s, chi)‖ <= lpC_M L^2`.
3. **Perron contour shift (`LandauPage.landau_page_H1`)**: Choosing
   `Q = floor(exp(c_1 sqrt(log x)))` and `T = exp(c_T sqrt(log x))` with `c_T = sqrt(lpC_zf) / 4`,
   `c_1 = c_T / 4`, `c_2 = c_T / 2`, small `y <= sqrt(x)` is bounded trivially while
   `sqrt(x) < y <= x` is estimated by shifting the truncated Perron vertical integral
   (`BVRect.shift` and `exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized`) to
   `Re s = 1 - lpC_zf / L`.
-/

section

section

open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

end Rectangle

def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

end

section

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

theorem ContinuousOn.rectangleBorder_integrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

theorem ContinuousOn.rectangleBorderIntegrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

theorem ContinuousOn.rectangleBorderNoPIntegrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable

theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z

lemma HasSimplePolesOn.mono {f : ℂ → ℂ} {s t : Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)

noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)

end

section

open Filter Set Complex Real

open scoped Topology in
private theorem riemannZetaLogDerivResidueBigO :
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  have H := log_deriv_riemannZeta_add_inv_sub_bounded.neg_left
  apply H.congr_left
  intro z
  change -(deriv riemannZeta z / riemannZeta z + (z-1)⁻¹) = -deriv riemannZeta z / riemannZeta z - (z-1)⁻¹
  ring

lemma ShiftZeroBound :
    ∃ (C : ℝ), C ≥ 1 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
  have zetaAnalyticOnNhd : AnalyticOnNhd ℂ riemannZeta {(1 : ℂ)}ᶜ := DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_compl_singleton
  have oneAddContinuous : Continuous (fun x : ℝ => (1 + (x : ℂ))) :=
    Continuous.add continuous_const continuous_ofReal
  have ShiftZeroBoundNear :
      ∃ (C r : ℝ), r ∈ Ioo 0 1 ∧
        ∀ (δ : ℝ), δ ∈ Ioo 0 r →
          -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
    obtain ⟨C, hC⟩ := riemannZetaLogDerivResidueBigO.bound
    rcases Metric.mem_nhdsWithin_iff.mp hC with ⟨ε, εpos, hε⟩
    refine ⟨C, min ε (1 / 2), ⟨?_, fun δ δrange => ?_⟩⟩
    · constructor
      · positivity
      · exact lt_of_le_of_lt (min_le_right ε (1 / 2)) (by norm_num)
    · have δin : ((1 : ℂ) + δ) ∈ Metric.ball 1 ε ∩ {1}ᶜ := by
        simp only [mem_inter_iff, Metric.mem_ball, dist_self_add_left, norm_real, norm_eq_abs,
          mem_compl_iff, mem_singleton_iff, add_eq_left, ofReal_eq_zero, abs_lt]
        exact ⟨⟨by linarith [δrange.1], by linarith [δrange.2, min_le_left ε (1 / 2)]⟩,
          by linarith [δrange.1]⟩
      have reBound := (Complex.re_le_norm _).trans (hε δin)
      simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, add_sub_cancel_left, sub_re, inv_re,
        ofReal_re, normSq_ofReal, div_self_mul_self', Pi.one_apply, norm_one, mul_one,
        tsub_le_iff_right] at reBound
      simp only [one_div, ← Complex.neg_re, ← neg_div, add_comm _ C, reBound]
  obtain ⟨C₀, r, rIn, boundNear⟩ := ShiftZeroBoundNear
  have ShiftZeroBoundCompact :
      ∃ (C : ℝ), ∀ (δ : ℝ), δ ∈ Icc r 1 →
        -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
    simp only [← sub_le_iff_le_add', ← Complex.neg_re]
    refine ⟨_, fun δ hδ => le_csSup (IsCompact.bddAbove (isCompact_Icc.image_of_continuousOn ?_))
      (Set.mem_image_of_mem _ hδ)⟩
    refine ContinuousOn.add (Complex.continuous_re.comp_continuousOn
      (ContinuousOn.neg (ContinuousOn.div (ContinuousOn.comp zetaAnalyticOnNhd.deriv.continuousOn
        (by apply fun x hx => oneAddContinuous.continuousOn) ?_)
      (ContinuousOn.comp zetaAnalyticOnNhd.continuousOn
        (by apply fun x hx => oneAddContinuous.continuousOn) ?_)
      (fun x hx => riemannZeta_ne_zero_of_one_lt_re ?_)))) (ContinuousOn.neg
        (ContinuousOn.div continuousOn_const continuousOn_id ?_))
    · simp only [MapsTo, mem_Icc, mem_compl_iff, mem_singleton_iff, add_eq_left,
        ofReal_eq_zero, and_imp]
      exact fun x hx _ => by linarith [rIn.1, hx]
    · simp only [MapsTo, mem_Icc, mem_compl_iff, mem_singleton_iff, add_eq_left,
        ofReal_eq_zero, and_imp]
      exact fun x hx _ => by linarith [rIn.1, hx]
    · simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right]
      linarith [rIn.1, hx.1]
    · simp only [ne_eq]
      exact fun x hx => by linarith [rIn.1, hx.1]
  obtain ⟨C₁, boundCompact⟩ := ShiftZeroBoundCompact
  refine ⟨1 + max |C₀| |C₁|, ?_, fun δ δrange => ?_⟩
  · simp only [ge_iff_le, le_add_iff_nonneg_right, le_sup_iff, abs_nonneg, or_self]
  · by_cases δ_lt_r : δ < r
    · have δIn : δ ∈ Ioo 0 r := by simp only [mem_Ioo, δrange.1, δ_lt_r, and_self]
      apply le_trans (boundNear δ δIn)
      simp only [one_div, add_le_add_iff_left]
      linarith [le_abs_self C₀, le_max_left |C₀| |C₁|]
    · have δIn : δ ∈ Icc r 1 := by
        simp only [mem_Icc, δrange.2.le, ← not_lt, δ_lt_r, not_false_eq_true, and_self]
      apply le_trans (boundCompact δ δIn)
      simp only [one_div, add_le_add_iff_left]
      linarith [le_abs_self C₁, le_max_right |C₀| |C₁|]

end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def explicitFormulaIntegrand {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (s : Complex) : Complex :=
  logDeriv chi.LFunction s * (-((x : Complex) ^ s / s))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronStepWeight (y : Real) : Real :=
  if y < 1 then 0 else if y = 1 then 1 / 2 else 1

def perronKernelIntegrand (y : Real) (s : Complex) : Complex :=
  (y : Complex) ^ s / s

def truncatedPerronKernel (y c T : Real) : Complex :=
  VIntegral' (perronKernelIntegrand y) c (-T) T

@[simp] theorem perronStepWeight_one : perronStepWeight 1 = 1 / 2 := by
  simp [perronStepWeight]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem perronKernelIntegrand_eq_exp {y : Real} (hy : 0 < y) (s : Complex) :
    perronKernelIntegrand y s =
      Complex.exp ((Real.log y : Complex) * s) / s := by
  rw [perronKernelIntegrand,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  rw [Complex.ofReal_log hy.le]

theorem holomorphicOn_perronKernelIntegrand {y : Real} (hy : 0 < y) :
    HolomorphicOn (perronKernelIntegrand y) {s : Complex | 0 < s.re} := by
  intro s hs
  have hsne : Ne s 0 := by
    intro hzero
    subst s
    simp at hs
  have hEq :
      perronKernelIntegrand y =
        fun z : Complex => Complex.exp ((Real.log y : Complex) * z) / z := by
    funext z
    exact perronKernelIntegrand_eq_exp hy z
  rw [hEq]
  fun_prop

theorem norm_perronKernelIntegrand {y : Real} (hy : 0 < y) (s : Complex) :
    norm (perronKernelIntegrand y s) = y ^ s.re / norm s := by
  rw [perronKernelIntegrand, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def twistedMangoldtSequence {N : Nat}
    (chi : DirichletCharacter Complex N) (n : Nat) : Complex :=
  chi n * (ArithmeticFunction.vonMangoldt n : Complex)

def explicitFormulaDirichletTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) (s : Complex) : Complex :=
  LSeries.term (twistedMangoldtSequence chi) s n *
    ((x : Complex) ^ s / s)

def explicitFormulaVerticalIntegral {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) : Complex :=
  VIntegral' (explicitFormulaIntegrand chi x) c (-T) T

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def scalarPerronSeriesTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Complex :=
  if n = 0 then 0 else
    twistedMangoldtSequence chi n *
      truncatedPerronKernel ((x : Real) / (n : Real)) c T

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem explicitFormulaDirichletTerm_eq_coeff_mul_perronKernel
    {N : Nat} (chi : DirichletCharacter Complex N) (x n : Nat)
    (s : Complex) (hn : Ne n 0) :
    explicitFormulaDirichletTerm chi x n s =
      twistedMangoldtSequence chi n *
        perronKernelIntegrand ((x : Real) / (n : Real)) s := by
  rw [explicitFormulaDirichletTerm, LSeries.term_def, if_neg hn,
    perronKernelIntegrand]
  rw [Complex.ofReal_div]
  rw [Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg x)
    (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_natCast]
  ring

theorem VIntegral_explicitFormulaDirichletTerm_eq_scalarPerronSeriesTerm
    {N : Nat} (chi : DirichletCharacter Complex N) (x n : Nat)
    (c T : Real) :
    VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T =
      scalarPerronSeriesTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronSeriesTerm, explicitFormulaDirichletTerm,
      LSeries.term_def, VIntegral', VIntegral]
  case neg =>
    have hFunctions : (fun t : Real =>
        explicitFormulaDirichletTerm chi x n (c + t * Complex.I)) =
        fun t : Real => twistedMangoldtSequence chi n *
          perronKernelIntegrand ((x : Real) / (n : Real))
            (c + t * Complex.I) := by
      funext t
      exact explicitFormulaDirichletTerm_eq_coeff_mul_perronKernel chi x n
        (c + t * Complex.I) hn
    rw [scalarPerronSeriesTerm, if_neg hn]
    simp only [VIntegral', VIntegral, truncatedPerronKernel]
    rw [hFunctions, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem neg_logDeriv_LFunction_eq_LSeries
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : 1 < s.re) :
    -logDeriv chi.LFunction s = LSeries (twistedMangoldtSequence chi) s := by
  have hSeries := DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs
  rw [logDeriv_apply,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi hs,
    DirichletCharacter.LFunction_eq_LSeries chi hs]
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  rw [hSequence, <- neg_div]
  exact hSeries.symm

theorem explicitFormulaIntegrand_eq_tsum
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (s : Complex) (hs : 1 < s.re) :
    explicitFormulaIntegrand chi x s =
      tsum (fun n : Nat => explicitFormulaDirichletTerm chi x n s) := by
  rw [explicitFormulaIntegrand]
  rw [show logDeriv chi.LFunction s * (-((x : Complex) ^ s / s)) =
      (-logDeriv chi.LFunction s) * ((x : Complex) ^ s / s) by ring]
  rw [neg_logDeriv_LFunction_eq_LSeries chi hs]
  rw [LSeries]
  simp only [explicitFormulaDirichletTerm]
  rw [<- tsum_mul_right]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronSeriesFunction {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) (c : Real) (t : Real) : Complex :=
  explicitFormulaDirichletTerm chi x n (c + t * Complex.I)

theorem perronSeriesFunction_continuous
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) :
    Continuous (perronSeriesFunction chi x n c) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    change Continuous (fun t : Real =>
      explicitFormulaDirichletTerm chi x 0 (c + t * Complex.I))
    simpa [explicitFormulaDirichletTerm, LSeries.term_def] using
      (continuous_const : Continuous (fun _ : Real => (0 : Complex)))
  case neg =>
    have hnC : Ne (n : Complex) 0 := by exact_mod_cast hn
    have hxC : Ne (x : Complex) 0 := by exact_mod_cast (Nat.ne_of_gt hx)
    have hsNe : forall t : Real, Ne ((c : Complex) + t * Complex.I) 0 := by
      intro t h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero, Complex.zero_re] at hre
      linarith
    have hpath : Continuous (fun t : Real =>
        (c : Complex) + t * Complex.I) := by
      fun_prop
    have hnPow : Continuous (fun t : Real =>
        (n : Complex) ^ ((c : Complex) + t * Complex.I)) :=
      hpath.const_cpow (Or.inl hnC)
    have hxPow : Continuous (fun t : Real =>
        (x : Complex) ^ ((c : Complex) + t * Complex.I)) :=
      hpath.const_cpow (Or.inl hxC)
    change Continuous (fun t : Real =>
      explicitFormulaDirichletTerm chi x n (c + t * Complex.I))
    simp only [explicitFormulaDirichletTerm, LSeries.term_def, hn, if_false]
    exact (continuous_const.div hnPow (fun _ =>
        Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))).mul
      (hxPow.div hpath hsNe)

def perronSeriesContinuousMap
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) : C(Real, Complex) :=
  ContinuousMap.mk (perronSeriesFunction chi x n c)
    (perronSeriesFunction_continuous chi hx n hc)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Set

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_perronSeriesFunction_le
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) (t : Real) :
    norm (perronSeriesFunction chi x n c t) <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [perronSeriesFunction, explicitFormulaDirichletTerm,
      LSeries.term_def]
  case neg =>
    have hcPos : 0 < c := lt_trans zero_lt_one hc
    have hcNe : Ne c 0 := ne_of_gt hcPos
    have hReNe : Ne (((c : Complex) + t * Complex.I).re) 0 := by
      simpa using hcNe
    have hNormLower : c <= norm ((c : Complex) + t * Complex.I) := by
      calc
        c = abs (((c : Complex) + t * Complex.I).re) := by
          simp [abs_of_pos hcPos]
        _ <= norm ((c : Complex) + t * Complex.I) :=
          Complex.abs_re_le_norm _
    simp only [perronSeriesFunction, explicitFormulaDirichletTerm,
      LSeries.term_def, hn, if_false, norm_mul, norm_div]
    rw [Complex.norm_natCast_cpow_of_re_ne_zero n hReNe,
      Complex.norm_natCast_cpow_of_re_ne_zero x hReNe,
      Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using hcNe)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
    have hNormPos : 0 < norm ((c : Complex) + t * Complex.I) :=
      lt_of_lt_of_le hcPos hNormLower
    have hxPowNonneg : 0 <= (x : Real) ^ c :=
      Real.rpow_nonneg (Nat.cast_nonneg x) c
    have hCoeffNonneg :
        0 <= norm (twistedMangoldtSequence chi n) / (n : Real) ^ c :=
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) c)
    calc
      norm (twistedMangoldtSequence chi n) / (n : Real) ^ c *
          ((x : Real) ^ c / norm ((c : Complex) + t * Complex.I)) <=
          norm (twistedMangoldtSequence chi n) / (n : Real) ^ c *
            ((x : Real) ^ c / c) := by
        gcongr
      _ = (x : Real) ^ c / c *
          (norm (twistedMangoldtSequence chi n) / (n : Real) ^ c) := by
        ring

theorem norm_restrict_perronSeriesContinuousMap_le
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c T : Real} (hc : 1 < c) :
    norm ((perronSeriesContinuousMap chi hx n hc).restrict
      (TopologicalSpace.Compacts.mk (uIcc (-T) T) isCompact_uIcc)) <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) := by
  have hcPos : 0 < c := lt_trans zero_lt_one hc
  have hMajorantNonneg : 0 <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) :=
    mul_nonneg
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) c) (le_of_lt hcPos))
      (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hMajorantNonneg).mpr
  intro t
  simpa [perronSeriesContinuousMap] using
    norm_perronSeriesFunction_le chi hx n hc t.1

theorem summable_norm_restrict_perronSeriesContinuousMap
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) :
    Summable (fun n : Nat =>
      norm ((perronSeriesContinuousMap chi hx n hc).restrict
        (TopologicalSpace.Compacts.mk (uIcc (-T) T) isCompact_uIcc))) := by
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  have hLSeries : LSeriesSummable (twistedMangoldtSequence chi) (c : Complex) := by
    rw [hSequence]
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi (by simpa using hc)
  have hMajorant : Summable (fun n : Nat =>
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / c)
  apply Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun n => norm_restrict_perronSeriesContinuousMap_le chi hx n hc)
    hMajorant

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem tsum_intervalIntegral_perronSeriesFunction
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) :
    tsum (fun n : Nat => intervalIntegral
      (perronSeriesFunction chi x n c) (-T) T MeasureTheory.volume) =
      intervalIntegral (fun t : Real =>
        tsum (fun n : Nat => perronSeriesFunction chi x n c t))
        (-T) T MeasureTheory.volume := by
  exact intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (summable_norm_restrict_perronSeriesContinuousMap chi hx hc)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem explicitFormulaVerticalIntegral_eq_tsum_VIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) :
    explicitFormulaVerticalIntegral chi x c T =
      tsum (fun n : Nat =>
        VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T) := by
  have hFunctions : (fun t : Real =>
      explicitFormulaIntegrand chi x (c + t * Complex.I)) =
      fun t : Real => tsum (fun n : Nat =>
        perronSeriesFunction chi x n c t) := by
    funext t
    apply explicitFormulaIntegrand_eq_tsum
    simpa using hc
  have hInterchange := tsum_intervalIntegral_perronSeriesFunction
    (T := T) chi hx hc
  simp only [explicitFormulaVerticalIntegral, VIntegral', VIntegral]
  rw [hFunctions]
  rw [<- hInterchange]
  rw [<- tsum_const_smul'' Complex.I]
  rw [<- tsum_const_smul'' (1 / (2 * Real.pi * Complex.I))]
  rfl

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem explicitFormulaVerticalIntegral_eq_tsum_scalarPerronSeriesTerm
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) :
    explicitFormulaVerticalIntegral chi x c T =
      tsum (scalarPerronSeriesTerm chi x c T) := by
  calc
    explicitFormulaVerticalIntegral chi x c T =
        tsum (fun n : Nat =>
          VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T) :=
      explicitFormulaVerticalIntegral_eq_tsum_VIntegral chi hx hc
    _ = tsum (scalarPerronSeriesTerm chi x c T) := by
      apply tsum_congr
      intro n
      exact VIntegral_explicitFormulaDirichletTerm_eq_scalarPerronSeriesTerm
        chi x n c T

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

def scalarPerronStepTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) : Complex :=
  if n = 0 then 0 else
    twistedMangoldtSequence chi n *
      (perronStepWeight ((x : Real) / (n : Real)) : Complex)

def characterChebyshevHalfSum {N : Nat}
    (x : Nat) (chi : DirichletCharacter Complex N) : Complex :=
  (Finset.sum (Finset.Ico 1 x) (twistedMangoldtSequence chi)) +
    (1 / 2 : Complex) * twistedMangoldtSequence chi x

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def scalarPerronErrorTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Complex :=
  scalarPerronSeriesTerm chi x c T n - scalarPerronStepTerm chi x n

def scalarPerronErrorMajorantTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = 0 then 0 else
    norm (twistedMangoldtSequence chi n) *
      if (x : Real) / (n : Real) = 1 then c / (Real.pi * T)
      else ((x : Real) / (n : Real)) ^ c *
        min 1 (1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def sourcePerronErrorMajorantTerm (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = 0 then 0 else
    ArithmeticFunction.vonMangoldt n *
      if (x : Real) / (n : Real) = 1 then c / (Real.pi * T)
      else ((x : Real) / (n : Real)) ^ c *
        min 1 (1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_twistedMangoldtSequence_le_vonMangoldt
    {N : Nat} (chi : DirichletCharacter Complex N) (n : Nat) :
    norm (twistedMangoldtSequence chi n) <= ArithmeticFunction.vonMangoldt n := by
  unfold twistedMangoldtSequence
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (chi.norm_le_one n)

theorem scalarPerronErrorMajorantTerm_le_source
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    scalarPerronErrorMajorantTerm chi x c T n <=
      sourcePerronErrorMajorantTerm x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [scalarPerronErrorMajorantTerm, sourcePerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      simp only [scalarPerronErrorMajorantTerm,
        sourcePerronErrorMajorantTerm, hn, hRatio, if_false, if_true]
      apply mul_le_mul_of_nonneg_right
        (norm_twistedMangoldtSequence_le_vonMangoldt chi n)
      positivity
    case neg =>
      simp only [scalarPerronErrorMajorantTerm,
        sourcePerronErrorMajorantTerm, hn, hRatio, if_false]
      apply mul_le_mul_of_nonneg_right
        (norm_twistedMangoldtSequence_le_vonMangoldt chi n)
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
        (le_min zero_le_one hReciprocal)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def optimizedPerronLine (x : Nat) : Real :=
  1 + 1 / Real.log (x : Real)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem one_le_log_natCast {x : Nat} (hx : 2 < x) :
    (1 : Real) <= Real.log (x : Real) := by
  have hLogThree := Real.le_log_one_add_of_nonneg
    (x := (2 : Real)) (by norm_num)
  norm_num at hLogThree
  have hxThree : (3 : Real) <= (x : Real) := by exact_mod_cast hx
  exact hLogThree.trans (Real.log_le_log (by norm_num) hxThree)

theorem optimizedPerronLine_gt_one {x : Nat} (hx : 2 < x) :
    1 < optimizedPerronLine x := by
  have hLogPos : 0 < Real.log (x : Real) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_natCast hx)
  have hInvPos : 0 < 1 / Real.log (x : Real) := by positivity
  unfold optimizedPerronLine
  linarith

theorem optimizedPerronLine_le_two {x : Nat} (hx : 2 < x) :
    optimizedPerronLine x <= 2 := by
  have hLog := one_le_log_natCast hx
  have hInv : 1 / Real.log (x : Real) <= 1 := by
    have h := one_div_le_one_div_of_le zero_lt_one hLog
    norm_num at h
    simpa only [one_div] using h
  unfold optimizedPerronLine
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem rpow_optimizedPerronLine_eq {x : Nat} (hx : 2 < x) :
    (x : Real) ^ optimizedPerronLine x =
      (x : Real) * Real.exp 1 := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hxNeOne : Ne (x : Real) 1 := by
    have hxThree : (3 : Real) <= (x : Real) := by exact_mod_cast hx
    linarith
  unfold optimizedPerronLine
  rw [Real.rpow_add hxReal, Real.rpow_one, one_div]
  rw [Real.rpow_inv_log hxReal hxNeOne]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def vonMangoldtLSeriesNormSum (c : Real) : Real :=
  tsum (fun n : Nat =>
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n))

theorem LSeriesTerm_vonMangoldt_eq_ofReal
    {c : Real} (n : Nat) :
    LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n =
      ((ArithmeticFunction.vonMangoldt n / (n : Real) ^ c : Real) : Complex) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [LSeries.term_def]
  case neg =>
    rw [LSeries.term_def, if_neg hn]
    rw [Complex.ofReal_div]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n) c]
    norm_cast

theorem re_LSeriesTerm_vonMangoldt_eq_norm
    {c : Real} (n : Nat) :
    (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n).re =
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) := by
  rw [LSeriesTerm_vonMangoldt_eq_ofReal]
  rw [Complex.ofReal_re, Complex.norm_real]
  apply Eq.symm
  rw [Real.norm_of_nonneg]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) c)

theorem norm_LSeriesTerm_vonMangoldt_eq
    {c : Real} (n : Nat) :
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) =
      ArithmeticFunction.vonMangoldt n / (n : Real) ^ c := by
  rw [LSeriesTerm_vonMangoldt_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) c)

theorem vonMangoldtLSeriesNormSum_eq_neg_logDeriv_re
    {c : Real} (hc : 1 < c) :
    vonMangoldtLSeriesNormSum c =
      (-deriv riemannZeta (c : Complex) / riemannZeta (c : Complex)).re := by
  have hSummable := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hSeries := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := (c : Complex)) (by simpa using hc)
  rw [LSeries] at hSeries
  have hReal := congrArg Complex.re hSeries
  rw [Complex.re_tsum hSummable] at hReal
  have hTerms : (fun n : Nat =>
      (LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n).re) = fun n : Nat =>
      norm (LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n) := by
    funext n
    exact re_LSeriesTerm_vonMangoldt_eq_norm n
  rw [hTerms] at hReal
  exact hReal

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem scalarPerronErrorMajorantTerm_le_summable
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (n : Nat) :
    scalarPerronErrorMajorantTerm chi x c T n <=
      (x : Real) ^ c *
          norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) +
        if n = x then
          norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
        else 0 := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronErrorMajorantTerm, LSeries.term_def,
      (Nat.ne_of_gt hx).symm]
  case neg =>
    have hnRealNe : Ne (n : Real) 0 := by exact_mod_cast hn
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      have hxnReal : (x : Real) = (n : Real) :=
        (div_eq_one_iff_eq hnRealNe).mp hRatio
      have hxn : x = n := by exact_mod_cast hxnReal
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_pos hRatio,
        if_pos hxn.symm]
      exact le_add_of_nonneg_left (mul_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg x) c) (norm_nonneg _))
    case neg =>
      have hnx : Ne n x := by
        intro h
        subst n
        apply hRatio
        exact div_self (by exact_mod_cast (Nat.ne_of_gt hx))
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_neg hRatio,
        if_neg hnx]
      calc
        norm (twistedMangoldtSequence chi n) *
            (((x : Real) / (n : Real)) ^ c *
              min 1 (1 / (Real.pi * T *
                abs (Real.log ((x : Real) / (n : Real)))))) <=
            norm (twistedMangoldtSequence chi n) *
              (((x : Real) / (n : Real)) ^ c * 1) := by
          gcongr
          exact min_le_left _ _
        _ = (x : Real) ^ c *
            norm (LSeries.term (twistedMangoldtSequence chi)
              (c : Complex) n) := by
          rw [LSeries.term_def, if_neg hn, norm_div,
            Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using ne_of_gt hc),
            Real.div_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg n) c]
          simp only [Complex.ofReal_re, mul_one]
          ring
        _ = (x : Real) ^ c *
              norm (LSeries.term (twistedMangoldtSequence chi)
                (c : Complex) n) + 0 := by
          ring

theorem scalarPerronErrorMajorantTerm_nonneg
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    0 <= scalarPerronErrorMajorantTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [scalarPerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_pos hRatio]
      positivity
    case neg =>
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_neg hRatio]
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
          (le_min zero_le_one hReciprocal))

theorem summable_scalarPerronErrorMajorantTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronErrorMajorantTerm chi x c T) := by
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  have hLSeries : LSeriesSummable (twistedMangoldtSequence chi) (c : Complex) := by
    rw [hSequence]
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      (x : Real) ^ c *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c)
  have hEndpoint : Summable (fun n : Nat =>
      if n = x then
        norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
      else 0) := by
    have hFunction : (fun n : Nat =>
        if n = x then
          norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
        else 0) = fun n : Nat =>
          if n = x then
            norm (twistedMangoldtSequence chi x) * (c / (Real.pi * T))
          else 0 := by
      funext n
      by_cases hnx : n = x
      case pos =>
        subst n
        rfl
      case neg =>
        simp [hnx]
    rw [hFunction]
    exact (hasSum_ite_eq x
      (norm (twistedMangoldtSequence chi x) * (c / (Real.pi * T)))).summable
  apply Summable.of_nonneg_of_le
    (fun n => scalarPerronErrorMajorantTerm_nonneg chi hx
      (lt_trans zero_lt_one hc) hT n)
    (fun n => scalarPerronErrorMajorantTerm_le_summable chi hx
      (lt_trans zero_lt_one hc) n)
    (hBase.add hEndpoint)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_twistedMangoldtSequence_one_eq (n : Nat) :
    norm (twistedMangoldtSequence (1 : DirichletCharacter Complex 1) n) =
      ArithmeticFunction.vonMangoldt n := by
  unfold twistedMangoldtSequence
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hOneFunction :
      ((fun m : Nat => (1 : DirichletCharacter Complex 1) m) : Nat -> Complex) = 1 :=
    DirichletCharacter.modOne_eq_one
  have hOneValue : (1 : DirichletCharacter Complex 1) n = 1 := by
    simpa using congrFun hOneFunction n
  rw [hOneValue, norm_one, one_mul]

theorem summable_sourcePerronErrorMajorantTerm
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (sourcePerronErrorMajorantTerm x c T) := by
  have hFunction : sourcePerronErrorMajorantTerm x c T =
      scalarPerronErrorMajorantTerm
        (1 : DirichletCharacter Complex 1) x c T := by
    funext n
    unfold sourcePerronErrorMajorantTerm
    unfold scalarPerronErrorMajorantTerm
    rw [norm_twistedMangoldtSequence_one_eq]
  rw [hFunction]
  exact summable_scalarPerronErrorMajorantTerm
    (1 : DirichletCharacter Complex 1) hx hc hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem perronStepWeight_natRatio_eq_one_of_lt
    {x n : Nat} (hn : 0 < n) (hnx : n < x) :
    perronStepWeight ((x : Real) / (n : Real)) = 1 := by
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatio : 1 < (x : Real) / (n : Real) := by
    rw [one_lt_div hnReal]
    exact hnxReal
  simp [perronStepWeight, not_lt_of_ge hRatio.le, ne_of_gt hRatio]

theorem perronStepWeight_natRatio_eq_half
    {x : Nat} (hx : 0 < x) :
    perronStepWeight ((x : Real) / (x : Real)) = 1 / 2 := by
  have hxNe : Ne (x : Real) 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  simp [hxNe, perronStepWeight]

theorem perronStepWeight_natRatio_eq_zero_of_lt
    {x n : Nat} (hn : 0 < n) (hxn : x < n) :
    perronStepWeight ((x : Real) / (n : Real)) = 0 := by
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hRatio : (x : Real) / (n : Real) < 1 := by
    rw [div_lt_one hnReal]
    exact hxnReal
  simp [perronStepWeight, hRatio]

theorem scalarPerronStepTerm_eq_coeff_of_lt
    {N x n : Nat} (chi : DirichletCharacter Complex N)
    (hn : 0 < n) (hnx : n < x) :
    scalarPerronStepTerm chi x n = twistedMangoldtSequence chi n := by
  simp [scalarPerronStepTerm, Nat.ne_of_gt hn,
    perronStepWeight_natRatio_eq_one_of_lt hn hnx]

theorem scalarPerronStepTerm_eq_half
    {N x : Nat} (chi : DirichletCharacter Complex N) (hx : 0 < x) :
    scalarPerronStepTerm chi x x =
      (1 / 2 : Complex) * twistedMangoldtSequence chi x := by
  rw [scalarPerronStepTerm, if_neg (Nat.ne_of_gt hx),
    perronStepWeight_natRatio_eq_half hx]
  simpa using mul_comm (twistedMangoldtSequence chi x) (1 / 2 : Complex)

theorem scalarPerronStepTerm_eq_zero_of_lt
    {N x n : Nat} (chi : DirichletCharacter Complex N)
    (hn : 0 < n) (hxn : x < n) :
    scalarPerronStepTerm chi x n = 0 := by
  simp [scalarPerronStepTerm, Nat.ne_of_gt hn,
    perronStepWeight_natRatio_eq_zero_of_lt hn hxn]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

theorem summable_scalarPerronStepTerm
    {N x : Nat} (chi : DirichletCharacter Complex N) :
    Summable (scalarPerronStepTerm chi x) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc 1 x)
  intro n hnMem
  by_cases hnZero : n = 0
  case pos =>
    simp [scalarPerronStepTerm, hnZero]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hnZero
    have hOne : 1 <= n := hnPos
    have hNotLe : Not (n <= x) := by
      intro hnx
      exact hnMem (by simp [hOne, hnx])
    exact scalarPerronStepTerm_eq_zero_of_lt chi hnPos
      (Nat.lt_of_not_ge hNotLe)

theorem tsum_scalarPerronStepTerm_eq_characterChebyshevHalfSum
    {N x : Nat} (chi : DirichletCharacter Complex N) (hx : 0 < x) :
    tsum (scalarPerronStepTerm chi x) = characterChebyshevHalfSum x chi := by
  have hTail : forall n : Nat, Not (Membership.mem (Finset.Icc 1 x) n) ->
      scalarPerronStepTerm chi x n = 0 := by
    intro n hnMem
    by_cases hnZero : n = 0
    case pos =>
      simp [scalarPerronStepTerm, hnZero]
    case neg =>
      have hnPos : 0 < n := Nat.pos_of_ne_zero hnZero
      have hOne : 1 <= n := hnPos
      have hNotLe : Not (n <= x) := by
        intro hnx
        exact hnMem (by simp [hOne, hnx])
      exact scalarPerronStepTerm_eq_zero_of_lt chi hnPos
        (Nat.lt_of_not_ge hNotLe)
  rw [tsum_eq_sum hTail]
  have hInterior :
      Finset.sum (Finset.Ico 1 x) (scalarPerronStepTerm chi x) =
        Finset.sum (Finset.Ico 1 x) (twistedMangoldtSequence chi) := by
    apply Finset.sum_congr rfl
    intro n hnMem
    have hnBounds := Finset.mem_Ico.mp hnMem
    exact scalarPerronStepTerm_eq_coeff_of_lt chi
      (lt_of_lt_of_le zero_lt_one hnBounds.1) hnBounds.2
  have hxMem : Membership.mem (Finset.Icc 1 x) x :=
    Finset.mem_Icc.mpr (And.intro hx (le_refl x))
  have hDecomp := Finset.sum_erase_add (Finset.Icc 1 x)
    (scalarPerronStepTerm chi x) hxMem
  rw [Finset.Icc_erase_right] at hDecomp
  rw [<- hDecomp]
  rw [scalarPerronStepTerm_eq_half chi hx]
  unfold characterChebyshevHalfSum
  rw [hInterior]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

theorem integrableOn_rpow_Iic
    {y : Real} (hy1 : 1 < y) (c : Real) :
    IntegrableOn (fun x : Real => y ^ x) (Iic c) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  simpa [Real.rpow_def_of_pos hy] using
    integrableOn_exp_mul_Iic (Real.log_pos hy1) c

theorem integral_rpow_Iic
    {y : Real} (hy1 : 1 < y) (c : Real) :
    integral (volume.restrict (Iic c)) (fun x : Real => y ^ x) =
      y ^ c / abs (Real.log y) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [show (fun x : Real => y ^ x) =
      fun x : Real => Real.exp (Real.log y * x) by
    funext x
    exact Real.rpow_def_of_pos hy x]
  rw [integral_exp_mul_Iic (Real.log_pos hy1)]
  rw [(Real.rpow_def_of_pos hy c).symm]
  rw [abs_of_pos (Real.log_pos hy1)]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set Topology

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_perron_left_horizontal_le
    {y t x : Real} (hy : 0 < y) (ht : 0 < abs t) :
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) <= y ^ x / abs t := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : abs t <=
      norm ((x : Complex) + (t : Complex) * Complex.I) := by
    simpa using Complex.abs_im_le_norm
      ((x : Complex) + (t : Complex) * Complex.I)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x) ht hLower

theorem integrableOn_perron_horizontal_Iic
    {y c t : Real} (hy1 : 1 < y) (ht : 0 < abs t) :
    IntegrableOn
      (fun x : Real => perronKernelIntegrand y
        ((x : Complex) + (t : Complex) * Complex.I))
      (Iic c) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hDom : IntegrableOn (fun x : Real => y ^ x / abs t) (Iic c) :=
    (integrableOn_rpow_Iic hy1 c).div_const (abs t)
  apply hDom.mono'
  next =>
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Iic
    intro x _
    have hEq :
        (fun u : Real => perronKernelIntegrand y
          ((u : Complex) + (t : Complex) * Complex.I)) =
          fun u : Real =>
            Complex.exp
                ((Real.log y : Complex) *
                  ((u : Complex) + (t : Complex) * Complex.I)) /
              ((u : Complex) + (t : Complex) * Complex.I) := by
      funext u
      exact perronKernelIntegrand_eq_exp hy _
    rw [hEq]
    fun_prop (disch :=
      intro hzero
      have hImag := congrArg Complex.im hzero
      simp at hImag
      exact (ne_of_gt ht) (abs_eq_zero.mpr hImag))
  next =>
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    exact norm_perron_left_horizontal_le hy ht

def leftHorizontalIntegral (y c t : Real) : Complex :=
  integral (volume.restrict (Iic c))
    (fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))

theorem tendsto_hIntegral'_left_atTop
    {y c t : Real} (hy1 : 1 < y) (ht : 0 < abs t) :
    Tendsto
      (fun R : Real => HIntegral' (perronKernelIntegrand y) (-R) c t)
      atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c t)) := by
  have hLimit := intervalIntegral_tendsto_integral_Iic
    (f := fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) c
    (integrableOn_perron_horizontal_Iic hy1 ht)
    tendsto_neg_atTop_atBot
  simpa [HIntegral', HIntegral, leftHorizontalIntegral, smul_eq_mul] using
    hLimit.const_smul (1 / (2 * Real.pi * Complex.I) : Complex)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_integral_perron_horizontal_Iic_lt
    {y c t : Real} (hy1 : 1 < y) (hc : 0 < c) (ht : 0 < abs t) :
    norm
        (integral (volume.restrict (Iic c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <
      y ^ c / (abs t * abs (Real.log y)) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  let mu := volume.restrict (Iic c)
  let f : Real -> Real := fun x =>
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))
  let g : Real -> Real := fun x => y ^ x / abs t
  have hf : Integrable f mu := by
    dsimp [f, mu]
    exact (integrableOn_perron_horizontal_Iic hy1 ht).norm
  have hg : Integrable g mu := by
    dsimp [g, mu]
    exact (integrableOn_rpow_Iic hy1 c).div_const (abs t)
  have hfg : Filter.Eventually (fun x => f x <= g x) (ae mu) :=
    Eventually.of_forall fun x => by
      exact norm_perron_left_horizontal_le hy ht
  have hdInt : Integrable (g - f) mu := hg.sub hf
  have hdNonneg : Filter.Eventually (fun x => 0 <= (g - f) x) (ae mu) :=
    hfg.mono fun x hx => by
      simpa only [Pi.sub_apply, sub_nonneg] using hx
  have hSmallSubset : Set.Ioc (-2 : Real) (-1) <= Set.Iic c := by
    intro x hx
    change x <= c
    linarith [hx.2]
  have hSmallSupport :
      Set.Ioc (-2 : Real) (-1) <= Function.support (g - f) := by
    intro x hx
    change Ne ((g - f) x) 0
    apply ne_of_gt
    rw [Pi.sub_apply, sub_pos]
    dsimp [f, g]
    rw [norm_perronKernelIntegrand hy]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero]
    have hx0 : Ne x 0 := by linarith [hx.2]
    have hDenom : abs t <
        norm ((x : Complex) + (t : Complex) * Complex.I) := by
      have hStrict := (Complex.abs_im_lt_norm).2 (by
        simpa using hx0 :
          Ne (((x : Complex) + (t : Complex) * Complex.I).re) 0)
      simpa using hStrict
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hy x) ht hDenom
  have hSmallMeasure : 0 < mu (Set.Ioc (-2 : Real) (-1)) := by
    dsimp [mu]
    rw [Measure.restrict_apply measurableSet_Ioc]
    rw [Set.inter_eq_left.mpr hSmallSubset]
    norm_num [Real.volume_Ioc]
  have hSupportMeasure : 0 < mu (Function.support (g - f)) :=
    hSmallMeasure.trans_le (measure_mono hSmallSupport)
  have hdPos : 0 < integral mu (g - f) :=
    (integral_pos_iff_support_of_nonneg_ae hdNonneg hdInt).2 hSupportMeasure
  change 0 < integral mu (fun x => g x - f x) at hdPos
  rw [integral_sub hg hf] at hdPos
  have hStrictIntegral : integral mu f < integral mu g := by linarith
  calc
    norm
        (integral (volume.restrict (Iic c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral mu f := by
      dsimp [mu, f]
      exact norm_integral_le_integral_norm _
    _ < integral mu g := hStrictIntegral
    _ = (1 / abs t) *
        integral (volume.restrict (Iic c)) (fun x : Real => y ^ x) := by
      dsimp [mu, g]
      rw [show (fun x : Real => y ^ x / abs t) =
          fun x : Real => (1 / abs t) * y ^ x by
        funext x
        ring]
      rw [integral_const_mul]
    _ = y ^ c / (abs t * abs (Real.log y)) := by
      rw [integral_rpow_Iic hy1]
      ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronKernelRemainder (y : Real) (s : Complex) : Complex :=
  dslope (fun z : Complex =>
    Complex.exp ((Real.log y : Complex) * z)) 0 s

theorem differentiableAt_perronKernelRemainder
    (y : Real) (s : Complex) :
    DifferentiableAt Complex (perronKernelRemainder y) s := by
  let h : Complex -> Complex := fun z =>
    Complex.exp ((Real.log y : Complex) * z)
  by_cases hs : s = 0
  next =>
    subst s
    have hh : AnalyticAt Complex h 0 := by
      dsimp [h]
      fun_prop
    choose p hp using hh
    exact hp.has_fpower_series_dslope_fslope.differentiableAt
  next =>
    change DifferentiableAt Complex (dslope h 0) s
    exact (differentiableAt_dslope_of_ne hs).2 (by
      dsimp [h]
      fun_prop)

theorem perronKernelIntegrand_sub_pole_eq_remainder
    {y : Real} (hy : 0 < y) :
    Set.EqOn
      (perronKernelIntegrand y - fun s : Complex => 1 / (s - 0))
      (perronKernelRemainder y) (Set.compl ({0} : Set Complex)) := by
  intro s hs
  have hs0 : Ne s 0 := by
    intro h
    apply hs
    simp [h]
  rw [Pi.sub_apply, perronKernelIntegrand_eq_exp hy]
  rw [perronKernelRemainder, dslope_of_ne _ hs0]
  simp only [slope, sub_zero, Complex.exp_zero, mul_zero, one_div]
  simp only [vsub_eq_sub, smul_eq_mul]
  ring

theorem rectangleIntegral'_perron_eq_one
    {y : Real} (hy : 0 < y) {z w : Complex}
    (hRe : z.re <= w.re) (hIm : z.im <= w.im)
    (hZero : Membership.mem (nhds (0 : Complex)) (Complex.Rectangle z w)) :
    RectangleIntegral' (perronKernelIntegrand y) z w = 1 := by
  apply ResidueTheoremOnRectangleWithSimplePole hRe hIm hZero
    (g := perronKernelRemainder y)
  next =>
    intro s _
    exact (differentiableAt_perronKernelRemainder y s).differentiableWithinAt
  next =>
    exact (perronKernelIntegrand_sub_pole_eq_remainder hy).mono
      (Set.sdiff_subset_compl _ _)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem truncatedPerronKernel_sub_one_eq_left_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hR : 0 < R) :
    truncatedPerronKernel y c T - 1 =
      -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
        HIntegral' (perronKernelIntegrand y) (-R) c T +
          VIntegral' (perronKernelIntegrand y) (-R) (-T) T := by
  let z : Complex := ((-R : Real) : Complex) -
    Complex.I * (T : Complex)
  let w : Complex := (c : Complex) + Complex.I * (T : Complex)
  have hIm : z.im <= w.im := by
    dsimp [z, w]
    simp
    linarith
  have hRe : z.re <= w.re := by
    dsimp [z, w]
    simp
    linarith
  have hZero : Membership.mem (nhds (0 : Complex)) (Complex.Rectangle z w) := by
    rw [rectangle_mem_nhds_iff]
    simp only [Complex.mem_reProdIm, z, w, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.add_re,
      add_zero, Complex.sub_im, Complex.mul_im, one_mul, zero_add,
      zero_sub, Complex.add_im, Complex.zero_re, Complex.zero_im]
    rw [Set.uIoo_of_lt (by linarith), Set.uIoo_of_lt (by linarith)]
    exact And.intro (And.intro (by linarith) hc)
      (And.intro (by linarith) hT)
  have hResidue := rectangleIntegral'_perron_eq_one hy hRe hIm hZero
  simp only [z, w, RectangleIntegral', RectangleIntegral, smul_eq_mul,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
    sub_zero, Complex.add_re, add_zero, Complex.sub_im, Complex.mul_im,
    one_mul, zero_add, zero_sub, Complex.add_im] at hResidue
  simp only [truncatedPerronKernel, HIntegral', VIntegral', smul_eq_mul]
  linear_combination hResidue

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

private lemma norm_perron_left_vertical_integrand_le_bv420
    {y R t : Real} (hy : 0 < y) (hR : 0 < R) :
    norm (perronKernelIntegrand y
      (((-R : Real) : Complex) + (t : Complex) * Complex.I)) <=
      y ^ (-R) / R := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : R <=
      norm (((-R : Real) : Complex) + (t : Complex) * Complex.I) := by
    have hAbs := Complex.abs_re_le_norm
      (((-R : Real) : Complex) + (t : Complex) * Complex.I)
    simpa [abs_of_pos hR] using hAbs
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le (-R)) hR hLower

theorem norm_vIntegral'_perron_left_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral' (perronKernelIntegrand y) (-R) (-T) T) <=
      (T / Real.pi) * (y ^ (-R) / R) := by
  rw [VIntegral', norm_smul]
  have hRaw :
      norm (VIntegral (perronKernelIntegrand y) (-R) (-T) T) <=
        2 * T * (y ^ (-R) / R) := by
    rw [VIntegral, norm_smul]
    simp only [Complex.norm_I, one_mul]
    have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T) (b := T)
      (f := fun t : Real => perronKernelIntegrand y
        (((-R : Real) : Complex) + (t : Complex) * Complex.I))
      (C := y ^ (-R) / R)
      (fun t _ => norm_perron_left_vertical_integrand_le_bv420 hy hR)
    calc
      norm
          (intervalIntegral
            (fun t : Real => perronKernelIntegrand y
              (((-R : Real) : Complex) + (t : Complex) * Complex.I))
            (-T) T MeasureTheory.volume) <=
          (y ^ (-R) / R) * abs (T - -T) := hIntegral
      _ = 2 * T * (y ^ (-R) / R) := by
        rw [abs_of_nonneg (by linarith)]
        ring
  calc
    norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
        norm (VIntegral (perronKernelIntegrand y) (-R) (-T) T) <=
        norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          (2 * T * (y ^ (-R) / R)) := by
      gcongr
    _ = (T / Real.pi) * (y ^ (-R) / R) := by
      rw [norm_div, norm_one, norm_mul, norm_mul]
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
      field_simp [ne_of_gt Real.pi_pos]

theorem tendsto_vIntegral'_perron_left_atTop
    {y T : Real} (hy1 : 1 < y) (hT : 0 <= T) :
    Tendsto (fun R : Real =>
      VIntegral' (perronKernelIntegrand y) (-R) (-T) T) atTop (nhds 0) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hY : Tendsto (fun R : Real => y ^ (-R)) atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one y hy1).comp tendsto_neg_atTop_atBot
  have hInv : Tendsto (fun R : Real => Inv.inv R) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hMajorant :
      Tendsto (fun R : Real => (T / Real.pi) * (y ^ (-R) / R))
        atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hY.mul hInv).const_mul (T / Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hMajorant
  filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
  exact norm_vIntegral'_perron_left_le hy hR hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

theorem truncatedPerronKernel_sub_one_eq_leftHorizontalIntegrals
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    truncatedPerronKernel y c T - 1 =
      -(1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c (-T) +
        (1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c T := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hMinusAbs : 0 < abs (-T) :=
    abs_pos.mpr (neg_ne_zero.mpr hT.ne')
  have hPlusAbs : 0 < abs T := abs_pos.mpr hT.ne'
  have hBottom := tendsto_hIntegral'_left_atTop
    (c := c) hy1 hMinusAbs
  have hTop := tendsto_hIntegral'_left_atTop
    (c := c) hy1 hPlusAbs
  have hLeft := tendsto_vIntegral'_perron_left_atTop hy1 hT.le
  have hCombined := (hBottom.neg.add hTop).add hLeft
  have hFinite : Filter.Eventually
      (fun R : Real => truncatedPerronKernel y c T - 1 =
        -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
          HIntegral' (perronKernelIntegrand y) (-R) c T +
            VIntegral' (perronKernelIntegrand y) (-R) (-T) T) atTop := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
    exact truncatedPerronKernel_sub_one_eq_left_rectangle_terms hy hc hT hR
  have hConst : Tendsto
      (fun _ : Real => truncatedPerronKernel y c T - 1) atTop
      (nhds
        (-(1 / (2 * Real.pi * Complex.I) : Complex) *
            leftHorizontalIntegral y c (-T) +
          (1 / (2 * Real.pi * Complex.I) : Complex) *
            leftHorizontalIntegral y c T)) := by
    have hCombined' : Tendsto
        (fun R : Real =>
          -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
            HIntegral' (perronKernelIntegrand y) (-R) c T +
              VIntegral' (perronKernelIntegrand y) (-R) (-T) T)
        atTop
        (nhds
          (-(1 / (2 * Real.pi * Complex.I) : Complex) *
              leftHorizontalIntegral y c (-T) +
            (1 / (2 * Real.pi * Complex.I) : Complex) *
              leftHorizontalIntegral y c T)) := by
      simpa using hCombined
    apply hCombined'.congr'
    filter_upwards [hFinite] with R hR
    exact hR.symm
  exact tendsto_nhds_unique tendsto_const_nhds hConst

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_sub_one_lt_log_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) <
      y ^ c / (Real.pi * T * abs (Real.log y)) := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  let B : Real := y ^ c / (T * abs (Real.log y))
  have hMinusAbs : 0 < abs (-T) :=
    abs_pos.mpr (neg_ne_zero.mpr hT.ne')
  have hPlusAbs : 0 < abs T := abs_pos.mpr hT.ne'
  have hMinus : norm (leftHorizontalIntegral y c (-T)) < B := by
    simpa [B, leftHorizontalIntegral, abs_of_pos hT] using
      (norm_integral_perron_horizontal_Iic_lt hy1 hc hMinusAbs)
  have hPlus : norm (leftHorizontalIntegral y c T) < B := by
    simpa [B, leftHorizontalIntegral, abs_of_pos hT] using
      (norm_integral_perron_horizontal_Iic_lt hy1 hc hPlusAbs)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  rw [truncatedPerronKernel_sub_one_eq_leftHorizontalIntegrals hy1 hc hT]
  change norm
      (-a * leftHorizontalIntegral y c (-T) +
        a * leftHorizontalIntegral y c T) < _
  calc
    norm
        (-a * leftHorizontalIntegral y c (-T) +
          a * leftHorizontalIntegral y c T) <=
        norm (-a * leftHorizontalIntegral y c (-T)) +
          norm (a * leftHorizontalIntegral y c T) := norm_add_le _ _
    _ = norm a * norm (leftHorizontalIntegral y c (-T)) +
          norm a * norm (leftHorizontalIntegral y c T) := by
      rw [norm_mul, norm_mul, norm_neg]
    _ < norm a * B + norm a * B := by
      exact add_lt_add (mul_lt_mul_of_pos_left hMinus hCoeffPos)
        (mul_lt_mul_of_pos_left hPlus hCoeffPos)
    _ = y ^ c / (Real.pi * T * abs (Real.log y)) := by
      rw [hCoeff]
      dsimp [B]
      field_simp [ne_of_gt Real.pi_pos]
      ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem circleIntegral_perronKernelIntegrand_eq
    {y R : Real} (hy : 0 < y) (hR : 0 < R) :
    circleIntegral (perronKernelIntegrand y) 0 R =
      2 * Real.pi * Complex.I := by
  let h : Complex -> Complex := fun z =>
    Complex.exp ((Real.log y : Complex) * z)
  have hd : DifferentiableOn Complex h (Metric.closedBall 0 R) := by
    intro z _
    dsimp [h]
    fun_prop
  have hw : Metric.ball (0 : Complex) R 0 := Metric.mem_ball_self hR
  have hC := hd.circleIntegral_sub_inv_smul hw
  have hEq : perronKernelIntegrand y =
      fun z : Complex => Inv.inv (z - 0) * h z := by
    funext z
    rw [perronKernelIntegrand_eq_exp hy]
    dsimp [h]
    simp [div_eq_mul_inv, mul_comm]
  rw [hEq]
  simpa [smul_eq_mul, h] using hC

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronRightArcRadius (c T : Real) : Real := Real.sqrt (c ^ 2 + T ^ 2)

def perronRightArcAngle (c T : Real) : Real := Real.arctan (T / c)

def perronRightArc (c T theta : Real) : Complex :=
  circleMap 0 (perronRightArcRadius c T) theta

private lemma sqrt_one_add_div_sq_bv424
    {c T : Real} (hc : 0 < c) :
    Real.sqrt (1 + (T / c) ^ 2) = perronRightArcRadius c T / c := by
  rw [show 1 + (T / c) ^ 2 = (c ^ 2 + T ^ 2) / c ^ 2 by
    field_simp]
  rw [Real.sqrt_div (by positivity)]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hc]
  rfl

theorem perronRightArc_angle
    {c T : Real} (hc : 0 < c) :
    perronRightArc c T (perronRightArcAngle c T) =
      (c : Complex) + (T : Complex) * Complex.I := by
  have hRoot := sqrt_one_add_div_sq_bv424 (T := T) hc
  apply Complex.ext
  next =>
    simp only [perronRightArc, circleMap_zero_re, perronRightArcAngle,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [Real.cos_arctan, hRoot]
    field_simp [ne_of_gt (show 0 < perronRightArcRadius c T by
      dsimp [perronRightArcRadius]
      positivity)]
  next =>
    simp only [perronRightArc, circleMap_zero_im, perronRightArcAngle,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
    rw [Real.sin_arctan, hRoot]
    field_simp [ne_of_gt (show 0 < perronRightArcRadius c T by
      dsimp [perronRightArcRadius]
      positivity)]
    ring

theorem perronRightArc_neg_angle
    {c T : Real} (hc : 0 < c) :
    perronRightArc c T (-perronRightArcAngle c T) =
      (c : Complex) - (T : Complex) * Complex.I := by
  have hPlus := perronRightArc_angle (T := T) hc
  apply Complex.ext
  next =>
    simp only [perronRightArc, circleMap_zero_re, Complex.sub_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
    rw [Real.cos_neg]
    simpa [perronRightArc, circleMap_zero_re] using congrArg Complex.re hPlus
  next =>
    simp only [perronRightArc, circleMap_zero_im, Complex.sub_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, zero_sub]
    rw [Real.sin_neg]
    have hIm : perronRightArcRadius c T *
        Real.sin (perronRightArcAngle c T) = T := by
      simpa [perronRightArc, circleMap_zero_im] using congrArg Complex.im hPlus
    nlinarith

theorem perronRightArc_re_ge
    {c T theta : Real} (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (-perronRightArcAngle c T)
      (perronRightArcAngle c T) theta) :
    c <= (perronRightArc c T theta).re := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hThetaBounds :
      And (-perronRightArcAngle c T <= theta)
        (theta <= perronRightArcAngle c T) := by
    rw [Set.uIcc_of_le (by linarith :
      -perronRightArcAngle c T <= perronRightArcAngle c T)] at htheta
    change And (-perronRightArcAngle c T <= theta)
      (theta <= perronRightArcAngle c T) at htheta
    exact htheta
  have hAbs : abs theta <= perronRightArcAngle c T :=
    abs_le.mpr hThetaBounds
  have hAnglePi : perronRightArcAngle c T <= Real.pi :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
  have hCos :
      Real.cos (perronRightArcAngle c T) <= Real.cos theta := by
    have hCosAbs := Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg theta) hAnglePi hAbs
    simpa using hCosAbs
  have hRadius : 0 <= perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hEndpointRe :
      perronRightArcRadius c T * Real.cos (perronRightArcAngle c T) = c := by
    simpa [perronRightArc, circleMap_zero_re] using
      congrArg Complex.re (perronRightArc_angle (T := T) hc)
  have hMul := mul_le_mul_of_nonneg_left hCos hRadius
  simpa [perronRightArc, circleMap_zero_re, hEndpointRe] using hMul

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronLeftArc (c T theta : Real) : Complex :=
  circleMap 0 (perronRightArcRadius c T) theta

theorem perronLeftArc_re_le
    {c T theta : Real} (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (perronRightArcAngle c T)
      (2 * Real.pi - perronRightArcAngle c T) theta) :
    (perronLeftArc c T theta).re <= c := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hOrdered : perronRightArcAngle c T <=
      2 * Real.pi - perronRightArcAngle c T := by
    linarith [Real.pi_pos]
  have hBounds :
      And (perronRightArcAngle c T <= theta)
        (theta <= 2 * Real.pi - perronRightArcAngle c T) := by
    rw [Set.uIcc_of_le hOrdered] at htheta
    exact htheta
  have hCos : Real.cos theta <= Real.cos (perronRightArcAngle c T) := by
    rcases le_total theta Real.pi with hThetaPi | hPiTheta
    next =>
      exact Real.cos_le_cos_of_nonneg_of_le_pi hAnglePos.le hThetaPi hBounds.1
    next =>
      have hPhiNonneg : 0 <= 2 * Real.pi - theta := by
        linarith [hBounds.2, hAnglePos]
      have hPhiPi : 2 * Real.pi - theta <= Real.pi := by linarith
      have hAnglePhi : perronRightArcAngle c T <=
          2 * Real.pi - theta := by linarith
      have hCosPhi := Real.cos_le_cos_of_nonneg_of_le_pi
        hAnglePos.le hPhiPi hAnglePhi
      simpa [Real.cos_two_pi_sub] using hCosPhi
  have hRadius : 0 <= perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hEndpointRe :
      perronRightArcRadius c T * Real.cos (perronRightArcAngle c T) = c := by
    simpa [perronRightArc, circleMap_zero_re] using
      congrArg Complex.re (perronRightArc_angle (T := T) hc)
  have hMul := mul_le_mul_of_nonneg_left hCos hRadius
  simpa [perronLeftArc, circleMap_zero_re, hEndpointRe] using hMul

theorem perronLeftArc_length_lt_two_pi
    {c T : Real} (hc : 0 < c) (hT : 0 < T) :
    (2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T < 2 * Real.pi := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronRightArcIntegral (y c T : Real) : Complex :=
  intervalIntegral
    (fun theta : Real =>
      (perronRightArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronRightArc c T theta))
    (-perronRightArcAngle c T) (perronRightArcAngle c T)
    MeasureTheory.volume

private lemma continuous_perron_vertical_derivative_bv426
    {y c : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun t : Real =>
        Complex.I * perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I)) := by
  have hEq :
      (fun t : Real =>
        Complex.I * perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I)) =
        fun t : Real => Complex.I *
          (Complex.exp
              ((Real.log y : Complex) *
                ((c : Complex) + (t : Complex) * Complex.I)) /
            ((c : Complex) + (t : Complex) * Complex.I)) := by
    funext t
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  fun_prop (disch :=
    intro t hzero
    have hReal := congrArg Complex.re hzero
    simp at hReal
    exact hc.ne' hReal)

private lemma continuous_perron_arc_derivative_bv426
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun theta : Real =>
        (perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) := by
  have hRadius : Ne (perronRightArcRadius c T) 0 := by
    apply ne_of_gt
    dsimp [perronRightArcRadius]
    positivity
  have hEq :
      (fun theta : Real =>
        (perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) =
        fun theta : Real =>
          (perronRightArc c T theta * Complex.I) *
            (Complex.exp
                ((Real.log y : Complex) * perronRightArc c T theta) /
              perronRightArc c T theta) := by
    funext theta
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  simp only [perronRightArc]
  fun_prop (disch :=
    intro theta hzero
    have hCircleNe : Ne (circleMap 0 (perronRightArcRadius c T) theta) 0 :=
      circleMap_ne_center hRadius
    exact hCircleNe (by simpa [perronRightArc] using hzero))

theorem vIntegral_eq_perronRightArcIntegral
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    VIntegral (perronKernelIntegrand y) c (-T) T =
      perronRightArcIntegral y c T := by
  let S : Set Complex := {z : Complex | 0 < z.re}
  have hConvex : Convex Real S := by
    simpa [S] using convex_halfSpace_re_gt (0 : Real)
  have hOpen : IsOpen S := by
    dsimp [S]
    exact isOpen_lt continuous_const Complex.continuous_re
  choose F hF using hConvex.exists_forall_hasDerivWithinAt
    (holomorphicOn_perronKernelIntegrand hy)
  let vertical : Real -> Complex :=
    fun t => (c : Complex) + (t : Complex) * Complex.I
  have hVerticalMem (t : Real) : S (vertical t) := by
    change 0 < (vertical t).re
    simp [vertical, hc]
  have hVerticalDeriv (t : Real) :
      HasDerivAt (Function.comp F vertical)
        (Complex.I * perronKernelIntegrand y (vertical t)) t := by
    have hFAt := (hF (vertical t) (hVerticalMem t)).hasDerivAt
      (hOpen.mem_nhds (hVerticalMem t))
    have hPath : HasDerivAt vertical Complex.I t := by
      simpa [vertical] using
        (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
          (c : Complex))
    simpa [smul_eq_mul, mul_comm] using hFAt.scomp t hPath
  have hVerticalFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -T) (b := T)
    (f := Function.comp F vertical)
    (f' := fun t : Real =>
      Complex.I * perronKernelIntegrand y (vertical t))
    (fun t _ => hVerticalDeriv t)
    (by
      simpa [vertical] using
        (continuous_perron_vertical_derivative_bv426 hy hc).intervalIntegrable (-T) T)
  have hArcMem (theta : Real)
      (htheta : Set.uIcc (-perronRightArcAngle c T)
        (perronRightArcAngle c T) theta) :
      S (perronRightArc c T theta) := by
    change 0 < (perronRightArc c T theta).re
    exact hc.trans_le (perronRightArc_re_ge hc hT htheta)
  have hArcDeriv (theta : Real)
      (htheta : Set.uIcc (-perronRightArcAngle c T)
        (perronRightArcAngle c T) theta) :
      HasDerivAt (Function.comp F (perronRightArc c T))
        ((perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) theta := by
    have hFAt := (hF (perronRightArc c T theta) (hArcMem theta htheta)).hasDerivAt
      (hOpen.mem_nhds (hArcMem theta htheta))
    have hPath : HasDerivAt (perronRightArc c T)
        (perronRightArc c T theta * Complex.I) theta := by
      change HasDerivAt (circleMap 0 (perronRightArcRadius c T))
        (circleMap 0 (perronRightArcRadius c T) theta * Complex.I) theta
      exact hasDerivAt_circleMap 0 (perronRightArcRadius c T) theta
    simpa [smul_eq_mul] using hFAt.scomp theta hPath
  have hArcFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -perronRightArcAngle c T) (b := perronRightArcAngle c T)
    (f := Function.comp F (perronRightArc c T))
    (f' := fun theta : Real =>
      (perronRightArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronRightArc c T theta))
    hArcDeriv
    (by
      exact (continuous_perron_arc_derivative_bv426 (T := T) hy hc).intervalIntegrable
        (-perronRightArcAngle c T) (perronRightArcAngle c T))
  rw [VIntegral, smul_eq_mul]
  have hVerticalValue :
      Complex.I * intervalIntegral
        (fun t : Real => perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
        Function.comp F vertical T - Function.comp F vertical (-T) := by
    rw [<- intervalIntegral.integral_const_mul]
    simpa [vertical] using hVerticalFTC
  rw [hVerticalValue]
  rw [perronRightArcIntegral, hArcFTC]
  simp only [Function.comp_apply, vertical]
  rw [perronRightArc_angle hc, perronRightArc_neg_angle hc]
  have hLower :
      (c : Complex) + ((-T : Real) : Complex) * Complex.I =
        (c : Complex) - (T : Complex) * Complex.I := by
    push_cast
    ring
  rw [hLower]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronLeftArcIntegral (y c T : Real) : Complex :=
  intervalIntegral
    (fun theta : Real =>
      (perronLeftArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronLeftArc c T theta))
    (perronRightArcAngle c T)
    (2 * Real.pi - perronRightArcAngle c T)
    MeasureTheory.volume

private lemma continuous_perron_circle_integrand_bv427
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun theta : Real =>
        (perronLeftArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronLeftArc c T theta)) := by
  have hRadius : Ne (perronRightArcRadius c T) 0 := by
    apply ne_of_gt
    dsimp [perronRightArcRadius]
    positivity
  have hEq :
      (fun theta : Real =>
        (perronLeftArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronLeftArc c T theta)) =
        fun theta : Real =>
          (perronLeftArc c T theta * Complex.I) *
            (Complex.exp
                ((Real.log y : Complex) * perronLeftArc c T theta) /
              perronLeftArc c T theta) := by
    funext theta
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  simp only [perronLeftArc]
  fun_prop (disch :=
    intro theta hzero
    have hCircleNe : Ne (circleMap 0 (perronRightArcRadius c T) theta) 0 :=
      circleMap_ne_center hRadius
    exact hCircleNe hzero)

theorem perronArcIntegrals_add_eq_circleIntegral
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    perronRightArcIntegral y c T + perronLeftArcIntegral y c T =
      circleIntegral (perronKernelIntegrand y) 0 (perronRightArcRadius c T) := by
  let a := perronRightArcAngle c T
  let b := 2 * Real.pi - a
  let q : Real -> Complex := fun theta =>
    (perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)
  have hCont : Continuous q := by
    simpa [q] using continuous_perron_circle_integrand_bv427 (T := T) hy hc
  have hPeriodic : Function.Periodic q (2 * Real.pi) := by
    intro theta
    dsimp [q, perronLeftArc]
    have hCircle := periodic_circleMap 0 (perronRightArcRadius c T) theta
    rw [hCircle]
  have hShiftBase := intervalIntegral.integral_comp_add_right
    (f := q) (a := -a) (b := 0) (2 * Real.pi)
  have hShift :
      intervalIntegral q (-a) 0 MeasureTheory.volume =
        intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
    calc
      intervalIntegral q (-a) 0 MeasureTheory.volume =
          intervalIntegral (fun theta => q (theta + 2 * Real.pi))
            (-a) 0 MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro theta _
        exact (hPeriodic theta).symm
      _ = intervalIntegral q (-a + 2 * Real.pi)
          (0 + 2 * Real.pi) MeasureTheory.volume := hShiftBase
      _ = intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
        dsimp [b]
        congr 1 <;> ring
  have hIntNegZero : IntervalIntegrable q MeasureTheory.volume (-a) 0 :=
    hCont.intervalIntegrable (-a) 0
  have hIntZeroA : IntervalIntegrable q MeasureTheory.volume 0 a :=
    hCont.intervalIntegrable 0 a
  have hIntAB : IntervalIntegrable q MeasureTheory.volume a b :=
    hCont.intervalIntegrable a b
  have hIntZeroB : IntervalIntegrable q MeasureTheory.volume 0 b :=
    hCont.intervalIntegrable 0 b
  have hIntBFull : IntervalIntegrable q MeasureTheory.volume b (2 * Real.pi) :=
    hCont.intervalIntegrable b (2 * Real.pi)
  have hRightSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntNegZero hIntZeroA
  have hMiddleSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntZeroA hIntAB
  have hFullSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntZeroB hIntBFull
  rw [perronRightArcIntegral, perronLeftArcIntegral, circleIntegral]
  simp only [deriv_circleMap, smul_eq_mul, perronRightArc, perronLeftArc]
  change intervalIntegral q (-a) a MeasureTheory.volume +
      intervalIntegral q a b MeasureTheory.volume =
    intervalIntegral q 0 (2 * Real.pi) MeasureTheory.volume
  calc
    intervalIntegral q (-a) a MeasureTheory.volume +
        intervalIntegral q a b MeasureTheory.volume =
        (intervalIntegral q (-a) 0 MeasureTheory.volume +
          intervalIntegral q 0 a MeasureTheory.volume) +
            intervalIntegral q a b MeasureTheory.volume := by
      rw [hRightSplit]
    _ = (intervalIntegral q b (2 * Real.pi) MeasureTheory.volume +
          intervalIntegral q 0 a MeasureTheory.volume) +
            intervalIntegral q a b MeasureTheory.volume := by
      rw [hShift]
    _ = (intervalIntegral q 0 a MeasureTheory.volume +
          intervalIntegral q a b MeasureTheory.volume) +
            intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
      abel
    _ = intervalIntegral q 0 b MeasureTheory.volume +
          intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
      rw [hMiddleSplit]
    _ = intervalIntegral q 0 (2 * Real.pi) MeasureTheory.volume := hFullSplit

theorem truncatedPerronKernel_sub_one_eq_neg_leftArc
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    truncatedPerronKernel y c T - 1 =
      -(1 / (2 * Real.pi * Complex.I) : Complex) *
        perronLeftArcIntegral y c T := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hRadius : 0 < perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hRaw :
      VIntegral (perronKernelIntegrand y) c (-T) T +
          perronLeftArcIntegral y c T =
        2 * Real.pi * Complex.I := by
    calc
      VIntegral (perronKernelIntegrand y) c (-T) T +
          perronLeftArcIntegral y c T =
          perronRightArcIntegral y c T +
            perronLeftArcIntegral y c T := by
        rw [vIntegral_eq_perronRightArcIntegral hy hc hT]
      _ = circleIntegral (perronKernelIntegrand y) 0
          (perronRightArcRadius c T) :=
        perronArcIntegrals_add_eq_circleIntegral hy hc
      _ = 2 * Real.pi * Complex.I :=
        circleIntegral_perronKernelIntegrand_eq hy hRadius
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hNormalize : a * (2 * Real.pi * Complex.I) = 1 := by
    dsimp [a]
    field_simp [ne_of_gt Real.pi_pos, Complex.I_ne_zero]
  rw [truncatedPerronKernel, VIntegral', smul_eq_mul]
  change a * VIntegral (perronKernelIntegrand y) c (-T) T - 1 =
    -a * perronLeftArcIntegral y c T
  rw [<- hNormalize]
  linear_combination a * hRaw

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_perronRightArc_integrand
    {y c T theta : Real} (hy : 0 < y) (hc : 0 < c) :
    norm ((perronRightArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronRightArc c T theta)) =
      y ^ (perronRightArc c T theta).re := by
  have hRadius : 0 < perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hNorm : norm (perronRightArc c T theta) = perronRightArcRadius c T := by
    rw [perronRightArc, norm_circleMap_zero, abs_of_pos hRadius]
  rw [norm_mul, norm_mul, Complex.norm_I,
    norm_perronKernelIntegrand hy, hNorm]
  field_simp

theorem norm_perronRightArc_integrand_le
    {y c T theta : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (-perronRightArcAngle c T)
      (perronRightArcAngle c T) theta) :
    norm ((perronRightArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronRightArc c T theta)) <= y ^ c := by
  rw [norm_perronRightArc_integrand hy hc]
  exact Real.rpow_le_rpow_of_exponent_ge hy hy1.le
    (perronRightArc_re_ge hc hT htheta)

theorem norm_perronRightArcIntegral_le
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (perronRightArcIntegral y c T) <=
      y ^ c * abs (perronRightArcAngle c T -
        (-perronRightArcAngle c T)) := by
  rw [perronRightArcIntegral]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun theta htheta =>
      norm_perronRightArc_integrand_le hy hy1 hc hT
        (Set.uIoc_subset_uIcc htheta))

theorem norm_perronRightArcIntegral_lt_pi_mul
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (perronRightArcIntegral y c T) < Real.pi * y ^ c := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 := by
    exact Real.arctan_lt_pi_div_two (T / c)
  have hLength :
      abs (perronRightArcAngle c T -
        (-perronRightArcAngle c T)) < Real.pi := by
    rw [abs_of_pos (by linarith)]
    linarith
  calc
    norm (perronRightArcIntegral y c T) <=
        y ^ c * abs (perronRightArcAngle c T -
          (-perronRightArcAngle c T)) :=
      norm_perronRightArcIntegral_le hy hy1 hc hT
    _ < y ^ c * Real.pi :=
      mul_lt_mul_of_pos_left hLength (Real.rpow_pos_of_pos hy c)
    _ = Real.pi * y ^ c := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_perronLeftArc_integrand_le
    {y c T theta : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (perronRightArcAngle c T)
      (2 * Real.pi - perronRightArcAngle c T) theta) :
    norm ((perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)) <= y ^ c := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [show norm ((perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)) =
      y ^ (perronLeftArc c T theta).re by
    simpa [perronLeftArc, perronRightArc] using
      (norm_perronRightArc_integrand (T := T) (theta := theta) hy hc)]
  exact Real.rpow_le_rpow_of_exponent_le hy1.le
    (perronLeftArc_re_le hc hT htheta)

theorem norm_perronLeftArcIntegral_le
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (perronLeftArcIntegral y c T) <=
      y ^ c * abs ((2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T) := by
  rw [perronLeftArcIntegral]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun theta htheta =>
      norm_perronLeftArc_integrand_le hy1 hc hT
        (Set.uIoc_subset_uIcc htheta))

theorem norm_perronLeftArcIntegral_lt_two_pi_mul
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (perronLeftArcIntegral y c T) < 2 * Real.pi * y ^ c := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hLengthPos : 0 <
      (2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T := by
    linarith [Real.pi_pos]
  have hLength := perronLeftArc_length_lt_two_pi hc hT
  calc
    norm (perronLeftArcIntegral y c T) <=
        y ^ c * abs ((2 * Real.pi - perronRightArcAngle c T) -
          perronRightArcAngle c T) :=
      norm_perronLeftArcIntegral_le hy1 hc hT
    _ = y ^ c * ((2 * Real.pi - perronRightArcAngle c T) -
          perronRightArcAngle c T) := by
      rw [abs_of_pos hLengthPos]
    _ < y ^ c * (2 * Real.pi) :=
      mul_lt_mul_of_pos_left hLength (Real.rpow_pos_of_pos hy c)
    _ = 2 * Real.pi * y ^ c := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_sub_one_lt_unit_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) < y ^ c := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  rw [truncatedPerronKernel_sub_one_eq_neg_leftArc hy1 hc hT]
  change norm (-a * perronLeftArcIntegral y c T) < _
  rw [norm_mul, norm_neg]
  calc
    norm a * norm (perronLeftArcIntegral y c T) <
        norm a * (2 * Real.pi * y ^ c) :=
      mul_lt_mul_of_pos_left
        (norm_perronLeftArcIntegral_lt_two_pi_mul hy1 hc hT) hCoeffPos
    _ = y ^ c := by
      rw [hCoeff]
      field_simp [ne_of_gt Real.pi_pos]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_sub_one_lt_min_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hPowerNonneg : 0 <= y ^ c := (Real.rpow_pos_of_pos hy c).le
  rw [mul_min_of_nonneg 1 (1 / (Real.pi * T * abs (Real.log y)))
    hPowerNonneg]
  apply lt_min
  next =>
    simpa using norm_truncatedPerronKernel_sub_one_lt_unit_bound hy1 hc hT
  next =>
    simpa [div_eq_mul_inv] using
      norm_truncatedPerronKernel_sub_one_lt_log_bound hy1 hc hT

theorem norm_truncatedPerronKernel_sub_stepWeight_lt_of_one_lt
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hWeight : perronStepWeight y = 1 := by
    simp [perronStepWeight, not_lt_of_ge hy1.le, ne_of_gt hy1]
  rw [hWeight, Complex.ofReal_one]
  exact norm_truncatedPerronKernel_sub_one_lt_min_bound hy1 hc hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

theorem integrableOn_rpow_Ioi
    {y : Real} (hy : 0 < y) (hy1 : y < 1) (c : Real) :
    IntegrableOn (fun x : Real => y ^ x) (Ioi c) := by
  simpa [Real.rpow_def_of_pos hy] using
    integrableOn_exp_mul_Ioi (Real.log_neg hy hy1) c

theorem integral_rpow_Ioi
    {y : Real} (hy : 0 < y) (hy1 : y < 1) (c : Real) :
    integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x) =
      y ^ c / abs (Real.log y) := by
  rw [show (fun x : Real => y ^ x) =
      fun x : Real => Real.exp (Real.log y * x) by
    funext x
    exact Real.rpow_def_of_pos hy x]
  rw [integral_exp_mul_Ioi (Real.log_neg hy hy1)]
  rw [(Real.rpow_def_of_pos hy c).symm]
  rw [abs_of_neg (Real.log_neg hy hy1)]
  ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set Topology

namespace BombieriVinogradov.SiegelWalfisz

private lemma sqrt_sq_add_sq_le_norm_add_mul_I_bv433
    {c t x : Real} (hc : 0 < c) (hcx : c <= x) :
    Real.sqrt (c ^ 2 + t ^ 2) <=
      norm ((x : Complex) + (t : Complex) * Complex.I) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  apply Real.sqrt_le_sqrt
  nlinarith

theorem norm_perron_horizontal_le
    {y c t x : Real} (hy : 0 < y) (hc : 0 < c) (hcx : c <= x) :
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) <=
      y ^ x / Real.sqrt (c ^ 2 + t ^ 2) := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : Real.sqrt (c ^ 2 + t ^ 2) <=
      norm ((x : Complex) + (t : Complex) * Complex.I) :=
    sqrt_sq_add_sq_le_norm_add_mul_I_bv433 hc hcx
  have hD : 0 < Real.sqrt (c ^ 2 + t ^ 2) := by positivity
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x) hD hLower

theorem integrableOn_perron_horizontal_Ioi
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    IntegrableOn
      (fun x : Real => perronKernelIntegrand y
        ((x : Complex) + (t : Complex) * Complex.I))
      (Ioi c) := by
  let D : Real := Real.sqrt (c ^ 2 + t ^ 2)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hDom : IntegrableOn (fun x : Real => y ^ x / D) (Ioi c) :=
    (integrableOn_rpow_Ioi hy hy1 c).div_const D
  apply hDom.mono'
  next =>
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    have hEq :
        (fun u : Real => perronKernelIntegrand y
          ((u : Complex) + (t : Complex) * Complex.I)) =
          fun u : Real =>
            Complex.exp
                ((Real.log y : Complex) *
                  ((u : Complex) + (t : Complex) * Complex.I)) /
              ((u : Complex) + (t : Complex) * Complex.I) := by
      funext u
      exact perronKernelIntegrand_eq_exp hy _
    rw [hEq]
    have hNumerator :
        ContinuousAt
          (fun u : Real =>
            Complex.exp
              ((Real.log y : Complex) *
                ((u : Complex) + (t : Complex) * Complex.I))) x := by
      fun_prop
    have hDenominator :
        ContinuousAt
          (fun u : Real => (u : Complex) + (t : Complex) * Complex.I) x := by
      fun_prop
    have hNe : Ne ((x : Complex) + (t : Complex) * Complex.I) 0 := by
      intro hzero
      have hReal := congrArg Complex.re hzero
      simp at hReal
      change c < x at hx
      linarith
    exact (hNumerator.div hDenominator hNe).continuousWithinAt
  next =>
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_perron_horizontal_le hy hc hx.le

theorem norm_integral_perron_horizontal_Ioi_le
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    norm
        (integral (volume.restrict (Ioi c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
      y ^ c /
        (Real.sqrt (c ^ 2 + t ^ 2) * abs (Real.log y)) := by
  let D : Real := Real.sqrt (c ^ 2 + t ^ 2)
  have hDom : IntegrableOn (fun x : Real => y ^ x / D) (Ioi c) :=
    (integrableOn_rpow_Ioi hy hy1 c).div_const D
  have hNorm :
      norm
          (integral (volume.restrict (Ioi c))
            (fun x : Real => perronKernelIntegrand y
              ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x / D) := by
    apply MeasureTheory.norm_integral_le_of_norm_le hDom
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_perron_horizontal_le hy hc hx.le
  calc
    norm
        (integral (volume.restrict (Ioi c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x / D) := hNorm
    _ = (1 / D) * integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x) := by
      rw [show (fun x : Real => y ^ x / D) = fun x : Real => (1 / D) * y ^ x by
        funext x
        ring]
      rw [integral_const_mul]
    _ = y ^ c / (Real.sqrt (c ^ 2 + t ^ 2) * abs (Real.log y)) := by
      rw [integral_rpow_Ioi hy hy1]
      dsimp [D]
      ring

def rightHorizontalIntegral (y c t : Real) : Complex :=
  integral (volume.restrict (Ioi c))
    (fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))

theorem tendsto_hIntegral'_right_atTop
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    Tendsto
      (fun R : Real => HIntegral' (perronKernelIntegrand y) c R t)
      atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c t)) := by
  have hLimit := intervalIntegral_tendsto_integral_Ioi
    (f := fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) c
    (integrableOn_perron_horizontal_Ioi (t := t) hy hy1 hc) tendsto_id
  simpa [HIntegral', HIntegral, rightHorizontalIntegral, smul_eq_mul] using
    hLimit.const_smul (1 / (2 * Real.pi * Complex.I) : Complex)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem vIntegral_eq_right_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hcR : c <= R) :
    VIntegral (perronKernelIntegrand y) c (-T) T =
      HIntegral (perronKernelIntegrand y) c R (-T) -
        HIntegral (perronKernelIntegrand y) c R T +
          VIntegral (perronKernelIntegrand y) R (-T) T := by
  let z : Complex := (c : Complex) - Complex.I * (T : Complex)
  let w : Complex := (R : Complex) + Complex.I * (T : Complex)
  have hIm : z.im <= w.im := by
    dsimp [z, w]
    simp
    linarith
  have hRe : z.re <= w.re := by
    simpa [z, w] using hcR
  have hSubset : Complex.Rectangle z w <= {s : Complex | 0 < s.re} := by
    intro s hs
    have hCoords := (mem_Rect hRe hIm s).mp hs
    have hLower : c <= s.re := by
      simpa [z, w] using hCoords.1
    exact hc.trans_le hLower
  have hZero : RectangleIntegral (perronKernelIntegrand y) z w = 0 :=
    (holomorphicOn_perronKernelIntegrand hy).vanishesOnRectangle hSubset
  have hExpanded :
      HIntegral (perronKernelIntegrand y) c R (-T) -
          HIntegral (perronKernelIntegrand y) c R T +
          VIntegral (perronKernelIntegrand y) R (-T) T -
          VIntegral (perronKernelIntegrand y) c (-T) T = 0 := by
    simpa [z, w, RectangleIntegral] using hZero
  linear_combination -hExpanded

theorem truncatedPerronKernel_eq_right_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hcR : c <= R) :
    truncatedPerronKernel y c T =
      HIntegral' (perronKernelIntegrand y) c R (-T) -
        HIntegral' (perronKernelIntegrand y) c R T +
          VIntegral' (perronKernelIntegrand y) R (-T) T := by
  simp only [truncatedPerronKernel, HIntegral', VIntegral']
  rw [vIntegral_eq_right_rectangle_terms hy hc hT hcR]
  module

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

private lemma norm_perron_vertical_integrand_le_bv435
    {y R t : Real} (hy : 0 < y) (hR : 0 < R) :
    norm (perronKernelIntegrand y
      ((R : Complex) + (t : Complex) * Complex.I)) <= y ^ R / R := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : R <= norm ((R : Complex) + (t : Complex) * Complex.I) := by
    simpa using Complex.re_le_norm ((R : Complex) + (t : Complex) * Complex.I)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le R) hR hLower

theorem norm_vIntegral_perron_right_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral (perronKernelIntegrand y) R (-T) T) <=
      2 * T * (y ^ R / R) := by
  rw [VIntegral, norm_smul]
  simp only [Complex.norm_I, one_mul]
  have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -T) (b := T)
    (f := fun t : Real => perronKernelIntegrand y
      ((R : Complex) + (t : Complex) * Complex.I))
    (C := y ^ R / R)
    (fun t _ => norm_perron_vertical_integrand_le_bv435 hy hR)
  calc
    norm
        (intervalIntegral
          (fun t : Real => perronKernelIntegrand y
            ((R : Complex) + (t : Complex) * Complex.I))
          (-T) T MeasureTheory.volume) <=
        (y ^ R / R) * abs (T - -T) := hIntegral
    _ = 2 * T * (y ^ R / R) := by
      rw [abs_of_nonneg (by linarith)]
      ring

theorem norm_vIntegral'_perron_right_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral' (perronKernelIntegrand y) R (-T) T) <=
      (T / Real.pi) * (y ^ R / R) := by
  rw [VIntegral', norm_smul]
  calc
    norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
        norm (VIntegral (perronKernelIntegrand y) R (-T) T) <=
        norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          (2 * T * (y ^ R / R)) := by
      gcongr
      exact norm_vIntegral_perron_right_le hy hR hT
    _ = (T / Real.pi) * (y ^ R / R) := by
      rw [norm_div, norm_one, norm_mul, norm_mul]
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
      field_simp [ne_of_gt Real.pi_pos]

theorem tendsto_vIntegral'_perron_right_atTop
    {y T : Real} (hy : 0 < y) (hy1 : y < 1) (hT : 0 <= T) :
    Tendsto (fun R : Real =>
      VIntegral' (perronKernelIntegrand y) R (-T) T) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hY : Tendsto (fun R : Real => y ^ R) atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one y (by linarith) hy1
  have hInv : Tendsto (fun R : Real => Inv.inv R) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hMajorant :
      Tendsto (fun R : Real => (T / Real.pi) * (y ^ R / R)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hY.mul hInv).const_mul (T / Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hMajorant
  filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
  exact norm_vIntegral'_perron_right_le hy hR hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

theorem truncatedPerronKernel_eq_rightHorizontalIntegrals
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    truncatedPerronKernel y c T =
      (1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c (-T) -
        (1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c T := by
  have hBottom := tendsto_hIntegral'_right_atTop
    (t := -T) hy hy1 hc
  have hTop := tendsto_hIntegral'_right_atTop
    (t := T) hy hy1 hc
  have hRight := tendsto_vIntegral'_perron_right_atTop hy hy1 hT.le
  have hCombined := (hBottom.sub hTop).add hRight
  have hFinite : Filter.Eventually
      (fun R : Real => truncatedPerronKernel y c T =
        HIntegral' (perronKernelIntegrand y) c R (-T) -
          HIntegral' (perronKernelIntegrand y) c R T +
            VIntegral' (perronKernelIntegrand y) R (-T) T) atTop := by
    filter_upwards [eventually_ge_atTop c] with R hR
    exact truncatedPerronKernel_eq_right_rectangle_terms hy hc hT hR
  have hConst : Tendsto (fun _ : Real => truncatedPerronKernel y c T) atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
            rightHorizontalIntegral y c (-T) -
          (1 / (2 * Real.pi * Complex.I) : Complex) *
            rightHorizontalIntegral y c T)) := by
    have hCombined' : Tendsto
        (fun R : Real =>
          HIntegral' (perronKernelIntegrand y) c R (-T) -
            HIntegral' (perronKernelIntegrand y) c R T +
              VIntegral' (perronKernelIntegrand y) R (-T) T)
        atTop
        (nhds
          ((1 / (2 * Real.pi * Complex.I) : Complex) *
              rightHorizontalIntegral y c (-T) -
            (1 / (2 * Real.pi * Complex.I) : Complex) *
              rightHorizontalIntegral y c T)) := by
      simpa using hCombined
    apply hCombined'.congr'
    filter_upwards [hFinite] with R hR
    exact hR.symm
  exact tendsto_nhds_unique tendsto_const_nhds hConst

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_le_sqrt_log_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <=
      y ^ c /
        (Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y)) := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  let B : Real :=
    y ^ c / (Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y))
  have hMinus : norm (rightHorizontalIntegral y c (-T)) <= B := by
    simpa [B, rightHorizontalIntegral] using
      (norm_integral_perron_horizontal_Ioi_le
        (t := -T) hy hy1 hc)
  have hPlus : norm (rightHorizontalIntegral y c T) <= B := by
    simpa [B, rightHorizontalIntegral] using
      (norm_integral_perron_horizontal_Ioi_le
        (t := T) hy hy1 hc)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  rw [truncatedPerronKernel_eq_rightHorizontalIntegrals hy hy1 hc hT]
  change norm
      (a * rightHorizontalIntegral y c (-T) -
        a * rightHorizontalIntegral y c T) <= _
  calc
    norm
        (a * rightHorizontalIntegral y c (-T) -
          a * rightHorizontalIntegral y c T) <=
        norm (a * rightHorizontalIntegral y c (-T)) +
          norm (a * rightHorizontalIntegral y c T) := norm_sub_le _ _
    _ = norm a * norm (rightHorizontalIntegral y c (-T)) +
          norm a * norm (rightHorizontalIntegral y c T) := by
      rw [norm_mul, norm_mul]
    _ <= norm a * B + norm a * B := by
      gcongr
    _ = y ^ c /
          (Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y)) := by
      rw [hCoeff]
      dsimp [B]
      field_simp [ne_of_gt Real.pi_pos]
      ring

theorem norm_truncatedPerronKernel_lt_log_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <
      y ^ c / (Real.pi * T * abs (Real.log y)) := by
  have hD : T < Real.sqrt (c ^ 2 + T ^ 2) := by
    have hSq : 0 <= c ^ 2 + T ^ 2 := by positivity
    have hSqrtSq := Real.sq_sqrt hSq
    have hSqrtNonneg := Real.sqrt_nonneg (c ^ 2 + T ^ 2)
    nlinarith [sq_pos_of_pos hc]
  have hLogAbs : 0 < abs (Real.log y) :=
    abs_pos.mpr (ne_of_lt (Real.log_neg hy hy1))
  have hNumerator : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  have hSmallDenom : 0 < Real.pi * T * abs (Real.log y) := by positivity
  have hDenomLt :
      Real.pi * T * abs (Real.log y) <
        Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y) := by
    nlinarith [Real.pi_pos]
  exact (norm_truncatedPerronKernel_le_sqrt_log_bound hy hy1 hc hT).trans_lt
    (div_lt_div_of_pos_left hNumerator hSmallDenom hDenomLt)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_lt_unit_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) < y ^ c := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  have hPowerPos : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  rw [truncatedPerronKernel, VIntegral']
  change norm (a * VIntegral (perronKernelIntegrand y) c (-T) T) < _
  rw [vIntegral_eq_perronRightArcIntegral hy hc hT, norm_mul]
  calc
    norm a * norm (perronRightArcIntegral y c T) <
        norm a * (Real.pi * y ^ c) :=
      mul_lt_mul_of_pos_left
        (norm_perronRightArcIntegral_lt_pi_mul hy hy1 hc hT) hCoeffPos
    _ = y ^ c / 2 := by
      rw [hCoeff]
      field_simp [ne_of_gt Real.pi_pos]
    _ < y ^ c := by linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_lt_min_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hPowerNonneg : 0 <= y ^ c := (Real.rpow_pos_of_pos hy c).le
  rw [mul_min_of_nonneg 1 (1 / (Real.pi * T * abs (Real.log y)))
    hPowerNonneg]
  apply lt_min
  next =>
    simpa using norm_truncatedPerronKernel_lt_unit_bound hy hy1 hc hT
  next =>
    simpa [div_eq_mul_inv] using
      norm_truncatedPerronKernel_lt_log_bound hy hy1 hc hT

theorem norm_truncatedPerronKernel_sub_stepWeight_lt_of_lt_one
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hWeight : perronStepWeight y = 0 := by
    simp [perronStepWeight, hy1]
  rw [hWeight, Complex.ofReal_zero, sub_zero]
  exact norm_truncatedPerronKernel_lt_min_bound hy hy1 hc hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

namespace Real

theorem arctan_lt_self_of_pos {x : Real} (hx : 0 < x) : arctan x < x := by
  have hArctanPos : 0 < arctan x := arctan_pos.mpr hx
  have hTangent := lt_tan hArctanPos (arctan_lt_pi_div_two x)
  simpa using hTangent

end Real

end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

private lemma inv_ofReal_add_ofReal_mul_I_bv441 (c t : Real) :
    Inv.inv ((c : Complex) + (t : Complex) * Complex.I) =
      ((c / (c ^ 2 + t ^ 2) : Real) : Complex) -
        ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I := by
  rw [Complex.inv_def]
  simp [Complex.normSq_apply, div_eq_mul_inv]
  ring

private lemma odd_fraction_integral_eq_zero_bv441 (c T : Real) :
    intervalIntegral (fun t : Real => t / (c ^ 2 + t ^ 2)) (-T) T
        MeasureTheory.volume = 0 := by
  let f : Real -> Real := fun t => t / (c ^ 2 + t ^ 2)
  have hOdd (t : Real) : f (-t) = -f t := by
    dsimp [f]
    ring
  have hComp := intervalIntegral.integral_comp_neg (f := f) (a := -T) (b := T)
  have hSame :
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
        intervalIntegral f (-T) T MeasureTheory.volume := by
    simpa only [neg_neg] using hComp
  have hNeg :
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
        -intervalIntegral f (-T) T MeasureTheory.volume := by
    calc
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
          intervalIntegral (fun t : Real => -f t) (-T) T MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t _
        exact hOdd t
      _ = -intervalIntegral f (-T) T MeasureTheory.volume :=
        intervalIntegral.integral_neg
  have hZero : intervalIntegral f (-T) T MeasureTheory.volume = 0 := by
    linarith
  simpa [f] using hZero

private lemma reciprocal_vertical_integral_eq_arctan_bv441
    {c T : Real} (hc : 0 < c) :
    intervalIntegral
        (fun t : Real => Inv.inv ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
      ((2 * Real.arctan (T / c) : Real) : Complex) := by
  have hden (t : Real) : Ne (c ^ 2 + t ^ 2) 0 := by
    nlinarith [sq_nonneg t]
  have hRealContinuous : Continuous (fun t : Real => c / (c ^ 2 + t ^ 2)) := by
    fun_prop (disch := exact hden _)
  have hImagContinuous : Continuous (fun t : Real => t / (c ^ 2 + t ^ 2)) := by
    fun_prop (disch := exact hden _)
  have hRealComplexContinuous :
      Continuous (fun t : Real => ((c / (c ^ 2 + t ^ 2) : Real) : Complex)) := by
    fun_prop
  have hImagComplexContinuous :
      Continuous
        (fun t : Real =>
          ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I) := by
    fun_prop
  have hRealIntegral :
      intervalIntegral (fun t : Real => c / (c ^ 2 + t ^ 2)) (-T) T
          MeasureTheory.volume =
        2 * Real.arctan (T / c) := by
    calc
      intervalIntegral (fun t : Real => c / (c ^ 2 + t ^ 2)) (-T) T
          MeasureTheory.volume =
          Real.arctan (T / c) - Real.arctan (-T / c) := integral_div_sq_add_sq
      _ = 2 * Real.arctan (T / c) := by
        rw [neg_div, Real.arctan_neg]
        ring
  calc
    intervalIntegral
        (fun t : Real => Inv.inv ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
        intervalIntegral
          (fun t : Real =>
            ((c / (c ^ 2 + t ^ 2) : Real) : Complex) -
              ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I)
          (-T) T MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t _
      exact inv_ofReal_add_ofReal_mul_I_bv441 c t
    _ = intervalIntegral
          (fun t : Real => ((c / (c ^ 2 + t ^ 2) : Real) : Complex))
          (-T) T MeasureTheory.volume -
        intervalIntegral
          (fun t : Real =>
            ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I)
          (-T) T MeasureTheory.volume := by
      exact intervalIntegral.integral_sub
        (hRealComplexContinuous.intervalIntegrable _ _)
        (hImagComplexContinuous.intervalIntegrable _ _)
    _ = ((2 * Real.arctan (T / c) : Real) : Complex) := by
      rw [intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      rw [hRealIntegral, odd_fraction_integral_eq_zero_bv441]
      simp

theorem truncatedPerronKernel_one_eq_arctan
    {c T : Real} (hc : 0 < c) :
    truncatedPerronKernel 1 c T =
      (Real.arctan (T / c) / Real.pi : Complex) := by
  rw [truncatedPerronKernel]
  simp [perronKernelIntegrand, VIntegral', VIntegral]
  rw [reciprocal_vertical_integral_eq_arctan_bv441 hc]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_one_sub_perronStepWeight_lt
    {c T : Real} (hc : 0 < c) (hT : 0 < T) :
    norm
        (truncatedPerronKernel 1 c T -
          (perronStepWeight 1 : Complex)) <
      c / (Real.pi * T) := by
  have hRatio : 0 < T / c := div_pos hT hc
  have hInverse : Inv.inv (T / c) = c / T := by
    field_simp
  have hComplement :
      Real.pi / 2 - Real.arctan (T / c) = Real.arctan (c / T) := by
    rw [hInverse.symm]
    exact (Real.arctan_inv_of_pos hRatio).symm
  have hArctanUpper : Real.arctan (T / c) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hSmall : Real.arctan (c / T) < c / T :=
    Real.arctan_lt_self_of_pos (div_pos hc hT)
  have hDifferenceNeg :
      Real.arctan (T / c) / Real.pi - 1 / 2 < 0 := by
    have hScaledUpper :
        Real.arctan (T / c) / Real.pi < (Real.pi / 2) / Real.pi :=
      div_lt_div_of_pos_right hArctanUpper Real.pi_pos
    have hHalf : (Real.pi / 2) / Real.pi = 1 / 2 := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hHalf] at hScaledUpper
    exact sub_neg.mpr hScaledUpper
  rw [truncatedPerronKernel_one_eq_arctan hc, perronStepWeight_one]
  rw [(Complex.ofReal_div _ _).symm, (Complex.ofReal_sub _ _).symm,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_neg hDifferenceNeg]
  rw [show
      Real.arctan (T / c) / Real.pi - 1 / 2 =
        -(Real.arctan (c / T) / Real.pi) by
      rw [hComplement.symm]
      field_simp [ne_of_gt Real.pi_pos]
      ring]
  rw [neg_neg]
  have hPi : 0 < Real.pi := Real.pi_pos
  have hScaled : Real.arctan (c / T) / Real.pi < (c / T) / Real.pi :=
    div_lt_div_of_pos_right hSmall hPi
  calc
    Real.arctan (c / T) / Real.pi < (c / T) / Real.pi := hScaled
    _ = c / (Real.pi * T) := by field_simp

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_sub_stepWeight_lt
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      if y = 1 then c / (Real.pi * T)
      else y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  rcases lt_trichotomy y 1 with hy1 | hyeq | hy1
  next =>
    rw [if_neg (ne_of_lt hy1)]
    exact norm_truncatedPerronKernel_sub_stepWeight_lt_of_lt_one
      hy hy1 hc hT
  next =>
    subst y
    rw [if_pos rfl]
    exact norm_truncatedPerronKernel_one_sub_perronStepWeight_lt hc hT
  next =>
    rw [if_neg (ne_of_gt hy1)]
    exact norm_truncatedPerronKernel_sub_stepWeight_lt_of_one_lt hy1 hc hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_scalarPerronErrorTerm_le_majorant
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    norm (scalarPerronErrorTerm chi x c T n) <=
      scalarPerronErrorMajorantTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronErrorTerm, scalarPerronErrorMajorantTerm,
      scalarPerronSeriesTerm, scalarPerronStepTerm]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    have hPerron := norm_truncatedPerronKernel_sub_stepWeight_lt
      hRatioPos hc hT
    rw [scalarPerronErrorTerm, scalarPerronSeriesTerm,
      scalarPerronStepTerm, if_neg hn, if_neg hn,
      scalarPerronErrorMajorantTerm, if_neg hn]
    have hFactor :
        twistedMangoldtSequence chi n *
            truncatedPerronKernel ((x : Real) / (n : Real)) c T -
          twistedMangoldtSequence chi n *
            (perronStepWeight ((x : Real) / (n : Real)) : Complex) =
        twistedMangoldtSequence chi n *
          (truncatedPerronKernel ((x : Real) / (n : Real)) c T -
            (perronStepWeight ((x : Real) / (n : Real)) : Complex)) := by
      ring
    rw [hFactor, norm_mul]
    exact mul_le_mul_of_nonneg_left hPerron.le (norm_nonneg _)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem summable_norm_scalarPerronErrorTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (fun n : Nat => norm (scalarPerronErrorTerm chi x c T n)) := by
  apply Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun n => norm_scalarPerronErrorTerm_le_majorant chi hx
      (lt_trans zero_lt_one hc) hT n)
    (summable_scalarPerronErrorMajorantTerm chi hx hc hT)

theorem summable_scalarPerronErrorTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronErrorTerm chi x c T) :=
  summable_norm_iff.mp (summable_norm_scalarPerronErrorTerm chi hx hc hT)

theorem summable_scalarPerronSeriesTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronSeriesTerm chi x c T) := by
  have hFunction : scalarPerronSeriesTerm chi x c T = fun n : Nat =>
      scalarPerronErrorTerm chi x c T n + scalarPerronStepTerm chi x n := by
    funext n
    unfold scalarPerronErrorTerm
    ring
  rw [hFunction]
  exact (summable_scalarPerronErrorTerm chi hx hc hT).add
    (summable_scalarPerronStepTerm chi)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_explicitFormulaVerticalIntegral_sub_halfSum_le
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    norm (explicitFormulaVerticalIntegral chi x c T -
      characterChebyshevHalfSum x chi) <=
      tsum (scalarPerronErrorMajorantTerm chi x c T) := by
  have hErrorNorm := summable_norm_scalarPerronErrorTerm chi hx hc hT
  have hMajorant := summable_scalarPerronErrorMajorantTerm chi hx hc hT
  have hSeries := summable_scalarPerronSeriesTerm chi hx hc hT
  have hStep := summable_scalarPerronStepTerm (x := x) chi
  rw [explicitFormulaVerticalIntegral_eq_tsum_scalarPerronSeriesTerm chi hx hc]
  rw [<- tsum_scalarPerronStepTerm_eq_characterChebyshevHalfSum chi hx]
  rw [<- hSeries.tsum_sub hStep]
  change norm (tsum (scalarPerronErrorTerm chi x c T)) <= _
  exact (norm_tsum_le_tsum_norm hErrorNorm).trans
    (hErrorNorm.tsum_le_tsum
      (fun n => norm_scalarPerronErrorTerm_le_majorant chi hx
        (lt_trans zero_lt_one hc) hT n)
      hMajorant)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_explicitFormulaVerticalIntegral_sub_halfSum_le_source
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    norm (explicitFormulaVerticalIntegral chi x c T -
      characterChebyshevHalfSum x chi) <=
      tsum (sourcePerronErrorMajorantTerm x c T) := by
  exact (norm_explicitFormulaVerticalIntegral_sub_halfSum_le chi hx hc hT).trans
    ((summable_scalarPerronErrorMajorantTerm chi hx hc hT).tsum_le_tsum
      (fun n => scalarPerronErrorMajorantTerm_le_source chi hx
        (lt_trans zero_lt_one hc) hT n)
      (summable_sourcePerronErrorMajorantTerm hx hc hT))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Set

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_vonMangoldtLSeriesNormSum_le_div :
    Exists fun C : Real => And (0 < C) (forall c : Real,
      1 < c -> c < 2 ->
        vonMangoldtLSeriesNormSum c <= C / (c - 1)) := by
  have hExist := ShiftZeroBound
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 1 <= C0 := hSpec.1
  have hBound : forall delta : Real, Membership.mem (Ioo 0 1) delta ->
      -(deriv riemannZeta (1 + (delta : Complex)) /
        riemannZeta (1 + (delta : Complex))).re <= 1 / delta + C0 :=
    hSpec.2
  refine Exists.intro (1 + C0) (And.intro (by linarith) ?_)
  intro c hcLower hcUpper
  have hDelta : Membership.mem (Ioo 0 1) (c - 1) := by
    exact And.intro (sub_pos.mpr hcLower) (by linarith)
  have hRaw := hBound (c - 1) hDelta
  have hPoint : (1 : Complex) + ((c - 1 : Real) : Complex) = (c : Complex) := by
    push_cast
    ring
  have hSeriesBound : vonMangoldtLSeriesNormSum c <=
      1 / (c - 1) + C0 := by
    rw [vonMangoldtLSeriesNormSum_eq_neg_logDeriv_re hcLower]
    rw [hPoint] at hRaw
    rw [neg_div, Complex.neg_re]
    exact hRaw
  have hC0Nonneg : 0 <= C0 := le_trans zero_le_one hC0
  have hDenom : Ne (c - 1) 0 := ne_of_gt hDelta.1
  have hMulDiv : C0 / (c - 1) * (c - 1) = C0 := by
    field_simp [hDenom]
  have hC0Div : C0 <= C0 / (c - 1) := by
    nlinarith [hDelta.1, hDelta.2, hC0Nonneg, hMulDiv]
  calc
    vonMangoldtLSeriesNormSum c <= 1 / (c - 1) + C0 := hSeriesBound
    _ <= 1 / (c - 1) + C0 / (c - 1) := add_le_add_right hC0Div _
    _ = (1 + C0) / (c - 1) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_LSeriesTerm_vonMangoldt_antitone
    {c d : Real} (hcd : c <= d) (n : Nat) :
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (d : Complex) n) <=
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) := by
  rw [norm_LSeriesTerm_vonMangoldt_eq,
    norm_LSeriesTerm_vonMangoldt_eq]
  by_cases hn : n = 0
  case pos =>
    subst n
    simp
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hnRealPos : 0 < (n : Real) := by exact_mod_cast hnPos
    have hnOne : (1 : Real) <= (n : Real) := by exact_mod_cast hnPos
    have hPow := Real.rpow_le_rpow_of_exponent_le hnOne hcd
    have hReciprocal : 1 / (n : Real) ^ d <= 1 / (n : Real) ^ c :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnRealPos c) hPow
    calc
      ArithmeticFunction.vonMangoldt n / (n : Real) ^ d =
          ArithmeticFunction.vonMangoldt n * (1 / (n : Real) ^ d) := by ring
      _ <= ArithmeticFunction.vonMangoldt n * (1 / (n : Real) ^ c) :=
        mul_le_mul_of_nonneg_left hReciprocal
          ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n / (n : Real) ^ c := by ring

theorem vonMangoldtLSeriesNormSum_antitone
    {c d : Real} (hc : 1 < c) (hcd : c <= d) :
    vonMangoldtLSeriesNormSum d <= vonMangoldtLSeriesNormSum c := by
  have hd : 1 < d := lt_of_lt_of_le hc hcd
  have hSummableD := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (d : Complex)) (by simpa using hd)
  have hSummableC := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  unfold vonMangoldtLSeriesNormSum
  exact hSummableD.norm.tsum_le_tsum
    (norm_LSeriesTerm_vonMangoldt_antitone hcd) hSummableC.norm

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_vonMangoldtLSeriesNormSum_le_div_le_three :
    Exists fun C : Real => And (0 < C) (forall c : Real,
      1 < c -> c <= 3 ->
        vonMangoldtLSeriesNormSum c <= C / (c - 1)) := by
  have hExist := exists_vonMangoldtLSeriesNormSum_le_div
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  have hNarrow := hSpec.2
  refine Exists.intro (4 * C0) (And.intro (by positivity) ?_)
  intro c hc1 hc3
  have hDenomPos : 0 < c - 1 := sub_pos.mpr hc1
  by_cases hc2 : c < 2
  case pos =>
    have hRaw := hNarrow c hc1 hc2
    calc
      vonMangoldtLSeriesNormSum c <= C0 / (c - 1) := hRaw
      _ <= (4 * C0) / (c - 1) := by
        have hUnitNonneg : 0 <= 1 / (c - 1) := by positivity
        calc
          C0 / (c - 1) = C0 * (1 / (c - 1)) := by ring
          _ <= (4 * C0) * (1 / (c - 1)) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hC0]) hUnitNonneg
          _ = (4 * C0) / (c - 1) := by ring
  case neg =>
    have hcTwo : (2 : Real) <= c := le_of_not_gt hc2
    have hMono := vonMangoldtLSeriesNormSum_antitone
      (c := (3 / 2 : Real)) (d := c) (by norm_num) (by linarith)
    have hAt := hNarrow (3 / 2 : Real) (by norm_num) (by norm_num)
    have hFixed : vonMangoldtLSeriesNormSum c <= 2 * C0 := by
      calc
        vonMangoldtLSeriesNormSum c <=
            vonMangoldtLSeriesNormSum (3 / 2 : Real) := hMono
        _ <= C0 / ((3 / 2 : Real) - 1) := hAt
        _ = 2 * C0 := by ring
    have hDenomUpper : c - 1 <= 2 := by linarith
    have hReciprocal : (1 / 2 : Real) <= 1 / (c - 1) :=
      one_div_le_one_div_of_le hDenomPos hDenomUpper
    calc
      vonMangoldtLSeriesNormSum c <= 2 * C0 := hFixed
      _ = (4 * C0) * (1 / 2 : Real) := by ring
      _ <= (4 * C0) * (1 / (c - 1)) :=
        mul_le_mul_of_nonneg_left hReciprocal (by positivity)
      _ = (4 * C0) / (c - 1) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def endpointPerronBound (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = x then
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T))
  else 0

theorem sourcePerronErrorMajorantTerm_self
    {x : Nat} (hx : 0 < x) (c T : Real) :
    sourcePerronErrorMajorantTerm x c T x =
      ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  have hxNe : Ne (x : Real) 0 := by exact_mod_cast Nat.ne_of_gt hx
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hx),
    if_pos (div_self hxNe)]

theorem endpointPerronBound_nonneg
    (x : Nat) {c T : Real} (hc : 0 <= c) (hT : 0 < T) (n : Nat) :
    0 <= endpointPerronBound x c T n := by
  unfold endpointPerronBound
  split
  case isTrue =>
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (div_nonneg hc (mul_nonneg Real.pi_pos.le hT.le))
  case isFalse =>
    exact le_refl 0

theorem summable_endpointPerronBound (x : Nat) (c T : Real) :
    Summable (endpointPerronBound x c T) := by
  exact (hasSum_ite_eq x
    (ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)))).summable

theorem tsum_endpointPerronBound_eq (x : Nat) (c T : Real) :
    tsum (endpointPerronBound x c T) =
      ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  exact (hasSum_ite_eq x
    (ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)))).tsum_eq

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem half_le_log_two : (1 / 2 : Real) <= Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
  norm_num at h
  exact le_trans (by norm_num : (1 / 2 : Real) <= 2 / 3) h

theorem half_le_abs_log_ratio_of_far
    {x n : Nat} (hx : 0 < x) (hn : 0 < n)
    (hfar : n <= x / 2 \/ 2 * x <= n) :
    (1 / 2 : Real) <= abs (Real.log ((x : Real) / (n : Real))) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  rcases hfar with hLower | hUpper
  case inl =>
    have hTwice : 2 * n <= x := by omega
    have hTwiceReal : (2 : Real) * (n : Real) <= (x : Real) := by
      exact_mod_cast hTwice
    have hRatio : (2 : Real) <= (x : Real) / (n : Real) := by
      nlinarith [hnReal, hDivMul, hTwiceReal]
    have hLog := Real.log_le_log (by norm_num : (0 : Real) < 2) hRatio
    have hLogNonneg : 0 <= Real.log ((x : Real) / (n : Real)) :=
      (Real.log_nonneg (by norm_num : (1 : Real) <= 2)).trans hLog
    rw [abs_of_nonneg hLogNonneg]
    exact half_le_log_two.trans hLog
  case inr =>
    have hTwiceReal : (2 : Real) * (x : Real) <= (n : Real) := by
      exact_mod_cast hUpper
    have hRatio : (x : Real) / (n : Real) <= (1 / 2 : Real) := by
      nlinarith [hnReal, hRatioPos, hDivMul, hTwiceReal]
    have hLog := Real.log_le_log hRatioPos hRatio
    have hHalfLog : Real.log (1 / 2 : Real) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hLogNonpos : Real.log ((x : Real) / (n : Real)) <= 0 := by
      rw [hHalfLog] at hLog
      nlinarith [half_le_log_two]
    rw [abs_of_nonpos hLogNonpos]
    rw [hHalfLog] at hLog
    nlinarith [half_le_log_two]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

theorem lower_distance_sum_eq_harmonic (x : Nat) :
    (Finset.sum (range x) (fun n : Nat =>
      1 / (((x - n : Nat) : Real)))) = (harmonic x : Real) := by
  calc
    Finset.sum (range x) (fun n : Nat =>
        1 / (((x - n : Nat) : Real))) =
      Finset.sum (range x) (fun n : Nat =>
        1 / ((((x - 1 - n) + 1 : Nat) : Real))) := by
      apply sum_congr rfl
      intro n hn
      have hnx : n < x := mem_range.mp hn
      congr 3
      omega
    _ = Finset.sum (range x) (fun k : Nat =>
        1 / (((k + 1 : Nat) : Real))) :=
      sum_range_reflect (fun k : Nat => 1 / (((k + 1 : Nat) : Real))) x
    _ = (harmonic x : Real) := by
      rw [harmonic, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]

theorem upper_distance_sum_eq_harmonic (x : Nat) :
    (Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
      1 / (((n - x : Nat) : Real)))) = (harmonic x : Real) := by
  rw [sum_Ico_eq_sum_range]
  have hLength : 2 * x + 1 - (x + 1) = x := by omega
  rw [hLength]
  calc
    Finset.sum (range x) (fun k : Nat =>
        1 / (((x + 1 + k - x : Nat) : Real))) =
      Finset.sum (range x) (fun k : Nat =>
        1 / (((k + 1 : Nat) : Real))) := by
      apply sum_congr rfl
      intro k hk
      congr 3
      omega
    _ = (harmonic x : Real) := by
      rw [harmonic, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem one_le_log_two_mul {x : Nat} (hx : 2 < x) :
    (1 : Real) <= Real.log (2 * (x : Real)) := by
  have hLogThree := Real.le_log_one_add_of_nonneg
    (x := (2 : Real)) (by norm_num)
  norm_num at hLogThree
  have hThree : (3 : Real) <= 2 * (x : Real) := by
    have hxThree : 3 <= x := hx
    exact_mod_cast (show 3 <= 2 * x by omega)
  exact hLogThree.trans (Real.log_le_log (by norm_num) hThree)

theorem harmonic_le_three_log_two_mul
    {x : Nat} (hx : 0 < x) :
    (harmonic x : Real) <= 3 * Real.log (2 * (x : Real)) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hLogMono : Real.log (x : Real) <= Real.log (2 * (x : Real)) := by
    apply Real.log_le_log hxReal
    nlinarith [hxReal]
  have hTwoLe : (2 : Real) <= 2 * (x : Real) := by exact_mod_cast
    (show 2 <= 2 * x by omega)
  have hHalf : (1 / 2 : Real) <= Real.log (2 * (x : Real)) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hTwoLe)
  have hHarmonic : (harmonic x : Real) <= 1 + Real.log (x : Real) :=
    harmonic_le_one_add_log x
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem endpointPerronBoundValue_le_logSquared
    {x : Nat} (hx : 2 < x) {c T : Real}
    (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) :
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
      3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hxPos
  have hLogOne := one_le_log_two_mul hx
  have hLogNonneg : 0 <= Real.log (2 * (x : Real)) := le_trans zero_le_one hLogOne
  have hLambdaLog : ArithmeticFunction.vonMangoldt x <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hxReal (by nlinarith [hxReal]))
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hDenom : T <= Real.pi * T := by
    nlinarith [hT, hPiOne]
  have hReciprocal : 1 / (Real.pi * T) <= 1 / T :=
    one_div_le_one_div_of_le hT hDenom
  have hFactor : c / (Real.pi * T) <= 3 / T := by
    calc
      c / (Real.pi * T) = c * (1 / (Real.pi * T)) := by ring
      _ <= c * (1 / T) := mul_le_mul_of_nonneg_left hReciprocal hc0
      _ <= 3 * (1 / T) := by
        exact mul_le_mul_of_nonneg_right hc3 (by positivity)
      _ = 3 / T := by ring
  have hFirst : ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
      Real.log (2 * (x : Real)) * (3 / T) := by
    exact mul_le_mul hLambdaLog hFactor (by positivity) hLogNonneg
  have hXL : (1 : Real) <= (x : Real) * Real.log (2 * (x : Real)) := by
    calc
      (1 : Real) = 1 * 1 := by ring
      _ <= (x : Real) * Real.log (2 * (x : Real)) :=
        mul_le_mul hxOne hLogOne zero_le_one hxReal.le
  calc
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
        Real.log (2 * (x : Real)) * (3 / T) := hFirst
    _ = (Real.log (2 * (x : Real)) * (3 / T)) * 1 := by ring
    _ <= (Real.log (2 * (x : Real)) * (3 / T)) *
        ((x : Real) * Real.log (2 * (x : Real))) :=
      mul_le_mul_of_nonneg_left hXL (mul_nonneg hLogNonneg (by positivity))
    _ = 3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset

namespace BombieriVinogradov.SiegelWalfisz

def lowerNearPerronBound (x : Nat) (T : Real) (n : Nat) : Real :=
  if n < x then
    8 * (x : Real) * Real.log (2 * (x : Real)) /
      (T * ((x - n : Nat) : Real))
  else 0

def upperNearPerronBound (x : Nat) (T : Real) (n : Nat) : Real :=
  if And (x < n) (n <= 2 * x) then
    8 * (x : Real) * Real.log (2 * (x : Real)) /
      (T * ((n - x : Nat) : Real))
  else 0

theorem lowerNearPerronBound_nonneg
    {x : Nat} (hx : 0 < x) {T : Real} (hT : 0 < T) (n : Nat) :
    0 <= lowerNearPerronBound x T n := by
  unfold lowerNearPerronBound
  split
  case isTrue hnx =>
    have hDist : 0 < ((x - n : Nat) : Real) := by
      exact_mod_cast Nat.sub_pos_of_lt hnx
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    have hLog : 0 <= Real.log (2 * (x : Real)) := by
      apply Real.log_nonneg
      nlinarith [hxOne]
    positivity
  case isFalse =>
    exact le_refl 0

theorem upperNearPerronBound_nonneg
    {x : Nat} (hx : 0 < x) {T : Real} (hT : 0 < T) (n : Nat) :
    0 <= upperNearPerronBound x T n := by
  unfold upperNearPerronBound
  split
  case isTrue hnear =>
    have hDist : 0 < ((n - x : Nat) : Real) := by
      exact_mod_cast Nat.sub_pos_of_lt hnear.1
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    have hLog : 0 <= Real.log (2 * (x : Real)) := by
      apply Real.log_nonneg
      nlinarith [hxOne]
    positivity
  case isFalse =>
    exact le_refl 0

theorem summable_lowerNearPerronBound (x : Nat) (T : Real) :
    Summable (lowerNearPerronBound x T) := by
  apply summable_of_ne_finset_zero (s := range x)
  intro n hnMem
  have hnx : Not (n < x) := by
    simpa only [mem_range] using hnMem
  simp [lowerNearPerronBound, hnx]

theorem summable_upperNearPerronBound (x : Nat) (T : Real) :
    Summable (upperNearPerronBound x T) := by
  apply summable_of_ne_finset_zero (s := Ico (x + 1) (2 * x + 1))
  intro n hnMem
  by_cases hnear : And (x < n) (n <= 2 * x)
  case pos =>
    exfalso
    apply hnMem
    exact mem_Ico.mpr (And.intro
      (Nat.add_one_le_iff.mpr hnear.1) (Nat.lt_succ_iff.mpr hnear.2))
  case neg =>
    simp [upperNearPerronBound, hnear]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

theorem tsum_lowerNearPerronBound_eq (x : Nat) (T : Real) :
    tsum (lowerNearPerronBound x T) =
      (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
  have hTail : forall n : Nat, Not (Membership.mem (range x) n) ->
      lowerNearPerronBound x T n = 0 := by
    intro n hnMem
    have hnx : Not (n < x) := by
      simpa only [mem_range] using hnMem
    simp [lowerNearPerronBound, hnx]
  rw [tsum_eq_sum hTail]
  calc
    Finset.sum (range x) (lowerNearPerronBound x T) =
        Finset.sum (range x) (fun n : Nat =>
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (1 / (((x - n : Nat) : Real)))) := by
      apply sum_congr rfl
      intro n hnMem
      have hnx : n < x := mem_range.mp hnMem
      rw [lowerNearPerronBound, if_pos hnx]
      ring
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        Finset.sum (range x) (fun n : Nat =>
          1 / (((x - n : Nat) : Real))) := by
      rw [Finset.mul_sum]
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
      rw [lower_distance_sum_eq_harmonic]

theorem tsum_upperNearPerronBound_eq (x : Nat) (T : Real) :
    tsum (upperNearPerronBound x T) =
      (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
  have hTail : forall n : Nat,
      Not (Membership.mem (Ico (x + 1) (2 * x + 1)) n) ->
        upperNearPerronBound x T n = 0 := by
    intro n hnMem
    by_cases hnear : And (x < n) (n <= 2 * x)
    case pos =>
      exfalso
      apply hnMem
      exact mem_Ico.mpr (And.intro
        (Nat.add_one_le_iff.mpr hnear.1) (Nat.lt_succ_iff.mpr hnear.2))
    case neg =>
      simp [upperNearPerronBound, hnear]
  rw [tsum_eq_sum hTail]
  calc
    Finset.sum (Ico (x + 1) (2 * x + 1))
        (upperNearPerronBound x T) =
      Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
        (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (1 / (((n - x : Nat) : Real)))) := by
      apply sum_congr rfl
      intro n hnMem
      have hBounds := mem_Ico.mp hnMem
      have hnear : And (x < n) (n <= 2 * x) := by omega
      rw [upperNearPerronBound, if_pos hnear]
      ring
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
          1 / (((n - x : Nat) : Real))) := by
      rw [Finset.mul_sum]
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
      rw [upper_distance_sum_eq_harmonic]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_le_farBase
    {x n : Nat} (hx : 0 < x) (hn : 0 < n)
    {c T : Real} (hT : 0 < T)
    (hfar : n <= x / 2 \/ 2 * x <= n) :
    sourcePerronErrorMajorantTerm x c T n <=
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
  have hLog := half_le_abs_log_ratio_of_far hx hn hfar
  have hLogNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiTwo : (2 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : 1 <= Real.pi *
      abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      (1 : Real) = 2 * (1 / 2) := by norm_num
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
        exact mul_le_mul hPiTwo hLog (by norm_num) Real.pi_pos.le
  have hDenom : T <= Real.pi * T *
      abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T = T * 1 := by ring
      _ <= T * (Real.pi *
          abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        1 / T :=
    one_div_le_one_div_of_le hT hDenom
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    rw [hRatio, Real.log_one, abs_zero] at hLog
    norm_num at hLog
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right _ _
    _ <= ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c * (1 / T)) := by
      gcongr
    _ = ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
      rw [norm_LSeriesTerm_vonMangoldt_eq,
        Real.div_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg n) c]
      ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_nonneg
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 0 <= c) (hT : 0 < T)
    (n : Nat) :
    0 <= sourcePerronErrorMajorantTerm x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [sourcePerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      rw [sourcePerronErrorMajorantTerm, if_neg hn, if_pos hRatio]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (div_nonneg hc (mul_nonneg Real.pi_pos.le hT.le))
    case neg =>
      rw [sourcePerronErrorMajorantTerm, if_neg hn, if_neg hRatio]
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
          (le_min zero_le_one hReciprocal))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def farSourcePerronErrorTerm
    (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n <= x / 2 \/ 2 * x <= n then
    sourcePerronErrorMajorantTerm x c T n
  else 0

theorem farSourcePerronErrorTerm_nonneg
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 0 <= c) (hT : 0 < T)
    (n : Nat) :
    0 <= farSourcePerronErrorTerm x c T n := by
  unfold farSourcePerronErrorTerm
  split
  case isTrue =>
    exact sourcePerronErrorMajorantTerm_nonneg hx hc hT n
  case isFalse =>
    exact le_refl 0

theorem farSourcePerronErrorTerm_le_base
    {x : Nat} (hx : 0 < x) {c T : Real} (hT : 0 < T) (n : Nat) :
    farSourcePerronErrorTerm x c T n <=
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [farSourcePerronErrorTerm, sourcePerronErrorMajorantTerm,
      LSeries.term_def]
  case neg =>
    by_cases hfar : n <= x / 2 \/ 2 * x <= n
    case pos =>
      rw [farSourcePerronErrorTerm, if_pos hfar]
      exact sourcePerronErrorMajorantTerm_le_farBase hx
        (Nat.pos_of_ne_zero hn) hT hfar
    case neg =>
      rw [farSourcePerronErrorTerm, if_neg hfar]
      positivity

theorem summable_farSourcePerronErrorTerm
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (farSourcePerronErrorTerm x c T) := by
  have hLSeries := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / T)
  exact Summable.of_nonneg_of_le
    (fun n => farSourcePerronErrorTerm_nonneg hx
      (le_trans zero_lt_one.le hc.le) hT n)
    (farSourcePerronErrorTerm_le_base hx hT)
    hBase

theorem tsum_farSourcePerronErrorTerm_le
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    tsum (farSourcePerronErrorTerm x c T) <=
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c := by
  have hLSeries := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / T)
  calc
    tsum (farSourcePerronErrorTerm x c T) <=
        tsum (fun n : Nat =>
          ((x : Real) ^ c / T) *
            norm (LSeries.term
              (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
              (c : Complex) n)) :=
      (summable_farSourcePerronErrorTerm hx hc hT).tsum_le_tsum
        (farSourcePerronErrorTerm_le_base hx hT) hBase
    _ = ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c := by
      rw [tsum_mul_left]
      rfl

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem cast_sub_div_le_abs_log_ratio_of_lt
    {x n : Nat} (hn : 0 < n) (hnx : n < x) :
    ((x - n : Nat) : Real) / (x : Real) <=
      abs (Real.log ((x : Real) / (n : Real))) := by
  have hx : 0 < x := lt_trans hn hnx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (1 : Real) <= (x : Real) / (n : Real) := by
    nlinarith [hnReal, hDivMul, hnxReal]
  have hLogNonneg : 0 <= Real.log ((x : Real) / (n : Real)) :=
    Real.log_nonneg hRatioOne
  have hInverse : (x : Real) / (n : Real) =
      ((n : Real) / (x : Real)) ^ (-1 : Int) := by
    rw [zpow_neg_one]
    field_simp [ne_of_gt hxReal, ne_of_gt hnReal]
  have hLogInverse : Real.log ((x : Real) / (n : Real)) =
      -Real.log ((n : Real) / (x : Real)) := by
    rw [hInverse, zpow_neg_one, Real.log_inv]
  have hBasic := Real.log_le_sub_one_of_pos (div_pos hnReal hxReal)
  have hCastSub : ((x - n : Nat) : Real) = (x : Real) - (n : Real) := by
    rw [Nat.cast_sub hnx.le]
  have hFraction : ((x : Real) - (n : Real)) / (x : Real) =
      1 - (n : Real) / (x : Real) := by
    field_simp [ne_of_gt hxReal]
  rw [abs_of_nonneg hLogNonneg, hLogInverse, hCastSub, hFraction]
  linarith

theorem cast_sub_div_le_abs_log_ratio_of_gt
    {x n : Nat} (hx : 0 < x) (hxn : x < n) :
    ((n - x : Nat) : Real) / (n : Real) <=
      abs (Real.log ((x : Real) / (n : Real))) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hn : 0 < n := lt_trans hx hxn
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (x : Real) / (n : Real) <= 1 := by
    nlinarith [hnReal, hDivMul, hxnReal]
  have hLogNonpos : Real.log ((x : Real) / (n : Real)) <= 0 :=
    Real.log_nonpos hRatioPos.le hRatioOne
  have hBasic := Real.log_le_sub_one_of_pos hRatioPos
  have hCastSub : ((n - x : Nat) : Real) = (n : Real) - (x : Real) := by
    rw [Nat.cast_sub hxn.le]
  have hFraction : ((n : Real) - (x : Real)) / (n : Real) =
      1 - (x : Real) / (n : Real) := by
    field_simp [ne_of_gt hnReal]
  rw [abs_of_nonpos hLogNonpos, hCastSub, hFraction]
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_le_lowerNear
    {x n : Nat} (hn : 0 < n) (hnHalf : x / 2 < n) (hnx : n < x)
    {c T : Real} (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) :
    sourcePerronErrorMajorantTerm x c T n <=
      8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((x - n : Nat) : Real)) := by
  have hx : 0 < x := lt_trans hn hnx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hTwice : x <= 2 * n := by omega
  have hTwiceReal : (x : Real) <= 2 * (n : Real) := by exact_mod_cast hTwice
  have hRatioTwo : (x : Real) / (n : Real) <= 2 := by
    nlinarith [hnReal, hDivMul, hTwiceReal]
  have hPow : ((x : Real) / (n : Real)) ^ c <= 8 := by
    calc
      ((x : Real) / (n : Real)) ^ c <= (2 : Real) ^ c :=
        Real.rpow_le_rpow hRatioPos.le hRatioTwo hc0
      _ <= (2 : Real) ^ (3 : Real) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc3
      _ = 8 := by norm_num
  have hnTwoX : n <= 2 * x := by omega
  have hnTwoXReal : (n : Real) <= 2 * (x : Real) := by exact_mod_cast hnTwoX
  have hLambdaLog : ArithmeticFunction.vonMangoldt n <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hnReal hnTwoXReal)
  have hLogTwoXNonneg : 0 <= Real.log (2 * (x : Real)) := by
    apply Real.log_nonneg
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    nlinarith [hxOne]
  have hDistance := cast_sub_div_le_abs_log_ratio_of_lt hn hnx
  have hAbsNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : ((x - n : Nat) : Real) / (x : Real) <=
      Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      ((x - n : Nat) : Real) / (x : Real) <=
          abs (Real.log ((x : Real) / (n : Real))) := hDistance
      _ = 1 * abs (Real.log ((x : Real) / (n : Real))) := by ring
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) :=
        mul_le_mul_of_nonneg_right hPiOne hAbsNonneg
  have hDenom : T * (((x - n : Nat) : Real) / (x : Real)) <=
      Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T * (((x - n : Nat) : Real) / (x : Real)) <=
          T * (Real.pi * abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hDistPos : 0 < ((x - n : Nat) : Real) := by
    exact_mod_cast Nat.sub_pos_of_lt hnx
  have hBaseDenomPos : 0 <
      T * (((x - n : Nat) : Real) / (x : Real)) := by
    positivity
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        (x : Real) / (T * ((x - n : Nat) : Real)) := by
    calc
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
          1 / (T * (((x - n : Nat) : Real) / (x : Real))) :=
        one_div_le_one_div_of_le hBaseDenomPos hDenom
      _ = (x : Real) / (T * ((x - n : Nat) : Real)) := by
        field_simp [ne_of_gt hxReal, ne_of_gt hT, ne_of_gt hDistPos]
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    have heq := (div_eq_one_iff_eq (ne_of_gt hnReal)).mp hRatio
    nlinarith
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right (1 : Real) _
    _ <= Real.log (2 * (x : Real)) *
        (8 * ((x : Real) / (T * ((x - n : Nat) : Real)))) := by
      exact mul_le_mul hLambdaLog
        (mul_le_mul hPow hReciprocal (by positivity) (by norm_num))
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c) (by positivity))
        hLogTwoXNonneg
    _ = 8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((x - n : Nat) : Real)) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_le_upperNear
    {x n : Nat} (hx : 0 < x) (hxn : x < n) (hnTwice : n <= 2 * x)
    {c T : Real} (hc0 : 0 <= c) (hT : 0 < T) :
    sourcePerronErrorMajorantTerm x c T n <=
      8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((n - x : Nat) : Real)) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hn : 0 < n := lt_trans hx hxn
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hnTwiceReal : (n : Real) <= 2 * (x : Real) := by exact_mod_cast hnTwice
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (x : Real) / (n : Real) <= 1 := by
    nlinarith [hnReal, hDivMul, hxnReal]
  have hPow : ((x : Real) / (n : Real)) ^ c <= 1 := by
    simpa using Real.rpow_le_rpow hRatioPos.le hRatioOne hc0
  have hLambdaLog : ArithmeticFunction.vonMangoldt n <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hnReal hnTwiceReal)
  have hLogTwoXNonneg : 0 <= Real.log (2 * (x : Real)) := by
    apply Real.log_nonneg
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    nlinarith [hxOne]
  have hDistance := cast_sub_div_le_abs_log_ratio_of_gt hx hxn
  have hAbsNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : ((n - x : Nat) : Real) / (n : Real) <=
      Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      ((n - x : Nat) : Real) / (n : Real) <=
          abs (Real.log ((x : Real) / (n : Real))) := hDistance
      _ = 1 * abs (Real.log ((x : Real) / (n : Real))) := by ring
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) :=
        mul_le_mul_of_nonneg_right hPiOne hAbsNonneg
  have hDenom : T * (((n - x : Nat) : Real) / (n : Real)) <=
      Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T * (((n - x : Nat) : Real) / (n : Real)) <=
          T * (Real.pi * abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hDistPos : 0 < ((n - x : Nat) : Real) := by
    exact_mod_cast Nat.sub_pos_of_lt hxn
  have hBaseDenomPos : 0 <
      T * (((n - x : Nat) : Real) / (n : Real)) := by
    positivity
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        (n : Real) / (T * ((n - x : Nat) : Real)) := by
    calc
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
          1 / (T * (((n - x : Nat) : Real) / (n : Real))) :=
        one_div_le_one_div_of_le hBaseDenomPos hDenom
      _ = (n : Real) / (T * ((n - x : Nat) : Real)) := by
        field_simp [ne_of_gt hnReal, ne_of_gt hT, ne_of_gt hDistPos]
  have hScaled : (n : Real) / (T * ((n - x : Nat) : Real)) <=
      8 * ((x : Real) / (T * ((n - x : Nat) : Real))) := by
    have hnEight : (n : Real) <= 8 * (x : Real) := by
      nlinarith [hnTwiceReal]
    have hUnitNonneg : 0 <= 1 / (T * ((n - x : Nat) : Real)) := by
      positivity
    calc
      (n : Real) / (T * ((n - x : Nat) : Real)) =
          (n : Real) * (1 / (T * ((n - x : Nat) : Real))) := by ring
      _ <= (8 * (x : Real)) *
          (1 / (T * ((n - x : Nat) : Real))) :=
        mul_le_mul_of_nonneg_right hnEight hUnitNonneg
      _ = 8 * ((x : Real) / (T * ((n - x : Nat) : Real))) := by ring
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    have heq := (div_eq_one_iff_eq (ne_of_gt hnReal)).mp hRatio
    nlinarith
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right (1 : Real) _
    _ <= Real.log (2 * (x : Real)) *
        (1 * ((n : Real) / (T * ((n - x : Nat) : Real)))) := by
      exact mul_le_mul hLambdaLog
        (mul_le_mul hPow hReciprocal (by positivity) (by norm_num))
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c) (by positivity))
        hLogTwoXNonneg
    _ <= Real.log (2 * (x : Real)) *
        (8 * ((x : Real) / (T * ((n - x : Nat) : Real)))) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_left hScaled hLogTwoXNonneg
    _ = 8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((n - x : Nat) : Real)) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_le_decomposition
    {x : Nat} (hx : 0 < x) {c T : Real}
    (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) (n : Nat) :
    sourcePerronErrorMajorantTerm x c T n <=
      farSourcePerronErrorTerm x c T n +
        lowerNearPerronBound x T n +
        endpointPerronBound x c T n +
        upperNearPerronBound x T n := by
  by_cases hfar : n <= x / 2 \/ 2 * x <= n
  case pos =>
    rw [farSourcePerronErrorTerm, if_pos hfar]
    have hLower := lowerNearPerronBound_nonneg hx hT n
    have hEndpoint := endpointPerronBound_nonneg x hc0 hT n
    have hUpper := upperNearPerronBound_nonneg hx hT n
    linarith
  case neg =>
    rw [farSourcePerronErrorTerm, if_neg hfar]
    by_cases hnZero : n = 0
    case pos =>
      subst n
      have hxNe : Ne 0 x := Ne.symm (Nat.ne_of_gt hx)
      have hLower := lowerNearPerronBound_nonneg hx hT 0
      simpa [sourcePerronErrorMajorantTerm, endpointPerronBound,
        upperNearPerronBound, hxNe] using hLower
    case neg =>
      have hn : 0 < n := Nat.pos_of_ne_zero hnZero
      rcases lt_trichotomy n x with hnx | hnx | hxn
      case inl =>
        have hnHalf : x / 2 < n := by
          by_contra hnot
          exact hfar (Or.inl (Nat.le_of_not_gt hnot))
        have hBound := sourcePerronErrorMajorantTerm_le_lowerNear
          hn hnHalf hnx hc0 hc3 hT
        have hne : Ne n x := Nat.ne_of_lt hnx
        have hnotUpper : Not (And (x < n) (n <= 2 * x)) := by
          intro h
          exact (Nat.not_lt_of_ge hnx.le) h.1
        rw [lowerNearPerronBound, if_pos hnx,
          endpointPerronBound, if_neg hne,
          upperNearPerronBound, if_neg hnotUpper]
        simpa only [zero_add, add_zero] using hBound
      case inr.inl =>
        subst n
        have hnotLower : Not (x < x) := Nat.lt_irrefl x
        have hnotUpper : Not (And (x < x) (x <= 2 * x)) := by
          intro h
          exact hnotLower h.1
        rw [lowerNearPerronBound, if_neg hnotLower,
          endpointPerronBound, if_pos rfl,
          upperNearPerronBound, if_neg hnotUpper]
        simpa only [zero_add, add_zero] using
          le_of_eq (sourcePerronErrorMajorantTerm_self hx c T)
      case inr.inr =>
        have hnTwice : n <= 2 * x := by
          by_contra hnot
          exact hfar (Or.inr (Nat.le_of_not_ge hnot))
        have hBound := sourcePerronErrorMajorantTerm_le_upperNear
          hx hxn hnTwice hc0 hT
        have hnotLower : Not (n < x) := Nat.not_lt_of_ge hxn.le
        have hne : Ne n x := Ne.symm (Nat.ne_of_lt hxn)
        have hnear : And (x < n) (n <= 2 * x) := And.intro hxn hnTwice
        rw [lowerNearPerronBound, if_neg hnotLower,
          endpointPerronBound, if_neg hne,
          upperNearPerronBound, if_pos hnear]
        simpa only [zero_add, add_zero] using hBound

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem tsum_sourcePerronErrorMajorantTerm_le_ranges
    {x : Nat} (hx : 0 < x) {c T : Real}
    (hc1 : 1 < c) (hc3 : c <= 3) (hT : 0 < T) :
    tsum (sourcePerronErrorMajorantTerm x c T) <=
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) +
        ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  have hSource := summable_sourcePerronErrorMajorantTerm hx hc1 hT
  have hFar := summable_farSourcePerronErrorTerm hx hc1 hT
  have hLower := summable_lowerNearPerronBound x T
  have hEndpoint := summable_endpointPerronBound x c T
  have hUpper := summable_upperNearPerronBound x T
  have hAll := ((hFar.add hLower).add hEndpoint).add hUpper
  have hDecomposition :
      tsum (sourcePerronErrorMajorantTerm x c T) <=
        tsum (farSourcePerronErrorTerm x c T) +
          tsum (lowerNearPerronBound x T) +
          tsum (endpointPerronBound x c T) +
          tsum (upperNearPerronBound x T) := by
    calc
      tsum (sourcePerronErrorMajorantTerm x c T) <=
          tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n +
              endpointPerronBound x c T n +
              upperNearPerronBound x T n) :=
        hSource.tsum_le_tsum
          (sourcePerronErrorMajorantTerm_le_decomposition hx
            (le_trans zero_lt_one.le hc1.le) hc3 hT) hAll
      _ = tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n +
              endpointPerronBound x c T n) +
            tsum (upperNearPerronBound x T) :=
        ((hFar.add hLower).add hEndpoint).tsum_add hUpper
      _ = (tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n) +
            tsum (endpointPerronBound x c T)) +
            tsum (upperNearPerronBound x T) := by
        rw [(hFar.add hLower).tsum_add hEndpoint]
      _ = ((tsum (farSourcePerronErrorTerm x c T) +
            tsum (lowerNearPerronBound x T)) +
            tsum (endpointPerronBound x c T)) +
            tsum (upperNearPerronBound x T) := by
        rw [hFar.tsum_add hLower]
  rw [tsum_lowerNearPerronBound_eq,
    tsum_endpointPerronBound_eq, tsum_upperNearPerronBound_eq] at hDecomposition
  calc
    tsum (sourcePerronErrorMajorantTerm x c T) <=
        tsum (farSourcePerronErrorTerm x c T) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) +
          ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) := hDecomposition
    _ <= ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) +
          ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) := by
      gcongr
      exact tsum_farSourcePerronErrorTerm_le hx hc1 hT
    _ = ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) +
        ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_tsum_sourcePerronErrorMajorantTerm_le_scale :
    Exists fun C : Real => And (0 < C) (forall x : Nat, 2 < x ->
      forall c T : Real, 1 < c -> c <= 3 -> 0 < T ->
        tsum (sourcePerronErrorMajorantTerm x c T) <=
          C * (((x : Real) ^ c / (T * (c - 1))) +
            ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T))) := by
  have hExist := exists_vonMangoldtLSeriesNormSum_le_div_le_three
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  have hSeries := hSpec.2
  refine Exists.intro (C0 + 51) (And.intro (by linarith) ?_)
  intro x hx c T hc1 hc3 hT
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hLogOne := one_le_log_two_mul hx
  have hLogNonneg : 0 <= Real.log (2 * (x : Real)) :=
    le_trans zero_le_one hLogOne
  have hRange := tsum_sourcePerronErrorMajorantTerm_le_ranges
    hxPos hc1 hc3 hT
  have hSeriesAt := hSeries c hc1 hc3
  have hcDenom : Ne (c - 1) 0 := ne_of_gt (sub_pos.mpr hc1)
  have hFar : ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c <=
      C0 * ((x : Real) ^ c / (T * (c - 1))) := by
    calc
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c <=
          ((x : Real) ^ c / T) * (C0 / (c - 1)) :=
        mul_le_mul_of_nonneg_left hSeriesAt (by positivity)
      _ = C0 * ((x : Real) ^ c / (T * (c - 1))) := by
        field_simp [ne_of_gt hT, hcDenom]
  have hHarmonic := harmonic_le_three_log_two_mul hxPos
  have hNear :
      2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real)) <=
      48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    calc
      2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) <=
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (3 * Real.log (2 * (x : Real)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hHarmonic (by positivity)) (by norm_num)
      _ = 48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
        ring
  have hEndpoint := endpointPerronBoundValue_le_logSquared hx
    (le_trans zero_lt_one.le hc1.le) hc3 hT
  have hCombined : tsum (sourcePerronErrorMajorantTerm x c T) <=
      C0 * ((x : Real) ^ c / (T * (c - 1))) +
        51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    calc
      tsum (sourcePerronErrorMajorantTerm x c T) <=
          ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
            2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
              (harmonic x : Real)) +
            ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := hRange
      _ <= C0 * ((x : Real) ^ c / (T * (c - 1))) +
            48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) +
            3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
        gcongr
      _ = C0 * ((x : Real) ^ c / (T * (c - 1))) +
          51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring
  have hFirstNonneg : 0 <= (x : Real) ^ c / (T * (c - 1)) := by
    positivity
  have hSecondNonneg :
      0 <= (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
    positivity
  calc
    tsum (sourcePerronErrorMajorantTerm x c T) <=
        C0 * ((x : Real) ^ c / (T * (c - 1))) +
          51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := hCombined
    _ <= (C0 + 51) * (((x : Real) ^ c / (T * (c - 1))) +
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := by
      nlinarith [mul_nonneg hC0.le hSecondNonneg,
        mul_nonneg (by norm_num : (0 : Real) <= 51) hFirstNonneg]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_scale :
    Exists fun C : Real => And (0 < C) (forall N : Nat, forall [NeZero N],
      forall chi : DirichletCharacter Complex N, forall x : Nat, 2 < x ->
      forall c T : Real, 1 < c -> c <= 3 -> 0 < T ->
        norm (explicitFormulaVerticalIntegral chi x c T -
          characterChebyshevHalfSum x chi) <=
          C * (((x : Real) ^ c / (T * (c - 1))) +
            ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T))) := by
  have hExist := exists_tsum_sourcePerronErrorMajorantTerm_le_scale
  let C : Real := hExist.choose
  have hSpec := hExist.choose_spec
  refine Exists.intro C (And.intro hSpec.1 ?_)
  intro N hNe chi x hx c T hc1 hc3 hT
  exact (norm_explicitFormulaVerticalIntegral_sub_halfSum_le_source chi
    (lt_trans zero_lt_two hx) hc1 hT).trans
      (hSpec.2 x hx c T hc1 hc3 hT)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem optimizedPerronScale_le
    {x : Nat} (hx : 2 < x) {T : Real} (hT : 0 < T) :
    ((x : Real) ^ optimizedPerronLine x /
        (T * (optimizedPerronLine x - 1))) +
      ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) <=
    4 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hLogOne := one_le_log_natCast hx
  have hLogPos : 0 < Real.log (x : Real) := lt_of_lt_of_le zero_lt_one hLogOne
  have hLogTwoOne := one_le_log_two_mul hx
  have hLogTwoNonneg : 0 <= Real.log (2 * (x : Real)) :=
    le_trans zero_le_one hLogTwoOne
  have hLogMono : Real.log (x : Real) <=
      Real.log (2 * (x : Real)) := by
    apply Real.log_le_log hxReal
    nlinarith [hxReal]
  have hLogSquare : Real.log (x : Real) <=
      Real.log (2 * (x : Real)) ^ 2 := by
    calc
      Real.log (x : Real) <= Real.log (2 * (x : Real)) := hLogMono
      _ = Real.log (2 * (x : Real)) * 1 := by ring
      _ <= Real.log (2 * (x : Real)) *
          Real.log (2 * (x : Real)) :=
        mul_le_mul_of_nonneg_left hLogTwoOne hLogTwoNonneg
      _ = Real.log (2 * (x : Real)) ^ 2 := by ring
  have hPower := rpow_optimizedPerronLine_eq hx
  have hLineSub : optimizedPerronLine x - 1 =
      1 / Real.log (x : Real) := by
    unfold optimizedPerronLine
    ring
  have hFirstEq :
      (x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1)) =
        (x : Real) * Real.exp 1 * Real.log (x : Real) / T := by
    rw [hPower, hLineSub]
    field_simp [ne_of_gt hLogPos, ne_of_gt hT]
  have hExp : Real.exp 1 <= 3 := Real.exp_one_lt_three.le
  have hFirst :
      (x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1)) <=
        3 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    rw [hFirstEq]
    have hXTNonneg : 0 <= (x : Real) / T := by positivity
    calc
      (x : Real) * Real.exp 1 * Real.log (x : Real) / T =
          ((x : Real) / T) * (Real.exp 1 * Real.log (x : Real)) := by ring
      _ <= ((x : Real) / T) *
          (3 * Real.log (2 * (x : Real)) ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hExp hLogSquare hLogPos.le (by norm_num)) hXTNonneg
      _ = 3 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized :
    Exists fun C : Real => And (0 < C) (forall N : Nat, forall [NeZero N],
      forall chi : DirichletCharacter Complex N, forall x : Nat, 2 < x ->
      forall T : Real, 0 < T ->
        norm (explicitFormulaVerticalIntegral chi x (optimizedPerronLine x) T -
          characterChebyshevHalfSum x chi) <=
          C * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := by
  have hExist := exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_scale
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  refine Exists.intro (4 * C0) (And.intro (by positivity) ?_)
  intro N hNe chi x hx T hT
  have hLineLower := optimizedPerronLine_gt_one hx
  have hLineUpper : optimizedPerronLine x <= 3 :=
    (optimizedPerronLine_le_two hx).trans (by norm_num)
  have hGeneral := hSpec.2 N chi x hx (optimizedPerronLine x) T
    hLineLower hLineUpper hT
  have hScale := optimizedPerronScale_le hx hT
  calc
    norm (explicitFormulaVerticalIntegral chi x (optimizedPerronLine x) T -
        characterChebyshevHalfSum x chi) <=
      C0 * (((x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1))) +
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := hGeneral
    _ <= C0 *
        (4 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) :=
      mul_le_mul_of_nonneg_left hScale hC0.le
    _ = (4 * C0) *
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end


section

open Complex Filter LSeries Metric Set Topology
namespace BVHeight
noncomputable section
variable (t : ℝ)
lemma hre {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at hs
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma hnorm {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := norm_sub_norm_le s (2+I*t)
  have h' := norm_add_le (2:ℂ) (I*t)
  simp [Real.norm_eq_abs] at h'
  linarith

noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]

theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)

theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 4 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := hmv
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring

noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant t N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le t hxone hxy
          (le_of_lt (hre t hs))
          (hnorm t hs)
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by positivity)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring

noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s

theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant t N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact hshift.mul_left ((4+|t|) * (N : ℝ) ^ 2)

theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable t N)
    (fun k ↦ characterLBlock_differentiableOn t χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le t χ hχ k hs)

theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s ∧ Summable (fun k => characterLBlock χ k s) := by
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl

  · classical
    have aux (S : Finset (ZMod N)) : Summable (fun k : ℕ => ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.sum_insert hj] using (hsub j).add ih
    exact aux _

theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (characterLBlockSeries_differentiableOn t χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [hV] with z hz
    exact (LFunction_eq_characterLBlockSeries_of_one_lt_re χ (by rintro rfl; exact hχ (Subsingleton.elim _ _)) hz).1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected h2 heq hs


end
end BVHeight
end

section

open Complex Set Filter DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
namespace BVRect
lemma shift {n q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : 2 < n) (hχ : χ ≠ 1)
    {a b T M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) (hM : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖explicitFormulaVerticalIntegral χ n b T‖ ≤
    2*T*(M*(n:ℝ)^a/a) + 2*(b-a)*(M*(n:ℝ)^b/T) := by
  let f := explicitFormulaIntegrand χ n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ht : -T ≤ T := by linarith
  have hd := differentiable_LFunction hχ
  have E : RectangleIntegral f (a + (-T:ℝ)*I) (b + T*I) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) _ (Subset.rfl)
    intro s hs
    have hs' : s.re ∈ Icc a b ∧ s.im ∈ Icc (-T) T := by
      simp [Rectangle,uIcc_of_le,hab,ht] at hs
      exact hs
    have nz := (H s hs'.1.1 hs'.1.2 (abs_le.mpr hs'.2)).1
    have sz : s ≠ 0 := fun e => by simp [e] at hs'; linarith [hs'.1.1]
    apply ((hd.deriv.differentiableAt.div (hd s) nz).differentiableWithinAt.mul _)
    apply DifferentiableWithinAt.neg
    change DifferentiableWithinAt ℂ (perronKernelIntegrand (n:ℝ)) _ s
    exact (holomorphicOn_perronKernelIntegrand (show 0 < (n:ℝ) by positivity) s
      (ha.trans_le hs'.1.1)).mono (by intro z hz; simp [Rectangle,uIcc_of_le,hab,ht] at hz; exact ha.trans_le hz.1.1)
  simp [RectangleIntegral] at E
  have e : VIntegral f b (-T) T = VIntegral f a (-T) T + HIntegral f a b T - HIntegral f a b (-T) := by linear_combination E
  have normF (s : ℂ) (h1 : a ≤ s.re) (h2 : s.re ≤ b) (h3 : |s.im| ≤ T) :
      ‖f s‖ ≤ M*(n:ℝ)^s.re/‖s‖ := by
    simp only [f, explicitFormulaIntegrand,logDeriv_apply,norm_mul,norm_neg,norm_div,
      Complex.norm_natCast_cpow_of_re_ne_zero n (ne_of_gt (ha.trans_le h1)),mul_div_assoc]
    gcongr
    simpa only [norm_div] using (H s h1 h2 h3).2
  have hor (t : ℝ) (ht' : |t| = T) : ‖HIntegral f a b t‖ ≤ (M*(n:ℝ)^b/T)*(b-a) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const _).trans_eq
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    · intro u hu
      rw [uIoc_of_le hab] at hu
      let z : ℂ := u+t*I
      have zr : z.re = u := by simp [z]
      have zi : z.im = t := by simp [z]
      have hz := normF z (zr ▸ hu.1.le) (zr ▸ hu.2) (by rw [zi,ht'])
      have hden : T ≤ ‖z‖ := by simpa [zi,ht'] using abs_im_le_norm z
      apply hz.trans
      rw [zr]; gcongr; exact hu.2
  have ver : ‖VIntegral f a (-T) T‖ ≤ (M*(n:ℝ)^a/a)*(T- -T) := by
    rw [VIntegral,norm_smul,norm_I,one_mul]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const _).trans_eq
    · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    · intro t ht'
      rw [uIoc_of_le ht] at ht'
      let z : ℂ := a+t*I
      have zr : z.re = a := by simp [z]
      have hz := normF z zr.ge (zr.trans_le hab) (by simpa [z] using abs_le.mpr ⟨ht'.1.le,ht'.2⟩)
      exact hz.trans (by rw [zr]; gcongr; simpa [zr] using re_le_norm z)
  change ‖(1/(2*Real.pi*I):ℂ) • VIntegral f b (-T) T‖ ≤ _
  have hpi : ‖(1/(2*Real.pi*I):ℂ)‖ ≤ 1 := by
    simp [abs_of_pos Real.pi_pos]; apply mul_le_one₀ _ (by positivity) (by norm_num); exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [norm_smul,e]
  apply (mul_le_of_le_one_left (norm_nonneg _) hpi).trans
  calc
    _ ≤ (‖VIntegral f a (-T) T‖ + ‖HIntegral f a b T‖) + ‖HIntegral f a b (-T)‖ :=
      (norm_sub_le ..).trans (by gcongr; exact norm_add_le ..)
    _ ≤ _ := by linarith [ver,hor T (abs_of_pos hT),hor (-T) (by simp [abs_of_pos hT])]
end BVRect

end

section
open Filter Complex DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
namespace BVRect
open Finset in
lemma endpoint {n q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : 1 ≤ n) :
  ‖∑ k ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*χ k‖ ≤
  ‖characterChebyshevHalfSum n χ‖ + Real.log n := by
  classical
  let f := twistedMangoldtSequence χ
  have e : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by ext k; simp; omega
  have eq : ∑ k ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*χ k = characterChebyshevHalfSum n χ + (1/2:ℂ)*f n := by
    rw [e,sum_insert (by simp),characterChebyshevHalfSum]; simp only [f,twistedMangoldtSequence]; simp_rw [mul_comm (ArithmeticFunction.vonMangoldt _:ℂ)]; ring_nf; rfl
  rw [eq]; apply (norm_add_le ..).trans; gcongr
  rw [norm_mul]; apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
  exact (norm_twistedMangoldtSequence_le_vonMangoldt χ n).trans ArithmeticFunction.vonMangoldt_le_log

end BVRect
end


-- ## From RHDirect/ElementaryEquiv.lean
noncomputable section

open Complex DirichletCharacter Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect

theorem LSeries_vonMangoldt_eq_neg_deriv_zeta_div {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

theorem LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs, deriv_LFunction_eq_deriv_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs

def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n

theorem chebyshevPsi_nonneg (x : ℝ) : 0 ≤ chebyshevPsi x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

end RHDirect

end


-- ## From RHDirect/Stage3RealAnalyticLandau.lean
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage3RealAnalyticLandau

theorem dirSeriesSummable_iff_real {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ n, 0 ≤ a n) (s : ℂ) :
    LSeriesSummable (fun n => (a n : ℂ)) s ↔ Summable (fun n : ℕ => a n * (n : ℝ) ^ (-s.re)) := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine summable_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero, ha0]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_of_nonneg (ha n),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Real.rpow_neg hpos.le,
      div_eq_mul_inv]

def stepSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem stepSum_const_on_Ico (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, Nat.floor_natCast]

theorem measurable_stepSum (a : ℕ → ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ Nat.floor := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor

private lemma intervalIntegral_stepSum_unit (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
    rw [stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]

private lemma intervalIntegrable_stepSum_mul_unit (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
  exact (congrArg (· * φ' t) (stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm

theorem abel_summation_general (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  
  have hint_nat : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x →
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have hint_step := intervalIntegrable_stepSum_mul_unit a m (hc.mono hsub_u)
      have hval_step := intervalIntegral_stepSum_unit a m (fun t ht => hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_step]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep_succ : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [Nat.floor_natCast, Nat.floor_natCast, hIcc, Finset.sum_insert hnot]
        ring
      rw [hIcc, Finset.sum_insert hnot, heq_m, hstep_succ]
      ring
  obtain ⟨hint_N, heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le
  
  have hsub_tail : Set.uIcc (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hfl_le]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1, ht.2⟩
  have htail_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x →
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hfl_le, Set.mem_Ioc] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [stepSum_const_on_Ico a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae htail_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail, hval_tail, heq_N,
    hstep_x]
  ring

theorem abel_summation_dirichlet (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)))
        (cexp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t := by
      exact (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp : cexp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-s - 1))) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
  have hab := abel_summation_general a hx hd hc
  have hcast : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint]
  ring

theorem integrableOn_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

theorem hasDerivAt_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z - 1))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s - 1)))).aestronglyMeasurable
  have hint := integrableOn_mellin_of_rpow_bound hE hbd hs
  have hdom_int : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_z : (-z - 1).re = -z.re - 1 := by simp
    rw [hre_z]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hcomb : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul hlog hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((Real.log t : ℂ) * (-w - 1)) := by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (-w - 1)) (-(Real.log t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    ring

theorem analyticOnNhd_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1 + s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have hopen : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  have hd := hasDerivAt_mellin_of_rpow_bound hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt

theorem LSeries_eq_mul_mellin_stepSum {a : ℕ → ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by
  
  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
  
  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← Real.rpow_add hN0]; congr 2; ring
  
  have hint := integrableOn_mellin_of_rpow_bound (measurable_stepSum a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := abel_summation_dirichlet a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS

theorem LSeries_sub_pole_eq_mellin_error {a : ℕ → ℂ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t) {s : ℂ} (hs : 1 < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s - 1 / (s - 1) =
      1 + s * ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ha_pow : (-s).re < -1 := by simp; linarith
  have hlin_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_cpow_of_lt ha_pow zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
  have hlin_val : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := fun t ht => by
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_of_lt ha_pow zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    have h1s : -s + 1 = -(s - 1) := by ring
    rw [h1s]; field_simp
  have hstep_int : IntegrableOn (fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    integrableOn_mellin_of_rpow_bound (measurable_stepSum a)
      (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs
  have hL := LSeries_eq_mul_mellin_stepSum
    (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs hsum
  have hsub_eq : ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    have hpt : (fun t : ℝ => (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1)) =
        fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1) - (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      funext t; ring
    rw [hpt, integral_sub hstep_int hlin_int, hlin_val]
  rw [hL, hsub_eq]
  field_simp
  ring

theorem chebyshevPsi_eq_mathlib_psi (x : ℝ) :
    chebyshevPsi x = Chebyshev.psi x := by
  unfold chebyshevPsi Chebyshev.psi
  have hset : Finset.range (⌊x⌋₊ + 1) = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ioc 0 ⌊x⌋₊)]
  simp

theorem chebyshevPsi_le_six_mul {t : ℝ} (ht : 1 ≤ t) :
    chebyshevPsi t ≤ 6 * t := by
  rw [chebyshevPsi_eq_mathlib_psi]
  have h := Chebyshev.psi_le ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hl4 : Real.log 4 ≤ 1.4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    have h1 := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h1
    linarith
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have h2 : 2 * Real.sqrt t * Real.log t ≤ 4 * t := by
    calc 2 * Real.sqrt t * Real.log t
        ≤ 2 * Real.sqrt t * (2 * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * (Real.sqrt t * Real.sqrt t) := by ring
      _ = 4 * t := by rw [hsq]
  nlinarith

end RHDirect.Stage3RealAnalyticLandau

end

-- ## From RHDirect/Stage3ZeroFreeRegion.lean
noncomputable section

open Complex DirichletCharacter Finset RHDirect

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage3ZeroFreeRegion

def negLogDerivZeta (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

def negLogDerivL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

theorem three_four_one_complex_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h1
    linarith
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  rw [hsq]
  nlinarith [sq_nonneg (1 + z.re)]

theorem negLogDerivZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    negLogDerivZeta s = LSeries (fun n => (Λ n : ℂ)) s :=
  (RHDirect.LSeries_vonMangoldt_eq_neg_deriv_zeta_div hs).symm

theorem negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    negLogDerivL χ s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
  (RHDirect.LSeries_twist_vonMangoldt_eq_neg_deriv_LFunction_div χ hs).symm

private lemma LSeries_term_add_I_mul (f : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => f m * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
    ring

theorem three_four_one_negLogDerivL_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
      4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
      negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ)) =
    LSeries (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs0,
      negLogDerivL_eq_LSeries χ hs1,
      negLogDerivL_eq_LSeries (χ ^ 2) hs2]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  have hsum2 : LSeriesSummable (fun n => (χ ^ 2) n * (Λ n : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n :=
    fun n => LSeries_term_add_I_mul _ σ t n
  have hterm2 : ∀ n, LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsum1' : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum1.congr hterm1
  have hsum2' : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum2.congr hterm2
  unfold LSeries
  rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1'.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1'.mul_left 4)).tsum_add hsum2']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring

private lemma real_tsum_nonneg_of_complex {f : ℕ → ℂ} (hf : Summable f)
    (hre : ∀ n, 0 ≤ (f n).re) : 0 ≤ (∑' n, f n).re := by
  have hsum_re : Summable (fun n => (f n).re) := Complex.reCLM.summable hf
  have heq : (∑' n, f n).re = ∑' n, (f n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hf
  rw [heq]
  exact tsum_nonneg hre

private lemma norm_cpow_neg_I_mul_nat {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-(I * (t : ℂ))).re = 0 := by simp
  rw [hre, Real.rpow_zero]

theorem three_four_one_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hre_comb :
      3 * (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ) +
          4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
          negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
    simp
  rw [hre_comb, three_four_one_negLogDerivL_eq_LSeries χ hσ t]
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr (fun n => LSeries_term_add_I_mul _ σ t n)
  have hsum2 : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) := by
    refine ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).congr fun n => ?_
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact LSeries_term_add_I_mul _ σ (2 * t) n
  have hsumm : Summable (LSeries.term (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ)) := by
    refine (((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  refine real_tsum_nonneg_of_complex hsumm fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.ofReal_inv]
    have hcoeff :
        ((Λ n : ℂ) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
          ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)).re =
        (Λ n * ((n : ℝ) ^ σ)⁻¹) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      have hreorder :
          (Λ n : ℂ) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
            ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) =
          (((Λ n * ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [hreorder, Complex.re_ofReal_mul]
    rw [hcoeff]
    refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hnR.le σ))) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · set z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_sq : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        have hpow2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
          rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
          congr 1; ring
        rw [sq, MulChar.mul_apply, hpow2]
        dsimp only [z]
        ring
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hu
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [norm_mul, norm_cpow_neg_I_mul_nat hn t, mul_one]
        exact χ.norm_le_one _
      have hre_z :
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re =
          3 + 4 * z.re + (z ^ 2).re := by
        rw [h1, hz_sq]
        have h4 : 4 * χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ))) = 4 * z := by
          dsimp only [z]; ring
        rw [h4]
        simp
      rw [hre_z]
      exact three_four_one_complex_nonneg hz_norm
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp

theorem negLogDerivL_one_re_le_negLogDerivZeta_re {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    (negLogDerivL (1 : DirichletCharacter ℂ q) (σ : ℂ)).re ≤ (negLogDerivZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [negLogDerivL_eq_LSeries (1 : DirichletCharacter ℂ q) hs, negLogDerivZeta_eq_LSeries hs]
  have hsum1 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs
  have hsumZ : LSeriesSummable (fun n => (Λ n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hdiff : 0 ≤ (LSeries (fun n => (Λ n : ℂ)) (σ : ℂ) -
      LSeries (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ)).re := by
    unfold LSeries
    rw [← Summable.tsum_sub hsumZ hsum1]
    refine real_tsum_nonneg_of_complex (Summable.sub hsumZ hsum1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn.ne', ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
      rw [hcpow]
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu, one_mul, sub_self, Complex.zero_re]
      · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, sub_zero, ← Complex.ofReal_div,
          Complex.ofReal_re]
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)
  simpa [Complex.sub_re] using hdiff

theorem three_four_one_zeta_negLogDerivL_re_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivL (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h1 := three_four_one_negLogDerivL_re_nonneg χ hσ t
  have h2 := negLogDerivL_one_re_le_negLogDerivZeta_re (q := q) hσ
  linarith

end RHDirect.Stage3ZeroFreeRegion

end


-- ## From RHDirect/Stage5ZetaZeroFree.lean
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage5ZetaZeroFree

theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

theorem borelCaratheodory_deriv_at_center {f : ℂ → ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ (2 / R) * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => ‖(f (z₀ + (t : ℂ)) - f z₀) / (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖) := by
    have h1 : Tendsto (fun w : ℂ => (f (z₀ + w) - f z₀) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)) := by
      have hs := hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have hlim_rhs : Tendsto (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / R) * (M - (f z₀).re))) := by
    have hcont : ContinuousAt (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re)) 0 := by
      have hsub : ContinuousAt (fun t : ℝ => R - t) 0 := continuousAt_const.sub continuousAt_id
      have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
      exact ((continuousAt_const.div hsub hne).mul continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0 : 0 < t := ht.1
  have htR : t < R := ht.2
  have hbc := borelCaratheodory_sub_center hR htR hf hre
    (z := z₀ + (t : ℂ)) (r := t) (by simp [Real.norm_of_nonneg ht0.le])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
  have hmul : (2 / (R - t)) * (M - (f z₀).re) * t = (2 * t / (R - t)) * (M - (f z₀).re) := by
    ring
  linarith

private lemma circleIntegral_sub_sq_inv_mul_eq_deriv {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ Metric.ball c R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f z = (2 * Real.pi * I) * deriv f w := by
  have hmem_nhds : Metric.closedBall c R ∈ 𝓝 w :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w (sub_pos.mpr (Metric.mem_ball.mp hw)))
      (fun x hx => by
        rw [Metric.mem_closedBall]
        exact le_of_lt (lt_of_le_of_lt (dist_triangle x w c) (by
          rw [Metric.mem_ball] at hx
          linarith)))
  have hds_diff : DifferentiableOn ℂ (dslope f w) (Metric.closedBall c R) :=
    (Complex.differentiableOn_dslope hmem_nhds).mpr hf
  have hds_dc : DiffContOnCl ℂ (dslope f w) (Metric.ball c R) := by
    refine ⟨hds_diff.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR.ne']
    exact hds_diff.continuousOn
  have hcauchy := hds_dc.circleIntegral_sub_inv_smul hw
  rw [dslope_same] at hcauchy
  
  have hzero : ∮ z in C(c, R), (z - w)⁻¹ ^ 2 * f w = 0 := by
    unfold circleIntegral
    have hcm_ne : ∀ θ : ℝ, circleMap c R θ - w ≠ 0 := by
      intro θ h0
      have heq : circleMap c R θ = w := sub_eq_zero.mp h0
      have hdist : dist w c = R := by
        rw [← heq]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere c hR.le θ)
      exact (Metric.mem_ball.mp hw).ne hdist
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => -(circleMap c R t - w)⁻¹ * f w)
          (deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => circleMap c R t - w) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact (hasDerivAt_circleMap c R θ).sub_const w
      have h2 := (h1.inv (hcm_ne θ)).neg.mul_const (f w)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hcm_ne θ]
    have hcont : ContinuousOn (fun θ : ℝ =>
        deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ ^ 2 * f w))
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      have hEq : (fun θ : ℝ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap c R θ
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap c R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => (circleMap c R θ - w)⁻¹ ^ 2 * f w)
          (Set.uIcc 0 (2 * Real.pi)) :=
        ((ContinuousOn.inv₀ ((continuous_circleMap c R).continuousOn.sub continuousOn_const)
          (fun θ _ => hcm_ne θ)).pow 2).mul continuousOn_const
      exact h1.smul h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    rw [h2pi, sub_self]
  have hcongr : EqOn (fun z : ℂ => (z - w)⁻¹ • dslope f w z)
      (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z - (z - w)⁻¹ ^ 2 * f w) (Metric.sphere c R) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hzw : z ≠ w := by
      intro h; subst h; exact (Metric.mem_ball.mp hw).ne hz
    dsimp only
    rw [dslope_of_ne f hzw, slope_def_field, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzw]
  have hint1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      (hf.continuousOn.mono Metric.sphere_subset_closedBall)
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hint2 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹ ^ 2 * f w) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_).pow 2).mul
      continuousOn_const
    rw [Metric.mem_sphere] at hz
    intro h; have heq : z = w := sub_eq_zero.mp h; subst heq; exact (Metric.mem_ball.mp hw).ne hz
  have hsub := circleIntegral.integral_sub hint1 hint2
  rw [hzero, sub_zero] at hsub
  rw [← hsub, ← circleIntegral.integral_congr hR.le hcongr]
  simpa [smul_eq_mul] using hcauchy

theorem borelCaratheodory_deriv_le {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R))
    (hre : ∀ ζ ∈ Metric.closedBall z₀ R, (f ζ).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖deriv f z‖ ≤ (2 * R / (R - r) ^ 2) * (M - (f z₀).re) := by
  have hz_ball : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hz hrR
  set w : ℂ := z - z₀ with hw_def
  have hw_norm : ‖w‖ ≤ r := hz
  have hw_lt : ‖w‖ < R := lt_of_le_of_lt hz hrR
  
  have hcauchy := circleIntegral_sub_sq_inv_mul_eq_deriv hR hz_ball hf

  have hden_ne : ∀ ζ ∈ Metric.closedBall z₀ R,
      (R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀) ≠ 0 := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ w * (ζ - z₀) := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
    have hlt : ‖w‖ * ‖ζ - z₀‖ < R ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg (ζ - z₀)]
    linarith
  have hconj_zero :
      ∮ ζ in C(z₀, R), f ζ * (R : ℂ) ^ 2 * ((R : ℂ) ^ 2 - starRingEnd ℂ w * (ζ - z₀))⁻¹ ^ 2 = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · refine (hf.continuousOn.mul continuousOn_const).mul ?_
      refine (ContinuousOn.inv₀ (continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun ζ hζ => hden_ne ζ hζ)).pow 2
    · intro ζ hζ
      have hζ_ball : ζ ∈ Metric.ball z₀ R := hζ.1
      have hζ_cb : ζ ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hζ_ball
      have hf_at : DifferentiableAt ℂ f ζ :=
        (hf.mono Metric.ball_subset_closedBall).differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
      have hden_at : DifferentiableAt ℂ
          (fun u : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ w * (u - z₀)) ζ :=
        (differentiableAt_const _).sub
          ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _)))
      exact (hf_at.mul (differentiableAt_const _)).mul ((hden_at.inv (hden_ne ζ hζ_cb)).pow 2)
  
  have hM_zero : ∮ ζ in C(z₀, R), (ζ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ) = 0 := by
    have hconst := circleIntegral_sub_sq_inv_mul_eq_deriv (f := fun _ => ((2 * M : ℝ) : ℂ))
      hR hz_ball (differentiableOn_const _)
    simpa [deriv_const] using hconst
  
  have hmean := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hR Set.countable_empty hf.continuousOn
    (fun ζ hζ => (hf.mono Metric.ball_subset_closedBall).differentiableAt
      (Metric.isOpen_ball.mem_nhds hζ.1))
  
  unfold circleIntegral at hcauchy hconj_zero hM_zero hmean
  
  have hkern_conj : ∀ θ : ℝ,
      starRingEnd ℂ (deriv (circleMap z₀ R) θ *
        (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) =
      -(deriv (circleMap z₀ R) θ *
        ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) := by
    intro θ
    set e : ℂ := cexp ((θ : ℂ) * I) with he_def
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have he_conj : starRingEnd ℂ e = e⁻¹ := by
      rw [he_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        Complex.exp_neg]
    have hcm : circleMap z₀ R θ - z₀ = (R : ℂ) * e := by simp [circleMap, he_def]
    have hcm_z : circleMap z₀ R θ - z = (R : ℂ) * e - w := by
      rw [hw_def]; simp [circleMap, he_def]; ring
    have hdcm : deriv (circleMap z₀ R) θ = (R : ℂ) * e * I := by
      rw [deriv_circleMap, circleMap, zero_add, he_def]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hsub_ne : (R : ℂ) * e - w ≠ 0 := by
      intro h0
      have h1 : (R : ℂ) * e = w := sub_eq_zero.mp h0
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, he_def,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      linarith
    rw [hcm, hcm_z, hdcm, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_inv₀, map_sub, map_pow, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
      he_conj, Complex.conj_conj]
    have hfac : (R : ℂ) ^ 2 - w * ((R : ℂ) * e⁻¹) = (R : ℂ) * e⁻¹ * ((R : ℂ) * e - w) := by
      field_simp [he_ne]
    rw [hfac]
    field_simp [hRne, he_ne, hsub_ne]
  
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) = 0 := by
    have hint_conj : IntervalIntegrable (fun θ : ℝ =>
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2))
        volume 0 (2 * Real.pi) := by
      have h1 : ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi)) := by
        have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact deriv_circleMap z₀ R θ
        rw [hEq]; exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ) * (R : ℂ) ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) :=
        (hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
          (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))).mul
          continuousOn_const
      have h3 : ContinuousOn (fun θ : ℝ =>
          ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)
          (Set.uIcc 0 (2 * Real.pi)) := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul
          ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const))) fun θ _ => ?_).pow 2
        exact hden_ne _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
      exact (h1.mul (h2.mul h3)).intervalIntegrable
    have h1 : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ *
          (f (circleMap z₀ R θ) * (R : ℂ) ^ 2 *
            ((R : ℂ) ^ 2 - starRingEnd ℂ w * (circleMap z₀ R θ - z₀))⁻¹ ^ 2)) = 0 := by
      simpa [smul_eq_mul] using congrArg (starRingEnd ℂ) hconj_zero
    rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
      ← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_conj] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(deriv (circleMap z₀ R) θ *
          ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) = 0 := by
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun θ _ => (hkern_conj θ).symm
    rw [intervalIntegral.integral_neg] at h2
    exact neg_eq_zero.mp h2
  
  have hcont_f : ContinuousOn (fun θ : ℝ => f (circleMap z₀ R θ)) (Set.uIcc 0 (2 * Real.pi)) :=
    hf.continuousOn.comp (continuous_circleMap z₀ R).continuousOn
      (fun θ _ => Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ))
  have hcont_kern : ContinuousOn (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2) (Set.uIcc 0 (2 * Real.pi)) := by
    refine ContinuousOn.mul ?_ ?_
    · show ContinuousOn (fun θ : ℝ => deriv (circleMap z₀ R) θ) (Set.uIcc 0 (2 * Real.pi))
      have hEq : (fun θ : ℝ => deriv (circleMap z₀ R) θ) = fun θ => circleMap 0 R θ * I := by
        funext θ; exact deriv_circleMap z₀ R θ
      rw [hEq]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    · refine (ContinuousOn.inv₀ ((continuous_circleMap z₀ R).continuousOn.sub continuousOn_const)
        fun θ _ => ?_).pow 2
      intro h0
      have h1 : circleMap z₀ R θ = z := sub_eq_zero.mp h0
      have h2 : dist z z₀ = R := by
        rw [← h1]
        exact Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
      rw [Metric.mem_ball] at hz_ball
      linarith
  have hint_f : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul hcont_f).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hint_fc : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (Complex.continuous_conj.comp_continuousOn hcont_f)).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply, Function.comp]; ring
  have hint_M : IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) := by
    have h := (hcont_kern.mul (continuousOn_const (c := ((2 * M : ℝ) : ℂ)))).intervalIntegrable (μ := volume)
    refine h.congr fun θ _ => ?_
    dsimp [Pi.mul_apply]; ring
  have hcomb : (2 * Real.pi * I) * deriv f z =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
          (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
    have h1 : (2 * Real.pi * I) * deriv f z =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ))) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ)))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))) := by
      simp only [smul_eq_mul] at hcauchy hM_zero
      rw [hcauchy, hconj_int, hM_zero]
      ring
    rw [h1, ← intervalIntegral.integral_add hint_f hint_fc,
      ← intervalIntegral.integral_sub (hint_f.add hint_fc) hint_M]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hre_sum : f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) =
        (((2 * (f (circleMap z₀ R θ)).re : ℝ) : ℂ)) := by
      simpa using Complex.add_conj (f (circleMap z₀ R θ))
    calc deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * f (circleMap z₀ R θ)) +
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * starRingEnd ℂ (f (circleMap z₀ R θ))) -
            deriv (circleMap z₀ R) θ * ((circleMap z₀ R θ - z)⁻¹ ^ 2 * ((2 * M : ℝ) : ℂ))
        = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (f (circleMap z₀ R θ) + starRingEnd ℂ (f (circleMap z₀ R θ)) - ((2 * M : ℝ) : ℂ)) := by
          ring
      _ = deriv (circleMap z₀ R) θ * (circleMap z₀ R θ - z)⁻¹ ^ 2 *
            (((2 * ((f (circleMap z₀ R θ)).re - M) : ℝ) : ℂ)) := by
          rw [hre_sum]; push_cast; ring
  
  have hmean_re :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (M - (f (circleMap z₀ R θ)).re) =
        2 * Real.pi * (M - (f z₀).re) := by
    have hsimpl : ∀ θ : ℝ,
        deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) =
          I * f (circleMap z₀ R θ) := by
      intro θ
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
      have h1 : circleMap z₀ R θ - z₀ = circleMap 0 R θ := by simp [circleMap]
      have hne : circleMap 0 R θ ≠ 0 := by
        simp [circleMap, hR.ne', Complex.exp_ne_zero]
      rw [h1]
      field_simp [hne]
    have hmean2 : I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        (2 * Real.pi * I) * f z₀ := by
      rw [← intervalIntegral.integral_const_mul]
      have hEq : ∫ θ in (0 : ℝ)..(2 * Real.pi), I * f (circleMap z₀ R θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z₀)⁻¹ • f (circleMap z₀ R θ)) :=
        intervalIntegral.integral_congr fun θ _ => (hsimpl θ).symm
      rw [hEq]
      simpa [smul_eq_mul] using hmean
    have hmean3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap z₀ R θ) =
        ((2 * Real.pi : ℝ) : ℂ) * f z₀ := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hmean2]; push_cast; ring
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap z₀ R θ)).re =
        2 * Real.pi * (f z₀).re := by
      have h1 := congrArg Complex.re hmean3
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hcont_f.intervalIntegrable] at h1
      simpa [Complex.reCLM_apply] using h1
    have hint_re : IntervalIntegrable (fun θ : ℝ => (f (circleMap z₀ R θ)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp_continuousOn hcont_f).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_re,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hre_int]
    ring
  
  have hnorm_lhs : ‖(2 * Real.pi * I) * deriv f z‖ = (2 * Real.pi) * ‖deriv f z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hRr_pos : 0 < R - r := by linarith
  have hnorm_bound :
      (2 * Real.pi) * ‖deriv f z‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * R / (R - r) ^ 2) * (M - (f (circleMap z₀ R θ)).re) := by
    rw [← hnorm_lhs, hcomb]
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on h2pi_pos.le ?_ ?_ fun θ _ => ?_
    · exact ((hcont_kern.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hcont_f).sub
          continuousOn_const)))).norm).intervalIntegrable
    · exact (continuousOn_const.mul (continuousOn_const.sub
        (Complex.continuous_re.comp_continuousOn hcont_f))).intervalIntegrable
    · have hmem : circleMap z₀ R θ ∈ Metric.closedBall z₀ R :=
        Metric.sphere_subset_closedBall (circleMap_mem_sphere z₀ hR.le θ)
      have hMge : 0 ≤ M - (f (circleMap z₀ R θ)).re := sub_nonneg.mpr (hre _ hmem)
      have hdist : R - r ≤ ‖circleMap z₀ R θ - z‖ := by
        have htri : ‖circleMap z₀ R θ - z₀‖ ≤ ‖circleMap z₀ R θ - z‖ + ‖z - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (circleMap z₀ R θ - z) (z - z₀)
        have hnormR : ‖circleMap z₀ R θ - z₀‖ = R := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere z₀ hR.le θ)
        linarith
      have hd_norm : ‖deriv (circleMap z₀ R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simpa [dist_eq_norm] using Metric.mem_sphere.mp (circleMap_mem_sphere (0 : ℂ) hR.le θ)
      rw [norm_mul, norm_mul, norm_pow, norm_inv, hd_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos, abs_sub_comm, abs_of_nonneg hMge]
      have hinv_le : (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 ≤ ((R - r) ^ 2)⁻¹ := by
        rw [← inv_pow]
        simpa [inv_pow] using inv_anti₀ (sq_pos_of_pos hRr_pos) (pow_le_pow_left₀ hRr_pos.le hdist 2)
      calc R * (‖circleMap z₀ R θ - z‖)⁻¹ ^ 2 * (2 * (M - (f (circleMap z₀ R θ)).re))
          ≤ R * ((R - r) ^ 2)⁻¹ * (2 * (M - (f (circleMap z₀ R θ)).re)) := by
            gcongr
        _ = 2 * R / (R - r) ^ 2 * (M - (f (circleMap z₀ R θ)).re) := by ring
  rw [intervalIntegral.integral_const_mul, hmean_re] at hnorm_bound
  have hfinal : (2 * Real.pi) * ‖deriv f z‖ ≤
      (2 * Real.pi) * ((2 * R / (R - r) ^ 2) * (M - (f z₀).re)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal h2pi_pos

def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

theorem blaschkeFactor_hasDerivAt_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (blaschkeFactor s₀ R ρ)
      (1 / (R : ℂ) - (ρ - s₀) * starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 3) s₀ := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).fun_sub h1
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hRne]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_logDeriv_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀ =
      1 / (s₀ - ρ) - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
  rw [(blaschkeFactor_hasDerivAt_center hR).deriv, blaschkeFactor_eval_center hR]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub' : ρ - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hneg : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
    rw [← map_neg]; congr 1; ring
  rw [hneg]
  field_simp [hRne, hsub, hsub']
  ring

theorem blaschkeFactor_logDeriv_center_re {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  rw [blaschkeFactor_logDeriv_center hR hne, Complex.sub_re, one_div, Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hR2, Complex.div_ofReal_re, Complex.conj_re]
  ring

lemma blaschkeFactor_logDeriv_center_re_nonneg {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀).re := by
  rw [blaschkeFactor_logDeriv_center_re hR hne]
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_lt : ‖s₀ - ρ‖ < R := by rwa [norm_sub_rev]
  have h1 : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hnorm_lt.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)

theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      · 
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      · 
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]

theorem landau_negLogDeriv_full {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L : List ℂ,
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      (-deriv g s₀ / g s₀).re ≤
        (2 / r) * Real.log M -
          (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, h, hL, hL_cov, hh_an, hh_nz, hh_eq, hh_M⟩ :=
    exists_blaschke_factorization hr hrR hg hg0
      (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))
  
  have hprod_le_one : ‖(L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, ‖ρ - s₀‖ ≤ R) →
        ‖(l.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod‖ ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, norm_mul]
        have ha : ‖blaschkeFactor s₀ R a s₀‖ ≤ 1 := by
          rw [blaschkeFactor_norm_center hR]
          exact (div_le_one hR).mpr (hl a (List.mem_cons_self ..))
        have ht := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))
        nlinarith [norm_nonneg (blaschkeFactor s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1 := congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le_one
  have hh0_ne : h s₀ ≠ 0 := hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have hh0_pos : 0 < ‖h s₀‖ := norm_pos_iff.mpr hh0_ne
  
  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
    exists_holomorphic_log_ball hr hh_diff (fun z hz => hh_nz z (Metric.ball_subset_closedBall hz))
  have hLog_diff : DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz => (hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re : ∀ z ∈ Metric.ball s₀ r, (Log z).re ≤ Real.log M := by
    intro z hz
    have h1 : Real.exp (Log z).re = ‖h z / h s₀‖ := by
      rw [← Complex.norm_exp, hLog_exp z hz]
    have h2 : ‖h z / h s₀‖ ≤ M := by
      rw [norm_div, div_le_iff₀ hh0_pos]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0 : 0 ≤ M := by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3 : (Log z).re = Real.log ‖h z / h s₀‖ := by
      rw [← h1, Real.log_exp]
    rw [h3]
    have hpos : 0 < ‖h z / h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) hh0_pos
    exact Real.log_le_log hpos h2
  have hbc_h : ‖deriv h s₀ / h s₀‖ ≤ (2 / r) * Real.log M := by
    have h1 := borelCaratheodory_deriv_at_center hr hLog_diff hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv, hLog0, Complex.zero_re, sub_zero] at h1
    exact h1
  
  have hB_nz : ∀ ρ ∈ L, blaschkeFactor s₀ R ρ s₀ ≠ 0 := by
    intro ρ hρ
    rw [blaschkeFactor_eval_center hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d := hasDerivAt_logDeriv_list_prod (s₀ := s₀) (L := L)
    (F := fun ρ z => blaschkeFactor s₀ R ρ z)
    (F' := fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀)
    (fun ρ _ => (blaschkeFactor_hasDerivAt_center hR).congr_deriv
      (blaschkeFactor_hasDerivAt_center hR).deriv.symm)
    hB_nz
  have hh_at : HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d := hh_at.fun_mul hP_d
  have hEq_nhds : g =ᶠ[𝓝 s₀] fun z => h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod := by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d : deriv g s₀ =
      deriv h s₀ * (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod +
      h s₀ * ((L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum) := by
    rw [hEq_nhds.deriv_eq, hmul_d.deriv]
  have hP_ne : (L.map (fun ρ => blaschkeFactor s₀ R ρ s₀)).prod ≠ 0 :=
    List.prod_ne_zero (by
      intro hmem
      obtain ⟨ρ, hρL, h0⟩ := List.mem_map.mp hmem
      exact hB_nz ρ hρL h0)
  have hlogd : deriv g s₀ / g s₀ =
      deriv h s₀ / h s₀ +
        (L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum := by
    rw [hg_d, hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hh0_ne, hP_ne]
  have hre_sum :
      ((L.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    have hmap_re : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ ≠ s₀) →
        ((l.map (fun ρ => deriv (blaschkeFactor s₀ R ρ) s₀ / blaschkeFactor s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        rw [blaschkeFactor_logDeriv_center_re hR (hl a (List.mem_cons_self ..)),
          ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))]
    exact hmap_re L (fun ρ hρ => (hL ρ hρ).2.1)
  have hneg_le : (-(deriv h s₀ / h s₀)).re ≤ (2 / r) * Real.log M := by
    rw [Complex.neg_re]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (deriv h s₀ / h s₀))).1
    linarith
  refine ⟨L, hL, hL_cov, ?_⟩
  have hneg_eq : -deriv g s₀ / g s₀ = -(deriv g s₀ / g s₀) := by ring
  rw [hneg_eq, hlogd, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re, hre_sum]
  rw [Complex.neg_re] at hneg_le
  linarith

theorem landau_negLogDeriv_le {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re) :
    (-deriv g s₀ / g s₀).re ≤ (2 / r) * Real.log M := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, _, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0 ≤ (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨ρ, hρL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith

theorem landau_negLogDeriv_le_one_zero {g : ℂ → ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₀_mem : ρ₀ ∈ Metric.closedBall s₀ r) (hρ₀_zero : g ρ₀ = 0) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₀).re / R ^ 2 - (1 / (s₀ - ρ₀)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀ ∈ L := hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nonneg : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀ ≤ (L.map φ).sum := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₀ ∈ l → φ ρ₀ ≤ (l.map φ).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro hl hmem
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht_nn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun x hx => by
            obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hx
            exact hl ρ (List.mem_cons_of_mem _ hρt)
          linarith
        · have ha_nn : 0 ≤ φ a := hl a (List.mem_cons_self ..)
          have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀ = (1 / (s₀ - ρ₀)).re - (s₀ - ρ₀).re / R ^ 2 := by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ₀)).re = (s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  linarith

def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)

lemma fractNat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (Nat.floor_le ht)

lemma fractNat_lt_one (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [Nat.lt_floor_add_one t]

lemma norm_fractNat_le_one {t : ℝ} (ht : 0 ≤ t) : ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fractNat_nonneg ht)]
  exact (fractNat_lt_one t).le

lemma measurable_fractNat : Measurable fractNat :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)

private lemma stepSum_const_one (t : ℝ) :
    Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
  unfold Stage3RealAnalyticLandau.stepSum
  simp

private lemma isPreconnected_re_pos_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    intro h; have := congrArg Complex.re h; norm_num at this
  have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
      JoinedIn U a b := by
    intro a b ha hb hmem
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => hmem t t.2⟩
  have hjoin2 : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine hseg z 2 hz h2U fun t ht => ?_
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = (1 - t) * z.re + 2 * t := by
          simp [Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re by rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
        intro h1
        have h1' : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = 1 := by
          rw [Set.mem_singleton_iff] at h1; rw [h1, Complex.one_re]
        rw [hre] at h1'
        have hnn : 0 ≤ (1 - t) * (z.re - 1) := mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      · 
        have hlt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          hz_ne (Complex.ext heq (by simpa using him))
        have hzI : z + I ∈ U := by
          refine ⟨by simpa using hz_re, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp [him] at this
        have h2I : (2 : ℂ) + I ∈ U := by
          refine ⟨by norm_num, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp at this
        have h1 : JoinedIn U z (z + I) := hseg z (z + I) hz hzI fun t ht => by
          have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re = z.re := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re by rw [hre]; exact hz_re, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; linarith
        have h2 : JoinedIn U (z + I) (2 + I) := hseg (z + I) (2 + I) hzI h2I fun t ht => by
          have hre : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re = (1 - t) * z.re + 2 * t := by
            simp [Complex.mul_re]; ring
          have him' : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).im = 1 := by
            simp [Complex.mul_im, him]
          refine ⟨show 0 < ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re by
            rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; norm_num at this
        have h3 : JoinedIn U (2 + I) 2 := hseg (2 + I) 2 h2I h2U fun t ht => by
          have hre : ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re = 2 := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
        exact (h1.trans h2).trans h3
    · 
      set w : ℂ := (2 : ℂ) + I * (z.im : ℂ)
      have hw : w ∈ U := by
        refine ⟨by simp [w], ?_⟩
        intro h1; have := congrArg Complex.re h1; simp [w] at this
      have h1 : JoinedIn U z w := hseg z w hz hw fun t ht => by
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * w).re = (1 - t) * z.re + 2 * t := by
          simp [w, Complex.mul_re]; ring
        have him' : ((1 - (t : ℂ)) * z + (t : ℂ) * w).im = z.im := by
          simp [w, Complex.mul_im]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2], ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; exact him this
      have h2 : JoinedIn U w 2 := hseg w 2 hw h2U fun t ht => by
        have hre : ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re = 2 := by
          simp [w, Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz => (hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected

theorem riemannZeta_sub_pole_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hLHS_an : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hE_meas : Measurable (fun t : ℝ => -((fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖-((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact norm_fractNat_le_one (zero_le_one.trans ht)
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U := by
    have h1 := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
    have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ), (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
      funext z
      have hneg : (fun t : ℝ => (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
          fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by funext t; ring
      rw [hneg, integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz => hz.1)
  have hEq_gt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta z - 1 / (z - 1) =
        1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro z hz
    have hL_eq : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have h1 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have hsum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z := by
      have h1 := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
    have hbd_step : ∀ t : ℝ, 1 ≤ t → ‖Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t := by
      intro t ht
      rw [stepSum_const_one, one_mul, Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel := Stage3RealAnalyticLandau.LSeries_sub_pole_eq_mellin_error hbd_step hz hsum
    rw [hL_eq] at hmel
    rw [hmel]
    have hpt : (fun t : ℝ => (Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t - (t : ℂ)) *
          (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      rw [stepSum_const_one]
      unfold fractNat
      push_cast
      ring
    rw [hpt, integral_neg]
    ring
  have hEv : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, fun h => by
    have := congrArg Complex.re h; norm_num at this⟩
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_re_pos_sdiff_one
    h2U hEv ⟨hs, hs1⟩

lemma norm_eulerMaclaurin_tail_le {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hre : -s.re - 1 < -1 := by linarith
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have hint_val : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun t ht => ?_
        · have hint_full : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
            Stage3RealAnalyticLandau.integrableOn_mellin_of_rpow_bound
              (Complex.measurable_ofReal.comp measurable_fractNat)
              (fun u hu => by simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans hu)) hs
          exact (hint_full.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0 : 0 < t := ha0.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre' : (-s - 1).re = -s.re - 1 := by simp
          rw [hre']
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (norm_fractNat_le_one ht0.le)
    _ = a ^ (-s.re) / s.re := hint_val

theorem riemannZeta_real_bounds {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hem := riemannZeta_sub_pole_eq_eulerMaclaurin hs0 hs1
  have hreal_int : ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
      (((∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact Complex.ofRealCLM.integral_comp_comm (by
      have hre : -σ - 1 < -1 := by linarith
      refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
        ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le)
  have hzeta_real : riemannZeta (σ : ℂ) =
      (((1 / (σ - 1) + 1 - σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have h1 : riemannZeta (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + 1 - (σ : ℂ) * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) := by
      linear_combination hem
    rw [h1, hreal_int]
    push_cast; rfl
  have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _)
  have hint_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
    have hre : -σ - 1 < -1 := by linarith
    have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hre zero_lt_one
    have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
      refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
    have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
      rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
      have h1 : -σ - 1 + 1 = -σ := by ring
      rw [h1]; field_simp [(by linarith : σ ≠ 0)]
    rw [← hval]
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
  rw [hzeta_real, Complex.ofReal_im, Complex.ofReal_re]
  have hσ_pos : 0 < σ := by linarith
  have hσ1_ne : σ - 1 ≠ 0 := by linarith
  have hupper : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [hσ1_ne]; ring
  have hmul_le : σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hint_le hσ_pos.le
    rw [mul_one_div_cancel hσ_pos.ne'] at h1
    exact h1
  refine ⟨rfl, ?_, ?_⟩
  · linarith
  · linarith [mul_nonneg hσ_pos.le hint_nn]

private lemma norm_LSeries_le_riemannZeta_real {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

theorem norm_riemannZeta_and_inv_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have h1 : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    refine norm_LSeries_le_riemannZeta_real (fun n => ?_) hσ t
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [ArithmeticFunction.zeta_apply, hn]
  have h2 : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
    have hinv : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have hne : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re hs.le
      rw [div_eq_iff hne, mul_comm, hmul]
    rw [hinv]
    exact norm_LSeries_le_riemannZeta_real norm_moebius_le_one hσ t
  exact ⟨h1, h2, (riemannZeta_real_bounds hσ).2.2⟩

theorem negLogDerivZeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (Stage3ZeroFreeRegion.negLogDerivZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hE_meas : Measurable (fun t : ℝ => ((fractNat t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_fractNat
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht; simpa [Real.rpow_zero] using norm_fractNat_le_one (zero_le_one.trans ht)
  
  have hI_d := Stage3RealAnalyticLandau.hasDerivAt_mellin_of_rpow_bound hE_meas zero_le_one hE_bd hs0
  have hEq : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z : ℂ =>
      1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with z hz
    linear_combination riemannZeta_sub_pole_eq_eulerMaclaurin hz.1 hz.2
  have hpole_d : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) := by
    have h1 := ((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (sub_ne_zero.mpr hs1)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [one_div])).congr_deriv ?_
    ring
  have hzeta_d : deriv riemannZeta (σ : ℂ) =
      -1 / ((σ : ℂ) - 1) ^ 2 -
        (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
        (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [hEq.deriv_eq]
    have h1 := (hpole_d.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul hI_d)
    rw [h1.deriv]
    ring
  
  have hint_real1 : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
    have hre : -σ - 1 < -1 := by linarith
    refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
      ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
  have hreal1 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re =
      ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real1
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re hcomm
  have hint_real2 : IntegrableOn (fun t : ℝ => -(fractNat t * Real.log t * t ^ (-σ - 1))) (Ioi (1 : ℝ)) := by
    set e : ℝ := (σ - 1) / 2
    have he0 : 0 < e := by dsimp only [e]; linarith
    have hre : e - σ - 1 < -1 := by dsimp only [e]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul e⁻¹).mono'
      (((measurable_fractNat.mul Real.measurable_log).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le)
      (Real.log_nonneg ht1.le)) (Real.rpow_nonneg ht0.le _))]
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    have hcomb : t ^ e * t ^ (-σ - 1) = t ^ (e - σ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h1 : fractNat t * Real.log t ≤ 1 * (e⁻¹ * t ^ e) :=
      mul_le_mul (fractNat_lt_one t).le hlog (Real.log_nonneg ht1.le) zero_le_one
    calc fractNat t * Real.log t * t ^ (-σ - 1)
        ≤ (1 * (e⁻¹ * t ^ e)) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ = e⁻¹ * (t ^ e * t ^ (-σ - 1)) := by ring
      _ = e⁻¹ * t ^ (e - σ - 1) := by rw [hcomb]
  have hreal2 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
        (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re =
      -(∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)))
        (fun t : ℝ => (((-(fractNat t * Real.log t * t ^ (-σ - 1)) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real2
    simpa [Complex.ofRealCLM_apply, integral_neg] using congrArg Complex.re hcomm
  have hneg_deriv_re : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have h1 : (-deriv riemannZeta (σ : ℂ)).re =
        1 / (σ - 1) ^ 2 +
          (∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1)) -
          σ * (∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
      rw [hzeta_d]
      have hp : (1 / ((σ : ℂ) - 1) ^ 2).re = 1 / (σ - 1) ^ 2 := by
        have hcast : ((σ : ℂ) - 1) ^ 2 = ((((σ - 1) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [neg_sub, Complex.sub_re, Complex.re_ofReal_mul, hreal1, hreal2]
      have hp' : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
        rw [neg_div, Complex.neg_re, hp]
      rw [hp']
      ring
    rw [h1]
    have hint1_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
      have hre : -σ - 1 < -1 := by linarith
      have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt hre zero_lt_one
      have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
        refine hint_dom.mono' ((measurable_fractNat.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
        rw [Real.norm_of_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.rpow_nonneg ht0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
      have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
        rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
        have h2 : -σ - 1 + 1 = -σ := by ring
        rw [h2]; field_simp [(by linarith : σ ≠ 0)]
      rw [← hval]
      refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (fractNat_lt_one t).le
    have hint2_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      exact mul_nonneg (mul_nonneg (fractNat_nonneg ht0.le) (Real.log_nonneg ht1.le))
        (Real.rpow_nonneg ht0.le _)
    nlinarith
  
  obtain ⟨hz_im, hz_ge, _⟩ := riemannZeta_real_bounds hσ
  have hz_pos : 0 < (riemannZeta (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hz_ge
  have hz_eq : riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hz_im])
  unfold Stage3ZeroFreeRegion.negLogDerivZeta
  rw [hz_eq, Complex.div_ofReal_re]
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hσ_pos : 0 < σ := by linarith
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := by
        refine div_le_div₀ (by positivity) hneg_deriv_re (by positivity) hz_ge
    _ = 1 / (σ - 1) + (σ - 1) / σ := by
        field_simp [hσ1_pos.ne', hσ_pos.ne']
    _ ≤ 1 / (σ - 1) + 1 := by
        have hfrac : (σ - 1) / σ ≤ 1 := (div_le_one hσ_pos).mpr (by linarith)
        linarith

end RHDirect.Stage5ZetaZeroFree
end

-- ## From RHDirect/Stage6EffectivePNT.lean
noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage6EffectivePNT

def zetaReg (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))

def negLogDerivZetaReg (z : ℂ) : ℂ :=
  -deriv zetaReg z / zetaReg z

theorem zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]

theorem zetaReg_eq_mul_riemannZeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    zetaReg z = (z - 1) * riemannZeta z := by
  unfold zetaReg
  rw [← Stage5ZetaZeroFree.riemannZeta_sub_pole_eq_eulerMaclaurin hz hz1]
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hne]
  ring

theorem differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re} := by
  have hE_meas : Measurable (fun t : ℝ => -((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp Stage5ZetaZeroFree.measurable_fractNat).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t →
      ‖-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact Stage5ZetaZeroFree.norm_fractNat_le_one (zero_le_one.trans ht)
  have hH_an := Stage3RealAnalyticLandau.analyticOnNhd_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
  have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ),
        (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
      fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    funext z
    have hneg : (fun t : ℝ => (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t; ring
    rw [hneg, integral_neg]; ring
  rw [hEq] at hH_an
  have hH_diff : DifferentiableOn ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) {z : ℂ | 0 < z.re} :=
    hH_an.differentiableOn
  unfold zetaReg
  exact (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul hH_diff)

theorem negLogDerivZetaReg_eq_sub_pole {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hnz : riemannZeta z ≠ 0) :
    negLogDerivZetaReg z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : zetaReg =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hz, hz1⟩] with w hw
    exact zetaReg_eq_mul_riemannZeta hw.1 hw.2
  have hdz : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  have hderiv_eq : deriv zetaReg z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [hev.deriv_eq, hdz.deriv, one_mul]
  unfold negLogDerivZetaReg
  rw [hderiv_eq, zetaReg_eq_mul_riemannZeta hz hz1]
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hsub_ne, hnz]
  ring


end RHDirect.Stage6EffectivePNT
end


noncomputable section

namespace LandauPage

open Complex Real Filter MeasureTheory Metric Set Topology DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
open RHDirect.Stage3ZeroFreeRegion RHDirect.Stage5ZetaZeroFree RHDirect.Stage6EffectivePNT
open scoped ArithmeticFunction.vonMangoldt BigOperators

-- ============================================================================
-- Part 1: Uniform polynomial bounds and Dirichlet L-function identities
-- ============================================================================

def blockC : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma summable_blockC : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))

lemma one_le_blockC : (1 : ℝ) ≤ blockC := by
  have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) = 1 := by simp
  rw [← h0]
  exact summable_blockC.le_tsum 0 (fun k _ => by positivity)

lemma norm_LFunction_le_of_mem_ball {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (2 + I * (t : ℂ)) (7 / 4 : ℝ)) :
    ‖χ.LFunction z‖ ≤ blockC * (4 + |t|) * (N : ℝ) ^ 2 := by
  rw [BVHeight.LFunction_eq_characterLBlockSeries t χ hχ hz, BVHeight.characterLBlockSeries]
  have hmaj : Summable (BVHeight.characterLBlockMajorant t N) :=
    BVHeight.characterLBlockMajorant_summable t N
  have hsum : Summable (fun k => ‖BVHeight.characterLBlock χ k z‖) :=
    hmaj.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => BVHeight.norm_characterLBlock_le t χ hχ k hz)
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine (hsum.tsum_le_tsum (fun k => BVHeight.norm_characterLBlock_le t χ hχ k hz) hmaj).trans ?_
  have heq : (∑' k : ℕ, BVHeight.characterLBlockMajorant t N k) =
      ((4 + |t|) * (N : ℝ) ^ 2) * blockC := by
    unfold BVHeight.characterLBlockMajorant blockC
    exact tsum_mul_left
  rw [heq]
  linarith [show ((4 + |t|) * (N : ℝ) ^ 2) * blockC = blockC * (4 + |t|) * (N : ℝ) ^ 2 by ring]

lemma norm_LFunction_le_closedBall {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {σ t : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 5 / 4)
    {z : ℂ} (hz : z ∈ Metric.closedBall ((σ : ℂ) + I * (t : ℂ)) (1 / 2 : ℝ)) :
    ‖χ.LFunction z‖ ≤ blockC * (4 + |t|) * (N : ℝ) ^ 2 := by
  apply norm_LFunction_le_of_mem_ball χ hχ t
  rw [Metric.mem_ball]
  rw [Metric.mem_closedBall] at hz
  have hdist : dist ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ)) = 2 - σ := by
    rw [dist_eq_norm]
    have hsub : ((σ : ℂ) + I * (t : ℂ)) - (2 + I * (t : ℂ)) = (((σ - 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have htri := dist_triangle z ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ))
  linarith

lemma norm_LSeries_le_riemannZeta_real' {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)

lemma norm_moebius_le_one' (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

lemma LSeriesSummable_of_norm_le_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s := by
  have hsumZ := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs).norm
  apply Summable.of_norm
  refine hsumZ.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply,
      if_neg hn, Nat.cast_one, norm_div, norm_div, norm_one]
    exact div_le_div_of_nonneg_right (hf n) (norm_nonneg _)

lemma LFunction_mul_LSeries_twist_moebius {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s * LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hf : LSeriesSummable (fun n : ℕ => χ n) s :=
    LSeriesSummable_of_norm_le_one (fun n => χ.norm_le_one n) hs
  have hg : LSeriesSummable (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s :=
    LSeriesSummable_of_norm_le_one (fun n => by
      rw [norm_mul]
      exact mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) (norm_moebius_le_one' n)) hs
  rw [← LSeries_convolution' hf hg]
  have hconv : LSeries.convolution (fun n : ℕ => χ n)
      (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) =
      fun n : ℕ => if n = 1 then (1 : ℂ) else 0 := by
    funext n
    rw [LSeries.convolution_def]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hsum : ∑ p ∈ n.divisorsAntidiagonal, χ p.1 * (χ p.2 * (ArithmeticFunction.moebius p.2 : ℂ)) =
          χ n * ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.2 : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hχ : χ p.1 * χ p.2 = χ n := by
          rw [← map_mul, ← Nat.cast_mul, hmul]
        rw [← mul_assoc, hχ]
      dsimp only
      rw [hsum]
      have hmoeb : (∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.2 : ℂ)) =
          if n = 1 then (1 : ℂ) else 0 := by
        have h1 := congrArg (fun (f : ArithmeticFunction ℤ) => (f n : ℂ))
          ArithmeticFunction.coe_zeta_mul_moebius
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply,
          Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h1
        convert h1 using 1
        apply Finset.sum_congr rfl
        intro p hp
        have hp1 : p.1 ≠ 0 := by
          intro h0; exact hn (by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, h0, zero_mul])
        simp [hp1]
      rw [hmoeb]
      split_ifs with h1
      · subst h1; simp
      · simp
  rw [hconv]
  unfold LSeries
  rw [tsum_eq_single 1]
  · simp [LSeries.term]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · simp [LSeries.term, hn0, hn]

lemma norm_inv_LFunction_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ))‖ ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hmul := LFunction_mul_LSeries_twist_moebius χ hs
  have hne : χ.LFunction ((σ : ℂ) + I * (t : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hinv : 1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ)) =
      LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    rw [div_eq_iff hne, mul_comm, hmul]
  rw [hinv]
  refine (norm_LSeries_le_riemannZeta_real' (fun n => ?_) hσ t).trans (riemannZeta_real_bounds hσ).2.2
  rw [norm_mul]
  exact mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) (norm_moebius_le_one' n)

lemma norm_negLogDerivL_le_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))‖ ≤ 1 / (σ - 1) + 1 := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  refine le_trans ?_ (negLogDerivZeta_real_le hσ)
  rw [negLogDerivL_eq_LSeries χ hs, negLogDerivZeta_eq_LSeries hsσ]
  have hsumσ := ArithmeticFunction.LSeriesSummable_vonMangoldt hsσ
  have hsumt : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  unfold LSeries
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumσ]
  refine (norm_tsum_le_tsum_norm hsumt.norm).trans ?_
  refine hsumt.norm.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hsumσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [LSeries.term, hn, ↓reduceIte, Complex.reCLM_apply, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
    rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
      (Real.rpow_nonneg hn0.le σ)

lemma norm_zetaReg_le_strip {z : ℂ} (hlo : 1 / 2 ≤ z.re) (hhi : z.re ≤ 2) :
    ‖zetaReg z‖ ≤ 10 * (|z.im| + 4) ^ 2 := by
  have hz0 : 0 < z.re := by linarith
  have htail := norm_eulerMaclaurin_tail_le (a := 1) le_rfl hz0
  rw [Real.one_rpow] at htail
  have htail2 : ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 2 :=
    htail.trans (by rw [div_le_iff₀ hz0]; linarith)
  have hnz : ‖z‖ ≤ |z.im| + 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz0] at h; linarith
  have hnz1 : ‖z - 1‖ ≤ |z.im| + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    have hre1 : |z.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hinner : ‖(1 : ℂ) - z * ∫ t in Ioi (1 : ℝ),
      ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 1 + 2 * (|z.im| + 2) := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by
          rw [norm_one, norm_mul]
      _ ≤ 1 + (|z.im| + 2) * 2 := by gcongr
      _ = 1 + 2 * (|z.im| + 2) := by ring
  unfold zetaReg
  calc _ ≤ ‖(1 : ℂ)‖ + ‖(z - 1) * (1 - z * ∫ t in Ioi (1 : ℝ),
            ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))‖ := norm_add_le _ _
    _ = 1 + ‖z - 1‖ * ‖1 - z * ∫ t in Ioi (1 : ℝ),
            ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + (|z.im| + 1) * (1 + 2 * (|z.im| + 2)) := by gcongr
    _ ≤ 10 * (|z.im| + 4) ^ 2 := by nlinarith [abs_nonneg z.im]

-- ============================================================================
-- Part 2: Quadratic character identities and Landau repulsion inequalities
-- ============================================================================

lemma quadratic_apply_cases {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 := by
  by_cases hu : IsUnit (n : ZMod N)
  · right
    have h1 : (χ (n : ZMod N)) ^ 2 = 1 := by
      have := congrArg (fun (ψ : DirichletCharacter ℂ N) => ψ (n : ZMod N)) hsq
      rw [sq, MulChar.mul_apply, MulChar.one_apply hu] at this
      simpa [sq] using this
    exact sq_eq_one_iff.mp h1
  · left; exact MulChar.map_nonunit _ hu

lemma quadratic_apply_conj {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    starRingEnd ℂ (χ n) = χ n := by
  rcases quadratic_apply_cases χ hsq n with h | h | h <;> simp [h]

lemma quadratic_apply_re_ge {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    -1 ≤ (χ n).re := by
  rcases quadratic_apply_cases χ hsq n with h | h | h <;> simp [h]

lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {s d : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ s)) :
    HasDerivAt (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h1 : Tendsto (fun t : ℂ => starRingEnd ℂ ((starRingEnd ℂ t)⁻¹ •
      (f (starRingEnd ℂ s + starRingEnd ℂ t) - f (starRingEnd ℂ s)))) (𝓝[≠] 0) (𝓝 (starRingEnd ℂ d)) := by
    have hconj0 : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h0 => ht (by simpa using congrArg (starRingEnd ℂ) h0)
    exact (Complex.continuous_conj.tendsto d).comp (hf.comp hconj0)
  refine h1.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, Complex.conj_conj]

lemma LFunction_conj_of_sq_eq_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (s : ℂ) :
    χ.LFunction (starRingEnd ℂ s) = starRingEnd ℂ (χ.LFunction s) := by
  set F : ℂ → ℂ := fun z => starRingEnd ℂ (χ.LFunction (starRingEnd ℂ z))
  have hF_diff : Differentiable ℂ F := fun z =>
    (hasDerivAt_conj_comp (DirichletCharacter.differentiable_LFunction hχ (starRingEnd ℂ z)).hasDerivAt).differentiableAt
  have hF_an : AnalyticOnNhd ℂ F Set.univ := hF_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hev : F =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hU] with z hz
    have hzc : 1 < (starRingEnd ℂ z).re := by simpa using hz
    dsimp only [F]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hzc, DirichletCharacter.LFunction_eq_LSeries χ hz]
    unfold LSeries
    have hsum := χ.LSeriesSummable_of_one_lt_re hzc
    have hmap := Complex.conjCLE.toContinuousLinearMap.map_tsum hsum
    change Complex.conjCLE.toContinuousLinearMap (∑' n, LSeries.term (fun m => χ m) (starRingEnd ℂ z) n) = _
    rw [hmap]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, map_div₀, quadratic_apply_conj χ hsq n]
      congr 1
      have harg : ((n : ℂ)).arg ≠ Real.pi := by
        rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_ne_zero.symm
      have hcp := Complex.cpow_conj (n : ℂ) z harg
      rw [Complex.conj_natCast] at hcp
      have hcp' := congrArg (starRingEnd ℂ) hcp
      simpa using hcp'
  have hEq := hF_an.eqOn_of_preconnected_of_eventuallyEq hL_an isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ s)
  have := congrArg (starRingEnd ℂ) hEq
  simpa [F] using this

lemma three_four_one_zeta_quadratic_re_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]; ring
  have hterm2 : ∀ n, LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]; ring
  have hsum0 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs0
  have hsum1 : Summable (fun n => LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr hterm1
  have hsum2 : Summable (fun n => LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs2).congr hterm2
  have hcomb :
      3 * (negLogDerivZeta (σ : ℂ)).re +
          4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
          (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re =
      (∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
          4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
          LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n)).re := by
    have hre : 3 * (negLogDerivZeta (σ : ℂ)).re +
        4 * (negLogDerivL χ ((σ : ℂ) + I * (t : ℂ))).re +
        (negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * negLogDerivZeta (σ : ℂ) +
        4 * negLogDerivL χ ((σ : ℂ) + I * (t : ℂ)) +
        negLogDerivZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by simp
    rw [hre, negLogDerivZeta_eq_LSeries hs0, negLogDerivL_eq_LSeries χ hs1,
      negLogDerivZeta_eq_LSeries hs2]
    unfold LSeries
    rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1.mul_left 4)).tsum_add hsum2]
  rw [hcomb]
  have hsumm := ((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2
  have heq : (∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
      4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n)).re =
      ∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
      4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hsumm
  rw [heq]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow]
    have hfact : 3 * ((Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)) +
        4 * (χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ))) / (((n : ℝ) ^ σ : ℝ) : ℂ)) +
        (Λ n : ℂ) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) *
        (3 + 4 * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))) + (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    have hnorm2 : ‖(n : ℂ) ^ (-(2 * I * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn]
      have : (-(2 * I * (t : ℂ))).re = 0 := by simp
      rw [this, Real.rpow_zero]
    have hnorm1 : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn]
      have : (-(I * (t : ℂ))).re = 0 := by simp
      rw [this, Real.rpow_zero]
    rcases quadratic_apply_cases χ hsq n with h0 | h1 | hm1
    · rw [h0, zero_mul, mul_zero, add_zero]
      have hre := (abs_le.mp (Complex.abs_re_le_norm ((n : ℂ) ^ (-(2 * I * (t : ℂ)))))).1
      simp only [Complex.add_re, Complex.re_ofNat]
      linarith
    · set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        dsimp only [z]; rw [h1, one_mul, sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
        congr 1; ring
      have hzn : ‖z‖ ≤ 1 := by dsimp only [z]; rw [norm_mul, h1, norm_one, hnorm1, mul_one]
      rw [hz2]
      simpa using three_four_one_complex_nonneg hzn
    · set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        dsimp only [z]
        rw [hm1, neg_one_mul, neg_sq, sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
        congr 1; ring
      have hzn : ‖z‖ ≤ 1 := by dsimp only [z]; rw [norm_mul, hm1, norm_neg, norm_one, hnorm1, mul_one]
      rw [hz2]
      simpa using three_four_one_complex_nonneg hzn

lemma one_add_quadratic_re_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsumZ : Summable (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsumχ : Summable (LSeries.term (fun m => χ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  have hcomb : (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ (σ : ℂ)).re =
      (∑' n, (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ m * (Λ m : ℂ)) (σ : ℂ) n)).re := by
    rw [← Complex.add_re, negLogDerivZeta_eq_LSeries hs, negLogDerivL_eq_LSeries χ hs]
    unfold LSeries
    rw [← hsumZ.tsum_add hsumχ]
  rw [hcomb]
  have hmap := Complex.reCLM.map_tsum (hsumZ.add hsumχ)
  rw [← Complex.reCLM_apply, hmap]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow, Complex.reCLM_apply]
    have hfact : (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) * (1 + χ n) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    simp only [Complex.add_re, Complex.one_re]
    linarith [quadratic_apply_re_ge χ hsq n]

lemma four_char_re_nonneg {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] [NeZero (Nat.lcm d₁ d₂)]
    (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂)
    (hsq₁ : χ₁ ^ 2 = 1) (hsq₂ : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ₁ (σ : ℂ)).re +
        (negLogDerivL χ₂ (σ : ℂ)).re + (negLogDerivL (DirichletCharacter.mul χ₁ χ₂) (σ : ℂ)).re := by
  set ψ := DirichletCharacter.mul χ₁ χ₂
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsumZ : Summable (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsum1 : Summable (LSeries.term (fun m => χ₁ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ₁.LSeriesSummable_twist_vonMangoldt hs
  have hsum2 : Summable (LSeries.term (fun m => χ₂ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ₂.LSeriesSummable_twist_vonMangoldt hs
  have hsum3 : Summable (LSeries.term (fun m => ψ m * (Λ m : ℂ)) (σ : ℂ)) :=
    ψ.LSeriesSummable_twist_vonMangoldt hs
  have hcomb : (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ₁ (σ : ℂ)).re +
      (negLogDerivL χ₂ (σ : ℂ)).re + (negLogDerivL ψ (σ : ℂ)).re =
      (∑' n, (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ₁ m * (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ₂ m * (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => ψ m * (Λ m : ℂ)) (σ : ℂ) n)).re := by
    have hre : (negLogDerivZeta (σ : ℂ)).re + (negLogDerivL χ₁ (σ : ℂ)).re +
        (negLogDerivL χ₂ (σ : ℂ)).re + (negLogDerivL ψ (σ : ℂ)).re =
        (negLogDerivZeta (σ : ℂ) + negLogDerivL χ₁ (σ : ℂ) +
        negLogDerivL χ₂ (σ : ℂ) + negLogDerivL ψ (σ : ℂ)).re := by simp
    rw [hre, negLogDerivZeta_eq_LSeries hs, negLogDerivL_eq_LSeries χ₁ hs,
      negLogDerivL_eq_LSeries χ₂ hs, negLogDerivL_eq_LSeries ψ hs]
    unfold LSeries
    rw [← hsumZ.tsum_add hsum1, ← (hsumZ.add hsum1).tsum_add hsum2,
      ← ((hsumZ.add hsum1).add hsum2).tsum_add hsum3]
  rw [hcomb]
  have hsumm := ((hsumZ.add hsum1).add hsum2).add hsum3
  have hmap := Complex.reCLM.map_tsum hsumm
  rw [← Complex.reCLM_apply, hmap]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow, Complex.reCLM_apply]
    have hfact : (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ₁ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ₂ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        ψ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) * (1 + χ₁ n + χ₂ n + ψ n) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    by_cases hcop : Nat.Coprime n (Nat.lcm d₁ d₂)
    · have hu : IsUnit (n : ZMod (Nat.lcm d₁ d₂)) := (ZMod.isUnit_iff_coprime n _).mpr hcop
      obtain ⟨u, hu'⟩ := hu
      have hψ_eq : ψ (n : ZMod (Nat.lcm d₁ d₂)) = χ₁ (n : ZMod d₁) * χ₂ (n : ZMod d₂) := by
        dsimp only [ψ, DirichletCharacter.mul]
        rw [← hu', MulChar.mul_apply,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (Nat.dvd_lcm_left d₁ d₂) u,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (Nat.dvd_lcm_right d₁ d₂) u,
          hu', ZMod.cast_natCast (Nat.dvd_lcm_left d₁ d₂), ZMod.cast_natCast (Nat.dvd_lcm_right d₁ d₂)]
      rw [hψ_eq]
      rcases quadratic_apply_cases χ₁ hsq₁ n with h1 | h1 | h1 <;>
        rcases quadratic_apply_cases χ₂ hsq₂ n with h2 | h2 | h2 <;>
        (simp [h1, h2]; try norm_num)
    · have hnu : ¬ IsUnit (n : ZMod (Nat.lcm d₁ d₂)) :=
        fun hu => hcop ((ZMod.isUnit_iff_coprime n _).mp hu)
      rw [MulChar.map_nonunit ψ hnu, add_zero]
      have hnotboth : ¬ Nat.Coprime n d₁ ∨ ¬ Nat.Coprime n d₂ := by
        by_contra hboth
        push Not at hboth
        exact hcop ((hboth.1.mul_right hboth.2).coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂))
      rcases hnotboth with hnc1 | hnc2
      · have hnu1 : ¬ IsUnit (n : ZMod d₁) := fun hu => hnc1 ((ZMod.isUnit_iff_coprime n d₁).mp hu)
        rw [MulChar.map_nonunit χ₁ hnu1]
        simp only [add_zero, Complex.add_re, Complex.one_re]
        linarith [quadratic_apply_re_ge χ₂ hsq₂ n]
      · have hnu2 : ¬ IsUnit (n : ZMod d₂) := fun hu => hnc2 ((ZMod.isUnit_iff_coprime n d₂).mp hu)
        rw [MulChar.map_nonunit χ₂ hnu2]
        simp only [add_zero, Complex.add_re, Complex.one_re]
        linarith [quadratic_apply_re_ge χ₁ hsq₁ n]

lemma mul_ne_one_of_primitive_ne_level {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂)
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive) (hsq₁ : χ₁ ^ 2 = 1) (hne : d₁ ≠ d₂) :
    DirichletCharacter.mul χ₁ χ₂ ≠ 1 := by
  have : NeZero (Nat.lcm d₁ d₂) := ⟨Nat.lcm_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  intro h1
  set ψ₁ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left d₁ d₂) χ₁
  set ψ₂ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right d₁ d₂) χ₂
  have hψ₁_sq : ψ₁ ^ 2 = 1 := by
    dsimp only [ψ₁]
    rw [← map_pow, hsq₁, map_one]
  have hmul : ψ₁ * ψ₂ = 1 := h1
  have heq : ψ₁ = ψ₂ := by
    calc ψ₁ = ψ₁ * 1 := (mul_one _).symm
      _ = ψ₁ * (ψ₁ * ψ₂) := by rw [hmul]
      _ = ψ₁ ^ 2 * ψ₂ := by rw [sq, mul_assoc]
      _ = ψ₂ := by rw [hψ₁_sq, one_mul]
  have hc1 : ψ₁.conductor = d₁ := by
    rw [DirichletCharacter.conductor_changeLevel, hp₁]
  have hc2 : ψ₂.conductor = d₂ := by
    rw [DirichletCharacter.conductor_changeLevel, hp₂]
  exact hne (by rw [← hc1, heq, hc2])

lemma landau_negLogDeriv_le_two_zeros {g : ℂ → ℂ} {s₀ ρ₁ ρ₂ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₁_mem : ρ₁ ∈ Metric.closedBall s₀ r) (hρ₁_zero : g ρ₁ = 0)
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall s₀ r) (hρ₂_zero : g ρ₂ = 0)
    (hρ_ne : ρ₁ ≠ ρ₂) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₁).re / R ^ 2 + (s₀ - ρ₂).re / R ^ 2 -
        (1 / (s₀ - ρ₁)).re - (1 / (s₀ - ρ₂)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := landau_negLogDeriv_full hr hrR hM hg hg0 hbd
  have h1L : ρ₁ ∈ L := hL_cov ρ₁ hρ₁_mem hρ₁_zero
  have h2L : ρ₂ ∈ L := hL_cov ρ₂ hρ₂_mem hρ₂_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nn : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne0, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← blaschkeFactor_logDeriv_center_re hR hρ_ne0]
    exact blaschkeFactor_logDeriv_center_re_nonneg hR hρ_ne0 hρR (hzeros ρ hρ_mem hρ_zero)
  have hsum_one : ∀ (l : List ℂ) (a : ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → a ∈ l → φ a ≤ (l.map φ).sum := by
    intro l a
    induction l with
    | nil => intro _ h; simp at h
    | cons x t ih =>
      intro hl hmem
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | ht
      · have htnn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun y hy => by
          obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hy
          exact hl ρ (List.mem_cons_of_mem _ hρt)
        linarith
      · have hxnn : 0 ≤ φ x := hl x (List.mem_cons_self ..)
        have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem x hρ)) ht
        linarith
  have hsum_two : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₁ ∈ l → ρ₂ ∈ l →
      φ ρ₁ + φ ρ₂ ≤ (l.map φ).sum := by
    intro l
    induction l with
    | nil => intro _ h1 _; simp at h1
    | cons x t ih =>
      intro hl h1 h2
      simp only [List.map_cons, List.sum_cons]
      have hlt : ∀ ρ ∈ t, 0 ≤ φ ρ := fun ρ hρ => hl ρ (List.mem_cons_of_mem x hρ)
      rcases List.mem_cons.mp h1 with rfl | h1t
      · rcases List.mem_cons.mp h2 with heq | h2t
        · exact absurd heq.symm hρ_ne
        · linarith [hsum_one t ρ₂ hlt h2t]
      · rcases List.mem_cons.mp h2 with rfl | h2t
        · linarith [hsum_one t ρ₁ hlt h1t]
        · have hxnn : 0 ≤ φ x := hl x (List.mem_cons_self ..)
          linarith [ih hlt h1t h2t]
  have hpair := hsum_two L hφ_nn h1L h2L
  have hφ_eq : ∀ ρ : ℂ, φ ρ = (1 / (s₀ - ρ)).re - (s₀ - ρ).re / R ^ 2 := fun ρ => by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ)).re = (s₀ - ρ).re / ‖s₀ - ρ‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  rw [hφ_eq ρ₁, hφ_eq ρ₂] at hpair
  linarith

-- ============================================================================
-- Part 3: Landau-Page Zero-Free Region (all 3 cases + B construction)
-- ============================================================================

def lpC0 : ℝ := max (8 * blockC) 80

lemma lpC0_ge_80 : (80 : ℝ) ≤ lpC0 := le_max_right _ _

lemma lpC0_ge_8blockC : 8 * blockC ≤ lpC0 := le_max_left _ _

def lpK : ℝ := 10 * (604 + 20 * Real.log lpC0)

lemma lpK_ge_6040 : (6040 : ℝ) ≤ lpK := by
  have hlog : 0 ≤ Real.log lpC0 := Real.log_nonneg (by linarith [lpC0_ge_80])
  unfold lpK; linarith

lemma lp_log_budget {L : ℝ} (hL : 2 < L) :
    7 + 40 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) < lpK * L / 4 := by
  have hKpos : 0 < lpK := by linarith [lpK_ge_6040]
  have hlog1000 : Real.log (1000 : ℝ) ≤ 10 := by
    have hpow : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1000) hpow
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast at h1; linarith
  have hlogK : Real.log lpK ≤ 10 + lpK / 1000 := by
    have heq : lpK = 1000 * (lpK / 1000) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have hsub := Real.log_le_sub_one_of_pos (show 0 < lpK / 1000 by positivity)
    linarith
  have hlogC0_nn : 0 ≤ Real.log lpC0 := Real.log_nonneg (by linarith [lpC0_ge_80])
  have hstep1 : 7 + 40 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) ≤
      (807 + 40 * Real.log lpC0) + (2 / 25 : ℝ) * lpK + 200 * L := by
    linarith
  have hstep2 : (807 + 40 * Real.log lpC0) + (2 / 25 : ℝ) * lpK + 200 * L <
      (604 + 20 * Real.log lpC0) * L + (1 / 25 : ℝ) * lpK * L := by
    nlinarith [hlogC0_nn, hKpos]
  have hstep3 : (604 + 20 * Real.log lpC0) * L + (1 / 25 : ℝ) * lpK * L =
      (7 / 50 : ℝ) * lpK * L := by
    unfold lpK; ring
  nlinarith [hKpos, hL]

lemma lp_M_ge_one {X : ℝ} (hX : 1 ≤ X) : (1 : ℝ) ≤ lpC0 * lpK ^ 2 * X ^ 5 := by
  have h1 : (1 : ℝ) ≤ lpC0 := by linarith [lpC0_ge_80]
  have h2 : (1 : ℝ) ≤ lpK ^ 2 := by have := lpK_ge_6040; nlinarith
  have h3 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX
  have h12 : (1 : ℝ) ≤ lpC0 * lpK ^ 2 := by nlinarith
  nlinarith

lemma lp_log_M {X : ℝ} (hX : 0 < X) :
    Real.log (lpC0 * lpK ^ 2 * X ^ 5) = Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log X := by
  have hC0 : 0 < lpC0 := by linarith [lpC0_ge_80]
  have hK : 0 < lpK := by linarith [lpK_ge_6040]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hC0.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast; ring

lemma lp_character_ball_setup {N Q : ℕ} [NeZero N] (hQ : 2 ≤ Q) (hN : N ≤ Q * Q)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T t : ℝ} (hT : 2 ≤ T)
    (ht : |t| ≤ 2 * (T + 1)) :
    let X : ℝ := (Q : ℝ) * (T + 4)
    let L : ℝ := Real.log X
    let σ : ℝ := 1 + 1 / (lpK * L)
    let s₀ : ℂ := (σ : ℂ) + I * (t : ℂ)
    let M : ℝ := lpC0 * lpK ^ 2 * X ^ 5
    0 < X ∧ 1 ≤ M ∧ AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall s₀ (1 / 2)) ∧
      χ.LFunction s₀ ≠ 0 ∧
      (∀ z ∈ Metric.closedBall s₀ (1 / 2), ‖χ.LFunction z‖ ≤ M * ‖χ.LFunction s₀‖) ∧
      (∀ ρ ∈ Metric.closedBall s₀ (1 / 4), χ.LFunction ρ = 0 → ρ.re ≤ s₀.re) := by
  intro X L σ s₀ M
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX_ge12 : (12 : ℝ) ≤ X := by dsimp only [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < X := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  have hL_le_X : L ≤ X := (Real.log_le_sub_one_of_pos hX_pos).trans (by linarith)
  have hK_ge : (6040 : ℝ) ≤ lpK := lpK_ge_6040
  have hK_pos : 0 < lpK := by linarith
  have hC0_pos : 0 < lpC0 := by linarith [lpC0_ge_80]
  have hbc_pos : 0 < blockC := by linarith [one_le_blockC]
  set δ := 1 / (lpK * L)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  have hσ2 : σ ≤ 5 / 4 := by dsimp only [σ]; linarith
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_nz : χ.LFunction s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by rw [hs₀_re]; linarith)
  have hAn : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall s₀ (1 / 2)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (Set.subset_univ _)
  have hM_ge1 : 1 ≤ M := lp_M_ge_one (by linarith)
  refine ⟨hX_pos, hM_ge1, hAn, hs₀_nz, ?_, ?_⟩
  · intro z hz
    have htop := norm_LFunction_le_closedBall χ hχ hσ1 hσ2 hz
    have hinv := norm_inv_LFunction_le χ hσ1 t
    have hσ_sub : σ - 1 = δ := by dsimp only [σ, δ]; ring
    rw [hσ_sub] at hinv
    have hinv2 : ‖1 / χ.LFunction s₀‖ ≤ 2 / δ := hinv.trans (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
    have h4t : 4 + |t| ≤ 2 * (T + 4) := by linarith
    have hN_le : (N : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (N : ℝ) ≤ ((Q * Q : ℕ) : ℝ) := by exact_mod_cast hN
      simpa [sq] using this
    have hN2 : (N : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 := by
      calc (N : ℝ) ^ 2 ≤ ((Q : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
        _ = (Q : ℝ) ^ 4 := by ring
    have hprod_le : blockC * (4 + |t|) * (N : ℝ) ^ 2 * (2 / δ) ≤ M := by
      have h1 : 2 / δ = 2 * lpK * L := by dsimp only [δ]; field_simp [hL_pos.ne']
      rw [h1]
      have hQ4 : (Q : ℝ) ^ 4 * (T + 4) ≤ X ^ 4 := by
        dsimp only [X]
        have hT4_3 : (1 : ℝ) ≤ (T + 4) ^ 3 := one_le_pow₀ (by linarith)
        have : (Q : ℝ) ^ 4 * (T + 4) * 1 ≤ (Q : ℝ) ^ 4 * (T + 4) * (T + 4) ^ 3 :=
          mul_le_mul_of_nonneg_left hT4_3 (by positivity)
        linarith [show (Q : ℝ) ^ 4 * (T + 4) * (T + 4) ^ 3 = ((Q : ℝ) * (T + 4)) ^ 4 by ring]
      have hK_le : lpK ≤ lpK ^ 2 := by nlinarith
      have h4b : 4 * blockC ≤ lpC0 := by linarith [lpC0_ge_8blockC, one_le_blockC]
      calc blockC * (4 + |t|) * (N : ℝ) ^ 2 * (2 * lpK * L)
          ≤ blockC * (2 * (T + 4)) * (Q : ℝ) ^ 4 * (2 * lpK * L) := by gcongr
        _ = (4 * blockC) * lpK * ((Q : ℝ) ^ 4 * (T + 4)) * L := by ring
        _ ≤ lpC0 * lpK ^ 2 * X ^ 4 * X := by gcongr
        _ = M := by dsimp only [M]; ring
    have hdiv : ‖χ.LFunction z‖ / ‖χ.LFunction s₀‖ ≤ M := by
      rw [← norm_div, show χ.LFunction z / χ.LFunction s₀ = χ.LFunction z * (1 / χ.LFunction s₀) by ring,
        norm_mul]
      exact (mul_le_mul htop hinv2 (norm_nonneg _) (by positivity)).trans hprod_le
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₀_nz)).mp hdiv
  · intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by rw [hs₀_re] at hgt; linarith) hρ0

lemma lp_negLogDerivL_bound {N Q : ℕ} [NeZero N] (hQ : 2 ≤ Q) (hN : N ≤ Q * Q)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T t : ℝ} (hT : 2 ≤ T)
    (ht : |t| ≤ 2 * (T + 1)) :
    (negLogDerivL χ (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log ((Q : ℝ) * (T + 4))) := by
  obtain ⟨hX_pos, hM_ge1, hAn, hs₀_nz, hbd, hzeros⟩ := lp_character_ball_setup hQ hN χ hχ hT ht
  have hland := landau_negLogDeriv_le (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₀_nz hbd hzeros
  unfold negLogDerivL
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8, lp_log_M hX_pos] at hland
  exact hland

lemma lp_negLogDerivL_bound_one_zero {N Q : ℕ} [NeZero N] (hQ : 2 ≤ Q) (hN : N ≤ Q * Q)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T t : ℝ} (hT : 2 ≤ T)
    (ht : |t| ≤ 2 * (T + 1)) {ρ : ℂ}
    (hρ_mem : ρ ∈ Metric.closedBall (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)) (1 / 4))
    (hρ_zero : χ.LFunction ρ = 0) :
    (negLogDerivL χ (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log ((Q : ℝ) * (T + 4))) + 1 -
        (1 / ((((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)) - ρ)).re := by
  obtain ⟨hX_pos, hM_ge1, hAn, hs₀_nz, hbd, hzeros⟩ := lp_character_ball_setup hQ hN χ hχ hT ht
  set s₀ : ℂ := ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)
  have hland := landau_negLogDeriv_le_one_zero (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₀_nz hbd hzeros hρ_mem hρ_zero
  have herr : (s₀ - ρ).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hρ_mem
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (ρ - s₀)).trans hρ_mem)).1
    rw [Complex.sub_re] at hre ⊢
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
  unfold negLogDerivL
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8, lp_log_M hX_pos] at hland
  linarith

lemma lp_negLogDerivL_bound_two_zeros {N Q : ℕ} [NeZero N] (hQ : 2 ≤ Q) (hN : N ≤ Q * Q)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {T : ℝ} (hT : 2 ≤ T)
    {ρ₁ ρ₂ : ℂ}
    (hρ₁_mem : ρ₁ ∈ Metric.closedBall ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) (1 / 4))
    (hρ₁_zero : χ.LFunction ρ₁ = 0)
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) (1 / 4))
    (hρ₂_zero : χ.LFunction ρ₂ = 0)
    (hρ_ne : ρ₁ ≠ ρ₂) :
    (negLogDerivL χ ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ)).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log ((Q : ℝ) * (T + 4))) + 2 -
        (1 / (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) - ρ₁)).re -
        (1 / (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) - ρ₂)).re := by
  obtain ⟨hX_pos, hM_ge1, hAn, hs₀_nz, hbd, hzeros⟩ :=
    lp_character_ball_setup hQ hN χ hχ hT (t := 0) (by simp; linarith)
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hAn hs₀_nz hbd hzeros
  set s₀ : ℂ := ((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ)
  have hland := landau_negLogDeriv_le_two_zeros (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₀_nz hbd hzeros hρ₁_mem hρ₁_zero hρ₂_mem hρ₂_zero hρ_ne
  have herr1 : (s₀ - ρ₁).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hρ₁_mem
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (ρ₁ - s₀)).trans hρ₁_mem)).1
    rw [Complex.sub_re] at hre ⊢
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
  have herr2 : (s₀ - ρ₂).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hρ₂_mem
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (ρ₂ - s₀)).trans hρ₂_mem)).1
    rw [Complex.sub_re] at hre ⊢
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
  unfold negLogDerivL
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8, lp_log_M hX_pos] at hland
  linarith

lemma lp_negLogDerivZetaReg_bound {Q : ℕ} (hQ : 2 ≤ Q) {T γ : ℝ} (hT : 2 ≤ T)
    (hγ : |γ| ≤ T + 1) :
    (negLogDerivZeta (((1 + 1 / (lpK * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + 2 * I * (γ : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * Real.log ((Q : ℝ) * (T + 4))) +
        (1 / (lpK * Real.log ((Q : ℝ) * (T + 4)))) /
          ((1 / (lpK * Real.log ((Q : ℝ) * (T + 4)))) ^ 2 + 4 * γ ^ 2) := by
  set L := Real.log ((Q : ℝ) * (T + 4))
  set δ := 1 / (lpK * L)
  set σ := 1 + δ
  set s₂ : ℂ := (σ : ℂ) + 2 * I * (γ : ℂ)
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  set X : ℝ := (Q : ℝ) * (T + 4)
  have hX_ge12 : (12 : ℝ) ≤ X := by dsimp only [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < X := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  have hL_le_X : L ≤ X := (Real.log_le_sub_one_of_pos hX_pos).trans (by linarith)
  have hK_ge : (6040 : ℝ) ≤ lpK := lpK_ge_6040
  have hK_pos : 0 < lpK := by linarith
  have hC0_pos : 0 < lpC0 := by linarith [lpC0_ge_80]
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  have hσ2 : σ ≤ 5 / 4 := by dsimp only [σ]; linarith
  have hs₂_re : s₂.re = σ := by simp [s₂]
  have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
  have hs₂_ne1 : s₂ ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs₂_re, Complex.one_re] at this; linarith
  have hs₂_nz_zeta : riemannZeta s₂ ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re]; linarith)
  have hs₂_nz : zetaReg s₂ ≠ 0 := by
    rw [zetaReg_eq_mul_riemannZeta (by rw [hs₂_re]; linarith) hs₂_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hs₂_ne1) hs₂_nz_zeta
  have hAn : AnalyticOnNhd ℂ zetaReg (Metric.closedBall s₂ (1 / 2)) := by
    refine (differentiableOn_zetaReg.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz)).1
    rw [Complex.sub_re, hs₂_re] at hre
    change 0 < z.re; linarith
  set M : ℝ := lpC0 * lpK ^ 2 * X ^ 5
  have hM_ge1 : 1 ≤ M := lp_M_ge_one (by linarith)
  have hbd : ∀ z ∈ Metric.closedBall s₂ (1 / 2), ‖zetaReg z‖ ≤ M * ‖zetaReg s₂‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz)
    have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₂)).trans hz)
    rw [Complex.sub_re, hs₂_re] at hre_diff
    rw [Complex.sub_im, hs₂_im] at him_diff
    have hz_strip := norm_zetaReg_le_strip (by linarith : 1 / 2 ≤ z.re) (by linarith : z.re ≤ 2)
    have hzim : |z.im| + 4 ≤ 2 * (T + 4) := by
      have htri : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by
        simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos two_pos]
      linarith [abs_le.mpr him_diff]
    have hz_top : ‖zetaReg z‖ ≤ 40 * (T + 4) ^ 2 := by
      have hsq : (|z.im| + 4) ^ 2 ≤ (2 * (T + 4)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hzim 2
      linarith [show 10 * (2 * (T + 4)) ^ 2 = 40 * (T + 4) ^ 2 by ring]
    have hs₂_eq : s₂ = (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ) := by dsimp only [s₂]; push_cast; ring
    have hinv_zeta : ‖1 / riemannZeta s₂‖ ≤ 2 / δ := by
      rw [hs₂_eq]
      have h := norm_riemannZeta_and_inv_of_one_lt_re hσ1 (2 * γ)
      have hσ_sub : σ - 1 = δ := by dsimp only [σ]; ring
      rw [hσ_sub] at h
      exact (h.2.1.trans h.2.2).trans (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
    have hsub_ge : δ ≤ ‖s₂ - 1‖ := by
      have h := Complex.abs_re_le_norm (s₂ - 1)
      rw [Complex.sub_re, hs₂_re, Complex.one_re, show σ - 1 = δ by dsimp only [σ]; ring,
        abs_of_pos hδ_pos] at h
      exact h
    have hinv_sub : ‖1 / (s₂ - 1)‖ ≤ 1 / δ := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hδ_pos hsub_ge
    have hinv_reg : ‖1 / zetaReg s₂‖ ≤ 2 / δ ^ 2 := by
      rw [zetaReg_eq_mul_riemannZeta (by rw [hs₂_re]; linarith) hs₂_ne1,
        show (1 : ℂ) / ((s₂ - 1) * riemannZeta s₂) = (1 / (s₂ - 1)) * (1 / riemannZeta s₂) by
          rw [div_mul_div_comm, one_mul],
        norm_mul]
      calc ‖1 / (s₂ - 1)‖ * ‖1 / riemannZeta s₂‖
          ≤ (1 / δ) * (2 / δ) := mul_le_mul hinv_sub hinv_zeta (norm_nonneg _) (by positivity)
        _ = 2 / δ ^ 2 := by ring
    have hprod_le : 40 * (T + 4) ^ 2 * (2 / δ ^ 2) ≤ M := by
      have h1 : 2 / δ ^ 2 = 2 * lpK ^ 2 * L ^ 2 := by dsimp only [δ]; field_simp [hL_pos.ne']
      rw [h1]
      have hT4X : T + 4 ≤ X := by dsimp only [X]; nlinarith
      have hT42 : (T + 4) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hT4X 2
      have hL2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_X 2
      have hX45 : X ^ 4 ≤ X ^ 5 := by
        have : X ^ 4 * 1 ≤ X ^ 4 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [show X ^ 4 * X = X ^ 5 by ring]
      have h80 : (80 : ℝ) ≤ lpC0 := lpC0_ge_80
      calc 40 * (T + 4) ^ 2 * (2 * lpK ^ 2 * L ^ 2)
          = 80 * lpK ^ 2 * ((T + 4) ^ 2 * L ^ 2) := by ring
        _ ≤ lpC0 * lpK ^ 2 * (X ^ 2 * X ^ 2) := by gcongr
        _ = lpC0 * lpK ^ 2 * X ^ 4 := by ring
        _ ≤ M := by dsimp only [M]; gcongr
    have hdiv : ‖zetaReg z‖ / ‖zetaReg s₂‖ ≤ M := by
      rw [← norm_div, show zetaReg z / zetaReg s₂ = zetaReg z * (1 / zetaReg s₂) by ring, norm_mul]
      exact (mul_le_mul hz_top hinv_reg (norm_nonneg _) (by positivity)).trans hprod_le
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₂_nz)).mp hdiv
  have hzeros : ∀ ρ ∈ Metric.closedBall s₂ (1 / 4), zetaReg ρ = 0 → ρ.re ≤ s₂.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    have hρ1 : 1 < ρ.re := by rw [hs₂_re] at hgt; linarith
    have hρne : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    rw [zetaReg_eq_mul_riemannZeta (by linarith) hρne] at hρ0
    exact mul_ne_zero (sub_ne_zero.mpr hρne) (riemannZeta_ne_zero_of_one_le_re hρ1.le) hρ0
  have hland := landau_negLogDeriv_le (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₂_nz hbd hzeros
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8, lp_log_M hX_pos] at hland
  have hrel := negLogDerivZetaReg_eq_sub_pole (by rw [hs₂_re]; linarith) hs₂_ne1 hs₂_nz_zeta
  have hpole_re : (1 / (s₂ - 1)).re = δ / (δ ^ 2 + 4 * γ ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    have hre1 : (s₂ - 1).re = δ := by rw [Complex.sub_re, hs₂_re, Complex.one_re]; dsimp only [σ]; ring
    have him1 : (s₂ - 1).im = 2 * γ := by rw [Complex.sub_im, hs₂_im, Complex.one_im, sub_zero]
    rw [hre1, him1]; ring
  have hzeta_re : (negLogDerivZeta s₂).re = (negLogDerivZetaReg s₂).re + (1 / (s₂ - 1)).re := by
    unfold negLogDerivZeta
    have h1 := congrArg Complex.re hrel
    rw [Complex.sub_re] at h1
    linarith
  rw [hzeta_re, hpole_re]
  unfold negLogDerivZetaReg
  linarith

def lpC : ℝ := 1 / (15 * lpK)

lemma lpC_pos : 0 < lpC := by
  unfold lpC; have := lpK_ge_6040; positivity

lemma lpC_le_quarter : lpC ≤ 1 / 4 := by
  unfold lpC; rw [div_le_div_iff₀ (by linarith [lpK_ge_6040]) (by norm_num)]
  linarith [lpK_ge_6040]

lemma zeroFree_of_sq_ne_one {d Q : ℕ} [NeZero d] (hQ : 2 ≤ Q) (hdQ : d ≤ Q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (hsq : χ ^ 2 ≠ 1) {T : ℝ} (hT : 2 ≤ T)
    {s : ℂ} (hre : 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (him : |s.im| ≤ T + 1) :
    χ.LFunction s ≠ 0 := by
  intro hz
  have hlt1 : s.re < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hge hz
  set L := Real.log ((Q : ℝ) * (T + 4))
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX_ge12 : (12 : ℝ) ≤ (Q : ℝ) * (T + 4) := by nlinarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < (Q : ℝ) * (T + 4) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  set δ := 1 / (lpK * L)
  have hK_ge := lpK_ge_6040
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set σ := 1 + δ
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  set γ := s.im
  set β := s.re
  have h1mβ : 1 - β ≤ δ / 15 := by
    have heq : lpC / L = δ / 15 := by unfold lpC; dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have hdQQ : d ≤ Q * Q := hdQ.trans (Nat.le_mul_self Q)
  have hs_mem : s ∈ Metric.closedBall ((σ : ℂ) + I * (γ : ℂ)) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - ((σ : ℂ) + I * (γ : ℂ)) = (((β - σ : ℝ) : ℂ)) :=
      Complex.ext (by simp [β]) (by simp [γ])
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [σ]; linarith)]
    have hδ_le : δ ≤ 1 / 16 := by
      dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp only [σ]; linarith
  have hb0 : (negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hsub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hsub] at h
  have hb1 := lp_negLogDerivL_bound_one_zero hQ hdQQ χ hχ hT (by linarith [abs_nonneg γ] : |γ| ≤ 2 * (T + 1)) hs_mem hz
  have hb2 := lp_negLogDerivL_bound hQ hdQQ (χ ^ 2) hsq hT (by rw [abs_mul, abs_of_pos two_pos]; linarith : |2 * γ| ≤ 2 * (T + 1))
  have hre_inv : (1 / (((σ : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (σ - β) := by
    have hdiff : ((σ : ℂ) + I * (γ : ℂ)) - s = (((σ - β : ℝ) : ℂ)) :=
      Complex.ext (by simp [β]) (by simp [γ])
    rw [hdiff, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre_inv] at hb1
  have h341 := three_four_one_zeta_negLogDerivL_re_nonneg χ hσ1 γ
  have h2eq : (σ : ℂ) + 2 * I * (γ : ℂ) = (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ) := by push_cast; ring
  rw [h2eq] at h341
  have hbud := lp_log_budget hL_gt2
  have hKL : lpK * L = 1 / δ := by dsimp only [δ]; field_simp [hL_pos.ne']
  rw [hKL] at hbud
  have hσβ_pos : 0 < σ - β := by dsimp only [σ]; linarith
  have hσβ_le : σ - β ≤ (16 / 15 : ℝ) * δ := by dsimp only [σ]; linarith
  have h4ge : 15 / (4 * δ) ≤ 4 / (σ - β) := by
    rw [div_le_div_iff₀ (by positivity) hσβ_pos]; linarith
  have hcomb : 4 / (σ - β) < 13 / (4 * δ) := by
    have h4eq : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
    have h3eq : 3 * (1 / δ) + (1 / δ) / 4 = 13 / (4 * δ) := by ring
    change (negLogDerivL χ ((σ : ℂ) + I * (γ : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) + 1 - 1 / (σ - β) at hb1
    change (negLogDerivL (χ ^ 2) ((σ : ℂ) + I * ((2 * γ : ℝ) : ℂ))).re ≤
      8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) at hb2
    linarith
  have : 15 / (4 * δ) < 13 / (4 * δ) := lt_of_le_of_lt h4ge hcomb
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this
  linarith

lemma zeroFree_of_sq_eq_one_im_ne_zero {d Q : ℕ} [NeZero d] (hQ : 2 ≤ Q) (hdQ : d ≤ Q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) {T : ℝ} (hT : 2 ≤ T)
    {s : ℂ} (hre : 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re)
    (him : |s.im| ≤ T + 1) (him0 : s.im ≠ 0) :
    χ.LFunction s ≠ 0 := by
  intro hz
  have hlt1 : s.re < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hge hz
  set L := Real.log ((Q : ℝ) * (T + 4))
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX_ge12 : (12 : ℝ) ≤ (Q : ℝ) * (T + 4) := by nlinarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < (Q : ℝ) * (T + 4) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  set δ := 1 / (lpK * L)
  have hK_ge := lpK_ge_6040
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 16 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set σ := 1 + δ
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  set γ := s.im
  set β := s.re
  have h1mβ : 1 - β ≤ δ / 15 := by
    have heq : lpC / L = δ / 15 := by unfold lpC; dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have hdQQ : d ≤ Q * Q := hdQ.trans (Nat.le_mul_self Q)
  have hb0 : (negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hsub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hsub] at h
  have hbud := lp_log_budget hL_gt2
  have hKL : lpK * L = 1 / δ := by dsimp only [δ]; field_simp [hL_pos.ne']
  rw [hKL] at hbud
  by_cases hγ_big : δ / 2 < |γ|
  · -- Subcase 2a: |γ| > δ / 2, use 3-4-1 with zetaReg
    have hs_mem : s ∈ Metric.closedBall ((σ : ℂ) + I * (γ : ℂ)) (1 / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : s - ((σ : ℂ) + I * (γ : ℂ)) = (((β - σ : ℝ) : ℂ)) :=
        Complex.ext (by simp [β]) (by simp [γ])
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [σ]; linarith)]
      dsimp only [σ]; linarith
    have hb1 := lp_negLogDerivL_bound_one_zero hQ hdQQ χ hχ hT
      (by linarith [abs_nonneg γ] : |γ| ≤ 2 * (T + 1)) hs_mem hz
    have hre_inv : (1 / (((σ : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (σ - β) := by
      have hdiff : ((σ : ℂ) + I * (γ : ℂ)) - s = (((σ - β : ℝ) : ℂ)) :=
        Complex.ext (by simp [β]) (by simp [γ])
      rw [hdiff, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre_inv] at hb1
    have hb2 := lp_negLogDerivZetaReg_bound hQ hT him
    have hpole_le : δ / (δ ^ 2 + 4 * γ ^ 2) ≤ 1 / (2 * δ) := by
      have hγsq : δ ^ 2 < 4 * γ ^ 2 := by
        have h1 : (δ / 2) ^ 2 < |γ| ^ 2 := by nlinarith
        rw [sq_abs] at h1; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h341 := three_four_one_zeta_quadratic_re_nonneg χ hsq hσ1 γ
    have hσβ_pos : 0 < σ - β := by dsimp only [σ]; linarith
    have hσβ_le : σ - β ≤ (16 / 15 : ℝ) * δ := by dsimp only [σ]; linarith
    have h4ge : 15 / (4 * δ) ≤ 4 / (σ - β) := by
      rw [div_le_div_iff₀ (by positivity) hσβ_pos]; linarith
    have hcomb : 4 / (σ - β) < 15 / (4 * δ) := by
      have h4eq : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
      have hsum : 3 * (1 / δ) + 1 / (2 * δ) + (1 / δ) / 4 = 15 / (4 * δ) := by ring
      change (negLogDerivL χ ((σ : ℂ) + I * (γ : ℂ))).re ≤
        8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) + 1 - 1 / (σ - β) at hb1
      change (negLogDerivZeta ((σ : ℂ) + 2 * I * (γ : ℂ))).re ≤
        8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) + δ / (δ ^ 2 + 4 * γ ^ 2) at hb2
      linarith
    linarith
  · -- Subcase 2b: 0 < |γ| ≤ δ / 2, use ζ(σ) L(σ, χ) with conjugate pair ρ, conj ρ
    push Not at hγ_big
    have hconj_zero : χ.LFunction (starRingEnd ℂ s) = 0 := by
      rw [LFunction_conj_of_sq_eq_one χ hχ hsq s, hz, map_zero]
    have hne_conj : s ≠ starRingEnd ℂ s := by
      intro heq
      have := congrArg Complex.im heq
      simp only [Complex.conj_im] at this
      exact him0 (by linarith)
    have hdist_s : ‖s - (σ : ℂ)‖ ≤ 1 / 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [abs_of_neg (by dsimp only [σ]; linarith)]
      dsimp only [σ]; linarith
    have hs_mem : s ∈ Metric.closedBall (σ : ℂ) (1 / 4) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist_s
    have hsc_mem : starRingEnd ℂ s ∈ Metric.closedBall (σ : ℂ) (1 / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : starRingEnd ℂ s - (σ : ℂ) = starRingEnd ℂ (s - (σ : ℂ)) := by simp
      rw [this, Complex.norm_conj]; exact hdist_s
    have hb2z := lp_negLogDerivL_bound_two_zeros hQ hdQQ χ hχ hT hs_mem hz hsc_mem hconj_zero hne_conj
    have hone := one_add_quadratic_re_nonneg χ hsq hσ1
    have hre1 : (1 / ((σ : ℂ) - s)).re = (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      have h1 : ((σ : ℂ) - s).re = σ - β := by simp [β]
      have h2 : ((σ : ℂ) - s).im = -γ := by simp [γ]
      rw [h1, h2]; ring
    have hre2 : (1 / ((σ : ℂ) - starRingEnd ℂ s)).re = (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      have h1 : ((σ : ℂ) - starRingEnd ℂ s).re = σ - β := by simp [β]
      have h2 : ((σ : ℂ) - starRingEnd ℂ s).im = γ := by simp [γ]
      rw [h1, h2]; ring
    rw [hre1, hre2] at hb2z
    have hlog_nn : 0 ≤ Real.log lpC0 + 2 * Real.log lpK + 5 * L := by
      have h1 : 0 ≤ Real.log lpC0 := Real.log_nonneg (by linarith [lpC0_ge_80])
      have h2 : 0 ≤ Real.log lpK := Real.log_nonneg (by linarith [lpK_ge_6040])
      linarith
    have hub : 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) < 5 / (4 * δ) := by
      have h2eq : (σ - β) / ((σ - β) ^ 2 + γ ^ 2) + (σ - β) / ((σ - β) ^ 2 + γ ^ 2) =
          2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by ring
      have hsum : 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) := by ring
      change (negLogDerivL χ (σ : ℂ)).re ≤
        8 * (Real.log lpC0 + 2 * Real.log lpK + 5 * L) + 2 -
          (σ - β) / ((σ - β) ^ 2 + γ ^ 2) - (σ - β) / ((σ - β) ^ 2 + γ ^ 2) at hb2z
      linarith
    have hx_lo : δ ≤ σ - β := by dsimp only [σ]; linarith
    have hx_hi : σ - β ≤ (16 / 15 : ℝ) * δ := by dsimp only [σ]; linarith
    have hγsq : γ ^ 2 ≤ (1 / 4 : ℝ) * δ ^ 2 := by
      have h1 : |γ| ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [abs_nonneg γ]
      rw [sq_abs] at h1; linarith
    have hden_pos : 0 < (σ - β) ^ 2 + γ ^ 2 := by positivity
    have hden_le : (σ - β) ^ 2 + γ ^ 2 ≤ (1249 / 900 : ℝ) * δ ^ 2 := by
      have h1 : (σ - β) ^ 2 ≤ ((16 / 15 : ℝ) * δ) ^ 2 := by nlinarith
      linarith [show ((16 / 15 : ℝ) * δ) ^ 2 + (1 / 4 : ℝ) * δ ^ 2 = (1249 / 900 : ℝ) * δ ^ 2 by ring]
    have hlb : 5 / (4 * δ) ≤ 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith
    linarith

lemma landau_two_real_zeros_contradiction {d₁ d₂ Q : ℕ} [NeZero d₁] [NeZero d₂]
    (hQ : 2 ≤ Q) (hd₁Q : d₁ ≤ Q) (hd₂Q : d₂ ≤ Q) (hne : d₁ ≠ d₂)
    (χ₁ : DirichletCharacter ℂ d₁) (hp₁ : χ₁.IsPrimitive) (hχ₁ : χ₁ ≠ 1) (hsq₁ : χ₁ ^ 2 = 1)
    (χ₂ : DirichletCharacter ℂ d₂) (hp₂ : χ₂.IsPrimitive) (hχ₂ : χ₂ ≠ 1) (hsq₂ : χ₂ ^ 2 = 1)
    {T : ℝ} (hT : 2 ≤ T)
    {β₁ β₂ : ℝ}
    (hβ₁ : 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ β₁) (hz₁ : χ₁.LFunction (β₁ : ℂ) = 0)
    (hβ₂ : 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ β₂) (hz₂ : χ₂.LFunction (β₂ : ℂ) = 0) :
    False := by
  have : NeZero (Nat.lcm d₁ d₂) := ⟨Nat.lcm_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  have hβ₁_lt : β₁ < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₁ (.inl hχ₁) (by simpa using hge) hz₁
  have hβ₂_lt : β₂ < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₂ (.inl hχ₂) (by simpa using hge) hz₂
  set L := Real.log ((Q : ℝ) * (T + 4))
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX_ge12 : (12 : ℝ) ≤ (Q : ℝ) * (T + 4) := by nlinarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < (Q : ℝ) * (T + 4) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  set δ := 1 / (lpK * L)
  have hK_ge := lpK_ge_6040
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 16 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set σ := 1 + δ
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  have h1mβ₁ : 1 - β₁ ≤ δ / 15 := by
    have heq : lpC / L = δ / 15 := by unfold lpC; dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have h1mβ₂ : 1 - β₂ ≤ δ / 15 := by
    have heq : lpC / L = δ / 15 := by unfold lpC; dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have hmem₁ : (β₁ : ℂ) ∈ Metric.closedBall ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : (β₁ : ℂ) - ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) = (((β₁ - σ : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [σ]; linarith)]
    dsimp only [σ]; linarith
  have hmem₂ : (β₂ : ℂ) ∈ Metric.closedBall ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : (β₂ : ℂ) - ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) = (((β₂ - σ : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp only [σ]; linarith)]
    dsimp only [σ]; linarith
  have hb0 : (negLogDerivZeta (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := negLogDerivZeta_real_le hσ1
    have hsub : σ - 1 = δ := by dsimp only [σ]; ring
    rwa [hsub] at h
  have hb1 := lp_negLogDerivL_bound_one_zero hQ (hd₁Q.trans (Nat.le_mul_self Q)) χ₁ hχ₁ hT
    (by simp; linarith : |(0 : ℝ)| ≤ 2 * (T + 1)) hmem₁ hz₁
  have hb2 := lp_negLogDerivL_bound_one_zero hQ (hd₂Q.trans (Nat.le_mul_self Q)) χ₂ hχ₂ hT
    (by simp; linarith : |(0 : ℝ)| ≤ 2 * (T + 1)) hmem₂ hz₂
  have hmul_ne1 : DirichletCharacter.mul χ₁ χ₂ ≠ 1 :=
    mul_ne_one_of_primitive_ne_level χ₁ χ₂ hp₁ hp₂ hsq₁ hne
  have hlcm_le : Nat.lcm d₁ d₂ ≤ Q * Q :=
    (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos d₁) (NeZero.pos d₂)) (Nat.lcm_dvd_mul d₁ d₂)).trans
      (Nat.mul_le_mul hd₁Q hd₂Q)
  have hb12 := lp_negLogDerivL_bound hQ hlcm_le (DirichletCharacter.mul χ₁ χ₂) hmul_ne1 hT
    (by simp; linarith : |(0 : ℝ)| ≤ 2 * (T + 1))
  have hsimp0 : (σ : ℂ) + I * ((0 : ℝ) : ℂ) = (σ : ℂ) := by simp
  rw [hsimp0] at hb1 hb2 hb12
  have hre1 : (1 / ((σ : ℂ) - (β₁ : ℂ))).re = 1 / (σ - β₁) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : (1 / ((σ : ℂ) - (β₂ : ℂ))).re = 1 / (σ - β₂) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at hb1
  rw [hre2] at hb2
  have hfour := four_char_re_nonneg χ₁ χ₂ hsq₁ hsq₂ hσ1
  have hbud := lp_log_budget hL_gt2
  have hKL : lpK * L = 1 / δ := by dsimp only [δ]; field_simp [hL_pos.ne']
  rw [hKL] at hbud
  have hlog_nn : 0 ≤ Real.log lpC0 + 2 * Real.log lpK + 5 * L := by
    have h1 : 0 ≤ Real.log lpC0 := Real.log_nonneg (by linarith [lpC0_ge_80])
    have h2 : 0 ≤ Real.log lpK := Real.log_nonneg (by linarith [lpK_ge_6040])
    linarith
  have hub : 1 / (σ - β₁) + 1 / (σ - β₂) < 5 / (4 * δ) := by
    have : 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) := by ring
    linarith
  have hlb1 : 15 / (16 * δ) ≤ 1 / (σ - β₁) := by
    rw [div_le_div_iff₀ (by positivity) (by dsimp only [σ]; linarith)]
    dsimp only [σ]; linarith
  have hlb2 : 15 / (16 * δ) ≤ 1 / (σ - β₂) := by
    rw [div_le_div_iff₀ (by positivity) (by dsimp only [σ]; linarith)]
    dsimp only [σ]; linarith
  have : 15 / (8 * δ) < 5 / (4 * δ) := by
    have : 15 / (16 * δ) + 15 / (16 * δ) = 15 / (8 * δ) := by ring
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this
  linarith

theorem landau_page_zeroFree {Q : ℕ} (hQ : 2 ≤ Q) {T : ℝ} (hT : 2 ≤ T) :
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ B ≤ Q ∧
      ∀ (d : ℕ) [NeZero d], 1 ≤ d → d ≤ Q → Nat.Coprime d B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
          ∀ s : ℂ, 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re → |s.im| ≤ T + 1 →
            χ.LFunction s ≠ 0 := by
  by_cases hex : ∃ (d₀ : ℕ) (_ : NeZero d₀) (_ : 1 ≤ d₀ ∧ d₀ ≤ Q) (χ₀ : DirichletCharacter ℂ d₀),
      χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
      ∃ β₀ : ℝ, 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ β₀ ∧ χ₀.LFunction (β₀ : ℂ) = 0
  · obtain ⟨d₀, hd₀_nz, ⟨hd₀1, hd₀Q⟩, χ₀, hp₀, hχ₀, hsq₀, β₀, hβ₀, hz₀⟩ := hex
    have hd₀_ne1 : d₀ ≠ 1 := by
      rintro rfl
      exact hχ₀ (Subsingleton.elim _ _)
    set B := d₀.minFac
    have hB_prime : B.Prime := Nat.minFac_prime hd₀_ne1
    have hB_dvd : B ∣ d₀ := Nat.minFac_dvd d₀
    have hB_le : B ≤ Q := (Nat.minFac_le (by omega)).trans hd₀Q
    refine ⟨B, Or.inr hB_prime, hB_le, ?_⟩
    intro d _ hd1 hdQ hcop χ hp hχ s hre him hz
    by_cases hsq : χ ^ 2 = 1
    · by_cases him0 : s.im = 0
      · have hd_ne : d ≠ d₀ := by
          rintro rfl
          have h1 : B ∣ Nat.gcd d B := Nat.dvd_gcd hB_dvd (dvd_refl B)
          rw [hcop.gcd_eq_one] at h1
          exact hB_prime.ne_one (Nat.dvd_one.mp h1)
        have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simpa using him0)
        rw [hs_eq] at hz
        exact landau_two_real_zeros_contradiction hQ hdQ hd₀Q hd_ne χ hp hχ hsq χ₀ hp₀ hχ₀ hsq₀
          hT hre hz hβ₀ hz₀
      · exact zeroFree_of_sq_eq_one_im_ne_zero hQ hdQ χ hχ hsq hT hre him him0 hz
    · exact zeroFree_of_sq_ne_one hQ hdQ χ hχ hsq hT hre him hz
  · refine ⟨1, Or.inl rfl, by omega, ?_⟩
    intro d hd_nz hd1 hdQ _ χ hp hχ s hre him hz
    by_cases hsq : χ ^ 2 = 1
    · by_cases him0 : s.im = 0
      · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simpa using him0)
        rw [hs_eq] at hz
        exact hex ⟨d, hd_nz, ⟨hd1, hdQ⟩, χ, hp, hχ, hsq, s.re, hre, hz⟩
      · exact zeroFree_of_sq_eq_one_im_ne_zero hQ hdQ χ hχ hsq hT hre him him0 hz
    · exact zeroFree_of_sq_ne_one hQ hdQ χ hχ hsq hT hre him hz

-- ============================================================================
-- Part 4: Borel-Caratheodory log-derivative bound in zero-free rectangle
-- ============================================================================

def lpC_zf : ℝ := lpC / 16

lemma lpC_zf_pos : 0 < lpC_zf := by unfold lpC_zf; have := lpC_pos; positivity

def lpC_M : ℝ :=
  max (1 / lpC_zf + 1) ((16 / lpC) * (Real.log (4 * blockC * (8 / lpC)) + 4))

lemma lpC_M_pos : 0 < lpC_M := by
  unfold lpC_M
  exact lt_of_lt_of_le (by have := lpC_zf_pos; positivity) (le_max_left _ _)

theorem logDeriv_bound_of_zeroFree {d Q : ℕ} [NeZero d] (hQ : 2 ≤ Q) (hdQ : d ≤ Q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) {T : ℝ} (hT : 2 ≤ T)
    (hzf : ∀ z : ℂ, 1 - lpC / Real.log ((Q : ℝ) * (T + 4)) ≤ z.re → |z.im| ≤ T + 1 →
      χ.LFunction z ≠ 0)
    {s : ℂ} (hre_lo : 1 - lpC_zf / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re)
    (_hre_hi : s.re ≤ 2) (him : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
      lpC_M * (Real.log ((Q : ℝ) * (T + 4))) ^ 2 := by
  set L := Real.log ((Q : ℝ) * (T + 4))
  have hQ_ge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  set X : ℝ := (Q : ℝ) * (T + 4)
  have hX_ge12 : (12 : ℝ) ≤ X := by dsimp only [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hL_gt2 : 2 < L := by
    have he2 : Real.exp 2 < X := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) he2)
  have hL_pos : 0 < L := by linarith
  have hL_le_X : L ≤ X := (Real.log_le_sub_one_of_pos hX_pos).trans (by linarith)
  have hs_nz : χ.LFunction s ≠ 0 := by
    apply hzf s _ (by linarith)
    have : lpC_zf ≤ lpC := by unfold lpC_zf; linarith [lpC_pos]
    have := div_le_div_of_nonneg_right this hL_pos.le
    linarith
  refine ⟨hs_nz, ?_⟩
  by_cases hright : 1 + lpC_zf / L ≤ s.re
  · have hs_gt1 : 1 < s.re := by
      have : 0 < lpC_zf / L := div_pos lpC_zf_pos hL_pos
      linarith
    have hs_eq : s = (s.re : ℂ) + I * (s.im : ℂ) := Complex.ext (by simp) (by simp)
    have hbd := norm_negLogDerivL_le_of_one_lt_re χ hs_gt1 s.im
    rw [← hs_eq] at hbd
    unfold negLogDerivL at hbd
    rw [neg_div, norm_neg] at hbd
    have hinv_le : 1 / (s.re - 1) ≤ L / lpC_zf := by
      rw [div_le_div_iff₀ (by linarith) lpC_zf_pos, one_mul]
      have h1 : lpC_zf / L ≤ s.re - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      rw [div_mul_cancel₀ _ hL_pos.ne'] at h2
      linarith
    have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
    have h1_le_L2 : 1 ≤ L ^ 2 := by nlinarith
    calc ‖deriv χ.LFunction s / χ.LFunction s‖
        ≤ 1 / (s.re - 1) + 1 := hbd
      _ ≤ (1 / lpC_zf) * L + 1 := by linarith [show L / lpC_zf = (1 / lpC_zf) * L by ring]
      _ ≤ (1 / lpC_zf) * L ^ 2 + 1 * L ^ 2 := by
          have := mul_le_mul_of_nonneg_left hL_le_L2 (show 0 ≤ 1 / lpC_zf by have := lpC_zf_pos; positivity)
          linarith
      _ = (1 / lpC_zf + 1) * L ^ 2 := by ring
      _ ≤ lpC_M * L ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg L)
  · push Not at hright
    set η : ℝ := lpC / (8 * L)
    have hη_pos : 0 < η := by dsimp only [η]; have := lpC_pos; positivity
    have hη_le : η ≤ 1 / 32 := by
      dsimp only [η]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [lpC_le_quarter]
    set R_open : ℝ := 5 * η
    set R : ℝ := 4 * η
    set r : ℝ := 2 * η
    have hR_open_pos : 0 < R_open := by positivity
    have hR_pos : 0 < R := by positivity
    have hrR : r < R := by dsimp only [r, R]; linarith
    set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + I * (s.im : ℂ)
    have hs₀_re : s₀.re = 1 + η := by simp [s₀]
    have hs₀_im : s₀.im = s.im := by simp [s₀]
    have hball_nz : ∀ z ∈ Metric.ball s₀ R_open, χ.LFunction z ≠ 0 := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz.le)
      have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz.le)
      rw [Complex.sub_re, hs₀_re] at hre_diff
      rw [Complex.sub_im, hs₀_im] at him_diff
      have h4η : 4 * η = lpC / (2 * L) := by dsimp only [η]; ring
      have hz_re : 1 - lpC / L ≤ z.re := by
        have : lpC / (2 * L) ≤ lpC / L := by
          rw [div_le_div_iff₀ (by positivity) hL_pos]; nlinarith [lpC_pos]
        dsimp only [R_open] at hre_diff; linarith
      have hz_im : |z.im| ≤ T + 1 := by
        have htri : |z.im| ≤ |s.im| + |z.im - s.im| := by
          simpa [add_sub_cancel] using abs_add_le s.im (z.im - s.im)
        dsimp only [R_open] at him_diff
        linarith [abs_le.mpr him_diff]
      exact hzf z hz_re hz_im
    have hball_diff : DifferentiableOn ℂ χ.LFunction (Metric.ball s₀ R_open) :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
      exists_holomorphic_log_ball hR_open_pos hball_diff hball_nz
    have hcb_sub : Metric.closedBall s₀ R ⊆ Metric.ball s₀ R_open :=
      Metric.closedBall_subset_ball (by dsimp only [R, R_open]; linarith)
    have hLog_diff_cb : DifferentiableOn ℂ Log (Metric.closedBall s₀ R) := fun z hz =>
      (hLog_d z (hcb_sub hz)).differentiableAt.differentiableWithinAt
    set M_re : ℝ := (Real.log (4 * blockC * (8 / lpC)) + 4) * L
    have hLog_re : ∀ z ∈ Metric.closedBall s₀ R, (Log z).re ≤ M_re := by
      intro z hz
      have hz_ball : z ∈ Metric.ball s₀ R_open := hcb_sub hz
      have h1 : Real.exp (Log z).re = ‖χ.LFunction z / χ.LFunction s₀‖ := by
        rw [← Complex.norm_exp, hLog_exp z hz_ball]
      have hz_cb : z ∈ Metric.closedBall s₀ (1 / 2) :=
        Metric.closedBall_subset_closedBall (by dsimp only [R]; linarith) hz
      have htop := norm_LFunction_le_closedBall χ hχ (by linarith : 1 < 1 + η) (by linarith : 1 + η ≤ 5 / 4) hz_cb
      have hinv := norm_inv_LFunction_le χ (by linarith : 1 < 1 + η) s.im
      have hsub : (1 + η) - 1 = η := by ring
      rw [hsub] at hinv
      have hinv2 : ‖1 / χ.LFunction s₀‖ ≤ 2 / η :=
        hinv.trans (div_le_div_of_nonneg_right (by linarith) hη_pos.le)
      have hratio : ‖χ.LFunction z / χ.LFunction s₀‖ ≤
          (4 * blockC * (8 / lpC)) * X ^ 4 := by
        rw [show χ.LFunction z / χ.LFunction s₀ = χ.LFunction z * (1 / χ.LFunction s₀) by ring, norm_mul]
        have h4s : 4 + |s.im| ≤ T + 4 := by linarith
        have hd2 : (d : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := by
          have hdR : (d : ℝ) ≤ Q := by exact_mod_cast hdQ
          exact pow_le_pow_left₀ (Nat.cast_nonneg d) hdR 2
        have h2η : 2 / η = 2 * (8 / lpC) * L := by
          dsimp only [η]; field_simp [hL_pos.ne', lpC_pos.ne']
        have hQ2T : (Q : ℝ) ^ 2 * (T + 4) ≤ X ^ 3 := by
          dsimp only [X]
          have hQT : (1 : ℝ) ≤ (Q : ℝ) * (T + 4) ^ 2 := by nlinarith
          have : (Q : ℝ) ^ 2 * (T + 4) * 1 ≤ (Q : ℝ) ^ 2 * (T + 4) * ((Q : ℝ) * (T + 4) ^ 2) :=
            mul_le_mul_of_nonneg_left hQT (by positivity)
          linarith [show (Q : ℝ) ^ 2 * (T + 4) * ((Q : ℝ) * (T + 4) ^ 2) = ((Q : ℝ) * (T + 4)) ^ 3 by ring]
        calc ‖χ.LFunction z‖ * ‖1 / χ.LFunction s₀‖
            ≤ (blockC * (4 + |s.im|) * (d : ℝ) ^ 2) * (2 / η) :=
              mul_le_mul htop hinv2 (norm_nonneg _) (by have := one_le_blockC; positivity)
          _ ≤ (blockC * (T + 4) * (Q : ℝ) ^ 2) * (2 * (8 / lpC) * L) := by
              rw [h2η]; have hbc : 0 ≤ blockC := by linarith [one_le_blockC]
              have hc : 0 < 8 / lpC := by have := lpC_pos; positivity
              gcongr
          _ = (2 * blockC * (8 / lpC)) * ((Q : ℝ) ^ 2 * (T + 4)) * L := by ring
          _ ≤ (4 * blockC * (8 / lpC)) * X ^ 3 * X := by
              have hbc : 0 < blockC := by linarith [one_le_blockC]
              have hc : 0 < 8 / lpC := by have := lpC_pos; positivity
              have h24 : 2 * blockC * (8 / lpC) ≤ 4 * blockC * (8 / lpC) := by nlinarith
              gcongr
          _ = (4 * blockC * (8 / lpC)) * X ^ 4 := by ring
      have hpos_r : 0 < ‖χ.LFunction z / χ.LFunction s₀‖ := by
        rw [norm_div]
        exact div_pos (norm_pos_iff.mpr (hball_nz z hz_ball))
          (norm_pos_iff.mpr (hball_nz s₀ (Metric.mem_ball_self hR_open_pos)))
      have hlog_eq : (Log z).re = Real.log ‖χ.LFunction z / χ.LFunction s₀‖ := by
        rw [← h1, Real.log_exp]
      rw [hlog_eq]
      have hlog_le := Real.log_le_log hpos_r hratio
      rw [Real.log_mul (by have := one_le_blockC; have := lpC_pos; positivity) (by positivity),
        Real.log_pow] at hlog_le
      push_cast at hlog_le
      have hA_nn : 0 ≤ Real.log (4 * blockC * (8 / lpC)) := by
        apply Real.log_nonneg
        have h1 : 1 ≤ blockC := one_le_blockC
        have h2 : 1 ≤ 8 / lpC := by rw [one_le_div lpC_pos]; linarith [lpC_le_quarter]
        nlinarith
      dsimp only [M_re, L]
      nlinarith
    have hs_dist : ‖s - s₀‖ ≤ r := by
      have hdiff : s - s₀ = (((s.re - (1 + η) : ℝ) : ℂ)) :=
        Complex.ext (by simp [hs₀_re]) (by simp [hs₀_im])
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h1 : lpC_zf / L = η / 2 := by unfold lpC_zf; dsimp only [η]; ring
      dsimp only [r]; constructor <;> linarith
    have hs_ball : s ∈ Metric.ball s₀ R_open := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp only [r, R_open] at hs_dist ⊢; linarith
    have hbc := borelCaratheodory_deriv_le hR_pos hrR hLog_diff_cb hLog_re hs_dist
    rw [(hLog_d s hs_ball).deriv, hLog0, Complex.zero_re, sub_zero] at hbc
    have hcoef : 2 * R / (R - r) ^ 2 * M_re =
        ((16 / lpC) * (Real.log (4 * blockC * (8 / lpC)) + 4)) * L ^ 2 := by
      dsimp only [R, r, M_re, η]
      field_simp [hL_pos.ne', lpC_pos.ne']; ring
    rw [hcoef] at hbc
    exact hbc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg L))

-- ============================================================================
-- Part 5: Perron contour shift assembly to target H1
-- ============================================================================

private lemma poly_exp_sqrt_absorb (k : ℕ) {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ x : ℕ in atTop, K * (√(Real.log (x : ℝ))) ^ k ≤ Real.exp (a * √(Real.log (x : ℝ))) := by
  have hu : Tendsto (fun x : ℕ => √(Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun u : ℝ => (a * u) ^ k * Real.exp (-(a * u))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun u : ℝ => (|K| / a ^ k) * ((a * u) ^ k * Real.exp (-(a * u))))
      atTop (nhds 0) := by
    simpa using h1.const_mul (|K| / a ^ k)
  filter_upwards [hu.eventually (h2.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))),
    hu.eventually (eventually_ge_atTop (0 : ℝ))] with x hsmall hu0
  set u := √(Real.log (x : ℝ))
  have hrew : (|K| / a ^ k) * ((a * u) ^ k * Real.exp (-(a * u))) =
      |K| * u ^ k / Real.exp (a * u) := by
    rw [mul_pow, Real.exp_neg]
    field_simp [(pow_pos ha k).ne', (Real.exp_pos (a * u)).ne']
  rw [hrew] at hsmall
  have h3 : |K| * u ^ k ≤ Real.exp (a * u) := by
    have := (div_le_iff₀ (Real.exp_pos (a * u))).mp hsmall
    linarith only [this]
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hu0 k)).trans h3

private lemma character_sum_small {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {y x : ℕ} (hx : 1 ≤ x) (hy : (y : ℝ) ≤ √(x : ℝ)) (hyx : y ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
      √(x : ℝ) * Real.log (x : ℝ) := by
  calc ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖
      ≤ ∑ n ∈ Finset.Icc 1 y, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 y, Real.log (x : ℝ) := by
        apply Finset.sum_le_sum; intro n hn
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        refine (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans ?_
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        apply Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        exact_mod_cast (Finset.mem_Icc.mp hn).2.trans hyx
    _ ≤ √(x : ℝ) * Real.log (x : ℝ) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hy (Real.log_nonneg (by exact_mod_cast hx))

private lemma perron_term1 {X u c_T c₂ c_zf C_M L a M y : ℝ}
    (hXpos : 0 < X) (hu_pos : 0 < u)
    (hc_T_pos : 0 < c_T) (hc₂_eq : c₂ = c_T / 2) (hc_zf_pos : 0 < c_zf) (hc_zf_eq : c_zf = 16 * c_T ^ 2)
    (hC_M_pos : 0 < C_M) (hL_pos : 0 < L) (hL_le : L ≤ 2 * c_T * u)
    (ha_eq : a = 1 - c_zf / L) (ha_half : 1 / 2 ≤ a)
    (hy_pos : 0 < y) (hyX : y ≤ X) (hlogy_ge : (1 / 2 : ℝ) * u ^ 2 ≤ Real.log y)
    (hM_nn : 0 ≤ M) (hM_le : M ≤ 4 * C_M * c_T ^ 2 * u ^ 2)
    (habs1 : 4 * 16 * C_M * c_T ^ 2 * u ^ 2 ≤ Real.exp (c₂ * u)) :
    2 * Real.exp (c_T * u) * (M * y ^ a / a) ≤ (1 / 4 : ℝ) * X * Real.exp (-c₂ * u) := by
  have ha_pos : 0 < a := by linarith
  have hcancel : Real.exp (c₂ * u) * Real.exp (-c₂ * u) = 1 := by rw [← Real.exp_add]; simp
  have hya : y ^ a ≤ X * Real.exp (-(4 * c_T * u)) := by
    rw [Real.rpow_def_of_pos hy_pos]
    have hstep : Real.log y * a = Real.log y - (c_zf / L) * Real.log y := by rw [ha_eq]; ring
    rw [hstep, Real.exp_sub, Real.exp_log hy_pos, div_eq_mul_inv, ← Real.exp_neg]
    have hexp_ge : 4 * c_T * u ≤ (c_zf / L) * Real.log y := by
      have hq : 8 * c_T / u ≤ c_zf / L := by
        rw [hc_zf_eq, div_le_div_iff₀ hu_pos hL_pos]
        nlinarith only [hc_T_pos, hL_le]
      calc 4 * c_T * u = (8 * c_T / u) * ((1 / 2 : ℝ) * u ^ 2) := by
            field_simp [hu_pos.ne']; ring
        _ ≤ (c_zf / L) * Real.log y :=
            mul_le_mul hq hlogy_ge (by positivity) (by positivity)
    exact mul_le_mul hyX (Real.exp_le_exp.mpr (neg_le_neg hexp_ge)) (Real.exp_pos _).le hXpos.le
  have hTya : Real.exp (c_T * u) * y ^ a ≤ X * Real.exp (-(3 * c_T * u)) := by
    calc Real.exp (c_T * u) * y ^ a ≤ Real.exp (c_T * u) * (X * Real.exp (-(4 * c_T * u))) :=
          mul_le_mul_of_nonneg_left hya (Real.exp_pos _).le
      _ = X * (Real.exp (c_T * u) * Real.exp (-(4 * c_T * u))) := by ring
      _ = X * Real.exp (-(3 * c_T * u)) := by rw [← Real.exp_add]; congr 2; ring
  have hdiv_a : M * y ^ a / a ≤ 2 * (M * y ^ a) := by
    rw [div_le_iff₀ ha_pos]
    have hnn : 0 ≤ M * y ^ a := mul_nonneg hM_nn (Real.rpow_nonneg hy_pos.le a)
    nlinarith only [ha_half, hnn]
  have hexp_3 : Real.exp (-(3 * c_T * u)) ≤ Real.exp (-c₂ * u) * Real.exp (-c₂ * u) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; rw [hc₂_eq]; nlinarith only [hc_T_pos, hu_pos]
  have h1 : 16 * C_M * c_T ^ 2 * u ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (c₂ * u) := by linarith only [habs1]
  calc 2 * Real.exp (c_T * u) * (M * y ^ a / a)
      ≤ 2 * Real.exp (c_T * u) * (2 * (M * y ^ a)) := mul_le_mul_of_nonneg_left hdiv_a (by positivity)
    _ = 4 * M * (Real.exp (c_T * u) * y ^ a) := by ring
    _ ≤ 4 * (4 * C_M * c_T ^ 2 * u ^ 2) * (X * Real.exp (-(3 * c_T * u))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hTya (by positivity) (by positivity)
    _ = (16 * C_M * c_T ^ 2 * u ^ 2) * X * Real.exp (-(3 * c_T * u)) := by ring
    _ ≤ (16 * C_M * c_T ^ 2 * u ^ 2) * X * (Real.exp (-c₂ * u) * Real.exp (-c₂ * u)) :=
        mul_le_mul_of_nonneg_left hexp_3 (by positivity)
    _ ≤ ((1 / 4 : ℝ) * Real.exp (c₂ * u)) * X * (Real.exp (-c₂ * u) * Real.exp (-c₂ * u)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hXpos.le) (by positivity)
    _ = (1 / 4 : ℝ) * X * (Real.exp (c₂ * u) * Real.exp (-c₂ * u)) * Real.exp (-c₂ * u) := by ring
    _ = (1 / 4 : ℝ) * X * Real.exp (-c₂ * u) := by rw [hcancel, mul_one]

private lemma perron_term2 {X u c_T c₂ C_M a b M y : ℝ}
    (hXpos : 0 < X) (hc₂_eq : c₂ = c_T / 2) (hC_M_pos : 0 < C_M)
    (ha_half : 1 / 2 ≤ a) (hb_le2 : b ≤ 2) (_hba : a ≤ b)
    (hy_pos : 0 < y) (hyX : y ≤ X) (hyb_eq : y ^ b = y * Real.exp 1)
    (hM_nn : 0 ≤ M) (hM_le : M ≤ 4 * C_M * c_T ^ 2 * u ^ 2)
    (habs2 : 4 * 48 * C_M * c_T ^ 2 * u ^ 2 ≤ Real.exp (c₂ * u)) :
    2 * (b - a) * (M * y ^ b / Real.exp (c_T * u)) ≤ (1 / 4 : ℝ) * X * Real.exp (-c₂ * u) := by
  have hcancel : Real.exp (c₂ * u) * Real.exp (-c₂ * u) = 1 := by rw [← Real.exp_add]; simp
  have hinvT : 1 / Real.exp (c_T * u) = Real.exp (-c₂ * u) * Real.exp (-c₂ * u) := by
    rw [hc₂_eq, ← Real.exp_add, one_div, ← Real.exp_neg]; congr 1; ring
  have hyb_le : y ^ b ≤ 3 * X := by
    rw [hyb_eq]; nlinarith only [hy_pos, hyX, Real.exp_one_lt_three]
  have h1 : M * y ^ b ≤ (4 * C_M * c_T ^ 2 * u ^ 2) * (3 * X) :=
    mul_le_mul hM_le hyb_le (Real.rpow_nonneg hy_pos.le b) (by positivity)
  have h2 : M * y ^ b * (1 / Real.exp (c_T * u)) ≤
      (4 * C_M * c_T ^ 2 * u ^ 2) * (3 * X) * (1 / Real.exp (c_T * u)) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : 48 * C_M * c_T ^ 2 * u ^ 2 ≤ (1 / 4 : ℝ) * Real.exp (c₂ * u) := by linarith only [habs2]
  calc 2 * (b - a) * (M * y ^ b / Real.exp (c_T * u))
      = (2 * (b - a)) * (M * y ^ b * (1 / Real.exp (c_T * u))) := by rw [div_eq_mul_one_div]
    _ ≤ (2 * 2) * ((4 * C_M * c_T ^ 2 * u ^ 2) * (3 * X) * (1 / Real.exp (c_T * u))) :=
        mul_le_mul (by linarith only [ha_half, hb_le2]) h2 (by positivity) (by norm_num)
    _ = (48 * C_M * c_T ^ 2 * u ^ 2) * X * (Real.exp (-c₂ * u) * Real.exp (-c₂ * u)) := by
        rw [hinvT]; ring
    _ ≤ ((1 / 4 : ℝ) * Real.exp (c₂ * u)) * X * (Real.exp (-c₂ * u) * Real.exp (-c₂ * u)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hXpos.le) (by positivity)
    _ = (1 / 4 : ℝ) * X * (Real.exp (c₂ * u) * Real.exp (-c₂ * u)) * Real.exp (-c₂ * u) := by ring
    _ = (1 / 4 : ℝ) * X * Real.exp (-c₂ * u) := by rw [hcancel, mul_one]

private lemma perron_term3 {X u c_T c₂ C_perr y : ℝ}
    (hXpos : 0 < X) (hu2 : u ^ 2 = Real.log X) (hc₂_eq : c₂ = c_T / 2)
    (hy_gt2 : 2 < y) (hyX : y ≤ X) (hlogy_le : Real.log y ≤ u ^ 2)
    (hC_perr : 0 < C_perr) (hlog4 : 4 ≤ Real.log X)
    (habs3 : 4 * 4 * C_perr * u ^ 4 ≤ Real.exp (c₂ * u)) :
    C_perr * (y * Real.log (2 * y) ^ 2 / Real.exp (c_T * u)) ≤ (1 / 4 : ℝ) * X * Real.exp (-c₂ * u) := by
  have hy_pos : 0 < y := by linarith only [hy_gt2]
  have hcancel : Real.exp (c₂ * u) * Real.exp (-c₂ * u) = 1 := by rw [← Real.exp_add]; simp
  have hinvT : 1 / Real.exp (c_T * u) = Real.exp (-c₂ * u) * Real.exp (-c₂ * u) := by
    rw [hc₂_eq, ← Real.exp_add, one_div, ← Real.exp_neg]; congr 1; ring
  have hlog2y : Real.log (2 * y) ≤ 2 * u ^ 2 := by
    rw [Real.log_mul (by norm_num) hy_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith only [hlog2, hlogy_le, hu2, hlog4]
  have hlog2y_sq : Real.log (2 * y) ^ 2 ≤ 4 * u ^ 4 := by
    have hnn : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith only [hy_gt2])
    have h := pow_le_pow_left₀ hnn hlog2y 2
    linarith only [h, show (2 * u ^ 2) ^ 2 = 4 * u ^ 4 by ring]
  have h1 : 4 * C_perr * u ^ 4 ≤ (1 / 4 : ℝ) * Real.exp (c₂ * u) := by linarith only [habs3]
  have h2 : y * Real.log (2 * y) ^ 2 ≤ X * (4 * u ^ 4) :=
    mul_le_mul hyX hlog2y_sq (sq_nonneg _) hXpos.le
  calc C_perr * (y * Real.log (2 * y) ^ 2 / Real.exp (c_T * u))
      = C_perr * (y * Real.log (2 * y) ^ 2) * (1 / Real.exp (c_T * u)) := by ring
    _ ≤ C_perr * (X * (4 * u ^ 4)) * (1 / Real.exp (c_T * u)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC_perr.le) (by positivity)
    _ = (4 * C_perr * u ^ 4) * X * (Real.exp (-c₂ * u) * Real.exp (-c₂ * u)) := by rw [hinvT]; ring
    _ ≤ ((1 / 4 : ℝ) * Real.exp (c₂ * u)) * X * (Real.exp (-c₂ * u) * Real.exp (-c₂ * u)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hXpos.le) (by positivity)
    _ = (1 / 4 : ℝ) * X * (Real.exp (c₂ * u) * Real.exp (-c₂ * u)) * Real.exp (-c₂ * u) := by ring
    _ = (1 / 4 : ℝ) * X * Real.exp (-c₂ * u) := by rw [hcancel, mul_one]

private lemma perron_term4 {X u c₂ y : ℝ}
    (hXpos : 0 < X) (hu_pos : 0 < u) (hu2 : u ^ 2 = Real.log X)
    (h4c2 : 4 * c₂ ≤ u)
    (hlogy_le : Real.log y ≤ u ^ 2) (habs4 : 4 * u ^ 2 ≤ Real.exp (c₂ * u)) :
    Real.log y ≤ (1 / 4 : ℝ) * X * Real.exp (-c₂ * u) := by
  have hsub : 2 * c₂ * u ≤ u ^ 2 := by nlinarith only [h4c2, hu_pos]
  have hX_ge : Real.exp (2 * c₂ * u) ≤ X := by
    rw [← Real.exp_log hXpos, ← hu2]; exact Real.exp_le_exp.mpr hsub
  have h2 : Real.log y ≤ (1 / 4 : ℝ) * Real.exp (c₂ * u) := by linarith only [hlogy_le, habs4]
  have h3 : Real.exp (c₂ * u) = Real.exp (2 * c₂ * u) * Real.exp (-c₂ * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3] at h2
  have h4 : (1 / 4 : ℝ) * (Real.exp (2 * c₂ * u) * Real.exp (-c₂ * u)) ≤
      (1 / 4 : ℝ) * (X * Real.exp (-c₂ * u)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_ge (Real.exp_pos _).le) (by norm_num)
  linarith only [h2, h4]

private lemma perron_large_y_combine {X u c_T c₂ c_zf C_M L a b M C_perr y : ℝ}
    (hXpos : 0 < X) (hu_pos : 0 < u) (hu2 : u ^ 2 = Real.log X)
    (hc_T_pos : 0 < c_T) (hc₂_eq : c₂ = c_T / 2) (hc_zf_pos : 0 < c_zf) (hc_zf_eq : c_zf = 16 * c_T ^ 2)
    (hC_M_pos : 0 < C_M)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * c_T * u)
    (ha_eq : a = 1 - c_zf / L) (ha_half : 1 / 2 ≤ a)
    (hb_le2 : b ≤ 2) (hba : a ≤ b)
    (hy_gt2 : 2 < y) (hyX : y ≤ X)
    (hlogy_ge : (1 / 2 : ℝ) * u ^ 2 ≤ Real.log y) (hlogy_le : Real.log y ≤ u ^ 2)
    (hyb_eq : y ^ b = y * Real.exp 1)
    (hM_nn : 0 ≤ M) (hM_le : M ≤ 4 * C_M * c_T ^ 2 * u ^ 2)
    (hC_perr : 0 < C_perr) (h4c2 : 4 * c₂ ≤ u) (hlog4 : 4 ≤ Real.log X)
    (habs1 : 4 * 16 * C_M * c_T ^ 2 * u ^ 2 ≤ Real.exp (c₂ * u))
    (habs2 : 4 * 48 * C_M * c_T ^ 2 * u ^ 2 ≤ Real.exp (c₂ * u))
    (habs3 : 4 * 4 * C_perr * u ^ 4 ≤ Real.exp (c₂ * u))
    (habs4 : 4 * u ^ 2 ≤ Real.exp (c₂ * u)) :
    let T := Real.exp (c_T * u)
    2 * T * (M * y ^ a / a) + 2 * (b - a) * (M * y ^ b / T) +
      C_perr * (y * Real.log (2 * y) ^ 2 / T) + Real.log y ≤
      X * Real.exp (-c₂ * u) := by
  have hy_pos : 0 < y := by linarith only [hy_gt2]
  have h1 := perron_term1 hXpos hu_pos hc_T_pos hc₂_eq hc_zf_pos hc_zf_eq hC_M_pos
    hL_pos hL_le ha_eq ha_half hy_pos hyX hlogy_ge hM_nn hM_le habs1
  have h2 := perron_term2 hXpos hc₂_eq hC_M_pos ha_half hb_le2 hba hy_pos hyX hyb_eq hM_nn hM_le habs2
  have h3 := perron_term3 hXpos hu2 hc₂_eq hy_gt2 hyX hlogy_le hC_perr hlog4 habs3
  have h4 := perron_term4 hXpos hu_pos hu2 h4c2 hlogy_le habs4
  dsimp only
  linarith only [h1, h2, h3, h4]

theorem landau_page_H1 :
    (∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
        ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
          ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) → Nat.Coprime d B →
            ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
                C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x))) := by
  obtain ⟨C_perr, hC_perr, hPerron⟩ :=
    exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized
  set c_T : ℝ := √lpC_zf / 4 with hc_T_def
  have hc_T_pos : 0 < c_T := by
    dsimp only [c_T]; have := lpC_zf_pos; positivity
  have hc_zf_eq : lpC_zf = 16 * c_T ^ 2 := by
    dsimp only [c_T]
    rw [div_pow, Real.sq_sqrt lpC_zf_pos.le]; ring
  set c₁ : ℝ := c_T / 4 with hc₁_def
  set c₂ : ℝ := c_T / 2 with hc₂_def
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁₂ : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith
  refine ⟨c₁, c₂, 1, hc₁_pos, hc₁₂, one_pos, ?_⟩
  have hlog_top : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu_top : Tendsto (fun x : ℕ => √(Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_top
  have hexp_c1 : Tendsto (fun x : ℕ => Real.exp (c₁ * √(Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hu_top.const_mul_atTop hc₁_pos)
  have hexp_cT : Tendsto (fun x : ℕ => Real.exp (c_T * √(Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hu_top.const_mul_atTop hc_T_pos)
  filter_upwards [
    eventually_ge_atTop 100,
    hlog_top.eventually (eventually_ge_atTop (4 : ℝ)),
    hu_top.eventually (eventually_ge_atTop (max (4 * lpC_zf / c_T + 1) (max (4 / c_T) (4 * c₂)))),
    hexp_c1.eventually (eventually_ge_atTop (4 : ℝ)),
    hexp_cT.eventually (eventually_ge_atTop (4 : ℝ)),
    poly_exp_sqrt_absorb 2 (a := c₂) (by positivity) (4 * 16 * lpC_M * c_T ^ 2),
    poly_exp_sqrt_absorb 2 (a := c₂) (by positivity) (4 * 48 * lpC_M * c_T ^ 2),
    poly_exp_sqrt_absorb 4 (a := c₂) (by positivity) (4 * 4 * C_perr),
    poly_exp_sqrt_absorb 2 (a := c₂) (by positivity) 4]
    with x hx100 hlog4 hu_big hexp1_4 hexpT_4 habs1 habs2 habs3 habs4
  set X : ℝ := (x : ℝ)
  set u : ℝ := √(Real.log X)
  have hXpos : 0 < X := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log X := by linarith
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
  have hu2 : u ^ 2 = Real.log X := Real.sq_sqrt hlog_pos.le
  set Q : ℕ := ⌊Real.exp (c₁ * u)⌋₊
  set T : ℝ := Real.exp (c_T * u)
  have hQ_le : (Q : ℝ) ≤ Real.exp (c₁ * u) := Nat.floor_le (Real.exp_pos _).le
  have hQ_ge2 : 2 ≤ Q := by
    have hlt := Nat.lt_floor_add_one (Real.exp (c₁ * u))
    have : (2 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hT_ge2 : 2 ≤ T := by linarith
  have hT_pos : 0 < T := Real.exp_pos _
  set L : ℝ := Real.log ((Q : ℝ) * (T + 4))
  have hL_ge : c_T * u ≤ L := by
    have h1 : T ≤ (Q : ℝ) * (T + 4) := by
      have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
      nlinarith
    have h2 := Real.log_le_log hT_pos h1
    rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hL_le : L ≤ 2 * c_T * u := by
    have hT4 : T + 4 ≤ 2 * T := by linarith
    have h2e : (2 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * c_T * u) := by
      have hu1 : 4 / c_T ≤ u := (le_max_left _ _).trans (le_max_right _ _ |>.trans hu_big)
      have h1 : (1 : ℝ) ≤ (3 / 4 : ℝ) * c_T * u := by
        have := mul_le_mul_of_nonneg_left hu1 hc_T_pos.le
        rw [mul_div_cancel₀ _ hc_T_pos.ne'] at this; linarith
      exact (by linarith : (2 : ℝ) ≤ (3 / 4 : ℝ) * c_T * u + 1).trans (Real.add_one_le_exp _)
    have hprod : (Q : ℝ) * (T + 4) ≤ Real.exp (2 * c_T * u) := by
      calc (Q : ℝ) * (T + 4)
          ≤ Real.exp (c₁ * u) * (2 * T) := mul_le_mul hQ_le hT4 (by linarith) (Real.exp_pos _).le
        _ = 2 * (Real.exp (c₁ * u) * Real.exp (c_T * u)) := by dsimp only [T]; ring
        _ ≤ Real.exp ((3 / 4 : ℝ) * c_T * u) * Real.exp ((c₁ + c_T) * u) := by
            rw [← Real.exp_add, ← add_mul]; gcongr
        _ = Real.exp (2 * c_T * u) := by
            rw [← Real.exp_add]; congr 1; dsimp only [c₁]; ring
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    have hlog := Real.log_le_log (mul_pos hQpos (by linarith)) hprod
    rwa [Real.log_exp] at hlog
  obtain ⟨B, hBprime, hBQ, hzf⟩ := landau_page_zeroFree hQ_ge2 hT_ge2
  refine ⟨B, hBprime, (Nat.cast_le.mpr hBQ).trans hQ_le, ?_⟩
  intro d hd1 hd_exp hcop χ hp hχ y hyx
  have : NeZero d := ⟨by omega⟩
  have hdQ : d ≤ Q := Nat.le_floor hd_exp
  rw [one_mul]
  by_cases hysmall : (y : ℝ) ≤ √X
  · have htriv := character_sum_small χ (by omega) hysmall hyx
    have hsq_eq : √X = X * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXpos]
      conv_rhs => rw [← Real.exp_log hXpos]
      rw [← Real.exp_add, hu2]; congr 1; ring
    have hdec : Real.exp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X ≤ Real.exp (-c₂ * u) := by
      have h4c2 : 4 * c₂ ≤ u := (le_max_right _ _).trans (le_max_right _ _ |>.trans hu_big)
      have hsub : 2 * c₂ * u ≤ (1 / 2 : ℝ) * u ^ 2 := by nlinarith
      have h1 : Real.log X ≤ Real.exp (c₂ * u) := by
        rw [← hu2]; linarith [habs4, pow_nonneg hu_pos.le 2]
      calc Real.exp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X
          ≤ Real.exp (-(2 * c₂ * u)) * Real.exp (c₂ * u) := by
            gcongr; linarith
        _ = Real.exp (-c₂ * u) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖
        ≤ √X * Real.log X := htriv
      _ = X * (Real.exp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X) := by rw [hsq_eq]; ring
      _ ≤ X * Real.exp (-c₂ * u) := mul_le_mul_of_nonneg_left hdec hXpos.le
  · push Not at hysmall
    have hy_gt2 : 2 < y := by
      have hsq10 : (10 : ℝ) ≤ √X := by
        have : (100 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hx100
        calc (10 : ℝ) = √100 := by norm_num
          _ ≤ √X := Real.sqrt_le_sqrt this
      have : (2 : ℝ) < (y : ℝ) := by linarith
      exact_mod_cast this
    have hyR_pos : 0 < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hyX : (y : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hyx
    have hlogy_ge : (1 / 2 : ℝ) * u ^ 2 ≤ Real.log (y : ℝ) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr hXpos) hysmall.le
      rw [Real.log_sqrt hXpos.le, ← hu2] at h
      linarith
    have hlogy_le : Real.log (y : ℝ) ≤ u ^ 2 := by
      rw [hu2]; exact Real.log_le_log hyR_pos hyX
    set a : ℝ := 1 - lpC_zf / L
    set b : ℝ := optimizedPerronLine y
    set M : ℝ := lpC_M * L ^ 2
    have ha_ge_half : 1 / 2 ≤ a := by
      have h1 : 4 * lpC_zf / c_T ≤ u := by
        have := (le_max_left _ _).trans hu_big; linarith
      have h2 : 2 * lpC_zf ≤ L := by
        have := mul_le_mul_of_nonneg_left h1 hc_T_pos.le
        rw [mul_div_cancel₀ _ hc_T_pos.ne'] at this; linarith
      have h3 : lpC_zf / L ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
      dsimp only [a]; linarith
    have ha_pos : 0 < a := by linarith
    have hb_gt1 : 1 < b := optimizedPerronLine_gt_one hy_gt2
    have hb_le2 : b ≤ 2 := optimizedPerronLine_le_two hy_gt2
    have hab : a ≤ b := by
      have : a ≤ 1 := by dsimp only [a]; linarith [div_pos lpC_zf_pos hL_pos]
      linarith
    have hM_nn : 0 ≤ M := by dsimp only [M]; have := lpC_M_pos; positivity
    have hrect : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ T →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M := fun s h1 h2 h3 =>
      logDeriv_bound_of_zeroFree hQ_ge2 hdQ χ hχ hT_ge2 (hzf d hd1 hdQ hcop χ hp hχ)
        h1 (h2.trans hb_le2) h3
    have hshift := BVRect.shift χ hy_gt2 hχ ha_pos hab hT_pos hM_nn hrect
    have hperr := hPerron d χ y hy_gt2 T hT_pos
    have htri := norm_sub_le (explicitFormulaVerticalIntegral χ y b T)
      (explicitFormulaVerticalIntegral χ y b T - characterChebyshevHalfSum y χ)
    rw [sub_sub_cancel] at htri
    have hep := BVRect.endpoint χ (by omega : 1 ≤ y)
    have hM_le : M ≤ 4 * lpC_M * c_T ^ 2 * u ^ 2 := by
      dsimp only [M]
      have hL2 : L ^ 2 ≤ (2 * c_T * u) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le 2
      have h1 := mul_le_mul_of_nonneg_left hL2 lpC_M_pos.le
      linarith [show lpC_M * (2 * c_T * u) ^ 2 = 4 * lpC_M * c_T ^ 2 * u ^ 2 by ring]
    have h4c2 : 4 * c₂ ≤ u := (le_max_right _ _).trans (le_max_right _ _ |>.trans hu_big)
    have hcomb := perron_large_y_combine hXpos hu_pos hu2 hc_T_pos hc₂_def lpC_zf_pos hc_zf_eq
      lpC_M_pos hL_pos hL_le rfl ha_ge_half hb_le2 hab (by exact_mod_cast hy_gt2) hyX
      hlogy_ge hlogy_le (rpow_optimizedPerronLine_eq hy_gt2) hM_nn hM_le hC_perr h4c2 hlog4
      habs1 habs2 habs3 habs4
    dsimp only at hcomb
    linarith only [hep, htri, hperr, hshift, hcomb]

end LandauPage

end

/-
# Weighted progression discrepancy from Landau–Page

The conductor correction and character orthogonality are adapted from
`Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1` in
lefttosolve2/open-math-agents (blob 70883b8fb4d5d10e819c55622cdb81d3e639402d,
@my-other-github-account). The source credits OpenAI, openai/math
3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
-/

namespace Erdos1057

open scoped BigOperators Classical


private theorem ioc_zero_eq_icc_one (y : ℕ) : Finset.Ioc 0 y = Finset.Icc 1 y := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

private theorem psi_eq_ioc (y : ℕ) :
    Chebyshev.psi (y : ℝ) = ∑ n ∈ Finset.Ioc 0 y, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi, Nat.floor_natCast]

private noncomputable def characterPrefix (y : ℕ) {d : ℕ}
    (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 y, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)

private noncomputable def characterError (y : ℕ) {d : ℕ}
    (χ : DirichletCharacter ℂ d) : ℂ :=
  characterPrefix y χ - if χ = 1 then (Chebyshev.psi (y : ℝ) : ℂ) else 0

private theorem character_prefix_orthogonality (y d : ℕ) [NeZero d] :
    (∑ χ : DirichletCharacter ℂ d, characterPrefix y χ) =
      (d.totient : ℂ) *
        ((∑ n ∈ (Finset.Ioc 0 y).filter (fun n => n % d = 1 % d), ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  have he (n : ℕ) : (1 : ZMod d) = (n : ZMod d) ↔ n % d = 1 % d := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact eq_comm
  have hsum (n : ℕ) :
      (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)) =
        if n % d = 1 % d then (d.totient : ℂ) else 0 := by
    simpa only [he, map_one, ZMod.inv_one, one_mul] using
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod d))
        (n : ZMod d)
  unfold characterPrefix
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hsum]
  simp only [Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

private theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^(Nat.log 2 X):ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]
private theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one
private theorem characterPrefix_primitive_difference (x : ℕ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖characterPrefix x χ-characterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 x:ℝ)*Real.log q := by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _ = ‖∑ n∈Finset.Ioc 0 x,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := by
      congr 1
      simp only [characterPrefix,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ n∈Finset.Ioc 0 x,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(Finset.Ioc 0 x).filter (fun n => ¬Nat.Coprime n q),ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq
private theorem characterError_primitive_difference (x : ℕ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖characterError x χ-characterError x χ.primitiveCharacter‖≤
      (Nat.log 2 x:ℝ)*Real.log q := by
  have he : characterError x χ-characterError x χ.primitiveCharacter=
      characterPrefix x χ-characterPrefix x χ.primitiveCharacter := by
    simp only [characterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact characterPrefix_primitive_difference x hq χ
private theorem characterError_le_primitive (x : ℕ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖characterError x χ‖≤‖characterError x χ.primitiveCharacter‖+
      (Nat.log 2 x:ℝ)*Real.log q := by
  have hn := norm_add_le (characterError x χ.primitiveCharacter)
    (characterError x χ-characterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (characterError_primitive_difference x hq χ) _)
private theorem principal_characterError (y d : ℕ) [NeZero d] :
    characterError y (1 : DirichletCharacter ℂ d).primitiveCharacter = 0 := by
  rw [characterError, if_pos DirichletCharacter.primitiveCharacter_one]
  rw [characterPrefix, psi_eq_ioc, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro n _
  have hn : (n : ZMod (1 : DirichletCharacter ℂ d).conductor) = 1 := by
    rw [DirichletCharacter.conductor_one]
    exact Subsingleton.elim _ _
  rw [hn, map_one, one_mul, sub_self]

/-- A primitive-character bound of size `M` for the divisors of `d` gives one weighted
progression bound at `y`. The finite correction comes from prime powers with prime dividing
`d`. -/
theorem weighted_discrepancy_of_primitive_bound {d y : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 ≤ M)
    (hprim : ∀ q : ℕ, 1 ≤ q → q ∣ d →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤ M) :
    |(∑ n ∈ (Finset.Ioc 0 y).filter (fun n => n % d = 1 % d), ArithmeticFunction.vonMangoldt n) -
        Chebyshev.psi (y : ℝ) / (d.totient : ℝ)| ≤ M + (Nat.log 2 y : ℝ) * Real.log d := by
  let : NeZero d := ⟨ne_of_gt hd⟩
  let P : ℝ := ∑ n ∈ (Finset.Ioc 0 y).filter (fun n => n % d = 1 % d), ArithmeticFunction.vonMangoldt n
  change |P - Chebyshev.psi (y : ℝ) / (d.totient : ℝ)| ≤ _
  have hphi : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hphiC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  have hbound (χ : DirichletCharacter ℂ d) : ‖characterError y χ‖ ≤
      M + (Nat.log 2 y : ℝ) * Real.log d := by
    apply (characterError_le_primitive y hd χ).trans
    apply add_le_add_left
    by_cases hχ : χ = 1
    · subst χ
      rw [principal_characterError, norm_zero]
      exact hM
    · have hχ' : χ.primitiveCharacter ≠ 1 :=
        mt (primitiveCharacter_eq_one_iff hd χ).mp hχ
      have h := hprim χ.conductor (Nat.succ_le_of_lt (Nat.pos_of_dvd_of_pos
        χ.conductor_dvd_level hd)) χ.conductor_dvd_level χ.primitiveCharacter
        χ.primitiveCharacter_isPrimitive hχ'
      simpa only [characterError, characterPrefix, if_neg hχ', sub_zero,
        ioc_zero_eq_icc_one, mul_comm] using h
  have horth : (∑ χ : DirichletCharacter ℂ d, characterError y χ) =
      (d.totient : ℂ) * ((P - Chebyshev.psi (y : ℝ) / (d.totient : ℝ) : ℝ) : ℂ) := by
    simp only [characterError, Finset.sum_sub_distrib, character_prefix_orthogonality]
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
    · rw [if_pos rfl]
      dsimp only [P]
      push_cast
      field_simp
    · intro χ _ hχ
      exact if_neg hχ
    · simp
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  apply le_of_mul_le_mul_left _ hphi
  calc
    (d.totient : ℝ) * |P - Chebyshev.psi (y : ℝ) / (d.totient : ℝ)|
        = ‖∑ χ : DirichletCharacter ℂ d, characterError y χ‖ := by
          rw [horth, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ χ : DirichletCharacter ℂ d, ‖characterError y χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, (M + (Nat.log 2 y : ℝ) * Real.log d) :=
          Finset.sum_le_sum fun χ _ => hbound χ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

private theorem cast_log_two_le (y : ℕ) :
    (Nat.log 2 y : ℝ) ≤ Real.log (y : ℝ) / Real.log 2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hy : y = 0
  · simp [hy, Nat.log_zero_right]
  · have h := Nat.pow_log_le_self 2 hy
    have hc : (2 : ℝ) ^ Nat.log 2 y ≤ (y : ℝ) := by exact_mod_cast h
    have hlog := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ h₂).2 hlog

/-- Fixed-scale Landau–Page input. The same exceptional integer `E` and the same error
scale `x` work for every prefix `y ≤ x`. -/
theorem weighted_discrepancy_of_landauPage {x d E : ℕ} {c₁ c₂ C : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d)
    (hdX : (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))))
    (hcop : d.Coprime E)
    (hLP : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) →
      q.Coprime E → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ y ≤ x, ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        C * (x : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ)))) :
    ∀ y ≤ x, |(∑ n ∈ (Finset.Ioc 0 y).filter (fun n => n % d = 1 % d), ArithmeticFunction.vonMangoldt n) -
        Chebyshev.psi (y : ℝ) / (d.totient : ℝ)| ≤
      C * (x : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) +
        Real.log (d : ℝ) * Real.log (y : ℝ) / Real.log 2 := by
  intro y hy
  apply (weighted_discrepancy_of_primitive_bound hd
    (M := C * (x : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))))
    (by positivity) ?_).trans
  · apply add_le_add_right
    calc
      _ ≤ (Real.log (y : ℝ) / Real.log 2) * Real.log (d : ℝ) :=
        mul_le_mul_of_nonneg_right (cast_log_two_le y) (Real.log_natCast_nonneg d)
      _ = _ := by ring
  · intro q hq hqd χ hprimitive hnonprincipal
    have hqX : (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) :=
      (show (q : ℝ) ≤ (d : ℝ) by exact_mod_cast Nat.le_of_dvd hd hqd).trans hdX
    exact hLP q hq hqX (Nat.Coprime.of_dvd_left hqd hcop) χ hprimitive hnonprincipal y hy

/-- The uniform progression estimate retains the exceptional integer from the
primitive-character Landau–Page estimate. Its input matches the reduction hypothesis
`Green46.green_46.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1`. -/
theorem eventual_weighted_discrepancy_of_landauPage
    (hLP : ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧
      ∀ᶠ x : ℕ in Filter.atTop, ∃ E : ℕ, (E = 1 ∨ E.Prime) ∧
        (E : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) ∧
        ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) →
          d.Coprime E → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
          ∀ y ≤ x, ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            C * (x : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ)))) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧
      ∀ᶠ x : ℕ in Filter.atTop, ∃ E : ℕ, (E = 1 ∨ E.Prime) ∧
        (E : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) ∧
        ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (x : ℝ))) →
          d.Coprime E → ∀ y ≤ x,
          |(∑ n ∈ (Finset.Ioc 0 y).filter (fun n => n % d = 1 % d), ArithmeticFunction.vonMangoldt n) -
              Chebyshev.psi (y : ℝ) / (d.totient : ℝ)| ≤
            C * (x : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (x : ℝ))) +
              Real.log (d : ℝ) * Real.log (y : ℝ) / Real.log 2 := by
  obtain ⟨c₁, c₂, C, hc₁, hc₂, hC, hLP⟩ := hLP
  refine ⟨c₁, c₂, C, hc₁, hc₂, hC, hLP.mono fun x hx => ?_⟩
  obtain ⟨E, hE, hEX, hchar⟩ := hx
  exact ⟨E, hE, hEX, fun _ hd hdX hcop =>
    weighted_discrepancy_of_landauPage hC.le (Nat.zero_lt_of_lt hd) hdX hcop hchar⟩

end Erdos1057

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3_H2_R1.H1 :=
  Erdos1057.eventual_weighted_discrepancy_of_landauPage LandauPage.landau_page_H1
