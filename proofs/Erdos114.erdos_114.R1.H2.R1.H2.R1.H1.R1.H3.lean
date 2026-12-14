import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- ===== EHP.RealSlices =====


section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg Complex.im hc

theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}

theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, Multiset.mem_toFinset, Polynomial.mem_roots hs,
    Polynomial.IsRoot, realSlice_eval]

theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))

/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [Set.ncard_coe_finset]
    exact sliceIntersection_count_le p u h⟩

theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)

theorem countable_zero_slice_directions (n : ℕ) (hn : 0   <   n) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩

/-- The exceptional directions are countable. Outside them every offset has
a nonzero slice and at most `natDegree p` distinct intersection parameters. -/
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0   <   p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).Finite ∧
      (sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).ncard ≤ 
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), Real.sin ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      Real.sin ((p.natDegree : ℝ) * θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul, mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
def normalProjection (θ : ℝ) (z : ℂ) : ℝ := (Complex.exp (-(θ:ℂ)*Complex.I)*z).im
def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)
def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u*(t:ℂ)))
theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I) = z := by
  let w := Complex.exp (-(θ : ℂ) * Complex.I) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective g := by
    intro x y hxy
    exact Complex.ofReal_injective (add_right_cancel
      (mul_left_cancel₀ (Complex.exp_ne_zero _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (Complex.exp ((θ : ℂ) * Complex.I)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, Set.mem_ofPred_eq, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

theorem affine_real_membership (w w₀ u : ℂ) (hu : u ≠ 0) :
    w ∈ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)) ↔ (u⁻¹ * (w - w₀)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hu]
  · intro h
    let a := u⁻¹ * (w - w₀)
    have ha : (a.re : ℂ) = a := by
      apply Complex.ext
      · rfl
      · simp [a, h]
    refine ⟨a.re, ?_⟩
    change w₀ + u * (a.re : ℂ) = w
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    ring

def affineLinePolynomial (p : ℂ[X]) (w₀ u : ℂ) : ℂ[X] := C u⁻¹ * (p - C w₀)

theorem affineLinePolynomial_natDegree (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    (affineLinePolynomial p w₀ u).natDegree = p.natDegree := by
  simp [affineLinePolynomial, natDegree_C_mul (inv_ne_zero hu), natDegree_sub_C]

theorem affineLinePolynomial_real_inverse (p : ℂ[X]) (w₀ u : ℂ) (hu : u ≠ 0) :
    {z : ℂ | ((affineLinePolynomial p w₀ u).eval z).im = 0} = affineRealInverse p w₀ u := by
  ext z
  simp only [affineLinePolynomial, eval_mul, eval_C, eval_sub, Set.mem_ofPred_eq,
    affineRealInverse, Set.mem_preimage, affine_real_membership _ _ _ hu]

def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (Complex.exp (-(φ : ℂ) * Complex.I) * f x).im = 0}.encard : ℝ≥0∞)

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
    ((x : ℂ) + (h : ℂ) * Complex.I))) φ

theorem polynomialAngularCount_eq_intersections (P : ℂ[X]) (φ θ h : ℝ) :
    polynomialAngularCount P φ θ h =
      curveIntersectionCount (affineRealInverse P 0
        (Complex.exp ((φ : ℂ) * Complex.I))) θ h := by
  have he : affineRealInverse P 0 (Complex.exp ((φ : ℂ) * Complex.I)) =
      {z : ℂ | ((C (Complex.exp (-(φ : ℂ) * Complex.I)) * P).eval z).im = 0} := by
    ext z
    simp only [affineRealInverse, Set.mem_preimage, Set.mem_ofPred_eq,
      affine_real_membership _ _ _ (Complex.exp_ne_zero _), sub_zero,
      eval_mul, eval_C]
    rw [← Complex.exp_neg]
    congr 3
    ring
  rw [he, polynomial_intersection_count_eq]
  unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters
  simp only [eval_mul, eval_C]


end
end EHP
-- ===== EHP.SliceRolle =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- Iterated Rolle's theorem counts distinct real roots, so it remains
valid in the presence of tangencies and repeated critical points. -/
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [Function.iterate_succ_apply']
    omega

/-- Two distinct real zeros of a cubic force a nonnegative discriminant.
The statement also allows a vanishing cubic coefficient. -/
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _

theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr   <   0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  linarith

theorem real_root_count_le_of_cubic_derivative (S : ℝ[X]) (k : ℕ) (P : Cubic ℝ)
    (hderiv : derivative^[k] S = P.toPoly) (hd : P.discr   <   0) :
    S.roots.toFinset.card ≤ k + 1 := by
  have hR := real_root_count_le_iterated_derivative S k
  rw [hderiv] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  omega

theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp

/-- The cubic test forces two missing geometric intersections when
the number of differentiations is `natDegree p - 3`. -/
theorem intersection_count_le_of_cubic_derivative (p : ℂ[X]) (θ h : ℝ) (k : ℕ)
    (P : Cubic ℝ) (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hderiv : derivative^[k] (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h) = P.toPoly)
    (hd : P.discr   <   0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (k + 1 : ℕ) := by
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast real_root_count_le_of_cubic_derivative _ k P hderiv hd

end EHP
end
end

-- ===== EHP.SliceCubic =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, imaginaryPart_derivative]

theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring

theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * Complex.I))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]

/-- The actual cubic left by differentiating a real slice `n-3` times.
No numerical surrogate for its coefficients is used. -/
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩

theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0)
    (hd : (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h).discr   <   0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (Complex.exp ((θ : ℂ) * Complex.I)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh

/-- The manuscript's expanded discriminant identity is an exact real
polynomial identity, including degenerate coefficient configurations. -/
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit

end EHP
end
end

-- ===== EHP.GeneralSlices =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem realSlice_top_coeff_general (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (p.leadingCoeff * u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * Complex.I) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * Complex.I))
    (by rw [hl]; decide)
  rw [hl, mul_one, leadingCoeff_linear hu] at hc
  exact congrArg Complex.im hc

theorem countable_sine_zero_directions (n : ℕ) (hn : 0   <   n) (α : ℝ) :
    {θ : ℝ | Real.sin ((n : ℝ) * θ + α) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * Real.pi - α) / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hθ
  refine ⟨k, (div_eq_iff hnz).mpr ?_⟩
  linarith

theorem ae_realSlice_ne_zero_general (p : ℂ[X]) (hn : 0   <   p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h ≠ 0 := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hae : ∀ᵐ θ : ℝ, Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_sine_zero_directions p.natDegree hn p.leadingCoeff.arg).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (p.leadingCoeff * Complex.exp ((θ : ℂ) * Complex.I) ^ p.natDegree).im =
      ‖p.leadingCoeff‖ * Real.sin ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.leadingCoeff]
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p.leadingCoeff.arg : ℂ) * Complex.I +
        (p.natDegree : ℂ) * ((θ : ℂ) * Complex.I) =
        (((p.natDegree : ℝ) * θ + p.leadingCoeff.arg : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    rw [Complex.mul_im]
    simp only [Complex.ofReal_im, zero_mul, Complex.ofReal_re, add_zero,
      Complex.exp_ofReal_mul_I_im]
  intro h hz
  have H := realSlice_top_coeff_general p (Complex.exp_ne_zero ((θ : ℂ) * Complex.I)) h
  rw [he, hz, coeff_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hlead) hθ) H.symm

theorem ae_polynomial_intersection_bound_general (p : ℂ[X]) (hn : 0   <   p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_ne_zero_general p hn] with θ hθ
  intro h
  rw [polynomial_intersection_count_eq_root_card p θ h (hθ h)]
  exact_mod_cast sliceIntersection_count_le p (Complex.exp ((θ : ℂ) * Complex.I)) h

end EHP
end
end


namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]

def sampledLineDeficit (G : ℂ[X]) (k : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
    (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h

theorem angular_count_eq_slice_root_count (G : ℂ[X]) (φ θ h : ℝ)
    (hs : realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h ≠ 0) :
    polynomialAngularCount G φ θ h =
      ((realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
        (Complex.exp ((θ : ℂ)*Complex.I)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomialAngularCount_eq_intersections,
    ← affineLinePolynomial_real_inverse G 0 _ (Complex.exp_ne_zero _),
    polynomial_intersection_count_eq_root_card _ θ h hs]

theorem angular_count_eq_top_of_zero_slice (G : ℂ[X]) (φ θ h : ℝ)
    (hs : realSlice (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h = 0) :
    polynomialAngularCount G φ θ h = ⊤ := by
  rw [polynomialAngularCount_eq_intersections,
    ← affineLinePolynomial_real_inverse G 0 _ (Complex.exp_ne_zero _),
    polynomial_intersection_count_eq]
  have he : sliceIntersectionParameters
      (affineLinePolynomial G 0 (Complex.exp ((φ : ℂ)*Complex.I)))
      (Complex.exp ((θ : ℂ)*Complex.I)) h = univ := by
    ext x
    simp only [sliceIntersectionParameters, mem_setOf_eq, mem_univ, iff_true]
    rw [← realSlice_eval, hs, eval_zero]
  rw [he]
  simp

theorem realSlice_sampled_derivative (F G : ℂ[X]) (k : ℕ) (hk : 0   <   k)
    (L : ℝ) (hder : derivative^[k] F = C (L : ℂ)*G) (w₀ : ℂ) (ψ θ h : ℝ) :
    derivative^[k] (realSlice (affineLinePolynomial F w₀
      (Complex.exp ((ψ : ℂ)*Complex.I))) (Complex.exp ((θ : ℂ)*Complex.I)) h) =
      C L * realSlice (affineLinePolynomial G 0
        (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I)))
          (Complex.exp ((θ : ℂ)*Complex.I)) h := by
  have he : Complex.exp ((θ : ℂ)*Complex.I)^k *
      (Complex.exp ((ψ : ℂ)*Complex.I))⁻¹ =
        (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [realSlice_iterated_derivative]
  simp only [affineLinePolynomial, iterate_derivative_C_mul, iterate_derivative_sub,
    iterate_derivative_C hk, sub_zero, hder, mul_comp, C_comp]
  rw [show C (Complex.exp ((θ : ℂ)*Complex.I)^k) *
      (C (Complex.exp ((ψ : ℂ)*Complex.I))⁻¹ *
        (C (L : ℂ)*G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
          C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I)))) =
      C (L : ℂ)*(C ((Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))⁻¹)*
        G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
          C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I))) by
      calc
        _ = C (L : ℂ)*((C (Complex.exp ((θ : ℂ)*Complex.I)^k)*
            C ((Complex.exp ((ψ : ℂ)*Complex.I))⁻¹))*
            G.comp (C (Complex.exp ((θ : ℂ)*Complex.I))*X+
              C (Complex.exp ((θ : ℂ)*Complex.I)*(h : ℂ)*Complex.I))) := by ring
        _ = _ := by rw [← C_mul, he]]
  rw [imaginaryPart_C_ofReal_mul]
  simp only [realSlice, mul_comp, C_comp, C_0, sub_zero]

theorem sampled_missing_intersections_le (F G : ℂ[X])
    (hF : F.Monic) (hn : 0   <   F.natDegree) (k : ℕ) (hk : 0   <   k)
    (L : ℝ) (hL : L ≠ 0) (hder : derivative^[k] F = C (L : ℂ)*G)
    (hdeg : G.natDegree+k = F.natDegree) (w₀ : ℂ) (ψ : ℝ) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      (G.natDegree : ℝ≥0∞)-polynomialAngularCount G (ψ-(k : ℝ)*θ) θ h ≤ 
        (F.natDegree : ℝ≥0∞)-curveIntersectionCount
          (affineRealInverse F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))) θ h := by
  let A := affineLinePolynomial F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))
  have hAdeg : A.natDegree = F.natDegree :=
    affineLinePolynomial_natDegree F _ _ (Complex.exp_ne_zero _)
  filter_upwards [ae_realSlice_ne_zero_general A (by simpa [hAdeg] using hn)] with θ hθ
  intro h
  let B := affineLinePolynomial G 0 (Complex.exp (((ψ-(k : ℝ)*θ : ℝ) : ℂ)*Complex.I))
  let u := Complex.exp ((θ : ℂ)*Complex.I)
  by_cases hB : realSlice B u h = 0
  · rw [angular_count_eq_top_of_zero_slice G _ θ h hB]
    simp
  · rw [angular_count_eq_slice_root_count G _ θ h hB,
      ← affineLinePolynomial_real_inverse F w₀ _ (Complex.exp_ne_zero _),
      polynomial_intersection_count_eq_root_card A θ h (hθ h)]
    have hS := sliceIntersection_count_le A u h
    rw [hAdeg] at hS
    have hT := sliceIntersection_count_le B u h
    have hBdeg : B.natDegree = G.natDegree := affineLinePolynomial_natDegree G _ _ (Complex.exp_ne_zero _)
    rw [hBdeg] at hT
    have hr := real_root_count_le_iterated_derivative (realSlice A u h) k
    rw [realSlice_sampled_derivative F G k hk L hder w₀ ψ θ h,
      roots_C_mul _ hL] at hr
    change (realSlice A u h).roots.toFinset.card ≤ 
      (realSlice B u h).roots.toFinset.card+k at hr
    change (G.natDegree : ℝ≥0∞)-((realSlice B u h).roots.toFinset.card : ℝ≥0∞) ≤ 
      (F.natDegree : ℝ≥0∞)-((realSlice A u h).roots.toFinset.card : ℝ≥0∞)
    rw [← ENNReal.natCast_sub, ← ENNReal.natCast_sub]
    exact_mod_cast (by omega : G.natDegree-(realSlice B u h).roots.toFinset.card ≤ 
      F.natDegree-(realSlice A u h).roots.toFinset.card)


end
end EHP

namespace EHP
noncomputable section
open Polynomial MeasureTheory Filter Set Complex Finset
open scoped Topology ENNReal NNReal
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0
def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

theorem monicIteratedDerivative_centered (F : ℂ[X]) (hF : F.Monic)
    (hcenter : IsCentered F) (k : ℕ) (hk : k   <   F.natDegree) :
    IsCentered (monicIteratedDerivative F k) := by
  change (monicIteratedDerivative F k).coeff ((monicIteratedDerivative F k).natDegree-1) = 0
  rw [monicIteratedDerivative_natDegree F hF k hk.le,
    monicIteratedDerivative, coeff_C_mul, coeff_iterate_derivative,
    show F.natDegree-k-1+k = F.natDegree-1 by omega]
  change F.coeff (F.natDegree-1) = 0 at hcenter
  rw [hcenter, smul_zero, mul_zero]

theorem monicIteratedDerivative_identity (F : ℂ[X]) (k : ℕ) (hk : k ≤ F.natDegree) :
    derivative^[k] F = C (F.natDegree.descFactorial k : ℂ)*monicIteratedDerivative F k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end
end EHP


namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ j, w j * ‖1 / (z - ξ j)‖) -
    ‖∑ j, w j • (1 / (z - ξ j))‖

def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ *
    ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)

theorem weightedRootDefect_mul {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (a z : ℂ) :
    weightedRootDefect (fun j => a * ξ j) w (a * z) =
      ‖a‖⁻¹ * weightedRootDefect ξ w z := by
  have he (j : Fin m) : 1 / (a * z - a * ξ j) =
      a⁻¹ * (1 / (z - ξ j)) := by
    rw [← mul_sub]
    simp [div_eq_mul_inv, mul_comm]
  have hs : (∑ j, w j • (a⁻¹ * (1 / (z - ξ j)))) =
      a⁻¹ * ∑ j, w j • (1 / (z - ξ j)) := by
    simp only [← mul_smul_comm, Finset.mul_sum]
  unfold weightedRootDefect
  simp_rw [he]
  rw [hs, norm_mul]
  simp only [norm_mul, norm_inv]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lintegral_complex_positive_scale (f : ℂ → ℝ≥0∞) (r : ℝ) (hr : 0  <  r) :
    (∫⁻ z : ℂ, f ((r : ℂ) * z)) =
      ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ z : ℂ, f z := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit
  have H := e.toMeasurableEquiv.measurableEmbedding.lintegral_map
      (μ := (volume : Measure ℂ)) f
  change (∫⁻ z, f z ∂Measure.map (fun z : ℂ => r • z) volume) =
    ∫⁻ z : ℂ, f (r • z) at H
  rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure] at H
  simpa only [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr)),
    smul_eq_mul, Complex.real_smul] using H.symm

theorem weightedRootEnergy_positive_scale {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (r : ℝ) (hr : 0  <  r) :
    weightedRootEnergy (fun j => (r : ℂ) * ξ j) w =
      ENNReal.ofReal r * weightedRootEnergy ξ w := by
  let f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (weightedRootDefect (fun j => (r : ℂ) * ξ j) w z)
  have hs : (∫⁻ z : ℂ, f ((r : ℂ) * z)) =
      ENNReal.ofReal r⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z) := by
    simp only [f, weightedRootDefect_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [lintegral_complex_positive_scale f r hr] at hs
  have hc : ENNReal.ofReal (r^2) * ENNReal.ofReal ((r^2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r), mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')]
    norm_num
  have hc' : ENNReal.ofReal (r^2) * ENNReal.ofReal r⁻¹ = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp
  have hres := congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal (r^2) * t) hs
  simp only [← mul_assoc, hc, hc', one_mul] at hres
  unfold weightedRootEnergy
  change (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, f z) = _
  rw [hres]
  ring

theorem weightedRootEnergy_constant (m : ℕ) (a : ℂ) :
    weightedRootEnergy (fun _ : Fin m => a) (fun _ => 1)=0 := by
  have he (z : ℂ) : weightedRootDefect (fun _ : Fin m => a) (fun _ => 1) z=0 := by
    simp [weightedRootDefect,nsmul_eq_mul,norm_mul]
  simp only [weightedRootEnergy,he,ENNReal.ofReal_zero,lintegral_zero,mul_zero]


end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
theorem normalProjection_real_mul (θ r : ℝ) (z : ℂ) :
    normalProjection θ ((r : ℂ) * z) = r * normalProjection θ z := by
  unfold normalProjection
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * ((r : ℂ) * z) =
    (r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * z) from by ring]
  simp

theorem curveIntersectionCount_preimage_real_mul (S : Set ℂ) (r : ℝ) (hr : r ≠ 0) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => (r : ℂ) * z) ⁻¹' S) θ h =
      curveIntersectionCount S θ (r * h) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = r * h} =
      (fun z : ℂ => (r : ℂ) * z) ''
        {z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨(r⁻¹ : ℝ) * z, ⟨by simpa [Complex.ofReal_inv, ← mul_assoc, hrc] using hz, ?_⟩, ?_⟩
      · rw [normalProjection_real_mul, hh, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · simp [Complex.ofReal_inv, hrc]
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_real_mul, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hrc).encard_image]

theorem lintegral_comp_positive_mul (f : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0  <  r) :
    (∫⁻ x : ℝ, f (r * x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
  have H := (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) f
  change (∫⁻ x, f x ∂Measure.map (fun x : ℝ => r * x) volume) =
    ∫⁻ x : ℝ, f (r * x) at H
  rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr hr)] at H
  exact H.symm

theorem centered_scaleRoots (p : ℂ[X]) (hp : IsCentered p) (t : ℂ) :
    IsCentered (p.scaleRoots t) := by
  change p.coeff (p.natDegree-1) = 0 at hp
  simp only [IsCentered, natDegree_scaleRoots, coeff_scaleRoots, hp, zero_mul]

theorem scaleRoots_eval_inverse_mul (p : ℂ[X]) (r z : ℂ) (hr : r≠0) :
    (p.scaleRoots r).eval z=r^p.natDegree*p.eval (r⁻¹*z) := by
  have h := scaleRoots_eval_mul p (r⁻¹*z) r
  simpa only [← mul_assoc,mul_inv_cancel₀ hr,one_mul] using h

theorem affineRealInverse_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (u : ℂ) (hu : u≠0) :
    affineRealInverse (p.scaleRoots (r:ℂ)) 0 u=
      (fun z : ℂ => (r⁻¹:ℝ)*z) ⁻¹' affineRealInverse p 0 u := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext z
  simp only [affineRealInverse,mem_preimage,affine_real_membership _ _ _ hu,sub_zero]
  rw [scaleRoots_eval_inverse_mul p _ z hrC]
  have he : u⁻¹*((r:ℂ)^p.natDegree*p.eval ((r:ℂ)⁻¹*z))=
      ((r^p.natDegree:ℝ):ℂ)*(u⁻¹*p.eval ((r⁻¹:ℝ)*z)) := by
    push_cast
    ring
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    mul_eq_zero,pow_ne_zero _ hr.ne',false_or]

theorem polynomialAngularCount_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (φ θ h : ℝ) :
    polynomialAngularCount (p.scaleRoots (r:ℂ)) φ θ h=
      polynomialAngularCount p φ θ (r⁻¹*h) := by
  rw [polynomialAngularCount_eq_intersections,
    affineRealInverse_scaleRoots_positive p r hr _ (Complex.exp_ne_zero _),
    curveIntersectionCount_preimage_real_mul _ r⁻¹ (inv_ne_zero hr.ne'),
    polynomialAngularCount_eq_intersections]

theorem sampledLineDeficit_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (ψ : ℝ) :
    sampledLineDeficit (p.scaleRoots (r:ℂ)) k ψ=ENNReal.ofReal r*sampledLineDeficit p k ψ := by
  unfold sampledLineDeficit
  simp only [natDegree_scaleRoots,polynomialAngularCount_scaleRoots_positive p r hr]
  have he (θ : ℝ) : (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      polynomialAngularCount p (ψ-(k:ℝ)*θ) θ (r⁻¹*h))=
      ENNReal.ofReal r*(∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
        polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h) := by
    simpa only [inv_inv] using lintegral_comp_positive_mul
      (fun h : ℝ => (p.natDegree:ℝ≥0∞)-polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h)
      r⁻¹ (inv_pos.mpr hr)
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

theorem root_enumeration_scaleRoots (p : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (r : ℂ) (hr : r≠0) :
    (List.ofFn (fun j => r*ξ j) : Multiset ℂ)=(p.scaleRoots r).roots := by
  rw [roots_scaleRoots p (isUnit_iff_ne_zero.mpr hr),← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Function.comp_def]

end
end EHP

namespace EHP
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
private theorem energy_eq {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) = (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) := by
  simp only [weightedRootEnergy,weightedRootDefect,one_mul,one_smul]

end
end EHP

open EHP Polynomial Filter MeasureTheory Set
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H3
  try dsimp only
  intro m k a b ha hb hunit p hp hd hc ξ hξ R hR hM ψ
  subst m
  rw [← energy_eq]
  suffices h : ENNReal.ofReal a * weightedRootEnergy ξ (fun _ => 1) ≤ sampledLineDeficit p k ψ + ENNReal.ofReal (R*b) by
    simpa only [sampledLineDeficit,polynomialAngularCount,targetAngleCount,neg_mul] using h
  rcases hR.eq_or_lt with hR | hR
  · have hzero : ξ=fun _ => 0 := by
      funext j
      exact norm_eq_zero.mp (le_antisymm (by simpa only [←hR] using hM j) (norm_nonneg _))
    simp [hzero,weightedRootEnergy_constant]
  · let q := p.scaleRoots ((R⁻¹:ℝ):ℂ)
    let η := fun j : Fin p.natDegree => ((R⁻¹:ℝ):ℂ)*ξ j
    have hq : q.Monic := (monic_scaleRoots_iff _).mpr hp
    have hd : q.natDegree=p.natDegree := natDegree_scaleRoots _ _
    have hc' : IsCentered p := hc
    have hqc : q.coeff (p.natDegree-1)=0 := by
      have h := centered_scaleRoots p hc' ((R⁻¹:ℝ):ℂ)
      simpa [IsCentered,hd,q] using h
    have hη : (List.ofFn η : Multiset ℂ)=q.roots :=
      root_enumeration_scaleRoots p ξ hξ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hR.ne'))
    have hηunit : ∀ j, ‖η j‖ ≤ 1 := by
      intro j
      dsimp only [η]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hR).le]
      exact (mul_le_mul_of_nonneg_left (hM j) (inv_pos.mpr hR).le).trans_eq (inv_mul_cancel₀ hR.ne')
    have hh := hunit q hq hd hqc η hη hηunit ψ
    have hh' : ENNReal.ofReal a * weightedRootEnergy η (fun _ => 1) ≤ 
        sampledLineDeficit q k ψ + ENNReal.ofReal b := by
      rw [energy_eq]
      simpa only [sampledLineDeficit,polynomialAngularCount,targetAngleCount,hd,neg_mul] using hh
    dsimp only [q,η] at hh'
    rw [weightedRootEnergy_positive_scale ξ (fun _ => 1) R⁻¹ (inv_pos.mpr hR),
      sampledLineDeficit_scaleRoots_positive p R⁻¹ (inv_pos.mpr hR)] at hh'
    have he : ENNReal.ofReal R*ENNReal.ofReal R⁻¹=1 := by
      rw [← ENNReal.ofReal_mul hR.le,mul_inv_cancel₀ hR.ne',ENNReal.ofReal_one]
    calc
      _ = (ENNReal.ofReal R*ENNReal.ofReal R⁻¹)*(ENNReal.ofReal a*weightedRootEnergy ξ (fun _ => 1)) := by rw [he,one_mul]
      _ = ENNReal.ofReal R*(ENNReal.ofReal a*(ENNReal.ofReal R⁻¹*weightedRootEnergy ξ (fun _ => 1))) := by ring
      _ ≤ ENNReal.ofReal R*(ENNReal.ofReal R⁻¹*sampledLineDeficit p k ψ+ENNReal.ofReal b) := by gcongr
      _ = _ := by rw [mul_add,←mul_assoc,he,one_mul,←ENNReal.ofReal_mul hR.le]
