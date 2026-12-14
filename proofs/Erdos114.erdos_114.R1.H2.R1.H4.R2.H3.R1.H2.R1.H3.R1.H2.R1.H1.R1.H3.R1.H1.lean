import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6


def cubicEvenSlice (n α f θ h : ℝ) : ℝ :=
  4/27*Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))^3 +
  h^2*((f*Real.sin (2*θ))^2-4/3*(f*Real.sin ((n-2)*θ+α))^2) +
  4*h^4*f*Real.cos (2*θ)-4*h^6


end EHP


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Inhabited

structure Column where
  slopeEnd : ℕ
  bands : List Band
  deriving Inhabited

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (p : Cubic) (t : ℤ) : ℤ := p.a+t*(p.b+t*(p.c+t*p.d))
def Cubic.deriv (p : Cubic) (t : ℤ) : ℤ := p.b+t*(2*p.c+3*p.d*t)

/-- The four Bernstein coefficients multiplied by three. The polynomial's
argument is the square of the height in grid units. -/
def Cubic.positive (p : Cubic) (w : Band) : Bool :=
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  let v := 3*p.eval l
  let u := 3*p.eval r
  decide (0<v ∧ 0<v+(r-l)*p.deriv l ∧ 0<u-(r-l)*p.deriv r ∧ 0<u)

structure Vertex where
  poly : Cubic
  slopeLo : ℤ

def scale : ℤ := 27*65536^4*60000

def vertex (samples : ℕ→ℤ) (i k : ℕ) : Vertex :=
  let y := QuinticSineGrid.span samples (5*k+2*i)
  let j := QuinticSineGrid.span samples (3*k+2*i)
  let z := QuinticSineGrid.span samples (2*k)
  let c := QuinticSineGrid.span samples (2*k+256)
  let j₂ := j.square
  let a₀ := 4*60000*(y.mul (j.mul j₂)).lo-12*27*65536^4
  let a₁ := 9*65536^2*60000*(3*z.square.lo-4*j₂.hi)-30*27*65536^4
  let a₂ := 4*27*65536^3*60000*c.lo-5*27*65536^4
  ⟨⟨a₀*512^6,a₁*512^4,a₂*512^2,-4*scale⟩,(y.mul j).lo⟩

def vertices (samples : ℕ→ℤ) (i k : ℕ) : List Vertex :=
  [vertex samples i k,vertex samples (i+1) k,vertex samples i (k+1),vertex samples (i+1) (k+1)]

def Vertex.slopeCheck (v : Vertex) (m : ℕ) : Bool :=
  decide (7500*65536^2*(m:ℤ)^2 < 512^2*(2500*v.slopeLo-65536^2))

def bandsCheck (vs : List Vertex) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws =>
    decide (prev ≤ w.lo ∧ w.lo<w.hi) && vs.all (fun v=>v.poly.positive w) && bandsCheck vs w.hi ws

def columnCheck (samples : ℕ→ℤ) (i k : ℕ) (c : Column) : Bool :=
  let vs := vertices samples i k
  (c.slopeEnd==0 || vs.all (fun v=>v.slopeCheck c.slopeEnd)) && bandsCheck vs 0 c.bands

def blockCheck (samples : ℕ→ℤ) (i k : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck samples i k c && blockCheck samples i (k+1) cs

def bandUnits (ws : List Band) := (ws.map (fun w=>w.hi-w.lo)).sum
def columnUnits (c : Column) := c.slopeEnd + bandUnits c.bands
def blockUnits (cs : List Column) := (cs.map columnUnits).sum

/-- Each leaf checks adjacent angular columns; joins concatenate contiguous
segments and add their independently certified amounts of area. -/
inductive Segment (samples : ℕ→ℤ) (i : ℕ) : ℕ→ℕ→ℕ→Prop where
  | checked (k n u : ℕ) (cs : List Column) (ok : blockCheck samples i k cs=true)
      (endpoint : k+cs.length=n) (width : blockUnits cs=u) : Segment samples i k n u
  | join {k m n u v : ℕ} : Segment samples i k m u → Segment samples i m n v →
      Segment samples i k n (u+v)

end EHP.Certificates.QuinticPaired

noncomputable section
open Set
namespace EHP.Certificates.QuinticPaired

def Cubic.value (p : Cubic) (t : ℝ) : ℝ := p.a+t*(p.b+t*(p.c+t*p.d))
def Cubic.slope (p : Cubic) (t : ℝ) : ℝ := p.b+t*(2*p.c+3*p.d*t)

private theorem cast_eval (p : Cubic) (l : ℤ) : ((p.eval l:ℤ):ℝ)=p.value l := by
  simp [Cubic.eval,Cubic.value]

private theorem cast_deriv (p : Cubic) (l : ℤ) : ((p.deriv l:ℤ):ℝ)=p.slope l := by
  simp [Cubic.deriv,Cubic.slope]

/-- A positive Bernstein expansion certifies the whole interval, including
both endpoints. -/
theorem Cubic.positive_sound (p : Cubic) (w : Band) (hw : w.lo<w.hi)
    (hp : p.positive w=true) {x : ℝ} (hx : x∈Icc ((w.lo:ℝ)^2) ((w.hi:ℝ)^2)) :
    0<p.value x := by
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  have hv : 0<3*p.eval l ∧ 0<3*p.eval l+(r-l)*p.deriv l ∧
      0<3*p.eval r-(r-l)*p.deriv r ∧ 0<3*p.eval r := of_decide_eq_true hp
  have H : 0<3*p.value (l:ℝ) ∧ 0<3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ) ∧
      0<3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ) ∧ 0<3*p.value (r:ℝ) := by
    simp only [←cast_eval,←cast_deriv]
    exact_mod_cast hv
  have hx' : x∈Icc (l:ℝ) (r:ℝ) := by simpa only [l,r,Int.cast_pow,Int.cast_natCast] using hx
  have hrl : (l:ℝ)<r := by
    simp only [l,r,Int.cast_pow,Int.cast_natCast]
    exact pow_lt_pow_left₀ (by exact_mod_cast hw) (by positivity) (by decide)
  rcases H with ⟨v₀,v₁,v₂,v₃⟩
  rcases hx'.2.lt_or_eq with hr | rfl
  · have hu := sub_pos.mpr hr
    have ht := sub_nonneg.mpr hx'.1
    have V : 0 < 3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by positivity
    have he : 3*((r:ℝ)-l)^3*p.value x =
        3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by
      simp only [Cubic.slope,Cubic.value]; ring
    rw [←he] at V
    by_contra! hn
    exact V.not_ge (mul_nonpos_of_nonneg_of_nonpos (by have := sub_pos.mpr hrl; positivity) hn)
  · linarith only [v₃]

end EHP.Certificates.QuinticPaired


noncomputable section

namespace EHP

/-- A one-sided second-derivative bound controls the error of linear
interpolation on the entire interval, not only at sampled points. -/
theorem interpolation_lower_bound (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a  ≤  b) (hM : 0  ≤  M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x  ≤  M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8  ≤ 
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        convert hd using 1 <;> (first | rfl | (simp only [g, id_eq] <;> ring) | ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.mpr (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0  ≤  M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]

theorem positive_on_interval_of_endpoint_bounds (f f₁ f₂ : ℝ → ℝ) (a b M m : ℝ)
    (hab : a < b) (hM : 0  ≤  M)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x  ≤  M)
    (ha : m  ≤  f a) (hb : m  ≤  f b) (hm : M * (b - a) ^ 2 / 8 < m) :
    ∀ x ∈ Set.Icc a b, 0 < f x := by
  intro x hx
  let t := (x - a) / (b - a)
  have hwidth : 0 < b - a := sub_pos.mpr hab
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hwidth.le, ?_⟩
    exact (div_le_one hwidth).mpr (by linarith [hx.2])
  have heq : (1 - t) * a + t * b = x := by
    dsimp [t]
    field_simp
    ring
  have hlower := interpolation_lower_bound f f₁ f₂ a b M t hab.le hM ht hc h₁ h₂ hbound
  rw [heq] at hlower
  have hweights : m  ≤  (1 - t) * f a + t * f b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  linarith

end EHP


noncomputable section

namespace EHP

/-- Global bounds with explicit first and second derivatives. These
witnesses make the interpolation error depend on analytic proofs. -/
def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x|  ≤  A ∧ |f₁ x|  ≤  B ∧ |f₂ x|  ≤  C

theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0  ≤  A ∧ 0  ≤  B ∧ 0  ≤  C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩

theorem HasSecondBounds.mono {f : ℝ → ℝ} {A B C A' B' C' : ℝ}
    (hf : HasSecondBounds f A B C) (hA : A  ≤  A') (hB : B  ≤  B') (hC : C  ≤  C') :
    HasSecondBounds f A' B' C' := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact ⟨f₁, f₂, h₁, h₂, fun x => ⟨(hb x).1.trans hA, (hb x).2.1.trans hB,
    (hb x).2.2.trans hC⟩⟩

theorem HasSecondBounds.add {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x + g x) (A + D) (B + E) (C + F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x + g₁ x, fun x => f₂ x + g₂ x,
    fun x => (hf₁ x).fun_add (hg₁ x), fun x => (hf₂ x).fun_add (hg₂ x), ?_⟩
  intro x
  exact ⟨(abs_add_le _ _).trans (add_le_add (hfb x).1 (hgb x).1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.1 (hgb x).2.1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.2 (hgb x).2.2)⟩

theorem HasSecondBounds.const_mul {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (c : ℝ) :
    HasSecondBounds (fun x => c * f x) (|c| * A) (|c| * B) (|c| * C) := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  refine ⟨fun x => c * f₁ x, fun x => c * f₂ x,
    fun x => (h₁ x).const_mul c, fun x => (h₂ x).const_mul c, ?_⟩
  intro x
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.2 (abs_nonneg _)⟩

theorem HasSecondBounds.mul {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x * g x) (A * D) (B * D + A * E)
      (C * D + 2 * B * E + A * F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x * g x + f x * g₁ x,
    fun x => (f₂ x * g x + f₁ x * g₁ x) + (f₁ x * g₁ x + f x * g₂ x),
    fun x => (hf₁ x).fun_mul (hg₁ x),
    fun x => ((hf₂ x).fun_mul (hg₁ x)).fun_add ((hf₁ x).fun_mul (hg₂ x)), ?_⟩
  intro x
  have hm {a b A B : ℝ} (ha : |a|  ≤  A) (hb : |b|  ≤  B) : |a * b|  ≤  A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine ⟨hm (hfb x).1 (hgb x).1, ?_, ?_⟩
  · exact (abs_add_le _ _).trans
      (add_le_add (hm (hfb x).2.1 (hgb x).1) (hm (hfb x).1 (hgb x).2.1))
  · calc
      _  ≤  (|f₂ x * g x| + |f₁ x * g₁ x|) + (|f₁ x * g₁ x| + |f x * g₂ x|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _  ≤  (C * D + B * E) + (B * E + A * F) :=
        add_le_add (add_le_add (hm (hfb x).2.2 (hgb x).1) (hm (hfb x).2.1 (hgb x).2.1))
          (add_le_add (hm (hfb x).2.1 (hgb x).2.1) (hm (hfb x).1 (hgb x).2.2))
      _ = _ := by ring

theorem hasSecondBounds_const (c : ℝ) : HasSecondBounds (fun _ : ℝ => c) |c| 0 0 := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => by simp⟩

theorem hasSecondBounds_sin_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.cos (k * x + b), fun x => -k ^ 2 * Real.sin (k * x + b), ?_, ?_, ?_⟩
  · intro x
    convert (Real.hasDerivAt_sin (k * x + b)).comp x (ha x) using 1 <;>
      (first | rfl | (simp only [Function.comp_def] <;> ring) | ring)
  · intro x
    convert ((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).const_mul k using 1 <;>
      (first | rfl | (simp only [Function.comp_def, neg_mul] <;> ring) | ring)
  · intro x
    refine ⟨Real.abs_sin_le_one _, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (sq_nonneg k)

theorem hasSecondBounds_cos_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.cos (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => -k * Real.sin (k * x + b), fun x => -k ^ 2 * Real.cos (k * x + b), ?_, ?_, ?_⟩
  · intro x
    convert (Real.hasDerivAt_cos (k * x + b)).comp x (ha x) using 1 <;>
      (first | rfl | (simp only [Function.comp_def, neg_mul] <;> ring) | ring)
  · intro x
    convert ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).const_mul (-k) using 1 <;>
      (first | rfl | (simp only [Function.comp_def, neg_mul] <;> ring) | ring)
  · intro x
    refine ⟨Real.abs_cos_le_one _, ?_, ?_⟩
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (sq_nonneg k)

/-- Products of bounded trigonometric factors have second derivative
bounded by the square of the sum of their absolute frequencies. -/
theorem HasSecondBounds.mul_frequency {f g : ℝ → ℝ} {k l : ℝ}
    (hf : HasSecondBounds f 1 k (k ^ 2)) (hg : HasSecondBounds g 1 l (l ^ 2)) :
    HasSecondBounds (fun x => f x * g x) 1 (k + l) ((k + l) ^ 2) := by
  convert hf.mul hg using 1 <;> ring

theorem hasSecondBounds_sin_sq_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b) ^ 2) 1 |k| (2 * k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.sin (2 * (k * x + b)),
    fun x => 2 * k ^ 2 * Real.cos (2 * (k * x + b)), ?_, ?_, ?_⟩
  · intro x
    convert ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).fun_pow 2 using 1 <;>
      (first | rfl | (simp only [Function.comp_def, Real.sin_two_mul] <;> ring) | ring)
  · intro x
    convert ((Real.hasDerivAt_sin (2 * (k * x + b))).comp x ((ha x).const_mul 2)).const_mul k using 1 <;>
      (first | rfl | (simp only [Function.comp_def] <;> ring) | ring)
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq (k * x + b), sq_nonneg (Real.cos (k * x + b))]
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * (k * x + b))) (abs_nonneg k)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0  ≤  2 * k ^ 2)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * (k * x + b)))
        (show 0  ≤  2 * k ^ 2 by positivity)

theorem HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8  ≤  f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)

end EHP


noncomputable section

namespace EHP

def cubicAngularError (n f g r : ℝ) : ℝ :=
  (4 * n - 6) ^ 2 * (g ^ 2 + 4 * f ^ 3 / 27) +
  2 * (2 * n - 1) ^ 2 * f * g * r +
  (8 + 8 / 3 * (n - 2) ^ 2) * f ^ 2 * r ^ 2 +
  (4 * n - 6) ^ 2 * g * r ^ 3 + 16 * f * r ^ 4

theorem cubicAngularError_nonneg (n f g r : ℝ) (hf : 0  ≤  f) (hg : 0  ≤  g) (hr : 0  ≤  r) :
    0  ≤  cubicAngularError n f g r := by unfold cubicAngularError; positivity

theorem cubicAngularError_mono (n f g r F G R : ℝ)
    (hf : 0  ≤  f) (hg : 0  ≤  g) (hr : 0  ≤  r) (hF : f  ≤  F) (hG : g  ≤  G) (hR : r  ≤  R) :
    cubicAngularError n f g r  ≤  cubicAngularError n F G R := by
  have hF0 : 0  ≤  F := hf.trans hF
  have hG0 : 0  ≤  G := hg.trans hG
  have hR0 : 0  ≤  R := hr.trans hR
  unfold cubicAngularError
  gcongr

/-- The angular second-derivative bound is proved term by term, with the
sharper bound for squared sine factors required by the certificate constants. -/
theorem cubicPhase_angular_bounds (n α β f g h : ℝ) (hn : 4  ≤  n) (hf : 0  ≤  f) (hg : 0  ≤  g) :
    ∃ A B : ℝ, HasSecondBounds (fun θ : ℝ => cubicPhaseTest n α β f g θ h)
      A B (cubicAngularError n f g |h|) := by
  have s₀ : HasSecondBounds (fun θ : ℝ => Real.sin (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n by linarith)] using hasSecondBounds_sin_affine n α
  have s₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α)) 1 (n - 2) ((n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 2 by linarith)] using hasSecondBounds_sin_affine (n - 2) α
  have s₂ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 3) * θ + (α + β))) 1 (n - 3) ((n - 3) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 3 by linarith)] using hasSecondBounds_sin_affine (n - 3) (α + β)
  have s : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_sin_affine 2 0
  have c₀ : HasSecondBounds (fun θ : ℝ => Real.cos (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n by linarith)] using hasSecondBounds_cos_affine n α
  have c : HasSecondBounds (fun θ : ℝ => Real.cos (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_cos_affine 2 0
  have sqs : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ) ^ 2) 1 2 (2 * 2 ^ 2) := by
    simpa using hasSecondBounds_sin_sq_affine 2 0
  have sqs₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α) ^ 2)
      1 (n - 2) (2 * (n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 2 by linarith)] using
      hasSecondBounds_sin_sq_affine (n - 2) α
  have t₀ := ((s₀.mul_frequency s₀).mul_frequency (s₂.mul_frequency s₂)).const_mul (g ^ 2)
  have t₁ := (s₀.mul_frequency (s₁.mul_frequency (s₁.mul_frequency s₁))).const_mul (4 / 27 * f ^ 3)
  have t₂ := ((s.mul_frequency s₀).mul_frequency s₂).const_mul (2 * h * f * g)
  have t₃ := sqs.const_mul (h ^ 2 * f ^ 2)
  have t₄ := sqs₁.const_mul (-4 / 3 * h ^ 2 * f ^ 2)
  have t₅ := (c₀.mul_frequency s₂).const_mul (4 * h ^ 3 * g)
  have t₆ := c.const_mul (4 * h ^ 4 * f)
  have t₇ := hasSecondBounds_const (-4 * h ^ 6)
  have H := ((((((t₀.add t₁).add t₂).add t₃).add t₄).add t₅).add t₆).add t₇
  have HC : (|g ^ 2| * (n + n + (n - 3 + (n - 3))) ^ 2 +
      |4 / 27 * f ^ 3| * (n + (n - 2 + (n - 2 + (n - 2)))) ^ 2 +
      |2 * h * f * g| * (2 + n + (n - 3)) ^ 2 + |h ^ 2 * f ^ 2| * (2 * 2 ^ 2) +
      |-4 / 3 * h ^ 2 * f ^ 2| * (2 * (n - 2) ^ 2) +
      |4 * h ^ 3 * g| * (n + (n - 3)) ^ 2 + |4 * h ^ 4 * f| * 2 ^ 2 + 0) =
      cubicAngularError n f g |h| := by
    simp only [cubicAngularError, abs_mul, abs_div, abs_pow, abs_of_nonneg hf,
      abs_of_nonneg hg, abs_neg]
    norm_num
    ring
  rw [HC] at H
  have HF : (fun x : ℝ =>
      g ^ 2 * (Real.sin (n * x + α) * Real.sin (n * x + α) *
        (Real.sin ((n - 3) * x + (α + β)) * Real.sin ((n - 3) * x + (α + β)))) +
      4 / 27 * f ^ 3 * (Real.sin (n * x + α) * (Real.sin ((n - 2) * x + α) *
        (Real.sin ((n - 2) * x + α) * Real.sin ((n - 2) * x + α)))) +
      2 * h * f * g * (Real.sin (2 * x) * Real.sin (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      h ^ 2 * f ^ 2 * Real.sin (2 * x) ^ 2 + -4 / 3 * h ^ 2 * f ^ 2 * Real.sin ((n - 2) * x + α) ^ 2 +
      4 * h ^ 3 * g * (Real.cos (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      4 * h ^ 4 * f * Real.cos (2 * x) + -4 * h ^ 6) =
      (fun θ : ℝ => cubicPhaseTest n α β f g θ h) := by
    funext θ
    dsimp [cubicPhaseTest]
    simp only [add_assoc]
    ring
  rw [HF] at H
  exact ⟨_, _, H⟩

theorem cubicPhase_angular_interpolation (n α β f g F G h r a b t : ℝ)
    (hn : 4  ≤  n) (hf : 0  ≤  f) (hg : 0  ≤  g) (hF : f  ≤  F) (hG : g  ≤  G)
    (hr : |h|  ≤  r) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * cubicPhaseTest n α β f g a h + t * cubicPhaseTest n α β f g b h -
      cubicAngularError n F G r * (b - a) ^ 2 / 8  ≤ 
    cubicPhaseTest n α β f g ((1 - t) * a + t * b) h := by
  obtain ⟨A, B, H⟩ := cubicPhase_angular_bounds n α β f g h hn hf hg
  exact (H.mono le_rfl le_rfl
    (cubicAngularError_mono n f g |h| F G r hf hg (abs_nonneg h) hF hG hr)).interpolation a b t hab ht

end EHP


noncomputable section

namespace EHP

theorem interval_lower_bound_from_interpolation (f : ℝ → ℝ) (a b E m : ℝ)
    (hab : a  ≤  b) (hE : 0  ≤  E)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f a + t * f b - E  ≤  f ((1 - t) * a + t * b))
    (ha : m  ≤  f a) (hb : m  ≤  f b) :
    ∀ x ∈ Set.Icc a b, m - E  ≤  f x := by
  intro x hx
  rcases hab.eq_or_lt with heq | hlt
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rw [hxa]
    linarith
  · let t := (x - a) / (b - a)
    have hw : 0 < b - a := sub_pos.mpr hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
        (div_le_one hw).mpr (by linarith [hx.2])⟩
    have heq : (1 - t) * a + t * b = x := by
      dsimp [t]
      field_simp
      ring
    have hh := hinterp t ht
    rw [heq] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]

def InClosedBox {ι : Type*} (a b x : ι → ℝ) : Prop :=
  ∀ i, x i ∈ Set.Icc (a i) (b i)

def IsBoxVertex {ι : Type*} (a b x : ι → ℝ) : Prop :=
  ∀ i, x i = a i ∨ x i = b i

theorem inClosedBox_update {ι : Type*} [DecidableEq ι] (a b x : ι → ℝ)
    (hx : InClosedBox a b x) (i : ι) (t : ℝ) (ht : t ∈ Set.Icc (a i) (b i)) :
    InClosedBox a b (Function.update x i t) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa using ht
  · simpa only [Function.update_of_ne hji] using hx j

/-- Tensor interpolation transfers a lower bound at every vertex to the
whole closed box. The accumulated error is a sum, not an unchecked sample
margin. Degenerate coordinate intervals are permitted. -/
theorem closed_box_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b E : ι → ℝ) (m : ℝ)
    (hab : ∀ i, a i  ≤  b i) (hE : ∀ i, 0  ≤  E i)
    (hinterp : ∀ x, InClosedBox a b x → ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f (Function.update x i (a i)) + t * f (Function.update x i (b i)) - E i  ≤ 
        f (Function.update x i ((1 - t) * a i + t * b i)))
    (hv : ∀ x, IsBoxVertex a b x → m  ≤  f x) :
    ∀ x, InClosedBox a b x → m - ∑ i, E i  ≤  f x := by
  have hfree : ∀ s : Finset ι, ∀ x, InClosedBox a b x →
      (∀ i, i ∉ s → x i = a i ∨ x i = b i) → m - ∑ i ∈ s, E i  ≤  f x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx hfix
      simpa using hv x (fun i => hfix i (by simp))
    | @insert i s hi ih =>
      intro x hx hfix
      have hleft : m - ∑ j ∈ s, E j  ≤  f (Function.update x i (a i)) := by
        apply ih _ (inClosedBox_update a b x hx i (a i) ⟨le_rfl, hab i⟩)
        intro j hjs
        by_cases hji : j = i
        · subst j
          simp
        · simp only [Function.update_of_ne hji]
          exact hfix j (by simp [hji, hjs])
      have hright : m - ∑ j ∈ s, E j  ≤  f (Function.update x i (b i)) := by
        apply ih _ (inClosedBox_update a b x hx i (b i) ⟨hab i, le_rfl⟩)
        intro j hjs
        by_cases hji : j = i
        · subst j
          simp
        · simp only [Function.update_of_ne hji]
          exact hfix j (by simp [hji, hjs])
      have hh := interval_lower_bound_from_interpolation
        (fun t => f (Function.update x i t)) (a i) (b i) (E i)
        (m - ∑ j ∈ s, E j) (hab i) (hE i) (hinterp x hx i) hleft hright (x i) (hx i)
      simp only [Function.update_eq_self] at hh
      rw [Finset.sum_insert hi]
      linarith
  intro x hx
  exact hfree Finset.univ x hx (by simp)

/-- The vertex test and diagonal second-derivative bounds certify strict
positivity on every point of a closed finite-dimensional parameter box. -/
theorem positive_on_closed_box_of_second_derivative_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f₁ f₂ : (ι → ℝ) → ι → ℝ → ℝ) (a b M : ι → ℝ) (m : ℝ)
    (hab : ∀ i, a i  ≤  b i) (hM : ∀ i, 0  ≤  M i)
    (hc : ∀ x, InClosedBox a b x → ∀ i,
      ContinuousOn (fun t => f (Function.update x i t)) (Set.Icc (a i) (b i)))
    (h₁ : ∀ x, InClosedBox a b x → ∀ i, ∀ t ∈ Set.Ioo (a i) (b i),
      HasDerivAt (fun t => f (Function.update x i t)) (f₁ x i t) t)
    (h₂ : ∀ x, InClosedBox a b x → ∀ i, ∀ t ∈ Set.Ioo (a i) (b i),
      HasDerivAt (f₁ x i) (f₂ x i t) t)
    (hbound : ∀ x, InClosedBox a b x → ∀ i, ∀ t ∈ Set.Ioo (a i) (b i),
      f₂ x i t  ≤  M i)
    (hv : ∀ x, IsBoxVertex a b x → m  ≤  f x)
    (hm : (∑ i, M i * (b i - a i) ^ 2 / 8) < m) :
    ∀ x, InClosedBox a b x → 0 < f x := by
  have hh := closed_box_lower_bound f a b (fun i => M i * (b i - a i) ^ 2 / 8) m hab
    (fun i => div_nonneg (mul_nonneg (hM i) (sq_nonneg _)) (by norm_num))
    (fun x hx i t ht => interpolation_lower_bound _ (f₁ x i) (f₂ x i)
      (a i) (b i) (M i) t (hab i) (hM i) ht (hc x hx i) (h₁ x hx i)
        (h₂ x hx i) (hbound x hx i)) hv
  intro x hx
  have h := hh x hx
  linarith

end EHP

noncomputable section
open Set
open EHP.Certificates.QuinticSineGrid (angle)

namespace EHP.Certificates.QuinticPaired

def thetaRange (k : ℕ) := Icc (angle k) (angle (k+1))
def alphaRange (i : ℕ) := Icc (angle (2*i)) (angle (2*(i+1)))

def Corners (P : ℕ → ℕ → Prop) (i k : ℕ) : Prop :=
  P i k ∧ P (i+1) k ∧ P i (k+1) ∧ P (i+1) (k+1)

theorem angle_step (k : ℕ) : angle (k+1)-angle k=Real.pi/512 := by
  unfold angle; push_cast; ring

theorem phase_step (i : ℕ) : angle (2*(i+1))-angle (2*i)=Real.pi/256 := by
  unfold angle; push_cast; ring

theorem angle_nonneg (k : ℕ) : 0 ≤ angle k := by unfold angle; positivity

private theorem strict_between (F : ℝ→ℝ) (a b M m : ℝ) (hab : a ≤ b)
    (hF : ∃ A B, HasSecondBounds F A B M)
    (h₁ : m+M*(b-a)^2/8<F a) (h₂ : m+M*(b-a)^2/8<F b) :
    ∀ x∈Icc a b, m<F x := by
  obtain ⟨_,_,H⟩:=hF
  have he := interval_lower_bound_from_interpolation F a b (M*(b-a)^2/8) (min (F a) (F b))
    hab (div_nonneg (mul_nonneg H.nonneg.2.2 (sq_nonneg _)) (by norm_num))
    (fun t ht=>H.interpolation a b t hab ht) (min_le_left _ _) (min_le_right _ _)
  intro x hx
  linarith only [he x hx,lt_min h₁ h₂]

private theorem rectangle_transfer (F : ℝ→ℝ→ℝ) (i k : ℕ) (ma mt e m : ℝ)
    (hα : ∀ θ, ∃ A B, HasSecondBounds (fun α=>F α θ) A B ma)
    (hθ : ∀ α, ∃ A B, HasSecondBounds (F α) A B mt)
    (he : ma*(Real.pi/256)^2/8+mt*(Real.pi/512)^2/8  ≤  e)
    (hv : Corners (fun j l => m+e<F (angle (2*j)) (angle l)) i k)
    {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k) : m<F α θ := by
  obtain ⟨h₀₀,h₁₀,h₀₁,h₁₁⟩:=hv
  have hphase : angle (2*i) ≤ angle (2*(i+1)) := by linarith only [phase_step i,Real.pi_pos]
  have hangle : angle k ≤ angle (k+1) := by linarith only [angle_step k,Real.pi_pos]
  apply strict_between (fun a=>F a θ) _ _ ma m hphase (hα θ) _ _ α ha
  · rw [phase_step]
    apply strict_between (F (angle (2*i))) _ _ mt _ hangle (hθ _) _ _ θ ht <;>
      rw [angle_step] <;> linarith only [h₀₀,h₀₁,he]
  · rw [phase_step]
    apply strict_between (F (angle (2*(i+1)))) _ _ mt _ hangle (hθ _) _ _ θ ht <;>
      rw [angle_step] <;> linarith only [h₁₀,h₁₁,he]

private theorem alpha_sine (x : ℝ) : HasSecondBounds (fun a => Real.sin (x+a)) 1 1 (1^2) := by
  simpa only [abs_one,one_pow,one_mul,add_comm] using hasSecondBounds_sin_affine 1 x

private theorem alpha_even_bounds (h θ : ℝ) :
    ∃ A B, HasSecondBounds (fun a=>cubicEvenSlice 5 a 1 θ h) A B (64/27+16/3*h^2) := by
  have s := alpha_sine (5*θ)
  have j := alpha_sine (3*θ)
  have sqj : HasSecondBounds (fun a=>Real.sin (3*θ+a)^2) 1 1 2 := by
    simpa only [abs_one,one_pow,one_mul,mul_one,add_comm] using hasSecondBounds_sin_sq_affine 1 (3*θ)
  have A := (s.mul_frequency (j.mul_frequency (j.mul_frequency j))).const_mul (4/27)
  have B := sqj.const_mul (-4/3*h^2)
  have D := hasSecondBounds_const (h^2*Real.sin (2*θ)^2+4*h^4*Real.cos (2*θ)-4*h^6)
  have H := (A.add B).add D
  have he : (fun a : ℝ => 4/27*(Real.sin (5*θ+a)*
      (Real.sin (3*θ+a)*(Real.sin (3*θ+a)*Real.sin (3*θ+a))))+
      (-4/3*h^2)*(Real.sin (3*θ+a)^2)+(h^2*Real.sin (2*θ)^2+4*h^4*Real.cos (2*θ)-4*h^6)) =
      fun a => cubicEvenSlice 5 a 1 θ h := by
    funext a; norm_num [cubicEvenSlice]; ring
  rw [he] at H
  refine ⟨_,_,H.mono le_rfl le_rfl ?_⟩
  rw [abs_mul,abs_of_nonneg (sq_nonneg h)]
  norm_num
  nlinarith only [sq_nonneg h]

private theorem theta_even_bounds (h α : ℝ) :
    ∃ A B, HasSecondBounds (fun θ=>cubicEvenSlice 5 α 1 θ h) A B
      (784/27+64*h^2+16*h^4) := by
  obtain ⟨A,B,H⟩ := cubicPhase_angular_bounds 5 α 0 1 0 h (by norm_num) (by norm_num) (by norm_num)
  have he : (fun θ : ℝ=>cubicPhaseTest 5 α 0 1 0 θ h) =
      fun θ=>cubicEvenSlice 5 α 1 θ h := by
    funext θ; norm_num [cubicPhaseTest,cubicEvenSlice]
  rw [he] at H
  refine ⟨A,B,H.mono le_rfl le_rfl ?_⟩
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]; norm_num [cubicAngularError]; nlinarith only [sq_nonneg h]
  · rw [abs_of_nonpos hh]; norm_num [cubicAngularError]; nlinarith only [sq_nonneg h]

def angularError (h : ℝ) : ℝ := (12 + 30*h^2 + 5*h^4)/60000

private theorem interpolation_error (ma mt : ℝ) (ha : 0 ≤ ma) (ht : 0 ≤ mt) :
    ma*(Real.pi/256)^2/8+mt*(Real.pi/512)^2/8  ≤  ma*(1/80)^2/8+mt*(1/160)^2/8 := by
  have h₁ : Real.pi/256 ≤ 1/80 := by linarith only [Real.pi_lt_d2]
  have h₂ : Real.pi/512 ≤ 1/160 := by linarith only [Real.pi_lt_d2]
  gcongr

theorem even_inside (i k : ℕ) {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hv : Corners (fun j l=>angularError h<cubicEvenSlice 5 (angle (2*j)) 1 (angle l) h) i k) :
    0<cubicEvenSlice 5 α 1 θ h := by
  apply rectangle_transfer (fun a θ=>cubicEvenSlice 5 a 1 θ h) i k
    (64/27+16/3*h^2) (784/27+64*h^2+16*h^4) (angularError h) 0
    (alpha_even_bounds h) (theta_even_bounds h) _ (by simpa only [zero_add] using hv) ha ht
  refine (interpolation_error _ _ (by positivity) (by positivity)).trans ?_
  unfold angularError
  nlinarith only [sq_nonneg h, pow_nonneg (sq_nonneg h) 2]

def slope (α θ : ℝ) : ℝ := Real.sin (5*θ+α)*Real.sin (3*θ+α)

theorem slope_inside (i k : ℕ) {α θ m : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hv : Corners (fun j l=> m+1/2500 < slope (angle (2*j)) (angle l)) i k) :
    m<slope α θ := by
  apply rectangle_transfer slope i k 4 64 (1/2500) m _ _ _ hv ha ht
  · intro t
    have H := (alpha_sine (5*t)).mul_frequency (alpha_sine (3*t))
    exact ⟨1,2,by norm_num [slope] at H ⊢; exact H⟩
  · intro a
    have hy : HasSecondBounds (fun t=>Real.sin (5*t+a)) 1 5 (5^2) := by
      simpa using hasSecondBounds_sin_affine 5 a
    have hj : HasSecondBounds (fun t=>Real.sin (3*t+a)) 1 3 (3^2) := by
      simpa using hasSecondBounds_sin_affine 3 a
    have H := hy.mul_frequency hj
    exact ⟨1,8,by norm_num [slope] at H ⊢; exact H⟩
  · exact (interpolation_error 4 64 (by norm_num) (by norm_num)).trans (by norm_num)

end EHP.Certificates.QuinticPaired

noncomputable section
open Set
open EHP.Certificates.QuinticSineGrid (angle span)

namespace EHP.Certificates.QuinticPaired

private theorem two_angle (k : ℕ) : angle (2*k)=2*angle k := by
  unfold angle
  push_cast
  ring

private theorem sum_angle (n k i : ℕ) :
    angle (n*k+2*i)=(n:ℝ)*angle k+angle (2*i) := by
  unfold angle
  push_cast
  ring

private theorem sin_vertex (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (n k i : ℕ) :
    (span s (n*k+2*i)).Contains (65536*Real.sin ((n:ℝ)*angle k+angle (2*i))) := by
  rw [←sum_angle]
  exact QuinticSineGrid.sin_mem s hs _

/-- At a grid vertex the integer cubic, evaluated at the squared height in
grid units, is a lower bound for the even part after interpolation error. -/
theorem vertex_even_lower (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k : ℕ) (h : ℝ) :
    (vertex s i k).poly.value ((512*h)^2)  ≤ 
      512^6*(scale:ℝ)*(cubicEvenSlice 5 (angle (2*i)) 1 (angle k) h-angularError h) := by
  let Y := span s (5*k+2*i)
  let J := span s (3*k+2*i)
  let Z := span s (2*k)
  let C := span s (2*k+256)
  let y := Real.sin (5*angle k+angle (2*i))
  let j := Real.sin (3*angle k+angle (2*i))
  let z := Real.sin (2*angle k)
  let c := Real.cos (2*angle k)
  have hy : Y.Contains (65536*y) := sin_vertex s hs 5 k i
  have hj : J.Contains (65536*j) := sin_vertex s hs 3 k i
  have hz : Z.Contains (65536*z) := by
    simpa only [Z,z,two_angle] using QuinticSineGrid.sin_mem s hs (2*k)
  have hc : C.Contains (65536*c) := by
    simpa only [C,c,two_angle] using QuinticSineGrid.cos_mem s hs (2*k)
  let A : ℤ := 4*60000*(Y.mul (J.mul J.square)).lo-12*27*65536^4
  let B : ℤ := 9*65536^2*60000*(3*Z.square.lo-4*J.square.hi)-30*27*65536^4
  let D : ℤ := 4*27*65536^3*60000*C.lo-5*27*65536^4
  have hA : (A:ℝ)  ≤  (scale:ℝ)*(4/27*y*j^3-12/60000) := by
    dsimp only [A,scale]
    push_cast
    linarith only [(IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hB : (B:ℝ)  ≤  (scale:ℝ)*(z^2-4/3*j^2-30/60000) := by
    dsimp only [B,scale]
    push_cast
    linarith only [(IntSpan.square_mem hz).1,(IntSpan.square_mem hj).2]
  have hD : (D:ℝ)  ≤  (scale:ℝ)*(4*c-5/60000) := by
    dsimp only [D,scale]
    push_cast
    linarith only [hc.1]
  have he : cubicEvenSlice 5 (angle (2*i)) 1 (angle k) h=
      4/27*y*j^3+h^2*(z^2-4/3*j^2)+4*h^4*c-4*h^6 := by
    norm_num [cubicEvenSlice,y,j,z,c]
  change (Cubic.mk (A*512^6) (B*512^4) (D*512^2) (-4*scale)).value _  ≤  _
  rw [he]
  simp only [Cubic.value,angularError]
  push_cast
  linarith only [hA, mul_le_mul_of_nonneg_right hB (sq_nonneg h),
    mul_le_mul_of_nonneg_right hD (pow_nonneg (sq_nonneg h) 2)]

private theorem vertex_slope (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k m : ℕ) (hv : (vertex s i k).slopeCheck m=true) :
    3*((m:ℝ)/512)^2+1/2500 < slope (angle (2*i)) (angle k) := by
  let Y := span s (5*k+2*i)
  let J := span s (3*k+2*i)
  have hy := sin_vertex s hs 5 k i
  have hj := sin_vertex s hs 3 k i
  have hc : (7500:ℤ)*65536^2*(m:ℤ)^2 < 512^2*(2500*(Y.mul J).lo-65536^2) := of_decide_eq_true hv
  have hc' : (7500:ℝ)*65536^2*(m:ℝ)^2 < 512^2*(2500*((Y.mul J).lo:ℝ)-65536^2) := by
    exact_mod_cast hc
  have hl : ((Y.mul J).lo:ℝ)  ≤ 
      (65536*Real.sin (5*angle k+angle (2*i)))*(65536*Real.sin (3*angle k+angle (2*i))) :=
    (IntSpan.mul_mem hy hj).1
  unfold slope
  linarith only [hl,hc']

private theorem all_vertices {s : ℕ→ℤ} {i k : ℕ} (P : Vertex → Bool)
    (hc : (vertices s i k).all P=true) : Corners (fun j l => P (vertex s j l)=true) i k := by
  simpa only [Corners,vertices,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] using hc

/-- Every height in the closed certified band makes the even part positive
for the whole angular cell. -/
theorem even_band (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k : ℕ) (w : Band) (hlo : w.lo<w.hi)
    (hw : (vertices s i k).all (fun v=>v.poly.positive w)=true)
    {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hh : h∈Icc ((w.lo:ℝ)/512) ((w.hi:ℝ)/512)) : 0<cubicEvenSlice 5 α 1 θ h := by
  have hx : (512*h)^2 ∈ Icc ((w.lo:ℝ)^2) ((w.hi:ℝ)^2) := by
    have hl : (w.lo:ℝ) ≤ 512*h := by linarith only [hh.1]
    have hu : 512*h ≤ (w.hi:ℝ) := by linarith only [hh.2]
    exact ⟨pow_le_pow_left₀ (by positivity) hl 2,
      pow_le_pow_left₀ ((Nat.cast_nonneg w.lo).trans hl) hu 2⟩
  have point (j l : ℕ) (v : (vertex s j l).poly.positive w=true) :
      angularError h < cubicEvenSlice 5 (angle (2*j)) 1 (angle l) h := by
    have hpos := ((vertex s j l).poly.positive_sound w hlo v hx).trans_le (vertex_even_lower s hs j l h)
    exact sub_pos.mp (pos_of_mul_pos_right hpos (by norm_num [scale]))
  obtain ⟨v₀,v₁,v₂,v₃⟩:=all_vertices _ hw
  exact even_inside i k ha ht ⟨point _ _ v₀,point _ _ v₁,point _ _ v₂,point _ _ v₃⟩

/-- Heights up to the certified endpoint satisfy the slope condition. -/
theorem slope_band (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k m : ℕ) (hm : (vertices s i k).all (fun v=>v.slopeCheck m)=true)
    {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hh : h∈Icc 0 ((m:ℝ)/512)) : 3*h^2<slope α θ := by
  obtain ⟨v₀,v₁,v₂,v₃⟩:=all_vertices _ hm
  have hb := slope_inside i k (m:=3*((m:ℝ)/512)^2) ha ht
    ⟨vertex_slope s hs _ _ m v₀,vertex_slope s hs _ _ m v₁,
      vertex_slope s hs _ _ m v₂,vertex_slope s hs _ _ m v₃⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1 hh.2 2) (by norm_num)) hb

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired

noncomputable section
open Set MeasureTheory
open scoped ENNReal
open EHP.Certificates.QuinticSineGrid (angle)
namespace EHP.Certificates.QuinticPaired

private def height (j : ℕ) : ℝ := (j:ℝ)/512

private theorem height_mono {j k : ℕ} (h : j ≤ k) : height j ≤ height k := by
  unfold height
  gcongr

private theorem height_add (j k : ℕ) : height (j+k)=height j+height k := by
  unfold height
  push_cast
  ring

private theorem height_sub {j k : ℕ} (h : j ≤ k) : height (k-j)=height k-height j := by
  simp only [height,Nat.cast_sub h]
  ring

private def evenWeight (α θ h : ℝ) : ℝ≥0∞ := if 0<cubicEvenSlice 5 α 1 θ h then 1 else 0
private def slopeWeight (α θ h : ℝ) : ℝ≥0∞ := if 3*h^2<slope α θ then 1 else 0

private def innerArea (α θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ), evenWeight α θ h+slopeWeight α θ h

private theorem strip_lower (F : ℝ→ℝ≥0∞) (a b : ℝ) (c : ℝ≥0∞)
    (hf : ∀ t∈Ioc a b, c ≤ F t) :
    c*ENNReal.ofReal (b-a)  ≤  ∫⁻ t in Ioc a b, F t := by
  rw [←Real.volume_Ioc,←setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioc hf

private theorem bands_lower (i k : ℕ) {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (ws : List Band) (prev : ℕ) (hc : bandsCheck (vertices quarter i k) prev ws=true) :
    ENNReal.ofReal (height (bandUnits ws))  ≤  ∫⁻ h in Ioi (height prev), evenWeight α θ h := by
  induction ws generalizing prev with
  | nil => simp [bandUnits,height]
  | cons w ws ih =>
    have ok : (prev ≤ w.lo ∧ w.lo<w.hi) ∧
        (vertices quarter i k).all (fun v=>v.poly.positive w)=true ∧
        bandsCheck (vertices quarter i k) w.hi ws=true := by
      simpa only [bandsCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    obtain ⟨⟨hprev,hlo⟩,hw,htail⟩:=ok
    have hl := height_mono hlo.le
    have H := strip_lower (evenWeight α θ) (height w.lo) (height w.hi) 1 (by
      intro h hh
      simp only [evenWeight,if_pos (even_band quarter quarter_valid i k w hlo hw ha ht
        (Ioc_subset_Icc_self hh)),le_refl])
    rw [one_mul] at H
    change ENNReal.ofReal (height ((w.hi-w.lo)+bandUnits ws))  ≤  _
    rw [height_add,ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity),
      height_sub hlo.le]
    have hb := add_le_add H (ih w.hi htail)
    rw [←lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,Ioc_union_Ioi_eq_Ioi hl] at hb
    exact hb.trans (lintegral_mono_set (fun _ h => (height_mono hprev).trans_lt h))

private theorem column_lower (i k : ℕ) (c : Column) (hc : columnCheck quarter i k c=true)
    {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k) :
    ENNReal.ofReal (height (columnUnits c))  ≤  innerArea α θ := by
  have ok : (c.slopeEnd=0 ∨ (vertices quarter i k).all (fun v=>v.slopeCheck c.slopeEnd)=true) ∧
      bandsCheck (vertices quarter i k) 0 c.bands=true := by
    simpa only [columnCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using hc
  have he := bands_lower i k ha ht c.bands 0 ok.2
  have hz : height 0=0 := by norm_num [height]
  rw [hz] at he
  have hs : ENNReal.ofReal (height c.slopeEnd)  ≤  ∫⁻ h in Ioi (0:ℝ), slopeWeight α θ h := by
    rcases ok.1 with hzero|hv
    · simp [hzero,height]
    · have H := strip_lower (slopeWeight α θ) 0 (height c.slopeEnd) 1 (by
        intro h hh
        simp only [slopeWeight,if_pos (slope_band quarter quarter_valid i k c.slopeEnd hv ha ht
          ⟨hh.1.le,hh.2⟩),le_refl])
      rw [sub_zero,one_mul] at H
      exact H.trans (lintegral_mono_set (fun _ h => h.1))
  have hm : Measurable (evenWeight α θ) := by
    have hcont : Continuous (fun h=>cubicEvenSlice 5 α 1 θ h) := by unfold cubicEvenSlice; fun_prop
    exact Measurable.ite (isOpen_lt continuous_const hcont).measurableSet measurable_const measurable_const
  rw [innerArea,lintegral_add_left hm,columnUnits,height_add,
    ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity),add_comm]
  exact add_le_add he hs

private def areaUnits (u : ℕ) : ℝ≥0∞ := ENNReal.ofReal (height u * (Real.pi/512))

private theorem areaUnits_add (u v : ℕ) : areaUnits (u+v)=areaUnits u+areaUnits v := by
  simp only [areaUnits,height_add,add_mul]
  exact ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity)

private theorem angle_mono {k l : ℕ} (h : k ≤ l) : angle k ≤ angle l := by
  unfold angle
  gcongr

private theorem add_cells (α : ℝ) {k m n u v : ℕ} (hk : k ≤ m) (hn : m ≤ n)
    (h₁ : areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle m), innerArea α θ)
    (h₂ : areaUnits v  ≤  ∫⁻ θ in Ioc (angle m) (angle n), innerArea α θ) :
    areaUnits (u+v)  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ := by
  rw [areaUnits_add,←Ioc_union_Ioc_eq_Ioc (angle_mono hk) (angle_mono hn),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  exact add_le_add h₁ h₂

private theorem block_lower (i : ℕ) {α : ℝ} (ha : α∈alphaRange i) (cs : List Column)
    (k : ℕ) (hc : blockCheck quarter i k cs=true) :
    areaUnits (blockUnits cs)  ≤  ∫⁻ θ in Ioc (angle k) (angle (k+cs.length)), innerArea α θ := by
  induction cs generalizing k with
  | nil => simp [blockUnits,areaUnits,height]
  | cons c cs ih =>
    have hh : columnCheck quarter i k c=true ∧ blockCheck quarter i (k+1) cs=true := by
      simpa only [blockCheck,Bool.and_eq_true] using hc
    obtain ⟨h₁,h₂⟩ := hh
    have point := strip_lower (innerArea α) (angle k) (angle (k+1))
      (ENNReal.ofReal (height (columnUnits c))) (fun θ ht=>
        column_lower i k c h₁ ha (Ioc_subset_Icc_self ht))
    rw [angle_step,←ENNReal.ofReal_mul (by unfold height; positivity)] at point
    have tail := ih (k+1) h₂
    have join := add_cells α (Nat.le_succ k) (Nat.le_add_right _ _) point tail
    simpa only [blockUnits,List.map_cons,List.sum_cons,List.length_cons,
      show k+(cs.length+1)=k+1+cs.length by omega] using join

/-- The integer total in a concatenated row bounds the integral on precisely
the angular interval represented by that row. -/
theorem Segment.area_lower {i k n u : ℕ} (seg : Segment quarter i k n u)
    {α : ℝ} (ha : α∈alphaRange i) :
    ENNReal.ofReal ((u:ℝ)/512*(Real.pi/512))  ≤ 
      ∫⁻ θ in Ioc (angle k) (angle n), ∫⁻ h in Ioi (0:ℝ),
        (if 0<cubicEvenSlice 5 α 1 θ h then (1:ℝ≥0∞) else 0) +
        (if 3*h^2<slope α θ then (1:ℝ≥0∞) else 0) := by
  change areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ
  suffices H : k ≤ n ∧ areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ from H.2
  induction seg with
  | checked k n u cs hc en amount =>
    subst n
    subst u
    exact ⟨Nat.le_add_right _ _,block_lower i ha cs k hc⟩
  | join x y hx hy =>
    exact ⟨hx.1.trans hy.1,add_cells α hx.1 hy.1 hx.2 hy.2⟩


end EHP.Certificates.QuinticPaired
namespace EHP
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_000 : Segment quarter 64 0 32 21452 :=
  Segment.checked 0 32 21452 [
    ⟨208, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,408⟩, ⟨408,416⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,384⟩, ⟨384,412⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,384⟩, ⟨384,409⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,384⟩, ⟨384,405⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,391⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,388⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,384⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,380⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,364⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,360⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,352⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_032 : Segment quarter 64 32 64 16612 :=
  Segment.checked 32 64 16612 [
    ⟨289, [⟨0,288⟩, ⟨288,348⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,335⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,331⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,322⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,317⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,312⟩]⟩, ⟨275, [⟨0,300⟩, ⟨300,308⟩]⟩,
    ⟨273, [⟨0,303⟩]⟩, ⟨270, [⟨0,298⟩]⟩,
    ⟨267, [⟨0,293⟩]⟩, ⟨264, [⟨0,288⟩]⟩,
    ⟨261, [⟨0,283⟩]⟩, ⟨257, [⟨0,278⟩]⟩,
    ⟨254, [⟨0,273⟩]⟩, ⟨250, [⟨0,268⟩]⟩,
    ⟨246, [⟨0,263⟩]⟩, ⟨241, [⟨0,257⟩]⟩,
    ⟨237, [⟨0,252⟩]⟩, ⟨232, [⟨0,246⟩]⟩,
    ⟨227, [⟨0,241⟩]⟩, ⟨222, [⟨0,235⟩]⟩,
    ⟨217, [⟨0,229⟩]⟩, ⟨211, [⟨0,223⟩]⟩,
    ⟨205, [⟨0,217⟩]⟩, ⟨199, [⟨0,211⟩]⟩,
    ⟨193, [⟨0,205⟩]⟩, ⟨186, [⟨0,198⟩]⟩,
    ⟨179, [⟨0,191⟩]⟩,
    ⟨172, [⟨0,184⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_064 : Segment quarter 64 64 96 8630 :=
  Segment.checked 64 96 8630 [
    ⟨165, [⟨0,177⟩]⟩, ⟨157, [⟨0,169⟩, ⟨255,292⟩]⟩,
    ⟨149, [⟨0,161⟩, ⟨244,302⟩]⟩, ⟨140, [⟨0,152⟩, ⟨235,310⟩]⟩,
    ⟨131, [⟨0,143⟩, ⟨227,316⟩]⟩, ⟨121, [⟨0,133⟩, ⟨220,321⟩]⟩,
    ⟨111, [⟨0,122⟩, ⟨214,326⟩]⟩, ⟨99, [⟨0,110⟩, ⟨208,331⟩]⟩,
    ⟨87, [⟨0,96⟩, ⟨202,335⟩]⟩, ⟨72, [⟨0,81⟩, ⟨196,339⟩]⟩,
    ⟨55, [⟨0,61⟩, ⟨191,342⟩]⟩, ⟨28, [⟨0,29⟩, ⟨185,346⟩]⟩,
    ⟨0, [⟨180,349⟩]⟩, ⟨0, [⟨175,352⟩]⟩,
    ⟨0, [⟨170,354⟩]⟩, ⟨0, [⟨165,357⟩]⟩,
    ⟨0, [⟨160,360⟩]⟩, ⟨0, [⟨155,362⟩]⟩,
    ⟨0, [⟨150,364⟩]⟩, ⟨0, [⟨145,367⟩]⟩,
    ⟨0, [⟨141,369⟩]⟩, ⟨0, [⟨136,370⟩]⟩,
    ⟨0, [⟨131,372⟩]⟩, ⟨0, [⟨127,374⟩]⟩,
    ⟨0, [⟨122,376⟩]⟩, ⟨0, [⟨118,377⟩]⟩,
    ⟨0, [⟨114,379⟩]⟩, ⟨0, [⟨109,380⟩]⟩,
    ⟨0, [⟨105,381⟩]⟩, ⟨0, [⟨101,382⟩]⟩,
    ⟨0, [⟨97,383⟩]⟩,
    ⟨0, [⟨93,384⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_096 : Segment quarter 64 96 128 10931 :=
  Segment.checked 96 128 10931 [
    ⟨0, [⟨89,385⟩]⟩, ⟨0, [⟨85,386⟩]⟩,
    ⟨0, [⟨81,386⟩]⟩, ⟨0, [⟨77,387⟩]⟩,
    ⟨0, [⟨73,387⟩]⟩, ⟨0, [⟨69,387⟩]⟩,
    ⟨0, [⟨66,388⟩]⟩, ⟨0, [⟨62,388⟩]⟩,
    ⟨0, [⟨58,388⟩]⟩, ⟨0, [⟨55,388⟩]⟩,
    ⟨0, [⟨52,387⟩]⟩, ⟨0, [⟨48,387⟩]⟩,
    ⟨0, [⟨45,387⟩]⟩, ⟨0, [⟨42,386⟩]⟩,
    ⟨0, [⟨39,386⟩]⟩, ⟨0, [⟨36,385⟩]⟩,
    ⟨0, [⟨33,384⟩]⟩, ⟨0, [⟨30,383⟩]⟩,
    ⟨0, [⟨27,382⟩]⟩, ⟨0, [⟨25,381⟩]⟩,
    ⟨0, [⟨22,380⟩]⟩, ⟨0, [⟨20,379⟩]⟩,
    ⟨0, [⟨18,378⟩]⟩, ⟨0, [⟨16,376⟩]⟩,
    ⟨0, [⟨14,375⟩]⟩, ⟨0, [⟨12,373⟩]⟩,
    ⟨0, [⟨11,371⟩]⟩, ⟨0, [⟨10,370⟩]⟩,
    ⟨0, [⟨9,368⟩]⟩, ⟨0, [⟨8,366⟩]⟩,
    ⟨0, [⟨8,364⟩]⟩,
    ⟨0, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_128 : Segment quarter 64 128 160 13890 :=
  Segment.checked 128 160 13890 [
    ⟨0, [⟨8,359⟩]⟩, ⟨39, [⟨8,357⟩]⟩,
    ⟨56, [⟨8,354⟩]⟩, ⟨69, [⟨7,352⟩]⟩,
    ⟨79, [⟨7,349⟩]⟩, ⟨88, [⟨5,346⟩]⟩,
    ⟨97, [⟨2,343⟩]⟩, ⟨104, [⟨0,340⟩]⟩,
    ⟨111, [⟨0,337⟩]⟩, ⟨117, [⟨0,334⟩]⟩,
    ⟨123, [⟨0,330⟩]⟩, ⟨128, [⟨0,327⟩]⟩,
    ⟨133, [⟨0,324⟩]⟩, ⟨138, [⟨0,320⟩]⟩,
    ⟨142, [⟨0,316⟩]⟩, ⟨145, [⟨0,312⟩]⟩,
    ⟨149, [⟨0,308⟩]⟩, ⟨152, [⟨0,304⟩]⟩,
    ⟨155, [⟨0,300⟩]⟩, ⟨157, [⟨0,296⟩]⟩,
    ⟨160, [⟨0,291⟩]⟩, ⟨162, [⟨0,287⟩]⟩,
    ⟨163, [⟨0,282⟩]⟩, ⟨165, [⟨0,277⟩]⟩,
    ⟨166, [⟨0,272⟩]⟩, ⟨167, [⟨0,267⟩]⟩,
    ⟨167, [⟨0,262⟩]⟩, ⟨167, [⟨0,257⟩]⟩,
    ⟨167, [⟨0,251⟩]⟩, ⟨166, [⟨0,246⟩]⟩,
    ⟨165, [⟨0,240⟩]⟩,
    ⟨164, [⟨0,234⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_160 : Segment quarter 64 160 192 4975 :=
  Segment.checked 160 192 4975 [
    ⟨162, [⟨0,227⟩]⟩, ⟨160, [⟨0,221⟩]⟩,
    ⟨157, [⟨0,214⟩]⟩, ⟨154, [⟨0,207⟩]⟩,
    ⟨151, [⟨0,200⟩]⟩, ⟨147, [⟨0,193⟩]⟩,
    ⟨143, [⟨0,185⟩]⟩, ⟨138, [⟨0,177⟩]⟩,
    ⟨133, [⟨0,168⟩]⟩, ⟨128, [⟨0,160⟩]⟩,
    ⟨121, [⟨0,150⟩]⟩, ⟨114, [⟨0,140⟩]⟩,
    ⟨107, [⟨0,129⟩]⟩, ⟨98, [⟨0,117⟩]⟩,
    ⟨88, [⟨0,104⟩]⟩, ⟨76, [⟨0,89⟩]⟩,
    ⟨61, [⟨0,70⟩]⟩, ⟨41, [⟨0,45⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_192 : Segment quarter 64 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_224 : Segment quarter 64 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_256 : Segment quarter 64 256 288 461 :=
  Segment.checked 256 288 461 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨16, []⟩, ⟨32, []⟩,
    ⟨40, [⟨0,36⟩]⟩, ⟨47, [⟨0,53⟩]⟩,
    ⟨51, [⟨0,64⟩]⟩,
    ⟨55, [⟨6,73⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_288 : Segment quarter 64 288 320 3425 :=
  Segment.checked 288 320 3425 [
    ⟨57, [⟨10,81⟩]⟩, ⟨58, [⟨13,88⟩]⟩,
    ⟨57, [⟨14,94⟩]⟩, ⟨55, [⟨15,99⟩]⟩,
    ⟨52, [⟨16,105⟩]⟩, ⟨49, [⟨16,109⟩]⟩,
    ⟨44, [⟨16,114⟩]⟩, ⟨37, [⟨16,118⟩]⟩,
    ⟨26, [⟨16,122⟩]⟩, ⟨0, [⟨16,126⟩]⟩,
    ⟨0, [⟨15,129⟩]⟩, ⟨0, [⟨15,132⟩]⟩,
    ⟨0, [⟨15,135⟩]⟩, ⟨0, [⟨15,137⟩]⟩,
    ⟨0, [⟨16,140⟩]⟩, ⟨0, [⟨18,142⟩]⟩,
    ⟨0, [⟨20,143⟩]⟩, ⟨0, [⟨22,145⟩]⟩,
    ⟨0, [⟨25,146⟩]⟩, ⟨0, [⟨28,147⟩]⟩,
    ⟨0, [⟨32,148⟩]⟩, ⟨0, [⟨36,149⟩]⟩,
    ⟨0, [⟨40,149⟩]⟩, ⟨0, [⟨45,148⟩]⟩,
    ⟨0, [⟨50,147⟩]⟩, ⟨0, [⟨56,146⟩]⟩,
    ⟨0, [⟨63,144⟩]⟩, ⟨0, [⟨70,140⟩]⟩,
    ⟨0, [⟨79,136⟩]⟩, ⟨0, [⟨90,129⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_320 : Segment quarter 64 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_352 : Segment quarter 64 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_384 : Segment quarter 64 384 416 12670 :=
  Segment.checked 384 416 12670 [
    ⟨0, []⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨103, [⟨0,118⟩]⟩, ⟨115, [⟨0,132⟩]⟩,
    ⟨125, [⟨0,145⟩]⟩, ⟨135, [⟨0,157⟩]⟩,
    ⟨144, [⟨0,168⟩]⟩, ⟨153, [⟨0,178⟩]⟩,
    ⟨160, [⟨0,188⟩]⟩, ⟨168, [⟨0,197⟩]⟩,
    ⟨175, [⟨0,206⟩]⟩, ⟨181, [⟨0,215⟩]⟩,
    ⟨187, [⟨0,223⟩]⟩, ⟨193, [⟨0,231⟩]⟩,
    ⟨198, [⟨0,239⟩]⟩, ⟨203, [⟨0,246⟩]⟩,
    ⟨208, [⟨0,253⟩]⟩, ⟨212, [⟨0,260⟩]⟩,
    ⟨216, [⟨0,267⟩]⟩, ⟨220, [⟨0,274⟩]⟩,
    ⟨223, [⟨0,280⟩]⟩, ⟨227, [⟨0,286⟩]⟩,
    ⟨230, [⟨0,293⟩]⟩, ⟨233, [⟨0,299⟩]⟩,
    ⟨235, [⟨0,305⟩]⟩, ⟨237, [⟨0,310⟩]⟩,
    ⟨239, [⟨0,316⟩]⟩, ⟨241, [⟨0,322⟩]⟩,
    ⟨243, [⟨0,327⟩]⟩,
    ⟨244, [⟨0,332⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_416 : Segment quarter 64 416 448 20058 :=
  Segment.checked 416 448 20058 [
    ⟨245, [⟨0,338⟩]⟩, ⟨246, [⟨0,343⟩]⟩,
    ⟨247, [⟨0,348⟩]⟩, ⟨247, [⟨0,353⟩]⟩,
    ⟨247, [⟨0,357⟩]⟩, ⟨247, [⟨0,362⟩]⟩,
    ⟨246, [⟨0,367⟩]⟩, ⟨245, [⟨0,371⟩]⟩,
    ⟨245, [⟨0,376⟩]⟩, ⟨243, [⟨0,380⟩]⟩,
    ⟨242, [⟨0,385⟩]⟩, ⟨241, [⟨0,389⟩]⟩,
    ⟨239, [⟨0,393⟩]⟩, ⟨237, [⟨0,397⟩]⟩,
    ⟨235, [⟨0,401⟩]⟩, ⟨233, [⟨0,405⟩]⟩,
    ⟨230, [⟨0,409⟩]⟩, ⟨228, [⟨0,412⟩]⟩,
    ⟨225, [⟨0,416⟩]⟩, ⟨222, [⟨0,420⟩]⟩,
    ⟨218, [⟨0,423⟩]⟩, ⟨215, [⟨0,427⟩]⟩,
    ⟨212, [⟨0,430⟩]⟩, ⟨208, [⟨0,433⟩]⟩,
    ⟨204, [⟨0,436⟩]⟩, ⟨200, [⟨0,439⟩]⟩,
    ⟨196, [⟨0,442⟩]⟩, ⟨191, [⟨0,445⟩]⟩,
    ⟨187, [⟨0,448⟩]⟩, ⟨182, [⟨0,451⟩]⟩,
    ⟨177, [⟨0,454⟩]⟩,
    ⟨172, [⟨0,456⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_448 : Segment quarter 64 448 480 17264 :=
  Segment.checked 448 480 17264 [
    ⟨167, [⟨0,459⟩]⟩, ⟨162, [⟨0,461⟩]⟩,
    ⟨156, [⟨0,464⟩]⟩, ⟨150, [⟨0,466⟩]⟩,
    ⟨145, [⟨0,468⟩]⟩, ⟨139, [⟨0,470⟩]⟩,
    ⟨132, [⟨0,472⟩]⟩, ⟨126, [⟨0,474⟩]⟩,
    ⟨120, [⟨0,476⟩]⟩, ⟨113, [⟨0,478⟩]⟩,
    ⟨106, [⟨0,480⟩]⟩, ⟨99, [⟨0,481⟩]⟩,
    ⟨92, [⟨0,483⟩]⟩, ⟨84, [⟨4,484⟩]⟩,
    ⟨76, [⟨9,486⟩]⟩, ⟨68, [⟨12,487⟩]⟩,
    ⟨59, [⟨13,489⟩]⟩, ⟨49, [⟨14,490⟩]⟩,
    ⟨37, [⟨14,491⟩]⟩, ⟨22, [⟨15,492⟩]⟩,
    ⟨0, [⟨15,493⟩]⟩, ⟨0, [⟨15,494⟩]⟩,
    ⟨0, [⟨16,494⟩]⟩, ⟨0, [⟨16,495⟩]⟩,
    ⟨0, [⟨18,496⟩]⟩, ⟨0, [⟨19,496⟩]⟩,
    ⟨0, [⟨21,497⟩]⟩, ⟨0, [⟨23,497⟩]⟩,
    ⟨0, [⟨25,497⟩]⟩, ⟨0, [⟨28,498⟩]⟩,
    ⟨0, [⟨31,498⟩]⟩,
    ⟨0, [⟨34,498⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment064_480 : Segment quarter 64 480 512 17841 :=
  Segment.checked 480 512 17841 [
    ⟨0, [⟨37,498⟩]⟩, ⟨0, [⟨41,498⟩]⟩,
    ⟨0, [⟨45,497⟩]⟩, ⟨0, [⟨49,497⟩]⟩,
    ⟨0, [⟨54,497⟩]⟩, ⟨0, [⟨59,496⟩]⟩,
    ⟨0, [⟨64,495⟩]⟩, ⟨21, [⟨69,495⟩]⟩,
    ⟨37, [⟨0,17⟩, ⟨75,494⟩]⟩, ⟨49, [⟨0,34⟩, ⟨80,493⟩]⟩,
    ⟨59, [⟨0,44⟩, ⟨85,493⟩]⟩, ⟨68, [⟨0,52⟩, ⟨90,492⟩]⟩,
    ⟨77, [⟨0,60⟩, ⟨95,491⟩]⟩, ⟨85, [⟨0,66⟩, ⟨99,490⟩]⟩,
    ⟨93, [⟨0,73⟩, ⟨103,488⟩]⟩, ⟨101, [⟨0,80⟩, ⟨106,487⟩]⟩,
    ⟨109, [⟨0,87⟩, ⟨106,486⟩]⟩, ⟨116, [⟨0,95⟩, ⟨106,120⟩, ⟨120,484⟩]⟩,
    ⟨123, [⟨0,96⟩, ⟨96,108⟩, ⟨108,144⟩, ⟨144,483⟩]⟩, ⟨130, [⟨0,96⟩, ⟨96,120⟩, ⟨120,482⟩]⟩,
    ⟨137, [⟨0,96⟩, ⟨96,120⟩, ⟨120,384⟩, ⟨384,480⟩]⟩, ⟨144, [⟨0,120⟩, ⟨120,192⟩, ⟨192,478⟩]⟩,
    ⟨150, [⟨0,96⟩, ⟨96,144⟩, ⟨144,477⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,144⟩, ⟨144,475⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,473⟩]⟩, ⟨169, [⟨0,144⟩, ⟨144,471⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,469⟩]⟩, ⟨181, [⟨0,144⟩, ⟨144,192⟩, ⟨192,467⟩]⟩,
    ⟨187, [⟨0,144⟩, ⟨144,192⟩, ⟨192,465⟩]⟩, ⟨192, [⟨0,96⟩, ⟨96,192⟩, ⟨192,463⟩]⟩,
    ⟨198, [⟨0,96⟩, ⟨96,192⟩, ⟨192,460⟩]⟩,
    ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,458⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row064 : Segment quarter 64 0 512 148209 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment064_000 segment064_032) (Segment.join segment064_064 segment064_096)) (Segment.join (Segment.join segment064_128 segment064_160) (Segment.join segment064_192 segment064_224))) (Segment.join (Segment.join (Segment.join segment064_256 segment064_288) (Segment.join segment064_320 segment064_352)) (Segment.join (Segment.join segment064_384 segment064_416) (Segment.join segment064_448 segment064_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_000 : Segment quarter 65 0 32 21436 :=
  Segment.checked 0 32 21436 [
    ⟨211, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,408⟩, ⟨408,417⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,384⟩, ⟨384,413⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,384⟩, ⟨384,410⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,384⟩, ⟨384,407⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,393⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,389⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,385⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,382⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,350⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_032 : Segment quarter 65 32 64 16474 :=
  Segment.checked 32 64 16474 [
    ⟨289, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,337⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,332⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,328⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,324⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨277, [⟨0,300⟩, ⟨300,310⟩]⟩, ⟨274, [⟨0,303⟩, ⟨303,305⟩]⟩,
    ⟨272, [⟨0,300⟩]⟩, ⟨269, [⟨0,295⟩]⟩,
    ⟨266, [⟨0,291⟩]⟩, ⟨263, [⟨0,286⟩]⟩,
    ⟨259, [⟨0,281⟩]⟩, ⟨256, [⟨0,275⟩]⟩,
    ⟨252, [⟨0,270⟩]⟩, ⟨248, [⟨0,265⟩]⟩,
    ⟨244, [⟨0,260⟩]⟩, ⟨239, [⟨0,254⟩]⟩,
    ⟨235, [⟨0,249⟩]⟩, ⟨230, [⟨0,244⟩]⟩,
    ⟨225, [⟨0,238⟩]⟩, ⟨220, [⟨0,232⟩]⟩,
    ⟨214, [⟨0,226⟩]⟩, ⟨208, [⟨0,220⟩]⟩,
    ⟨203, [⟨0,214⟩]⟩, ⟨196, [⟨0,208⟩]⟩,
    ⟨190, [⟨0,202⟩]⟩, ⟨183, [⟨0,195⟩]⟩,
    ⟨176, [⟨0,188⟩]⟩,
    ⟨169, [⟨0,181⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_064 : Segment quarter 65 64 96 8737 :=
  Segment.checked 64 96 8737 [
    ⟨161, [⟨0,173⟩, ⟨256,292⟩]⟩, ⟨153, [⟨0,165⟩, ⟨245,303⟩]⟩,
    ⟨145, [⟨0,157⟩, ⟨236,310⟩]⟩, ⟨136, [⟨0,148⟩, ⟨228,317⟩]⟩,
    ⟨127, [⟨0,139⟩, ⟨221,322⟩]⟩, ⟨117, [⟨0,128⟩, ⟨215,327⟩]⟩,
    ⟨106, [⟨0,117⟩, ⟨209,331⟩]⟩, ⟨94, [⟨0,105⟩, ⟨203,335⟩]⟩,
    ⟨81, [⟨0,90⟩, ⟨197,339⟩]⟩, ⟨66, [⟨0,73⟩, ⟨192,343⟩]⟩,
    ⟨46, [⟨0,50⟩, ⟨186,346⟩]⟩, ⟨0, [⟨181,349⟩]⟩,
    ⟨0, [⟨176,352⟩]⟩, ⟨0, [⟨171,355⟩]⟩,
    ⟨0, [⟨166,358⟩]⟩, ⟨0, [⟨161,360⟩]⟩,
    ⟨0, [⟨156,363⟩]⟩, ⟨0, [⟨151,365⟩]⟩,
    ⟨0, [⟨147,367⟩]⟩, ⟨0, [⟨142,369⟩]⟩,
    ⟨0, [⟨137,371⟩]⟩, ⟨0, [⟨133,373⟩]⟩,
    ⟨0, [⟨128,375⟩]⟩, ⟨0, [⟨124,376⟩]⟩,
    ⟨0, [⟨119,378⟩]⟩, ⟨0, [⟨115,379⟩]⟩,
    ⟨0, [⟨111,381⟩]⟩, ⟨0, [⟨106,382⟩]⟩,
    ⟨0, [⟨102,383⟩]⟩, ⟨0, [⟨98,384⟩]⟩,
    ⟨0, [⟨94,385⟩]⟩,
    ⟨0, [⟨90,386⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_096 : Segment quarter 65 96 128 11017 :=
  Segment.checked 96 128 11017 [
    ⟨0, [⟨86,387⟩]⟩, ⟨0, [⟨82,387⟩]⟩,
    ⟨0, [⟨78,388⟩]⟩, ⟨0, [⟨74,388⟩]⟩,
    ⟨0, [⟨70,389⟩]⟩, ⟨0, [⟨67,389⟩]⟩,
    ⟨0, [⟨63,389⟩]⟩, ⟨0, [⟨60,389⟩]⟩,
    ⟨0, [⟨56,389⟩]⟩, ⟨0, [⟨53,389⟩]⟩,
    ⟨0, [⟨49,389⟩]⟩, ⟨0, [⟨46,388⟩]⟩,
    ⟨0, [⟨43,388⟩]⟩, ⟨0, [⟨40,387⟩]⟩,
    ⟨0, [⟨37,387⟩]⟩, ⟨0, [⟨34,386⟩]⟩,
    ⟨0, [⟨31,385⟩]⟩, ⟨0, [⟨28,384⟩]⟩,
    ⟨0, [⟨26,383⟩]⟩, ⟨0, [⟨23,382⟩]⟩,
    ⟨0, [⟨21,381⟩]⟩, ⟨0, [⟨18,379⟩]⟩,
    ⟨0, [⟨16,378⟩]⟩, ⟨0, [⟨14,377⟩]⟩,
    ⟨0, [⟨13,375⟩]⟩, ⟨0, [⟨11,373⟩]⟩,
    ⟨0, [⟨10,372⟩]⟩, ⟨0, [⟨9,370⟩]⟩,
    ⟨0, [⟨8,368⟩]⟩, ⟨0, [⟨8,366⟩]⟩,
    ⟨0, [⟨8,364⟩]⟩,
    ⟨0, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_128 : Segment quarter 65 128 160 13992 :=
  Segment.checked 128 160 13992 [
    ⟨32, [⟨8,359⟩]⟩, ⟨51, [⟨8,357⟩]⟩,
    ⟨65, [⟨7,354⟩]⟩, ⟨76, [⟨7,351⟩]⟩,
    ⟨85, [⟨6,349⟩]⟩, ⟨94, [⟨4,346⟩]⟩,
    ⟨102, [⟨0,343⟩]⟩, ⟨109, [⟨0,340⟩]⟩,
    ⟨115, [⟨0,336⟩]⟩, ⟨121, [⟨0,333⟩]⟩,
    ⟨127, [⟨0,330⟩]⟩, ⟨132, [⟨0,326⟩]⟩,
    ⟨136, [⟨0,323⟩]⟩, ⟨141, [⟨0,319⟩]⟩,
    ⟨145, [⟨0,315⟩]⟩, ⟨148, [⟨0,311⟩]⟩,
    ⟨151, [⟨0,307⟩]⟩, ⟨154, [⟨0,303⟩]⟩,
    ⟨157, [⟨0,299⟩]⟩, ⟨159, [⟨0,295⟩]⟩,
    ⟨162, [⟨0,290⟩]⟩, ⟨163, [⟨0,286⟩]⟩,
    ⟨165, [⟨0,281⟩]⟩, ⟨166, [⟨0,276⟩]⟩,
    ⟨167, [⟨0,271⟩]⟩, ⟨168, [⟨0,266⟩]⟩,
    ⟨168, [⟨0,260⟩]⟩, ⟨168, [⟨0,255⟩]⟩,
    ⟨167, [⟨0,249⟩]⟩, ⟨166, [⟨0,244⟩]⟩,
    ⟨165, [⟨0,238⟩]⟩,
    ⟨163, [⟨0,232⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_160 : Segment quarter 65 160 192 4842 :=
  Segment.checked 160 192 4842 [
    ⟨161, [⟨0,225⟩]⟩, ⟨159, [⟨0,219⟩]⟩,
    ⟨156, [⟨0,212⟩]⟩, ⟨153, [⟨0,205⟩]⟩,
    ⟨150, [⟨0,198⟩]⟩, ⟨146, [⟨0,190⟩]⟩,
    ⟨142, [⟨0,182⟩]⟩, ⟨137, [⟨0,174⟩]⟩,
    ⟨132, [⟨0,165⟩]⟩, ⟨126, [⟨0,156⟩]⟩,
    ⟨119, [⟨0,146⟩]⟩, ⟨112, [⟨0,136⟩]⟩,
    ⟨103, [⟨0,125⟩]⟩, ⟨94, [⟨0,112⟩]⟩,
    ⟨83, [⟨0,98⟩]⟩, ⟨70, [⟨0,82⟩]⟩,
    ⟨54, [⟨0,62⟩]⟩, ⟨28, [⟨0,30⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_192 : Segment quarter 65 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_224 : Segment quarter 65 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_256 : Segment quarter 65 256 288 484 :=
  Segment.checked 256 288 484 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨24, []⟩, ⟨35, []⟩,
    ⟨43, [⟨0,43⟩]⟩, ⟨48, [⟨0,57⟩]⟩,
    ⟨52, [⟨6,67⟩]⟩,
    ⟨55, [⟨10,76⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_288 : Segment quarter 65 288 320 3249 :=
  Segment.checked 288 320 3249 [
    ⟨56, [⟨13,83⟩]⟩, ⟨56, [⟨14,89⟩]⟩,
    ⟨55, [⟨15,95⟩]⟩, ⟨53, [⟨16,101⟩]⟩,
    ⟨50, [⟨16,106⟩]⟩, ⟨45, [⟨16,110⟩]⟩,
    ⟨39, [⟨16,115⟩]⟩, ⟨30, [⟨16,119⟩]⟩,
    ⟨14, [⟨16,122⟩]⟩, ⟨0, [⟨16,126⟩]⟩,
    ⟨0, [⟨15,129⟩]⟩, ⟨0, [⟨15,132⟩]⟩,
    ⟨0, [⟨15,134⟩]⟩, ⟨0, [⟨16,137⟩]⟩,
    ⟨0, [⟨17,139⟩]⟩, ⟨0, [⟨19,141⟩]⟩,
    ⟨0, [⟨21,142⟩]⟩, ⟨0, [⟨24,144⟩]⟩,
    ⟨0, [⟨27,145⟩]⟩, ⟨0, [⟨31,146⟩]⟩,
    ⟨0, [⟨35,146⟩]⟩, ⟨0, [⟨39,146⟩]⟩,
    ⟨0, [⟨44,146⟩]⟩, ⟨0, [⟨49,145⟩]⟩,
    ⟨0, [⟨55,144⟩]⟩, ⟨0, [⟨61,142⟩]⟩,
    ⟨0, [⟨69,138⟩]⟩, ⟨0, [⟨77,134⟩]⟩,
    ⟨0, [⟨89,127⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_320 : Segment quarter 65 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_352 : Segment quarter 65 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_384 : Segment quarter 65 384 416 12928 :=
  Segment.checked 384 416 12928 [
    ⟨32, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨95, [⟨0,109⟩]⟩,
    ⟨108, [⟨0,124⟩]⟩, ⟨119, [⟨0,138⟩]⟩,
    ⟨129, [⟨0,150⟩]⟩, ⟨139, [⟨0,162⟩]⟩,
    ⟨148, [⟨0,172⟩]⟩, ⟨156, [⟨0,182⟩]⟩,
    ⟨163, [⟨0,192⟩]⟩, ⟨170, [⟨0,201⟩]⟩,
    ⟨177, [⟨0,210⟩]⟩, ⟨183, [⟨0,218⟩]⟩,
    ⟨189, [⟨0,226⟩]⟩, ⟨195, [⟨0,234⟩]⟩,
    ⟨200, [⟨0,242⟩]⟩, ⟨205, [⟨0,249⟩]⟩,
    ⟨209, [⟨0,256⟩]⟩, ⟨213, [⟨0,263⟩]⟩,
    ⟨217, [⟨0,270⟩]⟩, ⟨221, [⟨0,276⟩]⟩,
    ⟨225, [⟨0,283⟩]⟩, ⟨228, [⟨0,289⟩]⟩,
    ⟨231, [⟨0,295⟩]⟩, ⟨233, [⟨0,301⟩]⟩,
    ⟨236, [⟨0,307⟩]⟩, ⟨238, [⟨0,313⟩]⟩,
    ⟨240, [⟨0,318⟩]⟩, ⟨241, [⟨0,324⟩]⟩,
    ⟨243, [⟨0,329⟩]⟩,
    ⟨244, [⟨0,334⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_416 : Segment quarter 65 416 448 20045 :=
  Segment.checked 416 448 20045 [
    ⟨245, [⟨0,340⟩]⟩, ⟨246, [⟨0,345⟩]⟩,
    ⟨246, [⟨0,350⟩]⟩, ⟨246, [⟨0,355⟩]⟩,
    ⟨246, [⟨0,359⟩]⟩, ⟨246, [⟨0,364⟩]⟩,
    ⟨245, [⟨0,369⟩]⟩, ⟨245, [⟨0,373⟩]⟩,
    ⟨244, [⟨0,378⟩]⟩, ⟨242, [⟨0,382⟩]⟩,
    ⟨241, [⟨0,386⟩]⟩, ⟨239, [⟨0,390⟩]⟩,
    ⟨238, [⟨0,395⟩]⟩, ⟨236, [⟨0,399⟩]⟩,
    ⟨233, [⟨0,403⟩]⟩, ⟨231, [⟨0,406⟩]⟩,
    ⟨228, [⟨0,410⟩]⟩, ⟨226, [⟨0,414⟩]⟩,
    ⟨223, [⟨0,417⟩]⟩, ⟨220, [⟨0,421⟩]⟩,
    ⟨216, [⟨0,424⟩]⟩, ⟨213, [⟨0,428⟩]⟩,
    ⟨209, [⟨0,431⟩]⟩, ⟨205, [⟨0,434⟩]⟩,
    ⟨201, [⟨0,437⟩]⟩, ⟨197, [⟨0,440⟩]⟩,
    ⟨193, [⟨0,443⟩]⟩, ⟨188, [⟨0,446⟩]⟩,
    ⟨184, [⟨0,449⟩]⟩, ⟨179, [⟨0,452⟩]⟩,
    ⟨174, [⟨0,454⟩]⟩,
    ⟨169, [⟨0,457⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_448 : Segment quarter 65 448 480 17148 :=
  Segment.checked 448 480 17148 [
    ⟨164, [⟨0,460⟩]⟩, ⟨158, [⟨0,462⟩]⟩,
    ⟨153, [⟨0,464⟩]⟩, ⟨147, [⟨0,467⟩]⟩,
    ⟨141, [⟨0,469⟩]⟩, ⟨135, [⟨0,471⟩]⟩,
    ⟨129, [⟨0,473⟩]⟩, ⟨122, [⟨0,475⟩]⟩,
    ⟨116, [⟨0,477⟩]⟩, ⟨109, [⟨0,478⟩]⟩,
    ⟨102, [⟨0,480⟩]⟩, ⟨95, [⟨0,482⟩]⟩,
    ⟨87, [⟨0,483⟩]⟩, ⟨79, [⟨8,485⟩]⟩,
    ⟨71, [⟨11,486⟩]⟩, ⟨62, [⟨12,488⟩]⟩,
    ⟨53, [⟨13,489⟩]⟩, ⟨42, [⟨14,490⟩]⟩,
    ⟨28, [⟨14,491⟩]⟩, ⟨0, [⟨15,492⟩]⟩,
    ⟨0, [⟨15,493⟩]⟩, ⟨0, [⟨15,494⟩]⟩,
    ⟨0, [⟨16,494⟩]⟩, ⟨0, [⟨17,495⟩]⟩,
    ⟨0, [⟨18,496⟩]⟩, ⟨0, [⟨20,496⟩]⟩,
    ⟨0, [⟨22,497⟩]⟩, ⟨0, [⟨24,497⟩]⟩,
    ⟨0, [⟨26,497⟩]⟩, ⟨0, [⟨29,497⟩]⟩,
    ⟨0, [⟨32,497⟩]⟩,
    ⟨0, [⟨36,497⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment065_480 : Segment quarter 65 480 512 17899 :=
  Segment.checked 480 512 17899 [
    ⟨0, [⟨39,497⟩]⟩, ⟨0, [⟨43,497⟩]⟩,
    ⟨0, [⟨47,497⟩]⟩, ⟨0, [⟨52,496⟩]⟩,
    ⟨0, [⟨56,496⟩]⟩, ⟨0, [⟨61,495⟩]⟩,
    ⟨0, [⟨67,495⟩]⟩, ⟨29, [⟨72,494⟩]⟩,
    ⟨42, [⟨0,26⟩, ⟨77,493⟩]⟩, ⟨53, [⟨0,39⟩, ⟨83,493⟩]⟩,
    ⟨63, [⟨0,48⟩, ⟨88,492⟩]⟩, ⟨72, [⟨0,56⟩, ⟨93,491⟩]⟩,
    ⟨81, [⟨0,63⟩, ⟨97,490⟩]⟩, ⟨89, [⟨0,70⟩, ⟨101,489⟩]⟩,
    ⟨97, [⟨0,76⟩, ⟨105,487⟩]⟩, ⟨105, [⟨0,83⟩, ⟨107,486⟩]⟩,
    ⟨112, [⟨0,90⟩, ⟨107,485⟩]⟩, ⟨119, [⟨0,99⟩, ⟨106,120⟩, ⟨120,483⟩]⟩,
    ⟨127, [⟨0,108⟩, ⟨108,120⟩, ⟨120,482⟩]⟩, ⟨133, [⟨0,96⟩, ⟨96,120⟩, ⟨120,480⟩]⟩,
    ⟨140, [⟨0,120⟩, ⟨120,192⟩, ⟨192,479⟩]⟩, ⟨147, [⟨0,120⟩, ⟨120,144⟩, ⟨144,477⟩]⟩,
    ⟨153, [⟨0,96⟩, ⟨96,144⟩, ⟨144,475⟩]⟩, ⟨160, [⟨0,96⟩, ⟨96,144⟩, ⟨144,473⟩]⟩,
    ⟨166, [⟨0,144⟩, ⟨144,472⟩]⟩, ⟨172, [⟨0,144⟩, ⟨144,470⟩]⟩,
    ⟨178, [⟨0,144⟩, ⟨144,384⟩, ⟨384,468⟩]⟩, ⟨184, [⟨0,144⟩, ⟨144,192⟩, ⟨192,465⟩]⟩,
    ⟨190, [⟨0,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩, ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,461⟩]⟩,
    ⟨201, [⟨0,96⟩, ⟨96,192⟩, ⟨192,459⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,456⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row065 : Segment quarter 65 0 512 148251 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment065_000 segment065_032) (Segment.join segment065_064 segment065_096)) (Segment.join (Segment.join segment065_128 segment065_160) (Segment.join segment065_192 segment065_224))) (Segment.join (Segment.join (Segment.join segment065_256 segment065_288) (Segment.join segment065_320 segment065_352)) (Segment.join (Segment.join segment065_384 segment065_416) (Segment.join segment065_448 segment065_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_000 : Segment quarter 66 0 32 21405 :=
  Segment.checked 0 32 21405 [
    ⟨213, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,408⟩, ⟨408,418⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,384⟩, ⟨384,415⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,384⟩, ⟨384,411⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,390⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,387⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,383⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,379⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,375⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,355⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,347⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_032 : Segment quarter 66 32 64 16365 :=
  Segment.checked 32 64 16365 [
    ⟨288, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,334⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,330⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,321⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,312⟩]⟩,
    ⟨276, [⟨0,300⟩, ⟨300,307⟩]⟩, ⟨273, [⟨0,302⟩]⟩,
    ⟨270, [⟨0,298⟩]⟩, ⟨268, [⟨0,293⟩]⟩,
    ⟨265, [⟨0,288⟩]⟩, ⟨261, [⟨0,283⟩]⟩,
    ⟨258, [⟨0,278⟩]⟩, ⟨254, [⟨0,273⟩]⟩,
    ⟨250, [⟨0,267⟩]⟩, ⟨246, [⟨0,262⟩]⟩,
    ⟨242, [⟨0,257⟩]⟩, ⟨237, [⟨0,252⟩]⟩,
    ⟨233, [⟨0,246⟩]⟩, ⟨228, [⟨0,241⟩]⟩,
    ⟨223, [⟨0,235⟩]⟩, ⟨217, [⟨0,229⟩]⟩,
    ⟨212, [⟨0,223⟩]⟩, ⟨206, [⟨0,217⟩]⟩,
    ⟨200, [⟨0,211⟩]⟩, ⟨194, [⟨0,205⟩]⟩,
    ⟨187, [⟨0,198⟩]⟩, ⟨180, [⟨0,192⟩]⟩,
    ⟨173, [⟨0,185⟩]⟩,
    ⟨166, [⟨0,177⟩, ⟨257,293⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_064 : Segment quarter 66 64 96 8869 :=
  Segment.checked 64 96 8869 [
    ⟨158, [⟨0,170⟩, ⟨246,303⟩]⟩, ⟨150, [⟨0,162⟩, ⟨237,311⟩]⟩,
    ⟨141, [⟨0,153⟩, ⟨229,317⟩]⟩, ⟨132, [⟨0,144⟩, ⟨223,322⟩]⟩,
    ⟨123, [⟨0,134⟩, ⟨216,327⟩]⟩, ⟨113, [⟨0,124⟩, ⟨210,332⟩]⟩,
    ⟨101, [⟨0,112⟩, ⟨204,336⟩]⟩, ⟨89, [⟨0,99⟩, ⟨199,340⟩]⟩,
    ⟨75, [⟨0,84⟩, ⟨193,343⟩]⟩, ⟨58, [⟨0,65⟩, ⟨188,347⟩]⟩,
    ⟨35, [⟨0,38⟩, ⟨182,350⟩]⟩, ⟨0, [⟨177,353⟩]⟩,
    ⟨0, [⟨172,356⟩]⟩, ⟨0, [⟨167,358⟩]⟩,
    ⟨0, [⟨162,361⟩]⟩, ⟨0, [⟨157,363⟩]⟩,
    ⟨0, [⟨153,366⟩]⟩, ⟨0, [⟨148,368⟩]⟩,
    ⟨0, [⟨143,370⟩]⟩, ⟨0, [⟨139,372⟩]⟩,
    ⟨0, [⟨134,374⟩]⟩, ⟨0, [⟨130,376⟩]⟩,
    ⟨0, [⟨125,377⟩]⟩, ⟨0, [⟨121,379⟩]⟩,
    ⟨0, [⟨116,380⟩]⟩, ⟨0, [⟨112,382⟩]⟩,
    ⟨0, [⟨108,383⟩]⟩, ⟨0, [⟨104,384⟩]⟩,
    ⟨0, [⟨99,385⟩]⟩, ⟨0, [⟨95,386⟩]⟩,
    ⟨0, [⟨91,387⟩]⟩,
    ⟨0, [⟨87,388⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_096 : Segment quarter 66 96 128 11117 :=
  Segment.checked 96 128 11117 [
    ⟨0, [⟨83,388⟩]⟩, ⟨0, [⟨79,389⟩]⟩,
    ⟨0, [⟨75,389⟩]⟩, ⟨0, [⟨72,390⟩]⟩,
    ⟨0, [⟨68,390⟩]⟩, ⟨0, [⟨64,390⟩]⟩,
    ⟨0, [⟨61,390⟩]⟩, ⟨0, [⟨57,390⟩]⟩,
    ⟨0, [⟨54,390⟩]⟩, ⟨0, [⟨50,390⟩]⟩,
    ⟨0, [⟨47,390⟩]⟩, ⟨0, [⟨44,389⟩]⟩,
    ⟨0, [⟨41,389⟩]⟩, ⟨0, [⟨38,388⟩]⟩,
    ⟨0, [⟨35,387⟩]⟩, ⟨0, [⟨32,387⟩]⟩,
    ⟨0, [⟨29,386⟩]⟩, ⟨0, [⟨26,385⟩]⟩,
    ⟨0, [⟨24,384⟩]⟩, ⟨0, [⟨21,383⟩]⟩,
    ⟨0, [⟨19,381⟩]⟩, ⟨0, [⟨17,380⟩]⟩,
    ⟨0, [⟨15,379⟩]⟩, ⟨0, [⟨13,377⟩]⟩,
    ⟨0, [⟨12,375⟩]⟩, ⟨0, [⟨10,374⟩]⟩,
    ⟨0, [⟨9,372⟩]⟩, ⟨0, [⟨9,370⟩]⟩,
    ⟨0, [⟨8,368⟩]⟩, ⟨0, [⟨8,366⟩]⟩,
    ⟨0, [⟨8,364⟩]⟩,
    ⟨22, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_128 : Segment quarter 66 128 160 14059 :=
  Segment.checked 128 160 14059 [
    ⟨45, [⟨8,359⟩]⟩, ⟨60, [⟨8,356⟩]⟩,
    ⟨72, [⟨7,354⟩]⟩, ⟨82, [⟨6,351⟩]⟩,
    ⟨91, [⟨5,348⟩]⟩, ⟨99, [⟨0,345⟩]⟩,
    ⟨107, [⟨0,342⟩]⟩, ⟨113, [⟨0,339⟩]⟩,
    ⟨119, [⟨0,336⟩]⟩, ⟨125, [⟨0,333⟩]⟩,
    ⟨130, [⟨0,329⟩]⟩, ⟨135, [⟨0,326⟩]⟩,
    ⟨139, [⟨0,322⟩]⟩, ⟨144, [⟨0,318⟩]⟩,
    ⟨147, [⟨0,314⟩]⟩, ⟨151, [⟨0,310⟩]⟩,
    ⟨154, [⟨0,306⟩]⟩, ⟨157, [⟨0,302⟩]⟩,
    ⟨159, [⟨0,298⟩]⟩, ⟨161, [⟨0,293⟩]⟩,
    ⟨163, [⟨0,289⟩]⟩, ⟨165, [⟨0,284⟩]⟩,
    ⟨166, [⟨0,279⟩]⟩, ⟨167, [⟨0,274⟩]⟩,
    ⟨168, [⟨0,269⟩]⟩, ⟨169, [⟨0,264⟩]⟩,
    ⟨169, [⟨0,259⟩]⟩, ⟨168, [⟨0,253⟩]⟩,
    ⟨167, [⟨0,248⟩]⟩, ⟨166, [⟨0,242⟩]⟩,
    ⟨165, [⟨0,236⟩]⟩,
    ⟨163, [⟨0,229⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_160 : Segment quarter 66 160 192 4671 :=
  Segment.checked 160 192 4671 [
    ⟨161, [⟨0,223⟩]⟩, ⟨159, [⟨0,216⟩]⟩,
    ⟨156, [⟨0,210⟩]⟩, ⟨152, [⟨0,202⟩]⟩,
    ⟨149, [⟨0,195⟩]⟩, ⟨145, [⟨0,187⟩]⟩,
    ⟨140, [⟨0,179⟩]⟩, ⟨135, [⟨0,171⟩]⟩,
    ⟨130, [⟨0,162⟩]⟩, ⟨123, [⟨0,152⟩]⟩,
    ⟨116, [⟨0,142⟩]⟩, ⟨109, [⟨0,132⟩]⟩,
    ⟨100, [⟨0,120⟩]⟩, ⟨90, [⟨0,107⟩]⟩,
    ⟨79, [⟨0,92⟩]⟩, ⟨65, [⟨0,75⟩]⟩,
    ⟨46, [⟨0,51⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_192 : Segment quarter 66 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_224 : Segment quarter 66 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_256 : Segment quarter 66 256 288 508 :=
  Segment.checked 256 288 508 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨11, []⟩,
    ⟨29, []⟩, ⟨38, []⟩,
    ⟨45, [⟨0,49⟩]⟩, ⟨49, [⟨7,61⟩]⟩,
    ⟨53, [⟨10,70⟩]⟩,
    ⟨55, [⟨13,78⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_288 : Segment quarter 66 288 320 3064 :=
  Segment.checked 288 320 3064 [
    ⟨56, [⟨14,85⟩]⟩, ⟨55, [⟨16,91⟩]⟩,
    ⟨53, [⟨16,97⟩]⟩, ⟨50, [⟨17,102⟩]⟩,
    ⟨46, [⟨17,107⟩]⟩, ⟨41, [⟨17,111⟩]⟩,
    ⟨33, [⟨17,115⟩]⟩, ⟨21, [⟨16,119⟩]⟩,
    ⟨0, [⟨16,123⟩]⟩, ⟨0, [⟨16,126⟩]⟩,
    ⟨0, [⟨15,129⟩]⟩, ⟨0, [⟨15,132⟩]⟩,
    ⟨0, [⟨16,134⟩]⟩, ⟨0, [⟨17,136⟩]⟩,
    ⟨0, [⟨19,138⟩]⟩, ⟨0, [⟨21,140⟩]⟩,
    ⟨0, [⟨23,141⟩]⟩, ⟨0, [⟨26,142⟩]⟩,
    ⟨0, [⟨30,143⟩]⟩, ⟨0, [⟨34,144⟩]⟩,
    ⟨0, [⟨38,144⟩]⟩, ⟨0, [⟨43,144⟩]⟩,
    ⟨0, [⟨48,143⟩]⟩, ⟨0, [⟨54,142⟩]⟩,
    ⟨0, [⟨60,139⟩]⟩, ⟨0, [⟨67,136⟩]⟩,
    ⟨0, [⟨76,132⟩]⟩, ⟨0, [⟨87,125⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_320 : Segment quarter 66 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_352 : Segment quarter 66 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_384 : Segment quarter 66 384 416 13138 :=
  Segment.checked 384 416 13138 [
    ⟨45, [⟨0,51⟩]⟩, ⟨69, [⟨0,79⟩]⟩,
    ⟨86, [⟨0,99⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨112, [⟨0,130⟩]⟩, ⟨123, [⟨0,143⟩]⟩,
    ⟨133, [⟨0,155⟩]⟩, ⟨142, [⟨0,166⟩]⟩,
    ⟨151, [⟨0,176⟩]⟩, ⟨159, [⟨0,186⟩]⟩,
    ⟨166, [⟨0,196⟩]⟩, ⟨173, [⟨0,205⟩]⟩,
    ⟨179, [⟨0,213⟩]⟩, ⟨186, [⟨0,221⟩]⟩,
    ⟨191, [⟨0,229⟩]⟩, ⟨197, [⟨0,237⟩]⟩,
    ⟨202, [⟨0,245⟩]⟩, ⟨206, [⟨0,252⟩]⟩,
    ⟨211, [⟨0,259⟩]⟩, ⟨215, [⟨0,266⟩]⟩,
    ⟨219, [⟨0,272⟩]⟩, ⟨222, [⟨0,279⟩]⟩,
    ⟨226, [⟨0,285⟩]⟩, ⟨229, [⟨0,291⟩]⟩,
    ⟨231, [⟨0,297⟩]⟩, ⟨234, [⟨0,303⟩]⟩,
    ⟨236, [⟨0,309⟩]⟩, ⟨238, [⟨0,315⟩]⟩,
    ⟨240, [⟨0,320⟩]⟩, ⟨242, [⟨0,326⟩]⟩,
    ⟨243, [⟨0,331⟩]⟩,
    ⟨244, [⟨0,337⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_416 : Segment quarter 66 416 448 20041 :=
  Segment.checked 416 448 20041 [
    ⟨245, [⟨0,342⟩]⟩, ⟨246, [⟨0,347⟩]⟩,
    ⟨246, [⟨0,352⟩]⟩, ⟨246, [⟨0,357⟩]⟩,
    ⟨246, [⟨0,361⟩]⟩, ⟨245, [⟨0,366⟩]⟩,
    ⟨244, [⟨0,371⟩]⟩, ⟨244, [⟨0,375⟩]⟩,
    ⟨242, [⟨0,379⟩]⟩, ⟨241, [⟨0,384⟩]⟩,
    ⟨240, [⟨0,388⟩]⟩, ⟨238, [⟨0,392⟩]⟩,
    ⟨236, [⟨0,396⟩]⟩, ⟨234, [⟨0,400⟩]⟩,
    ⟨232, [⟨0,404⟩]⟩, ⟨229, [⟨0,408⟩]⟩,
    ⟨227, [⟨0,412⟩]⟩, ⟨224, [⟨0,415⟩]⟩,
    ⟨221, [⟨0,419⟩]⟩, ⟨217, [⟨0,422⟩]⟩,
    ⟨214, [⟨0,426⟩]⟩, ⟨211, [⟨0,429⟩]⟩,
    ⟨207, [⟨0,432⟩]⟩, ⟨203, [⟨0,435⟩]⟩,
    ⟨199, [⟨0,438⟩]⟩, ⟨195, [⟨0,442⟩]⟩,
    ⟨190, [⟨0,444⟩]⟩, ⟨186, [⟨0,447⟩]⟩,
    ⟨181, [⟨0,450⟩]⟩, ⟨176, [⟨0,453⟩]⟩,
    ⟨171, [⟨0,455⟩]⟩,
    ⟨166, [⟨0,458⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_448 : Segment quarter 66 448 480 17026 :=
  Segment.checked 448 480 17026 [
    ⟨160, [⟨0,460⟩]⟩, ⟨155, [⟨0,463⟩]⟩,
    ⟨149, [⟨0,465⟩]⟩, ⟨143, [⟨0,467⟩]⟩,
    ⟨137, [⟨0,469⟩]⟩, ⟨131, [⟨0,471⟩]⟩,
    ⟨125, [⟨0,473⟩]⟩, ⟨118, [⟨0,475⟩]⟩,
    ⟨111, [⟨0,477⟩]⟩, ⟨105, [⟨0,479⟩]⟩,
    ⟨97, [⟨0,481⟩]⟩, ⟨90, [⟨0,482⟩]⟩,
    ⟨82, [⟨6,484⟩]⟩, ⟨74, [⟨10,485⟩]⟩,
    ⟨65, [⟨12,486⟩]⟩, ⟨56, [⟨13,488⟩]⟩,
    ⟨46, [⟨14,489⟩]⟩, ⟨33, [⟨14,490⟩]⟩,
    ⟨15, [⟨14,491⟩]⟩, ⟨0, [⟨15,492⟩]⟩,
    ⟨0, [⟨15,493⟩]⟩, ⟨0, [⟨16,494⟩]⟩,
    ⟨0, [⟨16,494⟩]⟩, ⟨0, [⟨17,495⟩]⟩,
    ⟨0, [⟨19,495⟩]⟩, ⟨0, [⟨21,496⟩]⟩,
    ⟨0, [⟨23,496⟩]⟩, ⟨0, [⟨25,497⟩]⟩,
    ⟨0, [⟨28,497⟩]⟩, ⟨0, [⟨31,497⟩]⟩,
    ⟨0, [⟨34,497⟩]⟩,
    ⟨0, [⟨38,497⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment066_480 : Segment quarter 66 480 512 17987 :=
  Segment.checked 480 512 17987 [
    ⟨0, [⟨41,497⟩]⟩, ⟨0, [⟨45,496⟩]⟩,
    ⟨0, [⟨49,496⟩]⟩, ⟨0, [⟨54,496⟩]⟩,
    ⟨0, [⟨59,495⟩]⟩, ⟨0, [⟨64,495⟩]⟩,
    ⟨17, [⟨69,494⟩]⟩, ⟨35, [⟨0,15⟩, ⟨75,493⟩]⟩,
    ⟨47, [⟨0,33⟩, ⟨80,492⟩]⟩, ⟨58, [⟨0,44⟩, ⟨85,492⟩]⟩,
    ⟨67, [⟨0,52⟩, ⟨91,491⟩]⟩, ⟨76, [⟨0,60⟩, ⟨95,490⟩]⟩,
    ⟨85, [⟨0,67⟩, ⟨100,489⟩]⟩, ⟨93, [⟨0,73⟩, ⟨104,487⟩]⟩,
    ⟨101, [⟨0,80⟩, ⟨107,486⟩]⟩, ⟨108, [⟨0,87⟩, ⟨109,485⟩]⟩,
    ⟨116, [⟨0,94⟩, ⟨109,484⟩]⟩, ⟨123, [⟨0,102⟩, ⟨102,108⟩, ⟨108,120⟩, ⟨120,482⟩]⟩,
    ⟨130, [⟨0,96⟩, ⟨96,120⟩, ⟨120,481⟩]⟩, ⟨137, [⟨0,96⟩, ⟨96,120⟩, ⟨120,192⟩, ⟨192,479⟩]⟩,
    ⟨143, [⟨0,120⟩, ⟨120,144⟩, ⟨144,477⟩]⟩, ⟨150, [⟨0,96⟩, ⟨96,144⟩, ⟨144,476⟩]⟩,
    ⟨156, [⟨0,96⟩, ⟨96,144⟩, ⟨144,474⟩]⟩, ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,472⟩]⟩,
    ⟨169, [⟨0,144⟩, ⟨144,470⟩]⟩, ⟨175, [⟨0,144⟩, ⟨144,468⟩]⟩,
    ⟨181, [⟨0,144⟩, ⟨144,192⟩, ⟨192,466⟩]⟩, ⟨187, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩,
    ⟨192, [⟨0,96⟩, ⟨96,192⟩, ⟨192,462⟩]⟩, ⟨198, [⟨0,96⟩, ⟨96,192⟩, ⟨192,459⟩]⟩,
    ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,457⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,455⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row066 : Segment quarter 66 0 512 148250 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment066_000 segment066_032) (Segment.join segment066_064 segment066_096)) (Segment.join (Segment.join segment066_128 segment066_160) (Segment.join segment066_192 segment066_224))) (Segment.join (Segment.join (Segment.join segment066_256 segment066_288) (Segment.join segment066_320 segment066_352)) (Segment.join (Segment.join segment066_384 segment066_416) (Segment.join segment066_448 segment066_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_000 : Segment quarter 67 0 32 21380 :=
  Segment.checked 0 32 21380 [
    ⟨216, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,408⟩, ⟨408,419⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,384⟩, ⟨384,416⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,384⟩, ⟨384,413⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,406⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,392⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,388⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,384⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,381⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,377⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,373⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,349⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,345⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_032 : Segment quarter 67 32 64 16271 :=
  Segment.checked 32 64 16271 [
    ⟨288, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,332⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,327⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,323⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,318⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,314⟩]⟩, ⟨277, [⟨0,300⟩, ⟨300,309⟩]⟩,
    ⟨275, [⟨0,300⟩, ⟨300,304⟩]⟩, ⟨272, [⟨0,300⟩]⟩,
    ⟨269, [⟨0,295⟩]⟩, ⟨266, [⟨0,290⟩]⟩,
    ⟨263, [⟨0,285⟩]⟩, ⟨260, [⟨0,280⟩]⟩,
    ⟨256, [⟨0,275⟩]⟩, ⟨252, [⟨0,270⟩]⟩,
    ⟨249, [⟨0,265⟩]⟩, ⟨244, [⟨0,259⟩]⟩,
    ⟨240, [⟨0,254⟩]⟩, ⟨235, [⟨0,249⟩]⟩,
    ⟨231, [⟨0,243⟩]⟩, ⟨226, [⟨0,238⟩]⟩,
    ⟨220, [⟨0,232⟩]⟩, ⟨215, [⟨0,226⟩]⟩,
    ⟨209, [⟨0,220⟩]⟩, ⟨203, [⟨0,214⟩]⟩,
    ⟨197, [⟨0,208⟩]⟩, ⟨191, [⟨0,202⟩]⟩,
    ⟨184, [⟨0,195⟩]⟩, ⟨177, [⟨0,188⟩]⟩,
    ⟨170, [⟨0,181⟩, ⟨258,293⟩]⟩,
    ⟨163, [⟨0,174⟩, ⟨247,304⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_064 : Segment quarter 67 64 96 8961 :=
  Segment.checked 64 96 8961 [
    ⟨155, [⟨0,166⟩, ⟨238,311⟩]⟩, ⟨146, [⟨0,158⟩, ⟨231,318⟩]⟩,
    ⟨138, [⟨0,149⟩, ⟨224,323⟩]⟩, ⟨128, [⟨0,140⟩, ⟨217,328⟩]⟩,
    ⟨119, [⟨0,130⟩, ⟨211,332⟩]⟩, ⟨108, [⟨0,119⟩, ⟨205,336⟩]⟩,
    ⟨97, [⟨0,107⟩, ⟨200,340⟩]⟩, ⟨84, [⟨0,93⟩, ⟨194,344⟩]⟩,
    ⟨69, [⟨0,77⟩, ⟨189,347⟩]⟩, ⟨50, [⟨0,55⟩, ⟨184,350⟩]⟩,
    ⟨19, [⟨0,17⟩, ⟨179,353⟩]⟩, ⟨0, [⟨174,356⟩]⟩,
    ⟨0, [⟨169,359⟩]⟩, ⟨0, [⟨164,362⟩]⟩,
    ⟨0, [⟨159,364⟩]⟩, ⟨0, [⟨154,366⟩]⟩,
    ⟨0, [⟨149,369⟩]⟩, ⟨0, [⟨145,371⟩]⟩,
    ⟨0, [⟨140,373⟩]⟩, ⟨0, [⟨135,375⟩]⟩,
    ⟨0, [⟨131,376⟩]⟩, ⟨0, [⟨126,378⟩]⟩,
    ⟨0, [⟨122,380⟩]⟩, ⟨0, [⟨118,381⟩]⟩,
    ⟨0, [⟨113,383⟩]⟩, ⟨0, [⟨109,384⟩]⟩,
    ⟨0, [⟨105,385⟩]⟩, ⟨0, [⟨101,386⟩]⟩,
    ⟨0, [⟨96,387⟩]⟩, ⟨0, [⟨92,388⟩]⟩,
    ⟨0, [⟨88,389⟩]⟩,
    ⟨0, [⟨84,389⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_096 : Segment quarter 67 96 128 11207 :=
  Segment.checked 96 128 11207 [
    ⟨0, [⟨81,390⟩]⟩, ⟨0, [⟨77,391⟩]⟩,
    ⟨0, [⟨73,391⟩]⟩, ⟨0, [⟨69,391⟩]⟩,
    ⟨0, [⟨65,392⟩]⟩, ⟨0, [⟨62,392⟩]⟩,
    ⟨0, [⟨58,392⟩]⟩, ⟨0, [⟨55,392⟩]⟩,
    ⟨0, [⟨51,391⟩]⟩, ⟨0, [⟨48,391⟩]⟩,
    ⟨0, [⟨45,391⟩]⟩, ⟨0, [⟨42,390⟩]⟩,
    ⟨0, [⟨39,390⟩]⟩, ⟨0, [⟨36,389⟩]⟩,
    ⟨0, [⟨33,388⟩]⟩, ⟨0, [⟨30,387⟩]⟩,
    ⟨0, [⟨27,387⟩]⟩, ⟨0, [⟨25,385⟩]⟩,
    ⟨0, [⟨22,384⟩]⟩, ⟨0, [⟨20,383⟩]⟩,
    ⟨0, [⟨18,382⟩]⟩, ⟨0, [⟨16,380⟩]⟩,
    ⟨0, [⟨14,379⟩]⟩, ⟨0, [⟨12,377⟩]⟩,
    ⟨0, [⟨11,376⟩]⟩, ⟨0, [⟨10,374⟩]⟩,
    ⟨0, [⟨9,372⟩]⟩, ⟨0, [⟨8,370⟩]⟩,
    ⟨0, [⟨8,368⟩]⟩, ⟨0, [⟨8,366⟩]⟩,
    ⟨0, [⟨8,364⟩]⟩,
    ⟨39, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_128 : Segment quarter 67 128 160 14129 :=
  Segment.checked 128 160 14129 [
    ⟨56, [⟨8,359⟩]⟩, ⟨69, [⟨7,356⟩]⟩,
    ⟨79, [⟨7,353⟩]⟩, ⟨89, [⟨5,351⟩]⟩,
    ⟨97, [⟨2,348⟩]⟩, ⟨104, [⟨0,345⟩]⟩,
    ⟨111, [⟨0,342⟩]⟩, ⟨117, [⟨0,339⟩]⟩,
    ⟨123, [⟨0,335⟩]⟩, ⟨129, [⟨0,332⟩]⟩,
    ⟨134, [⟨0,328⟩]⟩, ⟨138, [⟨0,325⟩]⟩,
    ⟨142, [⟨0,321⟩]⟩, ⟨146, [⟨0,317⟩]⟩,
    ⟨150, [⟨0,313⟩]⟩, ⟨153, [⟨0,309⟩]⟩,
    ⟨156, [⟨0,305⟩]⟩, ⟨159, [⟨0,301⟩]⟩,
    ⟨161, [⟨0,297⟩]⟩, ⟨163, [⟨0,292⟩]⟩,
    ⟨165, [⟨0,288⟩]⟩, ⟨166, [⟨0,283⟩]⟩,
    ⟨168, [⟨0,278⟩]⟩, ⟨168, [⟨0,273⟩]⟩,
    ⟨169, [⟨0,268⟩]⟩, ⟨169, [⟨0,263⟩]⟩,
    ⟨169, [⟨0,257⟩]⟩, ⟨169, [⟨0,251⟩]⟩,
    ⟨168, [⟨0,246⟩]⟩, ⟨167, [⟨0,240⟩]⟩,
    ⟨165, [⟨0,234⟩]⟩,
    ⟨163, [⟨0,227⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_160 : Segment quarter 67 160 192 4547 :=
  Segment.checked 160 192 4547 [
    ⟨161, [⟨0,221⟩]⟩, ⟨158, [⟨0,214⟩]⟩,
    ⟨155, [⟨0,207⟩]⟩, ⟨151, [⟨0,200⟩]⟩,
    ⟨148, [⟨0,192⟩]⟩, ⟨143, [⟨0,184⟩]⟩,
    ⟨139, [⟨0,176⟩]⟩, ⟨133, [⟨0,168⟩]⟩,
    ⟨127, [⟨0,158⟩]⟩, ⟨121, [⟨0,149⟩]⟩,
    ⟨114, [⟨0,138⟩]⟩, ⟨106, [⟨0,127⟩]⟩,
    ⟨97, [⟨0,115⟩]⟩, ⟨86, [⟨0,101⟩]⟩,
    ⟨74, [⟨0,86⟩]⟩, ⟨58, [⟨0,66⟩]⟩,
    ⟨35, [⟨0,39⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_192 : Segment quarter 67 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_224 : Segment quarter 67 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_256 : Segment quarter 67 256 288 541 :=
  Segment.checked 256 288 541 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨20, []⟩,
    ⟨33, []⟩, ⟨41, [⟨16,36⟩]⟩,
    ⟨46, [⟨8,53⟩]⟩, ⟨50, [⟨11,64⟩]⟩,
    ⟨53, [⟨13,73⟩]⟩,
    ⟨55, [⟨15,80⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_288 : Segment quarter 67 288 320 2881 :=
  Segment.checked 288 320 2881 [
    ⟨54, [⟨16,87⟩]⟩, ⟨53, [⟨16,92⟩]⟩,
    ⟨51, [⟨17,98⟩]⟩, ⟨47, [⟨17,103⟩]⟩,
    ⟨42, [⟨17,107⟩]⟩, ⟨36, [⟨17,112⟩]⟩,
    ⟨26, [⟨17,116⟩]⟩, ⟨0, [⟨16,119⟩]⟩,
    ⟨0, [⟨16,123⟩]⟩, ⟨0, [⟨16,126⟩]⟩,
    ⟨0, [⟨16,129⟩]⟩, ⟨0, [⟨16,131⟩]⟩,
    ⟨0, [⟨17,133⟩]⟩, ⟨0, [⟨18,135⟩]⟩,
    ⟨0, [⟨20,137⟩]⟩, ⟨0, [⟨23,139⟩]⟩,
    ⟨0, [⟨26,140⟩]⟩, ⟨0, [⟨29,141⟩]⟩,
    ⟨0, [⟨33,142⟩]⟩, ⟨0, [⟨37,142⟩]⟩,
    ⟨0, [⟨41,142⟩]⟩, ⟨0, [⟨47,141⟩]⟩,
    ⟨0, [⟨52,139⟩]⟩, ⟨0, [⟨59,137⟩]⟩,
    ⟨0, [⟨66,134⟩]⟩, ⟨0, [⟨75,130⟩]⟩,
    ⟨0, [⟨86,123⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_320 : Segment quarter 67 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_352 : Segment quarter 67 352 384 45 :=
  Segment.checked 352 384 45 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨22, [⟨0,23⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_384 : Segment quarter 67 384 416 13337 :=
  Segment.checked 384 416 13337 [
    ⟨56, [⟨0,64⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨92, [⟨0,106⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨117, [⟨0,135⟩]⟩, ⟨127, [⟨0,148⟩]⟩,
    ⟨137, [⟨0,159⟩]⟩, ⟨146, [⟨0,170⟩]⟩,
    ⟨154, [⟨0,180⟩]⟩, ⟨162, [⟨0,190⟩]⟩,
    ⟨169, [⟨0,199⟩]⟩, ⟨176, [⟨0,208⟩]⟩,
    ⟨182, [⟨0,217⟩]⟩, ⟨188, [⟨0,225⟩]⟩,
    ⟨193, [⟨0,233⟩]⟩, ⟨198, [⟨0,240⟩]⟩,
    ⟨203, [⟨0,247⟩]⟩, ⟨208, [⟨0,255⟩]⟩,
    ⟨212, [⟨0,262⟩]⟩, ⟨216, [⟨0,268⟩]⟩,
    ⟨220, [⟨0,275⟩]⟩, ⟨223, [⟨0,281⟩]⟩,
    ⟨227, [⟨0,288⟩]⟩, ⟨229, [⟨0,294⟩]⟩,
    ⟨232, [⟨0,300⟩]⟩, ⟨235, [⟨0,306⟩]⟩,
    ⟨237, [⟨0,311⟩]⟩, ⟨239, [⟨0,317⟩]⟩,
    ⟨240, [⟨0,323⟩]⟩, ⟨242, [⟨0,328⟩]⟩,
    ⟨243, [⟨0,333⟩]⟩,
    ⟨244, [⟨0,339⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_416 : Segment quarter 67 416 448 20028 :=
  Segment.checked 416 448 20028 [
    ⟨245, [⟨0,344⟩]⟩, ⟨245, [⟨0,349⟩]⟩,
    ⟨246, [⟨0,354⟩]⟩, ⟨245, [⟨0,358⟩]⟩,
    ⟨245, [⟨0,363⟩]⟩, ⟨244, [⟨0,368⟩]⟩,
    ⟨244, [⟨0,372⟩]⟩, ⟨243, [⟨0,377⟩]⟩,
    ⟨241, [⟨0,381⟩]⟩, ⟨240, [⟨0,385⟩]⟩,
    ⟨238, [⟨0,390⟩]⟩, ⟨237, [⟨0,394⟩]⟩,
    ⟨235, [⟨0,398⟩]⟩, ⟨232, [⟨0,402⟩]⟩,
    ⟨230, [⟨0,405⟩]⟩, ⟨227, [⟨0,409⟩]⟩,
    ⟨225, [⟨0,413⟩]⟩, ⟨222, [⟨0,417⟩]⟩,
    ⟨219, [⟨0,420⟩]⟩, ⟨215, [⟨0,424⟩]⟩,
    ⟨212, [⟨0,427⟩]⟩, ⟨208, [⟨0,430⟩]⟩,
    ⟨204, [⟨0,433⟩]⟩, ⟨200, [⟨0,437⟩]⟩,
    ⟨196, [⟨0,440⟩]⟩, ⟨192, [⟨0,443⟩]⟩,
    ⟨187, [⟨0,445⟩]⟩, ⟨183, [⟨0,448⟩]⟩,
    ⟨178, [⟨0,451⟩]⟩, ⟨173, [⟨0,454⟩]⟩,
    ⟨168, [⟨0,456⟩]⟩,
    ⟨163, [⟨0,459⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_448 : Segment quarter 67 448 480 16909 :=
  Segment.checked 448 480 16909 [
    ⟨157, [⟨0,461⟩]⟩, ⟨151, [⟨0,463⟩]⟩,
    ⟨146, [⟨0,466⟩]⟩, ⟨140, [⟨0,468⟩]⟩,
    ⟨134, [⟨0,470⟩]⟩, ⟨127, [⟨0,472⟩]⟩,
    ⟨121, [⟨0,474⟩]⟩, ⟨114, [⟨0,476⟩]⟩,
    ⟨107, [⟨0,478⟩]⟩, ⟨100, [⟨0,479⟩]⟩,
    ⟨93, [⟨0,481⟩]⟩, ⟨85, [⟨4,482⟩]⟩,
    ⟨77, [⟨9,484⟩]⟩, ⟨69, [⟨11,485⟩]⟩,
    ⟨60, [⟨12,487⟩]⟩, ⟨50, [⟨13,488⟩]⟩,
    ⟨38, [⟨14,489⟩]⟩, ⟨23, [⟨14,490⟩]⟩,
    ⟨0, [⟨14,491⟩]⟩, ⟨0, [⟨15,492⟩]⟩,
    ⟨0, [⟨15,493⟩]⟩, ⟨0, [⟨16,494⟩]⟩,
    ⟨0, [⟨17,494⟩]⟩, ⟨0, [⟨18,495⟩]⟩,
    ⟨0, [⟨20,495⟩]⟩, ⟨0, [⟨22,496⟩]⟩,
    ⟨0, [⟨24,496⟩]⟩, ⟨0, [⟨27,496⟩]⟩,
    ⟨0, [⟨29,496⟩]⟩, ⟨0, [⟨33,496⟩]⟩,
    ⟨0, [⟨36,496⟩]⟩,
    ⟨0, [⟨39,496⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment067_480 : Segment quarter 67 480 512 18047 :=
  Segment.checked 480 512 18047 [
    ⟨0, [⟨43,496⟩]⟩, ⟨0, [⟨47,496⟩]⟩,
    ⟨0, [⟨52,495⟩]⟩, ⟨0, [⟨56,495⟩]⟩,
    ⟨0, [⟨61,494⟩]⟩, ⟨0, [⟨67,494⟩]⟩,
    ⟨26, [⟨72,493⟩]⟩, ⟨40, [⟨0,25⟩, ⟨77,492⟩]⟩,
    ⟨52, [⟨0,38⟩, ⟨83,492⟩]⟩, ⟨62, [⟨0,48⟩, ⟨88,491⟩]⟩,
    ⟨71, [⟨0,56⟩, ⟨93,490⟩]⟩, ⟨80, [⟨0,63⟩, ⟨98,489⟩]⟩,
    ⟨88, [⟨0,70⟩, ⟨102,488⟩]⟩, ⟨96, [⟨0,77⟩, ⟨106,486⟩]⟩,
    ⟨104, [⟨0,83⟩, ⟨109,485⟩]⟩, ⟨112, [⟨0,90⟩, ⟨110,484⟩]⟩,
    ⟨119, [⟨0,98⟩, ⟨110,144⟩, ⟨144,482⟩]⟩, ⟨126, [⟨0,108⟩, ⟨108,120⟩, ⟨120,481⟩]⟩,
    ⟨133, [⟨0,96⟩, ⟨96,120⟩, ⟨120,479⟩]⟩, ⟨140, [⟨0,120⟩, ⟨120,192⟩, ⟨192,478⟩]⟩,
    ⟨147, [⟨0,120⟩, ⟨120,144⟩, ⟨144,476⟩]⟩, ⟨153, [⟨0,96⟩, ⟨96,144⟩, ⟨144,474⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,144⟩, ⟨144,472⟩]⟩, ⟨166, [⟨0,96⟩, ⟨96,144⟩, ⟨144,471⟩]⟩,
    ⟨172, [⟨0,144⟩, ⟨144,469⟩]⟩, ⟨178, [⟨0,144⟩, ⟨144,192⟩, ⟨192,467⟩]⟩,
    ⟨184, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩, ⟨190, [⟨0,144⟩, ⟨144,192⟩, ⟨192,462⟩]⟩,
    ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,460⟩]⟩, ⟨201, [⟨0,96⟩, ⟨96,192⟩, ⟨192,458⟩]⟩,
    ⟨206, [⟨0,96⟩, ⟨96,192⟩, ⟨192,455⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,453⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row067 : Segment quarter 67 0 512 148283 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment067_000 segment067_032) (Segment.join segment067_064 segment067_096)) (Segment.join (Segment.join segment067_128 segment067_160) (Segment.join segment067_192 segment067_224))) (Segment.join (Segment.join (Segment.join segment067_256 segment067_288) (Segment.join segment067_320 segment067_352)) (Segment.join (Segment.join segment067_384 segment067_416) (Segment.join segment067_448 segment067_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_000 : Segment quarter 68 0 32 21350 :=
  Segment.checked 0 32 21350 [
    ⟨218, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,408⟩, ⟨408,420⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,384⟩, ⟨384,417⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,384⟩, ⟨384,414⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,407⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,397⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,390⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,386⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,382⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,375⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,371⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,367⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,342⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_032 : Segment quarter 68 32 64 16199 :=
  Segment.checked 32 64 16199 [
    ⟨288, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,329⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,325⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,320⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,316⟩]⟩,
    ⟨278, [⟨0,300⟩, ⟨300,311⟩]⟩, ⟨276, [⟨0,300⟩, ⟨300,306⟩]⟩,
    ⟨274, [⟨0,301⟩, ⟨301,302⟩]⟩, ⟨271, [⟨0,297⟩]⟩,
    ⟨268, [⟨0,292⟩]⟩, ⟨265, [⟨0,287⟩]⟩,
    ⟨262, [⟨0,282⟩]⟩, ⟨258, [⟨0,277⟩]⟩,
    ⟨255, [⟨0,272⟩]⟩, ⟨251, [⟨0,267⟩]⟩,
    ⟨247, [⟨0,262⟩]⟩, ⟨243, [⟨0,257⟩]⟩,
    ⟨238, [⟨0,251⟩]⟩, ⟨233, [⟨0,246⟩]⟩,
    ⟨228, [⟨0,240⟩]⟩, ⟨223, [⟨0,235⟩]⟩,
    ⟨218, [⟨0,229⟩]⟩, ⟨213, [⟨0,223⟩]⟩,
    ⟨207, [⟨0,218⟩]⟩, ⟨201, [⟨0,211⟩]⟩,
    ⟨195, [⟨0,205⟩]⟩, ⟨188, [⟨0,199⟩]⟩,
    ⟨181, [⟨0,192⟩]⟩, ⟨174, [⟨0,185⟩, ⟨259,294⟩]⟩,
    ⟨167, [⟨0,178⟩, ⟨248,304⟩]⟩,
    ⟨159, [⟨0,170⟩, ⟨239,312⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_064 : Segment quarter 68 64 96 9032 :=
  Segment.checked 64 96 9032 [
    ⟨151, [⟨0,163⟩, ⟨232,318⟩]⟩, ⟨143, [⟨0,154⟩, ⟨225,323⟩]⟩,
    ⟨134, [⟨0,145⟩, ⟨219,328⟩]⟩, ⟨124, [⟨0,136⟩, ⟨213,333⟩]⟩,
    ⟨114, [⟨0,125⟩, ⟨207,337⟩]⟩, ⟨103, [⟨0,114⟩, ⟨201,341⟩]⟩,
    ⟨91, [⟨0,101⟩, ⟨196,344⟩]⟩, ⟨78, [⟨0,87⟩, ⟨190,348⟩]⟩,
    ⟨62, [⟨0,69⟩, ⟨185,351⟩]⟩, ⟨41, [⟨0,44⟩, ⟨180,354⟩]⟩,
    ⟨0, [⟨175,357⟩]⟩, ⟨0, [⟨170,360⟩]⟩,
    ⟨0, [⟨165,362⟩]⟩, ⟨0, [⟨160,365⟩]⟩,
    ⟨0, [⟨155,367⟩]⟩, ⟨0, [⟨151,369⟩]⟩,
    ⟨0, [⟨146,371⟩]⟩, ⟨0, [⟨141,374⟩]⟩,
    ⟨0, [⟨137,375⟩]⟩, ⟨0, [⟨132,377⟩]⟩,
    ⟨0, [⟨128,379⟩]⟩, ⟨0, [⟨123,381⟩]⟩,
    ⟨0, [⟨119,382⟩]⟩, ⟨0, [⟨115,383⟩]⟩,
    ⟨0, [⟨110,385⟩]⟩, ⟨0, [⟨106,386⟩]⟩,
    ⟨0, [⟨102,387⟩]⟩, ⟨0, [⟨98,388⟩]⟩,
    ⟨0, [⟨94,389⟩]⟩, ⟨0, [⟨90,390⟩]⟩,
    ⟨0, [⟨86,391⟩]⟩,
    ⟨0, [⟨82,391⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_096 : Segment quarter 68 96 128 11326 :=
  Segment.checked 96 128 11326 [
    ⟨0, [⟨78,392⟩]⟩, ⟨0, [⟨74,392⟩]⟩,
    ⟨0, [⟨70,393⟩]⟩, ⟨0, [⟨67,393⟩]⟩,
    ⟨0, [⟨63,393⟩]⟩, ⟨0, [⟨59,393⟩]⟩,
    ⟨0, [⟨56,393⟩]⟩, ⟨0, [⟨53,393⟩]⟩,
    ⟨0, [⟨49,393⟩]⟩, ⟨0, [⟨46,392⟩]⟩,
    ⟨0, [⟨43,392⟩]⟩, ⟨0, [⟨40,391⟩]⟩,
    ⟨0, [⟨37,391⟩]⟩, ⟨0, [⟨34,390⟩]⟩,
    ⟨0, [⟨31,389⟩]⟩, ⟨0, [⟨28,388⟩]⟩,
    ⟨0, [⟨26,387⟩]⟩, ⟨0, [⟨23,386⟩]⟩,
    ⟨0, [⟨21,385⟩]⟩, ⟨0, [⟨18,384⟩]⟩,
    ⟨0, [⟨16,382⟩]⟩, ⟨0, [⟨14,381⟩]⟩,
    ⟨0, [⟨13,379⟩]⟩, ⟨0, [⟨11,378⟩]⟩,
    ⟨0, [⟨10,376⟩]⟩, ⟨0, [⟨9,374⟩]⟩,
    ⟨0, [⟨8,372⟩]⟩, ⟨0, [⟨8,370⟩]⟩,
    ⟨0, [⟨8,368⟩]⟩, ⟨0, [⟨8,366⟩]⟩,
    ⟨32, [⟨8,363⟩]⟩,
    ⟨51, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_128 : Segment quarter 68 128 160 14183 :=
  Segment.checked 128 160 14183 [
    ⟨65, [⟨7,358⟩]⟩, ⟨76, [⟨7,356⟩]⟩,
    ⟨86, [⟨6,353⟩]⟩, ⟨94, [⟨4,350⟩]⟩,
    ⟨102, [⟨0,347⟩]⟩, ⟨109, [⟨0,344⟩]⟩,
    ⟨116, [⟨0,341⟩]⟩, ⟨122, [⟨0,338⟩]⟩,
    ⟨127, [⟨0,335⟩]⟩, ⟨132, [⟨0,331⟩]⟩,
    ⟨137, [⟨0,328⟩]⟩, ⟨141, [⟨0,324⟩]⟩,
    ⟨145, [⟨0,320⟩]⟩, ⟨149, [⟨0,316⟩]⟩,
    ⟨152, [⟨0,312⟩]⟩, ⟨156, [⟨0,308⟩]⟩,
    ⟨158, [⟨0,304⟩]⟩, ⟨161, [⟨0,300⟩]⟩,
    ⟨163, [⟨0,295⟩]⟩, ⟨165, [⟨0,291⟩]⟩,
    ⟨166, [⟨0,286⟩]⟩, ⟨168, [⟨0,281⟩]⟩,
    ⟨169, [⟨0,276⟩]⟩, ⟨170, [⟨0,271⟩]⟩,
    ⟨170, [⟨0,266⟩]⟩, ⟨170, [⟨0,261⟩]⟩,
    ⟨170, [⟨0,255⟩]⟩, ⟨169, [⟨0,250⟩]⟩,
    ⟨168, [⟨0,244⟩]⟩, ⟨167, [⟨0,238⟩]⟩,
    ⟨165, [⟨0,232⟩]⟩,
    ⟨163, [⟨0,225⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_160 : Segment quarter 68 160 192 4404 :=
  Segment.checked 160 192 4404 [
    ⟨160, [⟨0,219⟩]⟩, ⟨157, [⟨0,212⟩]⟩,
    ⟨154, [⟨0,205⟩]⟩, ⟨150, [⟨0,197⟩]⟩,
    ⟨146, [⟨0,190⟩]⟩, ⟨142, [⟨0,182⟩]⟩,
    ⟨137, [⟨0,173⟩]⟩, ⟨131, [⟨0,164⟩]⟩,
    ⟨125, [⟨0,155⟩]⟩, ⟨118, [⟨0,145⟩]⟩,
    ⟨111, [⟨0,134⟩]⟩, ⟨102, [⟨0,123⟩]⟩,
    ⟨93, [⟨0,110⟩]⟩, ⟨81, [⟨0,96⟩]⟩,
    ⟨68, [⟨0,79⟩]⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨20, [⟨0,18⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_192 : Segment quarter 68 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_224 : Segment quarter 68 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_256 : Segment quarter 68 256 288 565 :=
  Segment.checked 256 288 565 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨26, []⟩,
    ⟨36, []⟩, ⟨43, [⟨14,43⟩]⟩,
    ⟨48, [⟨12,57⟩]⟩, ⟨51, [⟨13,67⟩]⟩,
    ⟨53, [⟨15,75⟩]⟩,
    ⟨54, [⟨16,82⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_288 : Segment quarter 68 288 320 2717 :=
  Segment.checked 288 320 2717 [
    ⟨53, [⟨17,88⟩]⟩, ⟨51, [⟨17,94⟩]⟩,
    ⟨48, [⟨17,99⟩]⟩, ⟨44, [⟨17,104⟩]⟩,
    ⟨38, [⟨17,108⟩]⟩, ⟨29, [⟨17,112⟩]⟩,
    ⟨14, [⟨17,116⟩]⟩, ⟨0, [⟨16,120⟩]⟩,
    ⟨0, [⟨16,123⟩]⟩, ⟨0, [⟨16,126⟩]⟩,
    ⟨0, [⟨16,128⟩]⟩, ⟨0, [⟨17,131⟩]⟩,
    ⟨0, [⟨18,133⟩]⟩, ⟨0, [⟨20,134⟩]⟩,
    ⟨0, [⟨22,136⟩]⟩, ⟨0, [⟨25,137⟩]⟩,
    ⟨0, [⟨28,138⟩]⟩, ⟨0, [⟨32,139⟩]⟩,
    ⟨0, [⟨36,140⟩]⟩, ⟨0, [⟨40,139⟩]⟩,
    ⟨0, [⟨45,139⟩]⟩, ⟨0, [⟨51,137⟩]⟩,
    ⟨0, [⟨57,135⟩]⟩, ⟨0, [⟨65,132⟩]⟩,
    ⟨0, [⟨73,128⟩]⟩, ⟨0, [⟨85,121⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_320 : Segment quarter 68 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_352 : Segment quarter 68 352 384 83 :=
  Segment.checked 352 384 83 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨39, [⟨0,44⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_384 : Segment quarter 68 384 416 13522 :=
  Segment.checked 384 416 13522 [
    ⟨65, [⟨0,74⟩]⟩, ⟨83, [⟨0,95⟩]⟩,
    ⟨97, [⟨0,112⟩]⟩, ⟨110, [⟨0,127⟩]⟩,
    ⟨121, [⟨0,140⟩]⟩, ⟨131, [⟨0,153⟩]⟩,
    ⟨141, [⟨0,164⟩]⟩, ⟨149, [⟨0,174⟩]⟩,
    ⟨157, [⟨0,184⟩]⟩, ⟨165, [⟨0,194⟩]⟩,
    ⟨171, [⟨0,203⟩]⟩, ⟨178, [⟨0,211⟩]⟩,
    ⟨184, [⟨0,220⟩]⟩, ⟨190, [⟨0,228⟩]⟩,
    ⟨195, [⟨0,236⟩]⟩, ⟨200, [⟨0,243⟩]⟩,
    ⟨205, [⟨0,250⟩]⟩, ⟨210, [⟨0,257⟩]⟩,
    ⟨214, [⟨0,264⟩]⟩, ⟨218, [⟨0,271⟩]⟩,
    ⟨221, [⟨0,278⟩]⟩, ⟨224, [⟨0,284⟩]⟩,
    ⟨227, [⟨0,290⟩]⟩, ⟨230, [⟨0,296⟩]⟩,
    ⟨233, [⟨0,302⟩]⟩, ⟨235, [⟨0,308⟩]⟩,
    ⟨237, [⟨0,314⟩]⟩, ⟨239, [⟨0,319⟩]⟩,
    ⟨241, [⟨0,325⟩]⟩, ⟨242, [⟨0,330⟩]⟩,
    ⟨243, [⟨0,335⟩]⟩,
    ⟨244, [⟨0,341⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_416 : Segment quarter 68 416 448 20017 :=
  Segment.checked 416 448 20017 [
    ⟨245, [⟨0,346⟩]⟩, ⟨245, [⟨0,351⟩]⟩,
    ⟨245, [⟨0,356⟩]⟩, ⟨245, [⟨0,360⟩]⟩,
    ⟨244, [⟨0,365⟩]⟩, ⟨244, [⟨0,370⟩]⟩,
    ⟨243, [⟨0,374⟩]⟩, ⟨242, [⟨0,378⟩]⟩,
    ⟨240, [⟨0,383⟩]⟩, ⟨239, [⟨0,387⟩]⟩,
    ⟨237, [⟨0,391⟩]⟩, ⟨235, [⟨0,395⟩]⟩,
    ⟨233, [⟨0,399⟩]⟩, ⟨231, [⟨0,403⟩]⟩,
    ⟨228, [⟨0,407⟩]⟩, ⟨226, [⟨0,411⟩]⟩,
    ⟨223, [⟨0,414⟩]⟩, ⟨220, [⟨0,418⟩]⟩,
    ⟨216, [⟨0,421⟩]⟩, ⟨213, [⟨0,425⟩]⟩,
    ⟨210, [⟨0,428⟩]⟩, ⟨206, [⟨0,431⟩]⟩,
    ⟨202, [⟨0,435⟩]⟩, ⟨198, [⟨0,438⟩]⟩,
    ⟨194, [⟨0,441⟩]⟩, ⟨189, [⟨0,444⟩]⟩,
    ⟨185, [⟨0,446⟩]⟩, ⟨180, [⟨0,449⟩]⟩,
    ⟨175, [⟨0,452⟩]⟩, ⟨170, [⟨0,455⟩]⟩,
    ⟨165, [⟨0,457⟩]⟩,
    ⟨159, [⟨0,460⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_448 : Segment quarter 68 448 480 16790 :=
  Segment.checked 448 480 16790 [
    ⟨154, [⟨0,462⟩]⟩, ⟨148, [⟨0,464⟩]⟩,
    ⟨142, [⟨0,466⟩]⟩, ⟨136, [⟨0,469⟩]⟩,
    ⟨130, [⟨0,471⟩]⟩, ⟨123, [⟨0,473⟩]⟩,
    ⟨117, [⟨0,474⟩]⟩, ⟨110, [⟨0,476⟩]⟩,
    ⟨103, [⟨0,478⟩]⟩, ⟨96, [⟨0,480⟩]⟩,
    ⟨88, [⟨0,481⟩]⟩, ⟨80, [⟨8,483⟩]⟩,
    ⟨72, [⟨10,484⟩]⟩, ⟨63, [⟨12,486⟩]⟩,
    ⟨53, [⟨13,487⟩]⟩, ⟨42, [⟨13,488⟩]⟩,
    ⟨29, [⟨14,489⟩]⟩, ⟨0, [⟨14,490⟩]⟩,
    ⟨0, [⟨14,491⟩]⟩, ⟨0, [⟨15,492⟩]⟩,
    ⟨0, [⟨15,493⟩]⟩, ⟨0, [⟨16,493⟩]⟩,
    ⟨0, [⟨17,494⟩]⟩, ⟨0, [⟨19,495⟩]⟩,
    ⟨0, [⟨21,495⟩]⟩, ⟨0, [⟨23,495⟩]⟩,
    ⟨0, [⟨25,496⟩]⟩, ⟨0, [⟨28,496⟩]⟩,
    ⟨0, [⟨31,496⟩]⟩, ⟨0, [⟨34,496⟩]⟩,
    ⟨0, [⟨38,496⟩]⟩,
    ⟨0, [⟨41,496⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment068_480 : Segment quarter 68 480 512 18124 :=
  Segment.checked 480 512 18124 [
    ⟨0, [⟨45,496⟩]⟩, ⟨0, [⟨50,495⟩]⟩,
    ⟨0, [⟨54,495⟩]⟩, ⟨0, [⟨59,494⟩]⟩,
    ⟨0, [⟨64,494⟩]⟩, ⟨11, [⟨69,493⟩]⟩,
    ⟨32, [⟨0,11⟩, ⟨75,492⟩]⟩, ⟨46, [⟨0,32⟩, ⟨80,492⟩]⟩,
    ⟨56, [⟨0,43⟩, ⟨86,491⟩]⟩, ⟨66, [⟨0,52⟩, ⟨91,490⟩]⟩,
    ⟨75, [⟨0,60⟩, ⟨96,489⟩]⟩, ⟨84, [⟨0,67⟩, ⟨100,488⟩]⟩,
    ⟨92, [⟨0,73⟩, ⟨104,487⟩]⟩, ⟨100, [⟨0,80⟩, ⟨108,485⟩]⟩,
    ⟨108, [⟨0,87⟩, ⟨111,484⟩]⟩, ⟨115, [⟨0,94⟩, ⟨111,483⟩]⟩,
    ⟨122, [⟨0,102⟩, ⟨110,120⟩, ⟨120,481⟩]⟩, ⟨129, [⟨0,108⟩, ⟨108,120⟩, ⟨120,480⟩]⟩,
    ⟨136, [⟨0,96⟩, ⟨96,120⟩, ⟨120,192⟩, ⟨192,478⟩]⟩, ⟨143, [⟨0,120⟩, ⟨120,144⟩, ⟨144,476⟩]⟩,
    ⟨150, [⟨0,96⟩, ⟨96,144⟩, ⟨144,475⟩]⟩, ⟨156, [⟨0,96⟩, ⟨96,144⟩, ⟨144,473⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,471⟩]⟩, ⟨169, [⟨0,144⟩, ⟨144,469⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,384⟩, ⟨384,467⟩]⟩, ⟨181, [⟨0,144⟩, ⟨144,192⟩, ⟨192,465⟩]⟩,
    ⟨187, [⟨0,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩, ⟨192, [⟨0,96⟩, ⟨96,192⟩, ⟨192,461⟩]⟩,
    ⟨198, [⟨0,96⟩, ⟨96,192⟩, ⟨192,458⟩]⟩, ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,456⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,451⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row068 : Segment quarter 68 0 512 148312 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment068_000 segment068_032) (Segment.join segment068_064 segment068_096)) (Segment.join (Segment.join segment068_128 segment068_160) (Segment.join segment068_192 segment068_224))) (Segment.join (Segment.join (Segment.join segment068_256 segment068_288) (Segment.join segment068_320 segment068_352)) (Segment.join (Segment.join segment068_384 segment068_416) (Segment.join segment068_448 segment068_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_000 : Segment quarter 69 0 32 21316 :=
  Segment.checked 0 32 21316 [
    ⟨221, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,408⟩, ⟨408,421⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,384⟩, ⟨384,418⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,288⟩, ⟨288,415⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,412⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,387⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,384⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,380⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,340⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_032 : Segment quarter 69 32 64 16132 :=
  Segment.checked 32 64 16132 [
    ⟨288, [⟨0,288⟩, ⟨288,335⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,331⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,322⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,318⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,313⟩]⟩,
    ⟨277, [⟨0,300⟩, ⟨300,308⟩]⟩, ⟨275, [⟨0,300⟩, ⟨300,304⟩]⟩,
    ⟨273, [⟨0,299⟩]⟩, ⟨270, [⟨0,294⟩]⟩,
    ⟨267, [⟨0,289⟩]⟩, ⟨264, [⟨0,284⟩]⟩,
    ⟨260, [⟨0,279⟩]⟩, ⟨257, [⟨0,274⟩]⟩,
    ⟨253, [⟨0,269⟩]⟩, ⟨249, [⟨0,264⟩]⟩,
    ⟨245, [⟨0,259⟩]⟩, ⟨241, [⟨0,254⟩]⟩,
    ⟨236, [⟨0,248⟩]⟩, ⟨231, [⟨0,243⟩]⟩,
    ⟨226, [⟨0,237⟩]⟩, ⟨221, [⟨0,232⟩]⟩,
    ⟨216, [⟨0,226⟩]⟩, ⟨210, [⟨0,220⟩]⟩,
    ⟨204, [⟨0,214⟩]⟩, ⟨198, [⟨0,208⟩]⟩,
    ⟨192, [⟨0,202⟩]⟩, ⟨185, [⟨0,196⟩]⟩,
    ⟨178, [⟨0,189⟩, ⟨260,294⟩]⟩, ⟨171, [⟨0,182⟩, ⟨249,305⟩]⟩,
    ⟨164, [⟨0,175⟩, ⟨240,312⟩]⟩,
    ⟨156, [⟨0,167⟩, ⟨233,318⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_064 : Segment quarter 69 64 96 9125 :=
  Segment.checked 64 96 9125 [
    ⟨148, [⟨0,159⟩, ⟨226,324⟩]⟩, ⟨139, [⟨0,150⟩, ⟨220,329⟩]⟩,
    ⟨130, [⟨0,141⟩, ⟨214,333⟩]⟩, ⟨120, [⟨0,131⟩, ⟨208,337⟩]⟩,
    ⟨110, [⟨0,121⟩, ⟨202,341⟩]⟩, ⟨99, [⟨0,109⟩, ⟨197,345⟩]⟩,
    ⟨86, [⟨0,95⟩, ⟨192,348⟩]⟩, ⟨72, [⟨0,80⟩, ⟨186,351⟩]⟩,
    ⟨54, [⟨0,60⟩, ⟨181,355⟩]⟩, ⟨28, [⟨0,29⟩, ⟨176,357⟩]⟩,
    ⟨0, [⟨171,360⟩]⟩, ⟨0, [⟨166,363⟩]⟩,
    ⟨0, [⟨162,365⟩]⟩, ⟨0, [⟨157,368⟩]⟩,
    ⟨0, [⟨152,370⟩]⟩, ⟨0, [⟨147,372⟩]⟩,
    ⟨0, [⟨143,374⟩]⟩, ⟨0, [⟨138,376⟩]⟩,
    ⟨0, [⟨134,378⟩]⟩, ⟨0, [⟨129,380⟩]⟩,
    ⟨0, [⟨125,381⟩]⟩, ⟨0, [⟨120,383⟩]⟩,
    ⟨0, [⟨116,384⟩]⟩, ⟨0, [⟨112,386⟩]⟩,
    ⟨0, [⟨107,387⟩]⟩, ⟨0, [⟨103,388⟩]⟩,
    ⟨0, [⟨99,389⟩]⟩, ⟨0, [⟨95,390⟩]⟩,
    ⟨0, [⟨91,391⟩]⟩, ⟨0, [⟨87,392⟩]⟩,
    ⟨0, [⟨83,392⟩]⟩,
    ⟨0, [⟨79,393⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_096 : Segment quarter 69 96 128 11437 :=
  Segment.checked 96 128 11437 [
    ⟨0, [⟨75,393⟩]⟩, ⟨0, [⟨72,394⟩]⟩,
    ⟨0, [⟨68,394⟩]⟩, ⟨0, [⟨64,394⟩]⟩,
    ⟨0, [⟨61,394⟩]⟩, ⟨0, [⟨57,394⟩]⟩,
    ⟨0, [⟨54,394⟩]⟩, ⟨0, [⟨50,394⟩]⟩,
    ⟨0, [⟨47,394⟩]⟩, ⟨0, [⟨44,393⟩]⟩,
    ⟨0, [⟨41,393⟩]⟩, ⟨0, [⟨38,392⟩]⟩,
    ⟨0, [⟨35,391⟩]⟩, ⟨0, [⟨32,391⟩]⟩,
    ⟨0, [⟨29,390⟩]⟩, ⟨0, [⟨26,389⟩]⟩,
    ⟨0, [⟨24,388⟩]⟩, ⟨0, [⟨21,387⟩]⟩,
    ⟨0, [⟨19,385⟩]⟩, ⟨0, [⟨17,384⟩]⟩,
    ⟨0, [⟨15,383⟩]⟩, ⟨0, [⟨13,381⟩]⟩,
    ⟨0, [⟨12,380⟩]⟩, ⟨0, [⟨10,378⟩]⟩,
    ⟨0, [⟨9,376⟩]⟩, ⟨0, [⟨9,374⟩]⟩,
    ⟨0, [⟨8,372⟩]⟩, ⟨0, [⟨8,370⟩]⟩,
    ⟨0, [⟨8,368⟩]⟩, ⟨22, [⟨8,366⟩]⟩,
    ⟨45, [⟨8,363⟩]⟩,
    ⟨60, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_128 : Segment quarter 69 128 160 14234 :=
  Segment.checked 128 160 14234 [
    ⟨72, [⟨7,358⟩]⟩, ⟨83, [⟨6,356⟩]⟩,
    ⟨91, [⟨5,353⟩]⟩, ⟨100, [⟨0,350⟩]⟩,
    ⟨107, [⟨0,347⟩]⟩, ⟨114, [⟨0,344⟩]⟩,
    ⟨120, [⟨0,341⟩]⟩, ⟨125, [⟨0,337⟩]⟩,
    ⟨131, [⟨0,334⟩]⟩, ⟨136, [⟨0,330⟩]⟩,
    ⟨140, [⟨0,327⟩]⟩, ⟨144, [⟨0,323⟩]⟩,
    ⟨148, [⟨0,319⟩]⟩, ⟨152, [⟨0,315⟩]⟩,
    ⟨155, [⟨0,311⟩]⟩, ⟨158, [⟨0,307⟩]⟩,
    ⟨160, [⟨0,303⟩]⟩, ⟨163, [⟨0,299⟩]⟩,
    ⟨165, [⟨0,294⟩]⟩, ⟨166, [⟨0,290⟩]⟩,
    ⟨168, [⟨0,285⟩]⟩, ⟨169, [⟨0,280⟩]⟩,
    ⟨170, [⟨0,275⟩]⟩, ⟨171, [⟨0,270⟩]⟩,
    ⟨171, [⟨0,265⟩]⟩, ⟨171, [⟨0,259⟩]⟩,
    ⟨170, [⟨0,253⟩]⟩, ⟨169, [⟨0,248⟩]⟩,
    ⟨168, [⟨0,242⟩]⟩, ⟨166, [⟨0,236⟩]⟩,
    ⟨164, [⟨0,229⟩]⟩,
    ⟨162, [⟨0,223⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_160 : Segment quarter 69 160 192 4248 :=
  Segment.checked 160 192 4248 [
    ⟨159, [⟨0,216⟩]⟩, ⟨156, [⟨0,209⟩]⟩,
    ⟨153, [⟨0,202⟩]⟩, ⟨149, [⟨0,194⟩]⟩,
    ⟨145, [⟨0,187⟩]⟩, ⟨140, [⟨0,178⟩]⟩,
    ⟨135, [⟨0,170⟩]⟩, ⟨129, [⟨0,161⟩]⟩,
    ⟨123, [⟨0,151⟩]⟩, ⟨116, [⟨0,141⟩]⟩,
    ⟨108, [⟨0,130⟩]⟩, ⟨99, [⟨0,118⟩]⟩,
    ⟨89, [⟨0,105⟩]⟩, ⟨76, [⟨0,89⟩]⟩,
    ⟨62, [⟨0,71⟩]⟩, ⟨41, [⟨0,46⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_192 : Segment quarter 69 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_224 : Segment quarter 69 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_256 : Segment quarter 69 256 288 596 :=
  Segment.checked 256 288 596 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨16, []⟩, ⟨30, []⟩,
    ⟨39, []⟩, ⟨44, [⟨15,49⟩]⟩,
    ⟨48, [⟨14,60⟩]⟩, ⟨51, [⟨15,69⟩]⟩,
    ⟨53, [⟨16,77⟩]⟩,
    ⟨53, [⟨17,84⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_288 : Segment quarter 69 288 320 2545 :=
  Segment.checked 288 320 2545 [
    ⟨51, [⟨18,90⟩]⟩, ⟨49, [⟨18,95⟩]⟩,
    ⟨45, [⟨18,100⟩]⟩, ⟨40, [⟨18,105⟩]⟩,
    ⟨32, [⟨18,109⟩]⟩, ⟨20, [⟨17,113⟩]⟩,
    ⟨0, [⟨17,116⟩]⟩, ⟨0, [⟨16,120⟩]⟩,
    ⟨0, [⟨16,123⟩]⟩, ⟨0, [⟨16,125⟩]⟩,
    ⟨0, [⟨17,128⟩]⟩, ⟨0, [⟨18,130⟩]⟩,
    ⟨0, [⟨19,132⟩]⟩, ⟨0, [⟨22,133⟩]⟩,
    ⟨0, [⟨24,135⟩]⟩, ⟨0, [⟨27,136⟩]⟩,
    ⟨0, [⟨31,137⟩]⟩, ⟨0, [⟨35,137⟩]⟩,
    ⟨0, [⟨39,137⟩]⟩, ⟨0, [⟨44,136⟩]⟩,
    ⟨0, [⟨50,135⟩]⟩, ⟨0, [⟨56,133⟩]⟩,
    ⟨0, [⟨63,130⟩]⟩, ⟨0, [⟨72,126⟩]⟩,
    ⟨0, [⟨83,119⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_320 : Segment quarter 69 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_352 : Segment quarter 69 352 384 109 :=
  Segment.checked 352 384 109 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨51, [⟨0,58⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_384 : Segment quarter 69 384 416 13698 :=
  Segment.checked 384 416 13698 [
    ⟨72, [⟨0,83⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨102, [⟨0,118⟩]⟩, ⟨114, [⟨0,132⟩]⟩,
    ⟨125, [⟨0,145⟩]⟩, ⟨135, [⟨0,157⟩]⟩,
    ⟨144, [⟨0,168⟩]⟩, ⟨152, [⟨0,178⟩]⟩,
    ⟨160, [⟨0,188⟩]⟩, ⟨167, [⟨0,197⟩]⟩,
    ⟨174, [⟨0,206⟩]⟩, ⟨180, [⟨0,215⟩]⟩,
    ⟨186, [⟨0,223⟩]⟩, ⟨192, [⟨0,231⟩]⟩,
    ⟨197, [⟨0,239⟩]⟩, ⟨202, [⟨0,246⟩]⟩,
    ⟨207, [⟨0,253⟩]⟩, ⟨211, [⟨0,260⟩]⟩,
    ⟨215, [⟨0,267⟩]⟩, ⟨219, [⟨0,274⟩]⟩,
    ⟨222, [⟨0,280⟩]⟩, ⟨225, [⟨0,286⟩]⟩,
    ⟨228, [⟨0,293⟩]⟩, ⟨231, [⟨0,299⟩]⟩,
    ⟨233, [⟨0,305⟩]⟩, ⟨236, [⟨0,310⟩]⟩,
    ⟨238, [⟨0,316⟩]⟩, ⟨239, [⟨0,322⟩]⟩,
    ⟨241, [⟨0,327⟩]⟩, ⟨242, [⟨0,332⟩]⟩,
    ⟨243, [⟨0,338⟩]⟩,
    ⟨244, [⟨0,343⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_416 : Segment quarter 69 416 448 19995 :=
  Segment.checked 416 448 19995 [
    ⟨244, [⟨0,348⟩]⟩, ⟨245, [⟨0,353⟩]⟩,
    ⟨244, [⟨0,357⟩]⟩, ⟨244, [⟨0,362⟩]⟩,
    ⟨243, [⟨0,367⟩]⟩, ⟨243, [⟨0,371⟩]⟩,
    ⟨242, [⟨0,376⟩]⟩, ⟨240, [⟨0,380⟩]⟩,
    ⟨239, [⟨0,384⟩]⟩, ⟨237, [⟨0,389⟩]⟩,
    ⟨236, [⟨0,393⟩]⟩, ⟨234, [⟨0,397⟩]⟩,
    ⟨231, [⟨0,401⟩]⟩, ⟨229, [⟨0,405⟩]⟩,
    ⟨226, [⟨0,408⟩]⟩, ⟨224, [⟨0,412⟩]⟩,
    ⟨221, [⟨0,416⟩]⟩, ⟨218, [⟨0,419⟩]⟩,
    ⟨214, [⟨0,423⟩]⟩, ⟨211, [⟨0,426⟩]⟩,
    ⟨207, [⟨0,429⟩]⟩, ⟨203, [⟨0,433⟩]⟩,
    ⟨199, [⟨0,436⟩]⟩, ⟨195, [⟨0,439⟩]⟩,
    ⟨191, [⟨0,442⟩]⟩, ⟨186, [⟨0,445⟩]⟩,
    ⟨182, [⟨0,447⟩]⟩, ⟨177, [⟨0,450⟩]⟩,
    ⟨172, [⟨0,453⟩]⟩, ⟨167, [⟨0,455⟩]⟩,
    ⟨161, [⟨0,458⟩]⟩,
    ⟨156, [⟨0,460⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_448 : Segment quarter 69 448 480 16673 :=
  Segment.checked 448 480 16673 [
    ⟨150, [⟨0,463⟩]⟩, ⟨144, [⟨0,465⟩]⟩,
    ⟨138, [⟨0,467⟩]⟩, ⟨132, [⟨0,469⟩]⟩,
    ⟨126, [⟨0,471⟩]⟩, ⟨119, [⟨0,473⟩]⟩,
    ⟨113, [⟨0,475⟩]⟩, ⟨106, [⟨0,477⟩]⟩,
    ⟨98, [⟨0,478⟩]⟩, ⟨91, [⟨0,480⟩]⟩,
    ⟨83, [⟨6,482⟩]⟩, ⟨75, [⟨10,483⟩]⟩,
    ⟨66, [⟨11,485⟩]⟩, ⟨57, [⟨12,486⟩]⟩,
    ⟨47, [⟨13,487⟩]⟩, ⟨34, [⟨13,488⟩]⟩,
    ⟨16, [⟨14,489⟩]⟩, ⟨0, [⟨14,490⟩]⟩,
    ⟨0, [⟨14,491⟩]⟩, ⟨0, [⟨15,492⟩]⟩,
    ⟨0, [⟨16,493⟩]⟩, ⟨0, [⟨17,493⟩]⟩,
    ⟨0, [⟨18,494⟩]⟩, ⟨0, [⟨20,494⟩]⟩,
    ⟨0, [⟨22,495⟩]⟩, ⟨0, [⟨24,495⟩]⟩,
    ⟨0, [⟨27,495⟩]⟩, ⟨0, [⟨30,495⟩]⟩,
    ⟨0, [⟨33,496⟩]⟩, ⟨0, [⟨36,496⟩]⟩,
    ⟨0, [⟨40,495⟩]⟩,
    ⟨0, [⟨44,495⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment069_480 : Segment quarter 69 480 512 18206 :=
  Segment.checked 480 512 18206 [
    ⟨0, [⟨48,495⟩]⟩, ⟨0, [⟨52,495⟩]⟩,
    ⟨0, [⟨57,494⟩]⟩, ⟨0, [⟨61,494⟩]⟩,
    ⟨0, [⟨67,493⟩]⟩, ⟨22, [⟨72,492⟩]⟩,
    ⟨38, [⟨0,23⟩, ⟨77,492⟩]⟩, ⟨50, [⟨0,38⟩, ⟨83,491⟩]⟩,
    ⟨61, [⟨0,48⟩, ⟨88,490⟩]⟩, ⟨70, [⟨0,56⟩, ⟨93,489⟩]⟩,
    ⟨79, [⟨0,63⟩, ⟨98,488⟩]⟩, ⟨88, [⟨0,70⟩, ⟨103,487⟩]⟩,
    ⟨96, [⟨0,77⟩, ⟨107,485⟩]⟩, ⟨104, [⟨0,83⟩, ⟨110,484⟩]⟩,
    ⟨111, [⟨0,90⟩, ⟨112,483⟩]⟩, ⟨119, [⟨0,97⟩, ⟨112,481⟩]⟩,
    ⟨126, [⟨0,108⟩, ⟨108,111⟩, ⟨111,120⟩, ⟨120,480⟩]⟩, ⟨133, [⟨0,108⟩, ⟨108,120⟩, ⟨120,456⟩, ⟨456,478⟩]⟩,
    ⟨140, [⟨0,120⟩, ⟨120,144⟩, ⟨144,477⟩]⟩, ⟨146, [⟨0,120⟩, ⟨120,144⟩, ⟨144,475⟩]⟩,
    ⟨153, [⟨0,96⟩, ⟨96,144⟩, ⟨144,473⟩]⟩, ⟨159, [⟨0,96⟩, ⟨96,144⟩, ⟨144,472⟩]⟩,
    ⟨166, [⟨0,96⟩, ⟨96,144⟩, ⟨144,470⟩]⟩, ⟨172, [⟨0,144⟩, ⟨144,468⟩]⟩,
    ⟨178, [⟨0,144⟩, ⟨144,192⟩, ⟨192,466⟩]⟩, ⟨184, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩,
    ⟨189, [⟨0,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩, ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,459⟩]⟩,
    ⟨200, [⟨0,96⟩, ⟨96,192⟩, ⟨192,457⟩]⟩, ⟨206, [⟨0,96⟩, ⟨96,192⟩, ⟨192,454⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,450⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row069 : Segment quarter 69 0 512 148314 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment069_000 segment069_032) (Segment.join segment069_064 segment069_096)) (Segment.join (Segment.join segment069_128 segment069_160) (Segment.join segment069_192 segment069_224))) (Segment.join (Segment.join (Segment.join segment069_256 segment069_288) (Segment.join segment069_320 segment069_352)) (Segment.join (Segment.join segment069_384 segment069_416) (Segment.join segment069_448 segment069_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_000 : Segment quarter 70 0 32 21288 :=
  Segment.checked 0 32 21288 [
    ⟨223, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,408⟩, ⟨408,422⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,384⟩, ⟨384,419⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,406⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,389⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,385⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,381⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,366⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,362⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,337⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_032 : Segment quarter 70 32 64 16076 :=
  Segment.checked 32 64 16076 [
    ⟨287, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,328⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,324⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,315⟩]⟩, ⟨279, [⟨0,300⟩, ⟨300,310⟩]⟩,
    ⟨277, [⟨0,300⟩, ⟨300,306⟩]⟩, ⟨274, [⟨0,300⟩, ⟨300,301⟩]⟩,
    ⟨271, [⟨0,296⟩]⟩, ⟨269, [⟨0,291⟩]⟩,
    ⟨266, [⟨0,287⟩]⟩, ⟨262, [⟨0,282⟩]⟩,
    ⟨259, [⟨0,277⟩]⟩, ⟨255, [⟨0,272⟩]⟩,
    ⟨251, [⟨0,266⟩]⟩, ⟨247, [⟨0,261⟩]⟩,
    ⟨243, [⟨0,256⟩]⟩, ⟨239, [⟨0,251⟩]⟩,
    ⟨234, [⟨0,245⟩]⟩, ⟨229, [⟨0,240⟩]⟩,
    ⟨224, [⟨0,235⟩]⟩, ⟨219, [⟨0,229⟩]⟩,
    ⟨213, [⟨0,223⟩]⟩, ⟨208, [⟨0,217⟩]⟩,
    ⟨202, [⟨0,211⟩]⟩, ⟨195, [⟨0,205⟩]⟩,
    ⟨189, [⟨0,199⟩]⟩, ⟨182, [⟨0,192⟩, ⟨261,295⟩]⟩,
    ⟨175, [⟨0,186⟩, ⟨250,305⟩]⟩, ⟨168, [⟨0,179⟩, ⟨242,313⟩]⟩,
    ⟨160, [⟨0,171⟩, ⟨234,319⟩]⟩,
    ⟨152, [⟨0,163⟩, ⟨227,324⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_064 : Segment quarter 70 64 96 9172 :=
  Segment.checked 64 96 9172 [
    ⟨144, [⟨0,155⟩, ⟨221,329⟩]⟩, ⟨135, [⟨0,146⟩, ⟨215,334⟩]⟩,
    ⟨126, [⟨0,137⟩, ⟨209,338⟩]⟩, ⟨116, [⟨0,127⟩, ⟨204,342⟩]⟩,
    ⟨105, [⟨0,116⟩, ⟨198,345⟩]⟩, ⟨94, [⟨0,103⟩, ⟨193,349⟩]⟩,
    ⟨80, [⟨0,89⟩, ⟨188,352⟩]⟩, ⟨65, [⟨0,72⟩, ⟨183,355⟩]⟩,
    ⟨45, [⟨0,50⟩, ⟨178,358⟩]⟩, ⟨0, [⟨173,361⟩]⟩,
    ⟨0, [⟨168,363⟩]⟩, ⟨0, [⟨163,366⟩]⟩,
    ⟨0, [⟨158,368⟩]⟩, ⟨0, [⟨153,371⟩]⟩,
    ⟨0, [⟨149,373⟩]⟩, ⟨0, [⟨144,375⟩]⟩,
    ⟨0, [⟨139,377⟩]⟩, ⟨0, [⟨135,379⟩]⟩,
    ⟨0, [⟨130,380⟩]⟩, ⟨0, [⟨126,382⟩]⟩,
    ⟨0, [⟨122,384⟩]⟩, ⟨0, [⟨117,385⟩]⟩,
    ⟨0, [⟨113,386⟩]⟩, ⟨0, [⟨109,388⟩]⟩,
    ⟨0, [⟨105,389⟩]⟩, ⟨0, [⟨100,390⟩]⟩,
    ⟨0, [⟨96,391⟩]⟩, ⟨0, [⟨92,392⟩]⟩,
    ⟨0, [⟨88,393⟩]⟩, ⟨0, [⟨84,393⟩]⟩,
    ⟨0, [⟨80,394⟩]⟩,
    ⟨0, [⟨77,395⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_096 : Segment quarter 70 96 128 11542 :=
  Segment.checked 96 128 11542 [
    ⟨0, [⟨73,395⟩]⟩, ⟨0, [⟨69,395⟩]⟩,
    ⟨0, [⟨65,396⟩]⟩, ⟨0, [⟨62,396⟩]⟩,
    ⟨0, [⟨58,396⟩]⟩, ⟨0, [⟨55,396⟩]⟩,
    ⟨0, [⟨51,395⟩]⟩, ⟨0, [⟨48,395⟩]⟩,
    ⟨0, [⟨45,395⟩]⟩, ⟨0, [⟨42,394⟩]⟩,
    ⟨0, [⟨39,394⟩]⟩, ⟨0, [⟨36,393⟩]⟩,
    ⟨0, [⟨33,392⟩]⟩, ⟨0, [⟨30,391⟩]⟩,
    ⟨0, [⟨27,391⟩]⟩, ⟨0, [⟨25,390⟩]⟩,
    ⟨0, [⟨22,388⟩]⟩, ⟨0, [⟨20,387⟩]⟩,
    ⟨0, [⟨18,386⟩]⟩, ⟨0, [⟨16,385⟩]⟩,
    ⟨0, [⟨14,383⟩]⟩, ⟨0, [⟨12,382⟩]⟩,
    ⟨0, [⟨11,380⟩]⟩, ⟨0, [⟨10,378⟩]⟩,
    ⟨0, [⟨9,376⟩]⟩, ⟨0, [⟨8,374⟩]⟩,
    ⟨0, [⟨8,372⟩]⟩, ⟨0, [⟨8,370⟩]⟩,
    ⟨0, [⟨8,368⟩]⟩, ⟨39, [⟨8,366⟩]⟩,
    ⟨56, [⟨8,363⟩]⟩,
    ⟨69, [⟨7,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_128 : Segment quarter 70 128 160 14270 :=
  Segment.checked 128 160 14270 [
    ⟨79, [⟨7,358⟩]⟩, ⟨89, [⟨5,355⟩]⟩,
    ⟨97, [⟨1,352⟩]⟩, ⟨105, [⟨0,349⟩]⟩,
    ⟨111, [⟨0,346⟩]⟩, ⟨118, [⟨0,343⟩]⟩,
    ⟨124, [⟨0,340⟩]⟩, ⟨129, [⟨0,337⟩]⟩,
    ⟨134, [⟨0,333⟩]⟩, ⟨139, [⟨0,330⟩]⟩,
    ⟨143, [⟨0,326⟩]⟩, ⟨147, [⟨0,322⟩]⟩,
    ⟨151, [⟨0,318⟩]⟩, ⟨154, [⟨0,314⟩]⟩,
    ⟨157, [⟨0,310⟩]⟩, ⟨160, [⟨0,306⟩]⟩,
    ⟨162, [⟨0,302⟩]⟩, ⟨165, [⟨0,297⟩]⟩,
    ⟨166, [⟨0,293⟩]⟩, ⟨168, [⟨0,288⟩]⟩,
    ⟨169, [⟨0,283⟩]⟩, ⟨170, [⟨0,278⟩]⟩,
    ⟨171, [⟨0,273⟩]⟩, ⟨172, [⟨0,268⟩]⟩,
    ⟨172, [⟨0,263⟩]⟩, ⟨171, [⟨0,257⟩]⟩,
    ⟨170, [⟨0,252⟩]⟩, ⟨169, [⟨0,246⟩]⟩,
    ⟨168, [⟨0,240⟩]⟩, ⟨166, [⟨0,234⟩]⟩,
    ⟨164, [⟨0,227⟩]⟩,
    ⟨162, [⟨0,221⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_160 : Segment quarter 70 160 192 4122 :=
  Segment.checked 160 192 4122 [
    ⟨159, [⟨0,214⟩]⟩, ⟨156, [⟨0,207⟩]⟩,
    ⟨152, [⟨0,199⟩]⟩, ⟨148, [⟨0,192⟩]⟩,
    ⟨144, [⟨0,184⟩]⟩, ⟨139, [⟨0,175⟩]⟩,
    ⟨133, [⟨0,167⟩]⟩, ⟨127, [⟨0,157⟩]⟩,
    ⟨120, [⟨0,148⟩]⟩, ⟨113, [⟨0,137⟩]⟩,
    ⟨105, [⟨0,126⟩]⟩, ⟨95, [⟨0,113⟩]⟩,
    ⟨84, [⟨0,99⟩]⟩, ⟨71, [⟨0,83⟩]⟩,
    ⟨54, [⟨0,62⟩]⟩, ⟨29, [⟨0,30⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_192 : Segment quarter 70 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_224 : Segment quarter 70 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_256 : Segment quarter 70 256 288 623 :=
  Segment.checked 256 288 623 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨23, []⟩, ⟨34, []⟩,
    ⟨41, [⟨26,34⟩]⟩, ⟨46, [⟨16,53⟩]⟩,
    ⟨49, [⟨16,63⟩]⟩, ⟨51, [⟨17,72⟩]⟩,
    ⟨52, [⟨17,79⟩]⟩,
    ⟨51, [⟨18,85⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_288 : Segment quarter 70 288 320 2373 :=
  Segment.checked 288 320 2373 [
    ⟨49, [⟨18,91⟩]⟩, ⟨46, [⟨18,96⟩]⟩,
    ⟨41, [⟨18,101⟩]⟩, ⟨35, [⟨18,105⟩]⟩,
    ⟨25, [⟨18,109⟩]⟩, ⟨0, [⟨17,113⟩]⟩,
    ⟨0, [⟨17,117⟩]⟩, ⟨0, [⟨16,120⟩]⟩,
    ⟨0, [⟨16,122⟩]⟩, ⟨0, [⟨17,125⟩]⟩,
    ⟨0, [⟨18,127⟩]⟩, ⟨0, [⟨19,129⟩]⟩,
    ⟨0, [⟨21,131⟩]⟩, ⟨0, [⟨24,132⟩]⟩,
    ⟨0, [⟨26,133⟩]⟩, ⟨0, [⟨30,134⟩]⟩,
    ⟨0, [⟨34,135⟩]⟩, ⟨0, [⟨38,135⟩]⟩,
    ⟨0, [⟨43,134⟩]⟩, ⟨0, [⟨49,133⟩]⟩,
    ⟨0, [⟨55,131⟩]⟩, ⟨0, [⟨62,128⟩]⟩,
    ⟨0, [⟨71,124⟩]⟩, ⟨0, [⟨82,117⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_320 : Segment quarter 70 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_352 : Segment quarter 70 352 384 196 :=
  Segment.checked 352 384 196 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨32, [⟨0,35⟩]⟩,
    ⟨60, [⟨0,69⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_384 : Segment quarter 70 384 416 13874 :=
  Segment.checked 384 416 13874 [
    ⟨79, [⟨0,91⟩]⟩, ⟨94, [⟨0,109⟩]⟩,
    ⟨107, [⟨0,124⟩]⟩, ⟨119, [⟨0,138⟩]⟩,
    ⟨129, [⟨0,150⟩]⟩, ⟨139, [⟨0,162⟩]⟩,
    ⟨147, [⟨0,172⟩]⟩, ⟨155, [⟨0,182⟩]⟩,
    ⟨163, [⟨0,192⟩]⟩, ⟨170, [⟨0,201⟩]⟩,
    ⟨177, [⟨0,210⟩]⟩, ⟨183, [⟨0,218⟩]⟩,
    ⟨188, [⟨0,226⟩]⟩, ⟨194, [⟨0,234⟩]⟩,
    ⟨199, [⟨0,242⟩]⟩, ⟨204, [⟨0,249⟩]⟩,
    ⟨208, [⟨0,256⟩]⟩, ⟨212, [⟨0,263⟩]⟩,
    ⟨216, [⟨0,270⟩]⟩, ⟨220, [⟨0,276⟩]⟩,
    ⟨223, [⟨0,283⟩]⟩, ⟨226, [⟨0,289⟩]⟩,
    ⟨229, [⟨0,295⟩]⟩, ⟨232, [⟨0,301⟩]⟩,
    ⟨234, [⟨0,307⟩]⟩, ⟨236, [⟨0,313⟩]⟩,
    ⟨238, [⟨0,318⟩]⟩, ⟨240, [⟨0,324⟩]⟩,
    ⟨241, [⟨0,329⟩]⟩, ⟨242, [⟨0,334⟩]⟩,
    ⟨243, [⟨0,340⟩]⟩,
    ⟨244, [⟨0,345⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_416 : Segment quarter 70 416 448 19975 :=
  Segment.checked 416 448 19975 [
    ⟨244, [⟨0,350⟩]⟩, ⟨244, [⟨0,354⟩]⟩,
    ⟨244, [⟨0,359⟩]⟩, ⟨243, [⟨0,364⟩]⟩,
    ⟨243, [⟨0,369⟩]⟩, ⟨242, [⟨0,373⟩]⟩,
    ⟨241, [⟨0,377⟩]⟩, ⟨239, [⟨0,382⟩]⟩,
    ⟨238, [⟨0,386⟩]⟩, ⟨236, [⟨0,390⟩]⟩,
    ⟨234, [⟨0,394⟩]⟩, ⟨232, [⟨0,398⟩]⟩,
    ⟨230, [⟨0,402⟩]⟩, ⟨227, [⟨0,406⟩]⟩,
    ⟨225, [⟨0,410⟩]⟩, ⟨222, [⟨0,413⟩]⟩,
    ⟨219, [⟨0,417⟩]⟩, ⟨215, [⟨0,420⟩]⟩,
    ⟨212, [⟨0,424⟩]⟩, ⟨209, [⟨0,427⟩]⟩,
    ⟨205, [⟨0,430⟩]⟩, ⟨201, [⟨0,434⟩]⟩,
    ⟨197, [⟨0,437⟩]⟩, ⟨193, [⟨0,440⟩]⟩,
    ⟨188, [⟨0,443⟩]⟩, ⟨183, [⟨0,446⟩]⟩,
    ⟨179, [⟨0,448⟩]⟩, ⟨174, [⟨0,451⟩]⟩,
    ⟨169, [⟨0,454⟩]⟩, ⟨163, [⟨0,456⟩]⟩,
    ⟨158, [⟨0,459⟩]⟩,
    ⟨152, [⟨0,461⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_448 : Segment quarter 70 448 480 16555 :=
  Segment.checked 448 480 16555 [
    ⟨147, [⟨0,463⟩]⟩, ⟨141, [⟨0,466⟩]⟩,
    ⟨135, [⟨0,468⟩]⟩, ⟨128, [⟨0,470⟩]⟩,
    ⟨122, [⟨0,472⟩]⟩, ⟨115, [⟨0,474⟩]⟩,
    ⟨108, [⟨0,475⟩]⟩, ⟨101, [⟨0,477⟩]⟩,
    ⟨94, [⟨0,479⟩]⟩, ⟨86, [⟨3,480⟩]⟩,
    ⟨78, [⟨8,482⟩]⟩, ⟨70, [⟨11,483⟩]⟩,
    ⟨61, [⟨12,485⟩]⟩, ⟨50, [⟨13,486⟩]⟩,
    ⟨39, [⟨13,487⟩]⟩, ⟨23, [⟨13,488⟩]⟩,
    ⟨0, [⟨14,489⟩]⟩, ⟨0, [⟨14,490⟩]⟩,
    ⟨0, [⟨15,491⟩]⟩, ⟨0, [⟨15,492⟩]⟩,
    ⟨0, [⟨16,493⟩]⟩, ⟨0, [⟨17,493⟩]⟩,
    ⟨0, [⟨19,494⟩]⟩, ⟨0, [⟨21,494⟩]⟩,
    ⟨0, [⟨23,494⟩]⟩, ⟨0, [⟨26,495⟩]⟩,
    ⟨0, [⟨28,495⟩]⟩, ⟨0, [⟨31,495⟩]⟩,
    ⟨0, [⟨35,495⟩]⟩, ⟨0, [⟨38,495⟩]⟩,
    ⟨0, [⟨42,495⟩]⟩,
    ⟨0, [⟨46,495⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment070_480 : Segment quarter 70 480 512 18266 :=
  Segment.checked 480 512 18266 [
    ⟨0, [⟨50,494⟩]⟩, ⟨0, [⟨54,494⟩]⟩,
    ⟨0, [⟨59,493⟩]⟩, ⟨0, [⟨64,493⟩]⟩,
    ⟨0, [⟨69,492⟩]⟩, ⟨30, [⟨0,2⟩, ⟨75,491⟩]⟩,
    ⟨44, [⟨0,31⟩, ⟨80,491⟩]⟩, ⟨55, [⟨0,43⟩, ⟨86,490⟩]⟩,
    ⟨65, [⟨0,52⟩, ⟨91,489⟩]⟩, ⟨74, [⟨0,60⟩, ⟨96,488⟩]⟩,
    ⟨83, [⟨0,67⟩, ⟨101,487⟩]⟩, ⟨91, [⟨0,74⟩, ⟨105,486⟩]⟩,
    ⟨99, [⟨0,80⟩, ⟨109,484⟩]⟩, ⟨107, [⟨0,87⟩, ⟨112,483⟩]⟩,
    ⟨115, [⟨0,93⟩, ⟨113,482⟩]⟩, ⟨122, [⟨0,101⟩, ⟨113,144⟩, ⟨144,480⟩]⟩,
    ⟨129, [⟨0,108⟩, ⟨108,114⟩, ⟨114,144⟩, ⟨144,479⟩]⟩, ⟨136, [⟨0,96⟩, ⟨96,120⟩, ⟨120,144⟩, ⟨144,477⟩]⟩,
    ⟨143, [⟨0,120⟩, ⟨120,144⟩, ⟨144,476⟩]⟩, ⟨150, [⟨0,120⟩, ⟨120,144⟩, ⟨144,474⟩]⟩,
    ⟨156, [⟨0,96⟩, ⟨96,144⟩, ⟨144,472⟩]⟩, ⟨162, [⟨0,96⟩, ⟨96,144⟩, ⟨144,470⟩]⟩,
    ⟨169, [⟨0,144⟩, ⟨144,468⟩]⟩, ⟨175, [⟨0,144⟩, ⟨144,192⟩, ⟨192,466⟩]⟩,
    ⟨181, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩, ⟨186, [⟨0,144⟩, ⟨144,192⟩, ⟨192,462⟩]⟩,
    ⟨192, [⟨0,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩, ⟨198, [⟨0,96⟩, ⟨96,192⟩, ⟨192,458⟩]⟩,
    ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,455⟩]⟩, ⟨208, [⟨0,96⟩, ⟨96,192⟩, ⟨192,453⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,448⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row070 : Segment quarter 70 0 512 148332 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment070_000 segment070_032) (Segment.join segment070_064 segment070_096)) (Segment.join (Segment.join segment070_128 segment070_160) (Segment.join segment070_192 segment070_224))) (Segment.join (Segment.join (Segment.join segment070_256 segment070_288) (Segment.join segment070_320 segment070_352)) (Segment.join (Segment.join segment070_384 segment070_416) (Segment.join segment070_448 segment070_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_000 : Segment quarter 71 0 32 21250 :=
  Segment.checked 0 32 21250 [
    ⟨226, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,408⟩, ⟨408,423⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,384⟩, ⟨384,420⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,411⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,407⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,397⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,390⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,386⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,379⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,375⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,371⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,367⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,364⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,360⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,356⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,335⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_032 : Segment quarter 71 32 64 16028 :=
  Segment.checked 32 64 16028 [
    ⟨287, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,321⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,317⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,312⟩]⟩, ⟨278, [⟨0,300⟩, ⟨300,308⟩]⟩,
    ⟨276, [⟨0,300⟩, ⟨300,303⟩]⟩, ⟨273, [⟨0,298⟩]⟩,
    ⟨270, [⟨0,294⟩]⟩, ⟨267, [⟨0,289⟩]⟩,
    ⟨264, [⟨0,284⟩]⟩, ⟨261, [⟨0,279⟩]⟩,
    ⟨257, [⟨0,274⟩]⟩, ⟨254, [⟨0,269⟩]⟩,
    ⟨250, [⟨0,264⟩]⟩, ⟨246, [⟨0,258⟩]⟩,
    ⟨241, [⟨0,253⟩]⟩, ⟨237, [⟨0,248⟩]⟩,
    ⟨232, [⟨0,242⟩]⟩, ⟨227, [⟨0,237⟩]⟩,
    ⟨222, [⟨0,232⟩]⟩, ⟨216, [⟨0,226⟩]⟩,
    ⟨211, [⟨0,220⟩]⟩, ⟨205, [⟨0,214⟩]⟩,
    ⟨199, [⟨0,208⟩]⟩, ⟨193, [⟨0,202⟩]⟩,
    ⟨186, [⟨0,196⟩, ⟨263,295⟩]⟩, ⟨179, [⟨0,189⟩, ⟨251,306⟩]⟩,
    ⟨172, [⟨0,182⟩, ⟨243,313⟩]⟩, ⟨165, [⟨0,175⟩, ⟨235,319⟩]⟩,
    ⟨157, [⟨0,168⟩, ⟨229,325⟩]⟩,
    ⟨149, [⟨0,160⟩, ⟨222,330⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_064 : Segment quarter 71 64 96 9263 :=
  Segment.checked 64 96 9263 [
    ⟨140, [⟨0,151⟩, ⟨216,334⟩]⟩, ⟨131, [⟨0,142⟩, ⟨211,338⟩]⟩,
    ⟨122, [⟨0,133⟩, ⟨205,342⟩]⟩, ⟨112, [⟨0,122⟩, ⟨200,346⟩]⟩,
    ⟨101, [⟨0,111⟩, ⟨194,349⟩]⟩, ⟨88, [⟨0,98⟩, ⟨189,352⟩]⟩,
    ⟨75, [⟨0,83⟩, ⟨184,356⟩]⟩, ⟨58, [⟨0,64⟩, ⟨179,359⟩]⟩,
    ⟨35, [⟨0,37⟩, ⟨174,361⟩]⟩, ⟨0, [⟨169,364⟩]⟩,
    ⟨0, [⟨164,367⟩]⟩, ⟨0, [⟨159,369⟩]⟩,
    ⟨0, [⟨155,371⟩]⟩, ⟨0, [⟨150,373⟩]⟩,
    ⟨0, [⟨145,376⟩]⟩, ⟨0, [⟨141,378⟩]⟩,
    ⟨0, [⟨136,379⟩]⟩, ⟨0, [⟨132,381⟩]⟩,
    ⟨0, [⟨127,383⟩]⟩, ⟨0, [⟨123,384⟩]⟩,
    ⟨0, [⟨119,386⟩]⟩, ⟨0, [⟨114,387⟩]⟩,
    ⟨0, [⟨110,389⟩]⟩, ⟨0, [⟨106,390⟩]⟩,
    ⟨0, [⟨102,391⟩]⟩, ⟨0, [⟨98,392⟩]⟩,
    ⟨0, [⟨94,393⟩]⟩, ⟨0, [⟨89,394⟩]⟩,
    ⟨0, [⟨86,394⟩]⟩, ⟨0, [⟨82,395⟩]⟩,
    ⟨0, [⟨78,396⟩]⟩,
    ⟨0, [⟨74,396⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_096 : Segment quarter 71 96 128 11664 :=
  Segment.checked 96 128 11664 [
    ⟨0, [⟨70,396⟩]⟩, ⟨0, [⟨67,397⟩]⟩,
    ⟨0, [⟨63,397⟩]⟩, ⟨0, [⟨59,397⟩]⟩,
    ⟨0, [⟨56,397⟩]⟩, ⟨0, [⟨53,397⟩]⟩,
    ⟨0, [⟨49,397⟩]⟩, ⟨0, [⟨46,396⟩]⟩,
    ⟨0, [⟨43,396⟩]⟩, ⟨0, [⟨40,395⟩]⟩,
    ⟨0, [⟨37,395⟩]⟩, ⟨0, [⟨34,394⟩]⟩,
    ⟨0, [⟨31,393⟩]⟩, ⟨0, [⟨28,392⟩]⟩,
    ⟨0, [⟨26,391⟩]⟩, ⟨0, [⟨23,390⟩]⟩,
    ⟨0, [⟨21,389⟩]⟩, ⟨0, [⟨18,388⟩]⟩,
    ⟨0, [⟨16,386⟩]⟩, ⟨0, [⟨14,385⟩]⟩,
    ⟨0, [⟨13,383⟩]⟩, ⟨0, [⟨11,382⟩]⟩,
    ⟨0, [⟨10,380⟩]⟩, ⟨0, [⟨9,378⟩]⟩,
    ⟨0, [⟨8,376⟩]⟩, ⟨0, [⟨8,374⟩]⟩,
    ⟨0, [⟨8,372⟩]⟩, ⟨0, [⟨8,370⟩]⟩,
    ⟨32, [⟨8,368⟩]⟩, ⟨51, [⟨8,365⟩]⟩,
    ⟨65, [⟨7,363⟩]⟩,
    ⟨76, [⟨7,360⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_128 : Segment quarter 71 128 160 14311 :=
  Segment.checked 128 160 14311 [
    ⟨86, [⟨6,358⟩]⟩, ⟨94, [⟨4,355⟩]⟩,
    ⟨102, [⟨0,352⟩]⟩, ⟨109, [⟨0,349⟩]⟩,
    ⟨116, [⟨0,346⟩]⟩, ⟨122, [⟨0,343⟩]⟩,
    ⟨128, [⟨0,339⟩]⟩, ⟨133, [⟨0,336⟩]⟩,
    ⟨138, [⟨0,332⟩]⟩, ⟨142, [⟨0,329⟩]⟩,
    ⟨146, [⟨0,325⟩]⟩, ⟨150, [⟨0,321⟩]⟩,
    ⟨153, [⟨0,317⟩]⟩, ⟨157, [⟨0,313⟩]⟩,
    ⟨159, [⟨0,309⟩]⟩, ⟨162, [⟨0,305⟩]⟩,
    ⟨164, [⟨0,301⟩]⟩, ⟨166, [⟨0,296⟩]⟩,
    ⟨168, [⟨0,292⟩]⟩, ⟨169, [⟨0,287⟩]⟩,
    ⟨171, [⟨0,282⟩]⟩, ⟨172, [⟨0,277⟩]⟩,
    ⟨172, [⟨0,272⟩]⟩, ⟨172, [⟨0,267⟩]⟩,
    ⟨172, [⟨0,261⟩]⟩, ⟨172, [⟨0,256⟩]⟩,
    ⟨171, [⟨0,250⟩]⟩, ⟨170, [⟨0,244⟩]⟩,
    ⟨168, [⟨0,238⟩]⟩, ⟨166, [⟨0,231⟩]⟩,
    ⟨164, [⟨0,225⟩]⟩,
    ⟨161, [⟨0,218⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_160 : Segment quarter 71 160 192 3953 :=
  Segment.checked 160 192 3953 [
    ⟨158, [⟨0,211⟩]⟩, ⟨155, [⟨0,204⟩]⟩,
    ⟨151, [⟨0,197⟩]⟩, ⟨147, [⟨0,189⟩]⟩,
    ⟨142, [⟨0,181⟩]⟩, ⟨137, [⟨0,172⟩]⟩,
    ⟨131, [⟨0,163⟩]⟩, ⟨125, [⟨0,154⟩]⟩,
    ⟨118, [⟨0,144⟩]⟩, ⟨110, [⟨0,133⟩]⟩,
    ⟨101, [⟨0,121⟩]⟩, ⟨91, [⟨0,108⟩]⟩,
    ⟨79, [⟨0,93⟩]⟩, ⟨65, [⟨0,75⟩]⟩,
    ⟨46, [⟨0,52⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_192 : Segment quarter 71 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_224 : Segment quarter 71 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_256 : Segment quarter 71 256 288 659 :=
  Segment.checked 256 288 659 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨10, []⟩,
    ⟨27, []⟩, ⟨36, []⟩,
    ⟨42, [⟨22,43⟩]⟩, ⟨47, [⟨18,57⟩]⟩,
    ⟨50, [⟨17,66⟩]⟩, ⟨51, [⟨18,74⟩]⟩,
    ⟨51, [⟨18,81⟩]⟩,
    ⟨49, [⟨19,87⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_288 : Segment quarter 71 288 320 2216 :=
  Segment.checked 288 320 2216 [
    ⟨46, [⟨19,92⟩]⟩, ⟨42, [⟨19,97⟩]⟩,
    ⟨37, [⟨18,102⟩]⟩, ⟨28, [⟨18,106⟩]⟩,
    ⟨14, [⟨18,110⟩]⟩, ⟨0, [⟨17,113⟩]⟩,
    ⟨0, [⟨17,117⟩]⟩, ⟨0, [⟨17,119⟩]⟩,
    ⟨0, [⟨17,122⟩]⟩, ⟨0, [⟨18,124⟩]⟩,
    ⟨0, [⟨19,126⟩]⟩, ⟨0, [⟨21,128⟩]⟩,
    ⟨0, [⟨23,130⟩]⟩, ⟨0, [⟨26,131⟩]⟩,
    ⟨0, [⟨29,132⟩]⟩, ⟨0, [⟨33,132⟩]⟩,
    ⟨0, [⟨37,132⟩]⟩, ⟨0, [⟨42,132⟩]⟩,
    ⟨0, [⟨47,131⟩]⟩, ⟨0, [⟨54,129⟩]⟩,
    ⟨0, [⟨61,126⟩]⟩, ⟨0, [⟨69,122⟩]⟩,
    ⟨0, [⟨80,115⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_320 : Segment quarter 71 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_352 : Segment quarter 71 352 384 244 :=
  Segment.checked 352 384 244 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩,
    ⟨69, [⟨0,79⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_384 : Segment quarter 71 384 416 14042 :=
  Segment.checked 384 416 14042 [
    ⟨86, [⟨0,99⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨112, [⟨0,130⟩]⟩, ⟨123, [⟨0,143⟩]⟩,
    ⟨133, [⟨0,155⟩]⟩, ⟨142, [⟨0,166⟩]⟩,
    ⟨151, [⟨0,176⟩]⟩, ⟨158, [⟨0,186⟩]⟩,
    ⟨166, [⟨0,196⟩]⟩, ⟨173, [⟨0,205⟩]⟩,
    ⟨179, [⟨0,213⟩]⟩, ⟨185, [⟨0,221⟩]⟩,
    ⟨191, [⟨0,229⟩]⟩, ⟨196, [⟨0,237⟩]⟩,
    ⟨201, [⟨0,245⟩]⟩, ⟨205, [⟨0,252⟩]⟩,
    ⟨210, [⟨0,259⟩]⟩, ⟨214, [⟨0,266⟩]⟩,
    ⟨218, [⟨0,272⟩]⟩, ⟨221, [⟨0,279⟩]⟩,
    ⟨224, [⟨0,285⟩]⟩, ⟨227, [⟨0,291⟩]⟩,
    ⟨230, [⟨0,297⟩]⟩, ⟨232, [⟨0,303⟩]⟩,
    ⟨235, [⟨0,309⟩]⟩, ⟨237, [⟨0,315⟩]⟩,
    ⟨238, [⟨0,320⟩]⟩, ⟨240, [⟨0,326⟩]⟩,
    ⟨241, [⟨0,331⟩]⟩, ⟨242, [⟨0,336⟩]⟩,
    ⟨243, [⟨0,342⟩]⟩,
    ⟨243, [⟨0,347⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_416 : Segment quarter 71 416 448 19951 :=
  Segment.checked 416 448 19951 [
    ⟨243, [⟨0,352⟩]⟩, ⟨243, [⟨0,356⟩]⟩,
    ⟨243, [⟨0,361⟩]⟩, ⟨242, [⟨0,366⟩]⟩,
    ⟨242, [⟨0,370⟩]⟩, ⟨241, [⟨0,375⟩]⟩,
    ⟨239, [⟨0,379⟩]⟩, ⟨238, [⟨0,383⟩]⟩,
    ⟨236, [⟨0,388⟩]⟩, ⟨235, [⟨0,392⟩]⟩,
    ⟨233, [⟨0,396⟩]⟩, ⟨230, [⟨0,400⟩]⟩,
    ⟨228, [⟨0,404⟩]⟩, ⟨225, [⟨0,407⟩]⟩,
    ⟨223, [⟨0,411⟩]⟩, ⟨220, [⟨0,415⟩]⟩,
    ⟨217, [⟨0,418⟩]⟩, ⟨213, [⟨0,422⟩]⟩,
    ⟨210, [⟨0,425⟩]⟩, ⟨206, [⟨0,428⟩]⟩,
    ⟨202, [⟨0,432⟩]⟩, ⟨198, [⟨0,435⟩]⟩,
    ⟨194, [⟨0,438⟩]⟩, ⟨190, [⟨0,441⟩]⟩,
    ⟨185, [⟨0,444⟩]⟩, ⟨181, [⟨0,447⟩]⟩,
    ⟨176, [⟨0,449⟩]⟩, ⟨171, [⟨0,452⟩]⟩,
    ⟨165, [⟨0,454⟩]⟩, ⟨160, [⟨0,457⟩]⟩,
    ⟨155, [⟨0,459⟩]⟩,
    ⟨149, [⟨0,462⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_448 : Segment quarter 71 448 480 16427 :=
  Segment.checked 448 480 16427 [
    ⟨143, [⟨0,464⟩]⟩, ⟨137, [⟨0,466⟩]⟩,
    ⟨131, [⟨0,468⟩]⟩, ⟨124, [⟨0,470⟩]⟩,
    ⟨118, [⟨0,472⟩]⟩, ⟨111, [⟨0,474⟩]⟩,
    ⟨104, [⟨0,476⟩]⟩, ⟨97, [⟨0,478⟩]⟩,
    ⟨89, [⟨0,479⟩]⟩, ⟨81, [⟨7,481⟩]⟩,
    ⟨73, [⟨10,482⟩]⟩, ⟨64, [⟨12,484⟩]⟩,
    ⟨54, [⟨12,485⟩]⟩, ⟨43, [⟨13,486⟩]⟩,
    ⟨29, [⟨13,487⟩]⟩, ⟨0, [⟨13,488⟩]⟩,
    ⟨0, [⟨14,489⟩]⟩, ⟨0, [⟨14,490⟩]⟩,
    ⟨0, [⟨15,491⟩]⟩, ⟨0, [⟨16,492⟩]⟩,
    ⟨0, [⟨17,492⟩]⟩, ⟨0, [⟨18,493⟩]⟩,
    ⟨0, [⟨20,493⟩]⟩, ⟨0, [⟨22,494⟩]⟩,
    ⟨0, [⟨25,494⟩]⟩, ⟨0, [⟨27,494⟩]⟩,
    ⟨0, [⟨30,495⟩]⟩, ⟨0, [⟨33,495⟩]⟩,
    ⟨0, [⟨37,495⟩]⟩, ⟨0, [⟨40,494⟩]⟩,
    ⟨0, [⟨44,494⟩]⟩,
    ⟨0, [⟨48,494⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment071_480 : Segment quarter 71 480 512 18361 :=
  Segment.checked 480 512 18361 [
    ⟨0, [⟨52,494⟩]⟩, ⟨0, [⟨57,493⟩]⟩,
    ⟨0, [⟨61,493⟩]⟩, ⟨0, [⟨67,492⟩]⟩,
    ⟨18, [⟨72,491⟩]⟩, ⟨36, [⟨0,20⟩, ⟨77,491⟩]⟩,
    ⟨49, [⟨0,37⟩, ⟨83,490⟩]⟩, ⟨59, [⟨0,48⟩, ⟨88,489⟩]⟩,
    ⟨69, [⟨0,56⟩, ⟨94,488⟩]⟩, ⟨78, [⟨0,64⟩, ⟨99,487⟩]⟩,
    ⟨87, [⟨0,70⟩, ⟨103,486⟩]⟩, ⟨95, [⟨0,77⟩, ⟨107,485⟩]⟩,
    ⟨103, [⟨0,83⟩, ⟨111,483⟩]⟩, ⟨111, [⟨0,90⟩, ⟨114,482⟩]⟩,
    ⟨118, [⟨0,97⟩, ⟨114,481⟩]⟩, ⟨125, [⟨0,105⟩, ⟨113,120⟩, ⟨120,479⟩]⟩,
    ⟨132, [⟨0,108⟩, ⟨108,120⟩, ⟨120,192⟩, ⟨192,477⟩]⟩, ⟨139, [⟨0,120⟩, ⟨120,144⟩, ⟨144,476⟩]⟩,
    ⟨146, [⟨0,120⟩, ⟨120,144⟩, ⟨144,474⟩]⟩, ⟨153, [⟨0,120⟩, ⟨120,144⟩, ⟨144,472⟩]⟩,
    ⟨159, [⟨0,96⟩, ⟨96,144⟩, ⟨144,471⟩]⟩, ⟨165, [⟨0,96⟩, ⟨96,144⟩, ⟨144,469⟩]⟩,
    ⟨172, [⟨0,144⟩, ⟨144,384⟩, ⟨384,467⟩]⟩, ⟨178, [⟨0,144⟩, ⟨144,192⟩, ⟨192,465⟩]⟩,
    ⟨184, [⟨0,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩, ⟨189, [⟨0,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩,
    ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,458⟩]⟩, ⟨200, [⟨0,96⟩, ⟨96,192⟩, ⟨192,456⟩]⟩,
    ⟨206, [⟨0,96⟩, ⟨96,192⟩, ⟨192,454⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,446⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row071 : Segment quarter 71 0 512 148369 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment071_000 segment071_032) (Segment.join segment071_064 segment071_096)) (Segment.join (Segment.join segment071_128 segment071_160) (Segment.join segment071_192 segment071_224))) (Segment.join (Segment.join (Segment.join segment071_256 segment071_288) (Segment.join segment071_320 segment071_352)) (Segment.join (Segment.join segment071_384 segment071_416) (Segment.join segment071_448 segment071_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(64:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+64
  have hk0 : 64 ≤ k := by dsimp [k]; omega
  have hk1 : k < 72 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row064,by decide⟩
    · exact ⟨_,row065,by decide⟩
    · exact ⟨_,row066,by decide⟩
    · exact ⟨_,row067,by decide⟩
    · exact ⟨_,row068,by decide⟩
    · exact ⟨_,row069,by decide⟩
    · exact ⟨_,row070,by decide⟩
    · exact ⟨_,row071,by decide⟩
  obtain ⟨u,seg,hmin⟩ := hrow
  have area := seg.area_lower hag
  rw [show angle 0 = 0 by norm_num [angle],show angle 512 = Real.pi by unfold angle; norm_num] at area
  have hcast : (147058:ℝ) ≤ u := by exact_mod_cast hmin
  have target : ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ ENNReal.ofReal ((u:ℝ)/512*(Real.pi/512)) := by
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hh := target.trans (area.trans (lintegral_mono_set Ioc_subset_Icc_self))
  norm_num [EHP.cubicEvenSlice,EHP.Certificates.QuinticPaired.slope] at hh ⊢
  exact hh

