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
theorem segment072_000 : Segment quarter 72 0 32 21215 :=
  Segment.checked 0 32 21215 [
    ⟨228, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,408⟩, ⟨408,424⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,384⟩, ⟨384,421⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,418⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,415⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,288⟩, ⟨288,412⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,388⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,384⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,380⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,377⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,373⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,369⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,365⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,357⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,353⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,349⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,332⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_032 : Segment quarter 72 32 64 15983 :=
  Segment.checked 32 64 15983 [
    ⟨286, [⟨0,288⟩, ⟨288,328⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨279, [⟨0,300⟩, ⟨300,310⟩]⟩, ⟨277, [⟨0,300⟩, ⟨300,305⟩]⟩,
    ⟨275, [⟨0,288⟩, ⟨288,300⟩]⟩, ⟨272, [⟨0,296⟩]⟩,
    ⟨269, [⟨0,291⟩]⟩, ⟨266, [⟨0,286⟩]⟩,
    ⟨263, [⟨0,281⟩]⟩, ⟨259, [⟨0,276⟩]⟩,
    ⟨256, [⟨0,271⟩]⟩, ⟨252, [⟨0,266⟩]⟩,
    ⟨248, [⟨0,261⟩]⟩, ⟨244, [⟨0,255⟩]⟩,
    ⟨239, [⟨0,250⟩]⟩, ⟨235, [⟨0,245⟩]⟩,
    ⟨230, [⟨0,240⟩]⟩, ⟨225, [⟨0,234⟩]⟩,
    ⟨220, [⟨0,229⟩]⟩, ⟨214, [⟨0,223⟩]⟩,
    ⟨208, [⟨0,217⟩]⟩, ⟨202, [⟨0,211⟩]⟩,
    ⟨196, [⟨0,205⟩]⟩, ⟨190, [⟨0,199⟩, ⟨264,295⟩]⟩,
    ⟨183, [⟨0,193⟩, ⟨252,306⟩]⟩, ⟨176, [⟨0,186⟩, ⟨244,313⟩]⟩,
    ⟨169, [⟨0,179⟩, ⟨236,320⟩]⟩, ⟨162, [⟨0,172⟩, ⟨230,325⟩]⟩,
    ⟨154, [⟨0,164⟩, ⟨224,330⟩]⟩,
    ⟨145, [⟨0,156⟩, ⟨218,334⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_064 : Segment quarter 72 64 96 9336 :=
  Segment.checked 64 96 9336 [
    ⟨137, [⟨0,147⟩, ⟨212,339⟩]⟩, ⟨127, [⟨0,138⟩, ⟨206,343⟩]⟩,
    ⟨118, [⟨0,128⟩, ⟨201,346⟩]⟩, ⟨107, [⟨0,118⟩, ⟨196,350⟩]⟩,
    ⟨96, [⟨0,106⟩, ⟨190,353⟩]⟩, ⟨83, [⟨0,92⟩, ⟨185,356⟩]⟩,
    ⟨68, [⟨0,76⟩, ⟨180,359⟩]⟩, ⟨50, [⟨0,55⟩, ⟨175,362⟩]⟩,
    ⟨19, [⟨0,17⟩, ⟨170,365⟩]⟩, ⟨0, [⟨166,367⟩]⟩,
    ⟨0, [⟨161,370⟩]⟩, ⟨0, [⟨156,372⟩]⟩,
    ⟨0, [⟨151,374⟩]⟩, ⟨0, [⟨147,376⟩]⟩,
    ⟨0, [⟨142,378⟩]⟩, ⟨0, [⟨138,380⟩]⟩,
    ⟨0, [⟨133,382⟩]⟩, ⟨0, [⟨129,384⟩]⟩,
    ⟨0, [⟨124,385⟩]⟩, ⟨0, [⟨120,387⟩]⟩,
    ⟨0, [⟨116,388⟩]⟩, ⟨0, [⟨111,389⟩]⟩,
    ⟨0, [⟨107,391⟩]⟩, ⟨0, [⟨103,392⟩]⟩,
    ⟨0, [⟨99,393⟩]⟩, ⟨0, [⟨95,394⟩]⟩,
    ⟨0, [⟨91,395⟩]⟩, ⟨0, [⟨87,395⟩]⟩,
    ⟨0, [⟨83,396⟩]⟩, ⟨0, [⟨79,397⟩]⟩,
    ⟨0, [⟨75,397⟩]⟩,
    ⟨0, [⟨71,398⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_096 : Segment quarter 72 96 128 11786 :=
  Segment.checked 96 128 11786 [
    ⟨0, [⟨68,398⟩]⟩, ⟨0, [⟨64,398⟩]⟩,
    ⟨0, [⟨61,398⟩]⟩, ⟨0, [⟨57,398⟩]⟩,
    ⟨0, [⟨54,398⟩]⟩, ⟨0, [⟨50,398⟩]⟩,
    ⟨0, [⟨47,398⟩]⟩, ⟨0, [⟨44,397⟩]⟩,
    ⟨0, [⟨41,397⟩]⟩, ⟨0, [⟨38,396⟩]⟩,
    ⟨0, [⟨35,395⟩]⟩, ⟨0, [⟨32,395⟩]⟩,
    ⟨0, [⟨29,394⟩]⟩, ⟨0, [⟨26,393⟩]⟩,
    ⟨0, [⟨24,392⟩]⟩, ⟨0, [⟨21,391⟩]⟩,
    ⟨0, [⟨19,390⟩]⟩, ⟨0, [⟨17,388⟩]⟩,
    ⟨0, [⟨15,387⟩]⟩, ⟨0, [⟨13,385⟩]⟩,
    ⟨0, [⟨12,384⟩]⟩, ⟨0, [⟨10,382⟩]⟩,
    ⟨0, [⟨9,380⟩]⟩, ⟨0, [⟨9,378⟩]⟩,
    ⟨0, [⟨8,377⟩]⟩, ⟨0, [⟨8,375⟩]⟩,
    ⟨0, [⟨8,372⟩]⟩, ⟨22, [⟨8,370⟩]⟩,
    ⟨45, [⟨8,368⟩]⟩, ⟨60, [⟨8,365⟩]⟩,
    ⟨72, [⟨7,363⟩]⟩,
    ⟨83, [⟨6,360⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_128 : Segment quarter 72 128 160 14340 :=
  Segment.checked 128 160 14340 [
    ⟨92, [⟨5,357⟩]⟩, ⟨100, [⟨0,354⟩]⟩,
    ⟨107, [⟨0,351⟩]⟩, ⟨114, [⟨0,348⟩]⟩,
    ⟨120, [⟨0,345⟩]⟩, ⟨126, [⟨0,342⟩]⟩,
    ⟨131, [⟨0,339⟩]⟩, ⟨136, [⟨0,335⟩]⟩,
    ⟨141, [⟨0,332⟩]⟩, ⟨145, [⟨0,328⟩]⟩,
    ⟨149, [⟨0,324⟩]⟩, ⟨153, [⟨0,320⟩]⟩,
    ⟨156, [⟨0,316⟩]⟩, ⟨159, [⟨0,312⟩]⟩,
    ⟨162, [⟨0,308⟩]⟩, ⟨164, [⟨0,304⟩]⟩,
    ⟨166, [⟨0,299⟩]⟩, ⟨168, [⟨0,295⟩]⟩,
    ⟨170, [⟨0,290⟩]⟩, ⟨171, [⟨0,285⟩]⟩,
    ⟨172, [⟨0,280⟩]⟩, ⟨173, [⟨0,275⟩]⟩,
    ⟨173, [⟨0,270⟩]⟩, ⟨173, [⟨0,265⟩]⟩,
    ⟨173, [⟨0,259⟩]⟩, ⟨172, [⟨0,254⟩]⟩,
    ⟨171, [⟨0,248⟩]⟩, ⟨170, [⟨0,242⟩]⟩,
    ⟨168, [⟨0,236⟩]⟩, ⟨166, [⟨0,229⟩]⟩,
    ⟨163, [⟨0,223⟩]⟩,
    ⟨160, [⟨0,216⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_160 : Segment quarter 72 160 192 3832 :=
  Segment.checked 160 192 3832 [
    ⟨157, [⟨0,209⟩]⟩, ⟨154, [⟨0,202⟩]⟩,
    ⟨150, [⟨0,194⟩]⟩, ⟨145, [⟨0,186⟩]⟩,
    ⟨140, [⟨0,178⟩]⟩, ⟨135, [⟨0,169⟩]⟩,
    ⟨129, [⟨0,160⟩]⟩, ⟨122, [⟨0,150⟩]⟩,
    ⟨115, [⟨0,140⟩]⟩, ⟨107, [⟨0,128⟩]⟩,
    ⟨98, [⟨0,116⟩]⟩, ⟨87, [⟨0,102⟩]⟩,
    ⟨74, [⟨0,86⟩]⟩, ⟨58, [⟨0,67⟩]⟩,
    ⟨35, [⟨0,39⟩]⟩, ⟨0, []⟩,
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
theorem segment072_192 : Segment quarter 72 192 224 0 :=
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
theorem segment072_224 : Segment quarter 72 224 256 0 :=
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
theorem segment072_256 : Segment quarter 72 256 288 683 :=
  Segment.checked 256 288 683 [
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
    ⟨0, []⟩, ⟨19, []⟩,
    ⟨31, []⟩, ⟨39, []⟩,
    ⟨44, [⟨21,48⟩]⟩, ⟨47, [⟨19,60⟩]⟩,
    ⟨50, [⟨19,69⟩]⟩, ⟨50, [⟨19,76⟩]⟩,
    ⟨49, [⟨19,82⟩]⟩,
    ⟨47, [⟨19,88⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_288 : Segment quarter 72 288 320 2058 :=
  Segment.checked 288 320 2058 [
    ⟨43, [⟨19,93⟩]⟩, ⟨38, [⟨19,98⟩]⟩,
    ⟨31, [⟨19,102⟩]⟩, ⟨20, [⟨18,106⟩]⟩,
    ⟨0, [⟨18,110⟩]⟩, ⟨0, [⟨17,113⟩]⟩,
    ⟨0, [⟨17,116⟩]⟩, ⟨0, [⟨17,119⟩]⟩,
    ⟨0, [⟨17,121⟩]⟩, ⟨0, [⟨19,124⟩]⟩,
    ⟨0, [⟨20,125⟩]⟩, ⟨0, [⟨22,127⟩]⟩,
    ⟨0, [⟨25,128⟩]⟩, ⟨0, [⟨28,129⟩]⟩,
    ⟨0, [⟨32,130⟩]⟩, ⟨0, [⟨36,130⟩]⟩,
    ⟨0, [⟨41,130⟩]⟩, ⟨0, [⟨46,129⟩]⟩,
    ⟨0, [⟨52,127⟩]⟩, ⟨0, [⟨59,124⟩]⟩,
    ⟨0, [⟨68,120⟩]⟩, ⟨0, [⟨79,113⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_320 : Segment quarter 72 320 352 0 :=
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
theorem segment072_352 : Segment quarter 72 352 384 328 :=
  Segment.checked 352 384 328 [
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
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,64⟩]⟩,
    ⟨76, [⟨0,87⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_384 : Segment quarter 72 384 416 14202 :=
  Segment.checked 384 416 14202 [
    ⟨92, [⟨0,106⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨117, [⟨0,135⟩]⟩, ⟨127, [⟨0,148⟩]⟩,
    ⟨137, [⟨0,159⟩]⟩, ⟨146, [⟨0,170⟩]⟩,
    ⟨154, [⟨0,180⟩]⟩, ⟨161, [⟨0,190⟩]⟩,
    ⟨168, [⟨0,199⟩]⟩, ⟨175, [⟨0,208⟩]⟩,
    ⟨181, [⟨0,217⟩]⟩, ⟨187, [⟨0,225⟩]⟩,
    ⟨193, [⟨0,232⟩]⟩, ⟨198, [⟨0,240⟩]⟩,
    ⟨202, [⟨0,247⟩]⟩, ⟨207, [⟨0,255⟩]⟩,
    ⟨211, [⟨0,262⟩]⟩, ⟨215, [⟨0,268⟩]⟩,
    ⟨219, [⟨0,275⟩]⟩, ⟨222, [⟨0,281⟩]⟩,
    ⟨225, [⟨0,288⟩]⟩, ⟨228, [⟨0,294⟩]⟩,
    ⟨231, [⟨0,300⟩]⟩, ⟨233, [⟨0,306⟩]⟩,
    ⟨235, [⟨0,311⟩]⟩, ⟨237, [⟨0,317⟩]⟩,
    ⟨239, [⟨0,323⟩]⟩, ⟨240, [⟨0,328⟩]⟩,
    ⟨241, [⟨0,333⟩]⟩, ⟨242, [⟨0,338⟩]⟩,
    ⟨242, [⟨0,344⟩]⟩,
    ⟨243, [⟨0,349⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_416 : Segment quarter 72 416 448 19926 :=
  Segment.checked 416 448 19926 [
    ⟨243, [⟨0,353⟩]⟩, ⟨243, [⟨0,358⟩]⟩,
    ⟨242, [⟨0,363⟩]⟩, ⟨242, [⟨0,368⟩]⟩,
    ⟨241, [⟨0,372⟩]⟩, ⟨240, [⟨0,376⟩]⟩,
    ⟨238, [⟨0,381⟩]⟩, ⟨237, [⟨0,385⟩]⟩,
    ⟨235, [⟨0,389⟩]⟩, ⟨233, [⟨0,393⟩]⟩,
    ⟨231, [⟨0,397⟩]⟩, ⟨229, [⟨0,401⟩]⟩,
    ⟨226, [⟨0,405⟩]⟩, ⟨224, [⟨0,409⟩]⟩,
    ⟨221, [⟨0,412⟩]⟩, ⟨218, [⟨0,416⟩]⟩,
    ⟨214, [⟨0,420⟩]⟩, ⟨211, [⟨0,423⟩]⟩,
    ⟨207, [⟨0,426⟩]⟩, ⟨204, [⟨0,430⟩]⟩,
    ⟨200, [⟨0,433⟩]⟩, ⟨196, [⟨0,436⟩]⟩,
    ⟨191, [⟨0,439⟩]⟩, ⟨187, [⟨0,442⟩]⟩,
    ⟨182, [⟨0,445⟩]⟩, ⟨178, [⟨0,447⟩]⟩,
    ⟨173, [⟨0,450⟩]⟩, ⟨168, [⟨0,453⟩]⟩,
    ⟨162, [⟨0,455⟩]⟩, ⟨157, [⟨0,458⟩]⟩,
    ⟨151, [⟨0,460⟩]⟩,
    ⟨145, [⟨0,462⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_448 : Segment quarter 72 448 480 16319 :=
  Segment.checked 448 480 16319 [
    ⟨139, [⟨0,465⟩]⟩, ⟨133, [⟨0,467⟩]⟩,
    ⟨127, [⟨0,469⟩]⟩, ⟨120, [⟨0,471⟩]⟩,
    ⟨114, [⟨0,473⟩]⟩, ⟨107, [⟨0,475⟩]⟩,
    ⟨100, [⟨0,476⟩]⟩, ⟨92, [⟨0,478⟩]⟩,
    ⟨84, [⟨5,480⟩]⟩, ⟨76, [⟨9,481⟩]⟩,
    ⟨67, [⟨11,482⟩]⟩, ⟨58, [⟨12,484⟩]⟩,
    ⟨47, [⟨13,485⟩]⟩, ⟨35, [⟨13,486⟩]⟩,
    ⟨16, [⟨13,487⟩]⟩, ⟨0, [⟨14,488⟩]⟩,
    ⟨0, [⟨14,489⟩]⟩, ⟨0, [⟨14,490⟩]⟩,
    ⟨0, [⟨15,491⟩]⟩, ⟨0, [⟨16,492⟩]⟩,
    ⟨0, [⟨18,492⟩]⟩, ⟨0, [⟨19,493⟩]⟩,
    ⟨0, [⟨21,493⟩]⟩, ⟨0, [⟨23,494⟩]⟩,
    ⟨0, [⟨26,494⟩]⟩, ⟨0, [⟨29,494⟩]⟩,
    ⟨0, [⟨32,494⟩]⟩, ⟨0, [⟨35,494⟩]⟩,
    ⟨0, [⟨38,494⟩]⟩, ⟨0, [⟨42,494⟩]⟩,
    ⟨0, [⟨46,494⟩]⟩,
    ⟨0, [⟨50,493⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment072_480 : Segment quarter 72 480 512 18430 :=
  Segment.checked 480 512 18430 [
    ⟨0, [⟨54,493⟩]⟩, ⟨0, [⟨59,492⟩]⟩,
    ⟨0, [⟨64,492⟩]⟩, ⟨0, [⟨69,491⟩]⟩,
    ⟨27, [⟨75,490⟩]⟩, ⟨42, [⟨0,29⟩, ⟨80,490⟩]⟩,
    ⟨54, [⟨0,42⟩, ⟨86,489⟩]⟩, ⟨64, [⟨0,52⟩, ⟨91,488⟩]⟩,
    ⟨73, [⟨0,60⟩, ⟨96,487⟩]⟩, ⟨82, [⟨0,67⟩, ⟨101,486⟩]⟩,
    ⟨91, [⟨0,74⟩, ⟨106,485⟩]⟩, ⟨99, [⟨0,80⟩, ⟨110,483⟩]⟩,
    ⟨107, [⟨0,87⟩, ⟨113,482⟩]⟩, ⟨114, [⟨0,93⟩, ⟨115,481⟩]⟩,
    ⟨121, [⟨0,100⟩, ⟨115,479⟩]⟩, ⟨129, [⟨0,111⟩, ⟨113,120⟩, ⟨120,478⟩]⟩,
    ⟨136, [⟨0,96⟩, ⟨96,120⟩, ⟨120,144⟩, ⟨144,476⟩]⟩, ⟨143, [⟨0,120⟩, ⟨120,144⟩, ⟨144,475⟩]⟩,
    ⟨149, [⟨0,120⟩, ⟨120,144⟩, ⟨144,473⟩]⟩, ⟨156, [⟨0,96⟩, ⟨96,144⟩, ⟨144,471⟩]⟩,
    ⟨162, [⟨0,96⟩, ⟨96,144⟩, ⟨144,469⟩]⟩, ⟨168, [⟨0,144⟩, ⟨144,467⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,192⟩, ⟨192,465⟩]⟩, ⟨181, [⟨0,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩,
    ⟨186, [⟨0,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩, ⟨192, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩,
    ⟨198, [⟨0,96⟩, ⟨96,192⟩, ⟨192,457⟩]⟩, ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,454⟩]⟩,
    ⟨208, [⟨0,96⟩, ⟨96,192⟩, ⟨192,452⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,444⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row072 : Segment quarter 72 0 512 148438 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment072_000 segment072_032) (Segment.join segment072_064 segment072_096)) (Segment.join (Segment.join segment072_128 segment072_160) (Segment.join segment072_192 segment072_224))) (Segment.join (Segment.join (Segment.join segment072_256 segment072_288) (Segment.join segment072_320 segment072_352)) (Segment.join (Segment.join segment072_384 segment072_416) (Segment.join segment072_448 segment072_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_000 : Segment quarter 73 0 32 21177 :=
  Segment.checked 0 32 21177 [
    ⟨230, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,408⟩, ⟨408,425⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,384⟩, ⟨384,422⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,406⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,389⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,385⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,355⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,351⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,329⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_032 : Segment quarter 73 32 64 15945 :=
  Segment.checked 32 64 15945 [
    ⟨286, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,321⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,312⟩]⟩,
    ⟨278, [⟨0,300⟩, ⟨300,307⟩]⟩, ⟨276, [⟨0,288⟩, ⟨288,302⟩]⟩,
    ⟨273, [⟨0,297⟩]⟩, ⟨271, [⟨0,293⟩]⟩,
    ⟨268, [⟨0,288⟩]⟩, ⟨265, [⟨0,283⟩]⟩,
    ⟨261, [⟨0,278⟩]⟩, ⟨258, [⟨0,273⟩]⟩,
    ⟨254, [⟨0,268⟩]⟩, ⟨250, [⟨0,263⟩]⟩,
    ⟨246, [⟨0,258⟩]⟩, ⟨242, [⟨0,252⟩]⟩,
    ⟨237, [⟨0,247⟩]⟩, ⟨233, [⟨0,242⟩]⟩,
    ⟨228, [⟨0,237⟩]⟩, ⟨223, [⟨0,231⟩]⟩,
    ⟨217, [⟨0,226⟩]⟩, ⟨212, [⟨0,220⟩]⟩,
    ⟨206, [⟨0,214⟩]⟩, ⟨200, [⟨0,208⟩]⟩,
    ⟨194, [⟨0,202⟩, ⟨265,296⟩]⟩, ⟨187, [⟨0,196⟩, ⟨253,306⟩]⟩,
    ⟨180, [⟨0,190⟩, ⟨245,314⟩]⟩, ⟨173, [⟨0,183⟩, ⟨238,320⟩]⟩,
    ⟨166, [⟨0,176⟩, ⟨231,325⟩]⟩, ⟨158, [⟨0,168⟩, ⟨225,330⟩]⟩,
    ⟨150, [⟨0,161⟩, ⟨219,335⟩]⟩,
    ⟨142, [⟨0,152⟩, ⟨213,339⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_064 : Segment quarter 73 64 96 9391 :=
  Segment.checked 64 96 9391 [
    ⟨133, [⟨0,144⟩, ⟨208,343⟩]⟩, ⟨123, [⟨0,134⟩, ⟨202,347⟩]⟩,
    ⟨113, [⟨0,124⟩, ⟨197,350⟩]⟩, ⟨103, [⟨0,113⟩, ⟨192,353⟩]⟩,
    ⟨91, [⟨0,100⟩, ⟨187,357⟩]⟩, ⟨77, [⟨0,86⟩, ⟨182,360⟩]⟩,
    ⟨61, [⟨0,68⟩, ⟨177,362⟩]⟩, ⟨40, [⟨0,44⟩, ⟨172,365⟩]⟩,
    ⟨0, [⟨167,368⟩]⟩, ⟨0, [⟨162,370⟩]⟩,
    ⟨0, [⟨157,372⟩]⟩, ⟨0, [⟨153,375⟩]⟩,
    ⟨0, [⟨148,377⟩]⟩, ⟨0, [⟨144,379⟩]⟩,
    ⟨0, [⟨139,381⟩]⟩, ⟨0, [⟨135,383⟩]⟩,
    ⟨0, [⟨130,384⟩]⟩, ⟨0, [⟨126,386⟩]⟩,
    ⟨0, [⟨121,388⟩]⟩, ⟨0, [⟨117,389⟩]⟩,
    ⟨0, [⟨113,390⟩]⟩, ⟨0, [⟨108,392⟩]⟩,
    ⟨0, [⟨104,393⟩]⟩, ⟨0, [⟨100,394⟩]⟩,
    ⟨0, [⟨96,395⟩]⟩, ⟨0, [⟨92,396⟩]⟩,
    ⟨0, [⟨88,396⟩]⟩, ⟨0, [⟨84,397⟩]⟩,
    ⟨0, [⟨80,398⟩]⟩, ⟨0, [⟨76,398⟩]⟩,
    ⟨0, [⟨73,399⟩]⟩,
    ⟨0, [⟨69,399⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_096 : Segment quarter 73 96 128 11895 :=
  Segment.checked 96 128 11895 [
    ⟨0, [⟨65,399⟩]⟩, ⟨0, [⟨62,400⟩]⟩,
    ⟨0, [⟨58,400⟩]⟩, ⟨0, [⟨55,399⟩]⟩,
    ⟨0, [⟨51,399⟩]⟩, ⟨0, [⟨48,399⟩]⟩,
    ⟨0, [⟨45,399⟩]⟩, ⟨0, [⟨42,398⟩]⟩,
    ⟨0, [⟨39,398⟩]⟩, ⟨0, [⟨36,397⟩]⟩,
    ⟨0, [⟨33,396⟩]⟩, ⟨0, [⟨30,395⟩]⟩,
    ⟨0, [⟨27,395⟩]⟩, ⟨0, [⟨25,394⟩]⟩,
    ⟨0, [⟨22,392⟩]⟩, ⟨0, [⟨20,391⟩]⟩,
    ⟨0, [⟨18,390⟩]⟩, ⟨0, [⟨16,389⟩]⟩,
    ⟨0, [⟨14,387⟩]⟩, ⟨0, [⟨12,386⟩]⟩,
    ⟨0, [⟨11,384⟩]⟩, ⟨0, [⟨10,382⟩]⟩,
    ⟨0, [⟨9,381⟩]⟩, ⟨0, [⟨8,379⟩]⟩,
    ⟨0, [⟨8,377⟩]⟩, ⟨0, [⟨8,375⟩]⟩,
    ⟨0, [⟨8,372⟩]⟩, ⟨39, [⟨8,370⟩]⟩,
    ⟨56, [⟨8,368⟩]⟩, ⟨69, [⟨7,365⟩]⟩,
    ⟨79, [⟨7,362⟩]⟩,
    ⟨89, [⟨5,360⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_128 : Segment quarter 73 128 160 14364 :=
  Segment.checked 128 160 14364 [
    ⟨97, [⟨1,357⟩]⟩, ⟨105, [⟨0,354⟩]⟩,
    ⟨112, [⟨0,351⟩]⟩, ⟨118, [⟨0,348⟩]⟩,
    ⟨124, [⟨0,345⟩]⟩, ⟨130, [⟨0,341⟩]⟩,
    ⟨135, [⟨0,338⟩]⟩, ⟨139, [⟨0,334⟩]⟩,
    ⟨144, [⟨0,331⟩]⟩, ⟨148, [⟨0,327⟩]⟩,
    ⟨152, [⟨0,323⟩]⟩, ⟨155, [⟨0,319⟩]⟩,
    ⟨158, [⟨0,315⟩]⟩, ⟨161, [⟨0,311⟩]⟩,
    ⟨164, [⟨0,307⟩]⟩, ⟨166, [⟨0,303⟩]⟩,
    ⟨168, [⟨0,298⟩]⟩, ⟨170, [⟨0,293⟩]⟩,
    ⟨171, [⟨0,289⟩]⟩, ⟨172, [⟨0,284⟩]⟩,
    ⟨173, [⟨0,279⟩]⟩, ⟨174, [⟨0,274⟩]⟩,
    ⟨174, [⟨0,268⟩]⟩, ⟨174, [⟨0,263⟩]⟩,
    ⟨173, [⟨0,257⟩]⟩, ⟨172, [⟨0,252⟩]⟩,
    ⟨171, [⟨0,246⟩]⟩, ⟨169, [⟨0,240⟩]⟩,
    ⟨167, [⟨0,234⟩]⟩, ⟨165, [⟨0,227⟩]⟩,
    ⟨163, [⟨0,220⟩]⟩,
    ⟨160, [⟨0,213⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_160 : Segment quarter 73 160 192 3693 :=
  Segment.checked 160 192 3693 [
    ⟨156, [⟨0,206⟩]⟩, ⟨152, [⟨0,199⟩]⟩,
    ⟨148, [⟨0,191⟩]⟩, ⟨144, [⟨0,183⟩]⟩,
    ⟨139, [⟨0,175⟩]⟩, ⟨133, [⟨0,166⟩]⟩,
    ⟨127, [⟨0,156⟩]⟩, ⟨120, [⟨0,146⟩]⟩,
    ⟨112, [⟨0,135⟩]⟩, ⟨103, [⟨0,124⟩]⟩,
    ⟨94, [⟨0,111⟩]⟩, ⟨82, [⟨0,96⟩]⟩,
    ⟨68, [⟨0,79⟩]⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨20, [⟨0,19⟩]⟩, ⟨0, []⟩,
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
theorem segment073_192 : Segment quarter 73 192 224 0 :=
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
theorem segment073_224 : Segment quarter 73 224 256 0 :=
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
theorem segment073_256 : Segment quarter 73 256 288 697 :=
  Segment.checked 256 288 697 [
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
    ⟨0, []⟩, ⟨25, []⟩,
    ⟨34, []⟩, ⟨40, []⟩,
    ⟨45, [⟨21,52⟩]⟩, ⟨48, [⟨20,63⟩]⟩,
    ⟨49, [⟨20,71⟩]⟩, ⟨49, [⟨20,78⟩]⟩,
    ⟨47, [⟨20,84⟩]⟩,
    ⟨44, [⟨20,89⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_288 : Segment quarter 73 288 320 1904 :=
  Segment.checked 288 320 1904 [
    ⟨40, [⟨19,94⟩]⟩, ⟨34, [⟨19,99⟩]⟩,
    ⟨24, [⟨19,103⟩]⟩, ⟨0, [⟨18,107⟩]⟩,
    ⟨0, [⟨18,110⟩]⟩, ⟨0, [⟨17,113⟩]⟩,
    ⟨0, [⟨17,116⟩]⟩, ⟨0, [⟨17,119⟩]⟩,
    ⟨0, [⟨18,121⟩]⟩, ⟨0, [⟨20,123⟩]⟩,
    ⟨0, [⟨22,124⟩]⟩, ⟨0, [⟨24,126⟩]⟩,
    ⟨0, [⟨28,127⟩]⟩, ⟨0, [⟨31,127⟩]⟩,
    ⟨0, [⟨35,128⟩]⟩, ⟨0, [⟨40,127⟩]⟩,
    ⟨0, [⟨45,126⟩]⟩, ⟨0, [⟨51,125⟩]⟩,
    ⟨0, [⟨58,122⟩]⟩, ⟨0, [⟨66,118⟩]⟩,
    ⟨0, [⟨78,111⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_320 : Segment quarter 73 320 352 0 :=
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
theorem segment073_352 : Segment quarter 73 352 384 400 :=
  Segment.checked 352 384 400 [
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
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨65, [⟨0,74⟩]⟩,
    ⟨83, [⟨0,95⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_384 : Segment quarter 73 384 416 14351 :=
  Segment.checked 384 416 14351 [
    ⟨97, [⟨0,112⟩]⟩, ⟨110, [⟨0,127⟩]⟩,
    ⟨121, [⟨0,140⟩]⟩, ⟨131, [⟨0,152⟩]⟩,
    ⟨140, [⟨0,164⟩]⟩, ⟨149, [⟨0,174⟩]⟩,
    ⟨157, [⟨0,184⟩]⟩, ⟨164, [⟨0,194⟩]⟩,
    ⟨171, [⟨0,203⟩]⟩, ⟨177, [⟨0,211⟩]⟩,
    ⟨183, [⟨0,220⟩]⟩, ⟨189, [⟨0,228⟩]⟩,
    ⟨194, [⟨0,236⟩]⟩, ⟨199, [⟨0,243⟩]⟩,
    ⟨204, [⟨0,250⟩]⟩, ⟨208, [⟨0,257⟩]⟩,
    ⟨213, [⟨0,264⟩]⟩, ⟨216, [⟨0,271⟩]⟩,
    ⟨220, [⟨0,278⟩]⟩, ⟨223, [⟨0,284⟩]⟩,
    ⟨226, [⟨0,290⟩]⟩, ⟨229, [⟨0,296⟩]⟩,
    ⟨231, [⟨0,302⟩]⟩, ⟨234, [⟨0,308⟩]⟩,
    ⟨235, [⟨0,314⟩]⟩, ⟨237, [⟨0,319⟩]⟩,
    ⟨239, [⟨0,325⟩]⟩, ⟨240, [⟨0,330⟩]⟩,
    ⟨241, [⟨0,335⟩]⟩, ⟨242, [⟨0,340⟩]⟩,
    ⟨242, [⟨0,346⟩]⟩,
    ⟨242, [⟨0,350⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_416 : Segment quarter 73 416 448 19899 :=
  Segment.checked 416 448 19899 [
    ⟨242, [⟨0,355⟩]⟩, ⟨242, [⟨0,360⟩]⟩,
    ⟨241, [⟨0,365⟩]⟩, ⟨241, [⟨0,369⟩]⟩,
    ⟨240, [⟨0,374⟩]⟩, ⟨238, [⟨0,378⟩]⟩,
    ⟨237, [⟨0,382⟩]⟩, ⟨235, [⟨0,387⟩]⟩,
    ⟨234, [⟨0,391⟩]⟩, ⟨232, [⟨0,395⟩]⟩,
    ⟨229, [⟨0,399⟩]⟩, ⟨227, [⟨0,403⟩]⟩,
    ⟨224, [⟨0,406⟩]⟩, ⟨222, [⟨0,410⟩]⟩,
    ⟨219, [⟨0,414⟩]⟩, ⟨216, [⟨0,417⟩]⟩,
    ⟨212, [⟨0,421⟩]⟩, ⟨209, [⟨0,424⟩]⟩,
    ⟨205, [⟨0,427⟩]⟩, ⟨201, [⟨0,431⟩]⟩,
    ⟨197, [⟨0,434⟩]⟩, ⟨193, [⟨0,437⟩]⟩,
    ⟨189, [⟨0,440⟩]⟩, ⟨184, [⟨0,443⟩]⟩,
    ⟨179, [⟨0,446⟩]⟩, ⟨175, [⟨0,448⟩]⟩,
    ⟨170, [⟨0,451⟩]⟩, ⟨164, [⟨0,454⟩]⟩,
    ⟨159, [⟨0,456⟩]⟩, ⟨153, [⟨0,459⟩]⟩,
    ⟨148, [⟨0,461⟩]⟩,
    ⟨142, [⟨0,463⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_448 : Segment quarter 73 448 480 16194 :=
  Segment.checked 448 480 16194 [
    ⟨136, [⟨0,465⟩]⟩, ⟨129, [⟨0,467⟩]⟩,
    ⟨123, [⟨0,469⟩]⟩, ⟨116, [⟨0,471⟩]⟩,
    ⟨109, [⟨0,473⟩]⟩, ⟨102, [⟨0,475⟩]⟩,
    ⟨95, [⟨0,477⟩]⟩, ⟨87, [⟨2,478⟩]⟩,
    ⟨79, [⟨8,480⟩]⟩, ⟨71, [⟨10,481⟩]⟩,
    ⟨61, [⟨12,483⟩]⟩, ⟨51, [⟨12,484⟩]⟩,
    ⟨39, [⟨13,485⟩]⟩, ⟨24, [⟨13,486⟩]⟩,
    ⟨0, [⟨13,487⟩]⟩, ⟨0, [⟨14,488⟩]⟩,
    ⟨0, [⟨14,489⟩]⟩, ⟨0, [⟨15,490⟩]⟩,
    ⟨0, [⟨16,491⟩]⟩, ⟨0, [⟨17,491⟩]⟩,
    ⟨0, [⟨18,492⟩]⟩, ⟨0, [⟨20,493⟩]⟩,
    ⟨0, [⟨22,493⟩]⟩, ⟨0, [⟨25,493⟩]⟩,
    ⟨0, [⟨28,493⟩]⟩, ⟨0, [⟨30,494⟩]⟩,
    ⟨0, [⟨34,494⟩]⟩, ⟨0, [⟨37,494⟩]⟩,
    ⟨0, [⟨40,494⟩]⟩, ⟨0, [⟨44,493⟩]⟩,
    ⟨0, [⟨48,493⟩]⟩,
    ⟨0, [⟨52,493⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment073_480 : Segment quarter 73 480 512 18518 :=
  Segment.checked 480 512 18518 [
    ⟨0, [⟨57,492⟩]⟩, ⟨0, [⟨62,492⟩]⟩,
    ⟨0, [⟨67,491⟩]⟩, ⟨12, [⟨72,490⟩]⟩,
    ⟨34, [⟨0,17⟩, ⟨77,490⟩]⟩, ⟨47, [⟨0,36⟩, ⟨83,489⟩]⟩,
    ⟨58, [⟨0,47⟩, ⟨88,488⟩]⟩, ⟨68, [⟨0,56⟩, ⟨94,487⟩]⟩,
    ⟨77, [⟨0,64⟩, ⟨99,486⟩]⟩, ⟨86, [⟨0,71⟩, ⟨104,485⟩]⟩,
    ⟨94, [⟨0,77⟩, ⟨108,484⟩]⟩, ⟨102, [⟨0,83⟩, ⟨112,482⟩]⟩,
    ⟨110, [⟨0,90⟩, ⟨115,481⟩]⟩, ⟨118, [⟨0,97⟩, ⟨117,480⟩]⟩,
    ⟨125, [⟨0,104⟩, ⟨117,192⟩, ⟨192,478⟩]⟩, ⟨132, [⟨0,114⟩, ⟨114,120⟩, ⟨120,144⟩, ⟨144,476⟩]⟩,
    ⟨139, [⟨0,120⟩, ⟨120,144⟩, ⟨144,475⟩]⟩, ⟨146, [⟨0,120⟩, ⟨120,144⟩, ⟨144,473⟩]⟩,
    ⟨152, [⟨0,120⟩, ⟨120,144⟩, ⟨144,471⟩]⟩, ⟨159, [⟨0,96⟩, ⟨96,144⟩, ⟨144,470⟩]⟩,
    ⟨165, [⟨0,96⟩, ⟨96,144⟩, ⟨144,468⟩]⟩, ⟨171, [⟨0,144⟩, ⟨144,192⟩, ⟨192,466⟩]⟩,
    ⟨177, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩, ⟨183, [⟨0,144⟩, ⟨144,192⟩, ⟨192,462⟩]⟩,
    ⟨189, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩, ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,457⟩]⟩,
    ⟨200, [⟨0,96⟩, ⟨96,192⟩, ⟨192,455⟩]⟩, ⟨206, [⟨0,96⟩, ⟨96,192⟩, ⟨192,453⟩]⟩,
    ⟨211, [⟨0,96⟩, ⟨96,192⟩, ⟨192,450⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,442⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row073 : Segment quarter 73 0 512 148428 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment073_000 segment073_032) (Segment.join segment073_064 segment073_096)) (Segment.join (Segment.join segment073_128 segment073_160) (Segment.join segment073_192 segment073_224))) (Segment.join (Segment.join (Segment.join segment073_256 segment073_288) (Segment.join segment073_320 segment073_352)) (Segment.join (Segment.join segment073_384 segment073_416) (Segment.join segment073_448 segment073_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_000 : Segment quarter 74 0 32 21131 :=
  Segment.checked 0 32 21131 [
    ⟨232, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,420⟩, ⟨420,426⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,384⟩, ⟨384,423⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,288⟩, ⟨288,411⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,397⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,390⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,379⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,364⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,360⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,356⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,348⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,335⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,331⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,327⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_032 : Segment quarter 74 32 64 15914 :=
  Segment.checked 32 64 15914 [
    ⟨285, [⟨0,288⟩, ⟨288,322⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,318⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,313⟩]⟩, ⟨280, [⟨0,300⟩, ⟨300,309⟩]⟩,
    ⟨277, [⟨0,300⟩, ⟨300,304⟩]⟩, ⟨275, [⟨0,298⟩, ⟨298,299⟩]⟩,
    ⟨272, [⟨0,295⟩]⟩, ⟨270, [⟨0,290⟩]⟩,
    ⟨267, [⟨0,285⟩]⟩, ⟨263, [⟨0,280⟩]⟩,
    ⟨260, [⟨0,275⟩]⟩, ⟨256, [⟨0,270⟩]⟩,
    ⟨253, [⟨0,265⟩]⟩, ⟨249, [⟨0,260⟩]⟩,
    ⟨244, [⟨0,255⟩]⟩, ⟨240, [⟨0,250⟩]⟩,
    ⟨235, [⟨0,244⟩]⟩, ⟨231, [⟨0,239⟩]⟩,
    ⟨226, [⟨0,234⟩]⟩, ⟨220, [⟨0,228⟩]⟩,
    ⟨215, [⟨0,223⟩]⟩, ⟨209, [⟨0,217⟩]⟩,
    ⟨203, [⟨0,211⟩]⟩, ⟨197, [⟨0,205⟩, ⟨266,296⟩]⟩,
    ⟨191, [⟨0,199⟩, ⟨255,307⟩]⟩, ⟨184, [⟨0,193⟩, ⟨246,314⟩]⟩,
    ⟨177, [⟨0,186⟩, ⟨239,320⟩]⟩, ⟨170, [⟨0,180⟩, ⟨232,326⟩]⟩,
    ⟨163, [⟨0,172⟩, ⟨226,331⟩]⟩, ⟨155, [⟨0,165⟩, ⟨220,335⟩]⟩,
    ⟨147, [⟨0,157⟩, ⟨214,339⟩]⟩,
    ⟨138, [⟨0,149⟩, ⟨209,343⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_064 : Segment quarter 74 64 96 9467 :=
  Segment.checked 64 96 9467 [
    ⟨129, [⟨0,140⟩, ⟨204,347⟩]⟩, ⟨119, [⟨0,130⟩, ⟨198,351⟩]⟩,
    ⟨109, [⟨0,119⟩, ⟨193,354⟩]⟩, ⟨98, [⟨0,108⟩, ⟨188,357⟩]⟩,
    ⟨85, [⟨0,94⟩, ⟨183,360⟩]⟩, ⟨71, [⟨0,79⟩, ⟨178,363⟩]⟩,
    ⟨54, [⟨0,59⟩, ⟨173,366⟩]⟩, ⟨28, [⟨0,28⟩, ⟨168,368⟩]⟩,
    ⟨0, [⟨164,371⟩]⟩, ⟨0, [⟨159,373⟩]⟩,
    ⟨0, [⟨154,375⟩]⟩, ⟨0, [⟨150,377⟩]⟩,
    ⟨0, [⟨145,380⟩]⟩, ⟨0, [⟨140,381⟩]⟩,
    ⟨0, [⟨136,383⟩]⟩, ⟨0, [⟨131,385⟩]⟩,
    ⟨0, [⟨127,387⟩]⟩, ⟨0, [⟨123,388⟩]⟩,
    ⟨0, [⟨118,390⟩]⟩, ⟨0, [⟨114,391⟩]⟩,
    ⟨0, [⟨110,392⟩]⟩, ⟨0, [⟨106,394⟩]⟩,
    ⟨0, [⟨101,395⟩]⟩, ⟨0, [⟨97,396⟩]⟩,
    ⟨0, [⟨93,397⟩]⟩, ⟨0, [⟨89,397⟩]⟩,
    ⟨0, [⟨85,398⟩]⟩, ⟨0, [⟨82,399⟩]⟩,
    ⟨0, [⟨78,399⟩]⟩, ⟨0, [⟨74,400⟩]⟩,
    ⟨0, [⟨70,400⟩]⟩,
    ⟨0, [⟨67,401⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_096 : Segment quarter 74 96 128 12026 :=
  Segment.checked 96 128 12026 [
    ⟨0, [⟨63,401⟩]⟩, ⟨0, [⟨59,401⟩]⟩,
    ⟨0, [⟨56,401⟩]⟩, ⟨0, [⟨53,401⟩]⟩,
    ⟨0, [⟨49,400⟩]⟩, ⟨0, [⟨46,400⟩]⟩,
    ⟨0, [⟨43,400⟩]⟩, ⟨0, [⟨40,399⟩]⟩,
    ⟨0, [⟨37,399⟩]⟩, ⟨0, [⟨34,398⟩]⟩,
    ⟨0, [⟨31,397⟩]⟩, ⟨0, [⟨28,396⟩]⟩,
    ⟨0, [⟨26,395⟩]⟩, ⟨0, [⟨23,394⟩]⟩,
    ⟨0, [⟨21,393⟩]⟩, ⟨0, [⟨18,392⟩]⟩,
    ⟨0, [⟨16,390⟩]⟩, ⟨0, [⟨14,389⟩]⟩,
    ⟨0, [⟨13,388⟩]⟩, ⟨0, [⟨11,386⟩]⟩,
    ⟨0, [⟨10,384⟩]⟩, ⟨0, [⟨9,383⟩]⟩,
    ⟨0, [⟨8,381⟩]⟩, ⟨0, [⟨8,379⟩]⟩,
    ⟨0, [⟨8,377⟩]⟩, ⟨0, [⟨8,374⟩]⟩,
    ⟨32, [⟨8,372⟩]⟩, ⟨51, [⟨8,370⟩]⟩,
    ⟨65, [⟨7,367⟩]⟩, ⟨76, [⟨7,365⟩]⟩,
    ⟨86, [⟨6,362⟩]⟩,
    ⟨94, [⟨3,359⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_128 : Segment quarter 74 128 160 14379 :=
  Segment.checked 128 160 14379 [
    ⟨102, [⟨0,356⟩]⟩, ⟨110, [⟨0,353⟩]⟩,
    ⟨116, [⟨0,350⟩]⟩, ⟨122, [⟨0,347⟩]⟩,
    ⟨128, [⟨0,344⟩]⟩, ⟨133, [⟨0,341⟩]⟩,
    ⟨138, [⟨0,337⟩]⟩, ⟨143, [⟨0,334⟩]⟩,
    ⟨147, [⟨0,330⟩]⟩, ⟨151, [⟨0,326⟩]⟩,
    ⟨154, [⟨0,322⟩]⟩, ⟨158, [⟨0,318⟩]⟩,
    ⟨161, [⟨0,314⟩]⟩, ⟨163, [⟨0,310⟩]⟩,
    ⟨166, [⟨0,306⟩]⟩, ⟨168, [⟨0,301⟩]⟩,
    ⟨170, [⟨0,297⟩]⟩, ⟨171, [⟨0,292⟩]⟩,
    ⟨172, [⟨0,287⟩]⟩, ⟨173, [⟨0,282⟩]⟩,
    ⟨174, [⟨0,277⟩]⟩, ⟨175, [⟨0,272⟩]⟩,
    ⟨175, [⟨0,267⟩]⟩, ⟨174, [⟨0,261⟩]⟩,
    ⟨173, [⟨0,256⟩]⟩, ⟨172, [⟨0,250⟩]⟩,
    ⟨171, [⟨0,244⟩]⟩, ⟨169, [⟨0,238⟩]⟩,
    ⟨167, [⟨0,231⟩]⟩, ⟨165, [⟨0,225⟩]⟩,
    ⟨162, [⟨0,218⟩]⟩,
    ⟨159, [⟨0,211⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_160 : Segment quarter 74 160 192 3542 :=
  Segment.checked 160 192 3542 [
    ⟨155, [⟨0,204⟩]⟩, ⟨151, [⟨0,196⟩]⟩,
    ⟨147, [⟨0,188⟩]⟩, ⟨142, [⟨0,180⟩]⟩,
    ⟨137, [⟨0,171⟩]⟩, ⟨131, [⟨0,162⟩]⟩,
    ⟨124, [⟨0,153⟩]⟩, ⟨117, [⟨0,142⟩]⟩,
    ⟨109, [⟨0,131⟩]⟩, ⟨100, [⟨0,119⟩]⟩,
    ⟨89, [⟨0,106⟩]⟩, ⟨77, [⟨0,90⟩]⟩,
    ⟨62, [⟨0,72⟩]⟩, ⟨41, [⟨0,46⟩]⟩,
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
theorem segment074_192 : Segment quarter 74 192 224 0 :=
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
theorem segment074_224 : Segment quarter 74 224 256 0 :=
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
theorem segment074_256 : Segment quarter 74 256 288 736 :=
  Segment.checked 256 288 736 [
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
    ⟨15, []⟩, ⟨29, []⟩,
    ⟨37, []⟩, ⟨42, [⟨28,41⟩]⟩,
    ⟨46, [⟨22,56⟩]⟩, ⟨48, [⟨21,65⟩]⟩,
    ⟨48, [⟨20,73⟩]⟩, ⟨47, [⟨20,79⟩]⟩,
    ⟨45, [⟨20,85⟩]⟩,
    ⟨41, [⟨20,90⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_288 : Segment quarter 74 288 320 1758 :=
  Segment.checked 288 320 1758 [
    ⟨35, [⟨20,95⟩]⟩, ⟨28, [⟨19,99⟩]⟩,
    ⟨13, [⟨19,103⟩]⟩, ⟨0, [⟨18,107⟩]⟩,
    ⟨0, [⟨18,110⟩]⟩, ⟨0, [⟨17,113⟩]⟩,
    ⟨0, [⟨18,116⟩]⟩, ⟨0, [⟨18,118⟩]⟩,
    ⟨0, [⟨20,120⟩]⟩, ⟨0, [⟨21,122⟩]⟩,
    ⟨0, [⟨24,123⟩]⟩, ⟨0, [⟨27,124⟩]⟩,
    ⟨0, [⟨30,125⟩]⟩, ⟨0, [⟨34,125⟩]⟩,
    ⟨0, [⟨39,125⟩]⟩, ⟨0, [⟨44,124⟩]⟩,
    ⟨0, [⟨50,122⟩]⟩, ⟨0, [⟨57,120⟩]⟩,
    ⟨0, [⟨65,116⟩]⟩, ⟨0, [⟨76,109⟩]⟩,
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
theorem segment074_320 : Segment quarter 74 320 352 0 :=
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
theorem segment074_352 : Segment quarter 74 352 384 455 :=
  Segment.checked 352 384 455 [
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
    ⟨0, []⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩,
    ⟨89, [⟨0,102⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_384 : Segment quarter 74 384 416 14503 :=
  Segment.checked 384 416 14503 [
    ⟨102, [⟨0,118⟩]⟩, ⟨114, [⟨0,132⟩]⟩,
    ⟨125, [⟨0,145⟩]⟩, ⟨135, [⟨0,157⟩]⟩,
    ⟨144, [⟨0,168⟩]⟩, ⟨152, [⟨0,178⟩]⟩,
    ⟨160, [⟨0,188⟩]⟩, ⟨167, [⟨0,197⟩]⟩,
    ⟨173, [⟨0,206⟩]⟩, ⟨180, [⟨0,215⟩]⟩,
    ⟨186, [⟨0,223⟩]⟩, ⟨191, [⟨0,231⟩]⟩,
    ⟨196, [⟨0,239⟩]⟩, ⟨201, [⟨0,246⟩]⟩,
    ⟨206, [⟨0,253⟩]⟩, ⟨210, [⟨0,260⟩]⟩,
    ⟨214, [⟨0,267⟩]⟩, ⟨218, [⟨0,274⟩]⟩,
    ⟨221, [⟨0,280⟩]⟩, ⟨224, [⟨0,286⟩]⟩,
    ⟨227, [⟨0,293⟩]⟩, ⟨230, [⟨0,299⟩]⟩,
    ⟨232, [⟨0,304⟩]⟩, ⟨234, [⟨0,310⟩]⟩,
    ⟨236, [⟨0,316⟩]⟩, ⟨237, [⟨0,321⟩]⟩,
    ⟨239, [⟨0,327⟩]⟩, ⟨240, [⟨0,332⟩]⟩,
    ⟨241, [⟨0,337⟩]⟩, ⟨241, [⟨0,342⟩]⟩,
    ⟨242, [⟨0,347⟩]⟩,
    ⟨242, [⟨0,352⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_416 : Segment quarter 74 416 448 19870 :=
  Segment.checked 416 448 19870 [
    ⟨242, [⟨0,357⟩]⟩, ⟨241, [⟨0,362⟩]⟩,
    ⟨241, [⟨0,367⟩]⟩, ⟨240, [⟨0,371⟩]⟩,
    ⟨239, [⟨0,375⟩]⟩, ⟨237, [⟨0,380⟩]⟩,
    ⟨236, [⟨0,384⟩]⟩, ⟨234, [⟨0,388⟩]⟩,
    ⟨232, [⟨0,392⟩]⟩, ⟨230, [⟨0,396⟩]⟩,
    ⟨228, [⟨0,400⟩]⟩, ⟨225, [⟨0,404⟩]⟩,
    ⟨223, [⟨0,408⟩]⟩, ⟨220, [⟨0,412⟩]⟩,
    ⟨217, [⟨0,415⟩]⟩, ⟨213, [⟨0,419⟩]⟩,
    ⟨210, [⟨0,422⟩]⟩, ⟨206, [⟨0,425⟩]⟩,
    ⟨203, [⟨0,429⟩]⟩, ⟨199, [⟨0,432⟩]⟩,
    ⟨195, [⟨0,435⟩]⟩, ⟨190, [⟨0,438⟩]⟩,
    ⟨186, [⟨0,441⟩]⟩, ⟨181, [⟨0,444⟩]⟩,
    ⟨176, [⟨0,447⟩]⟩, ⟨171, [⟨0,449⟩]⟩,
    ⟨166, [⟨0,452⟩]⟩, ⟨161, [⟨0,454⟩]⟩,
    ⟨156, [⟨0,457⟩]⟩, ⟨150, [⟨0,459⟩]⟩,
    ⟨144, [⟨0,462⟩]⟩,
    ⟨138, [⟨0,464⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_448 : Segment quarter 74 448 480 16075 :=
  Segment.checked 448 480 16075 [
    ⟨132, [⟨0,466⟩]⟩, ⟨126, [⟨0,468⟩]⟩,
    ⟨119, [⟨0,470⟩]⟩, ⟨112, [⟨0,472⟩]⟩,
    ⟨105, [⟨0,474⟩]⟩, ⟨98, [⟨0,475⟩]⟩,
    ⟨90, [⟨0,477⟩]⟩, ⟨82, [⟨7,479⟩]⟩,
    ⟨74, [⟨10,480⟩]⟩, ⟨65, [⟨11,482⟩]⟩,
    ⟨55, [⟨12,483⟩]⟩, ⟨44, [⟨13,484⟩]⟩,
    ⟨30, [⟨13,485⟩]⟩, ⟨0, [⟨13,486⟩]⟩,
    ⟨0, [⟨13,488⟩]⟩, ⟨0, [⟨14,488⟩]⟩,
    ⟨0, [⟨14,489⟩]⟩, ⟨0, [⟨15,490⟩]⟩,
    ⟨0, [⟨16,491⟩]⟩, ⟨0, [⟨18,491⟩]⟩,
    ⟨0, [⟨19,492⟩]⟩, ⟨0, [⟨21,492⟩]⟩,
    ⟨0, [⟨24,493⟩]⟩, ⟨0, [⟨26,493⟩]⟩,
    ⟨0, [⟨29,493⟩]⟩, ⟨0, [⟨32,493⟩]⟩,
    ⟨0, [⟨35,493⟩]⟩, ⟨0, [⟨39,493⟩]⟩,
    ⟨0, [⟨42,493⟩]⟩, ⟨0, [⟨46,493⟩]⟩,
    ⟨0, [⟨50,492⟩]⟩,
    ⟨0, [⟨55,492⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment074_480 : Segment quarter 74 480 512 18595 :=
  Segment.checked 480 512 18595 [
    ⟨0, [⟨59,491⟩]⟩, ⟨0, [⟨64,491⟩]⟩,
    ⟨0, [⟨69,490⟩]⟩, ⟨23, [⟨75,490⟩]⟩,
    ⟨40, [⟨0,27⟩, ⟨80,489⟩]⟩, ⟨52, [⟨0,41⟩, ⟨86,488⟩]⟩,
    ⟨63, [⟨0,52⟩, ⟨91,487⟩]⟩, ⟨72, [⟨0,60⟩, ⟨96,486⟩]⟩,
    ⟨81, [⟨0,67⟩, ⟨101,485⟩]⟩, ⟨90, [⟨0,74⟩, ⟨106,484⟩]⟩,
    ⟨98, [⟨0,80⟩, ⟨110,482⟩]⟩, ⟨106, [⟨0,87⟩, ⟨114,481⟩]⟩,
    ⟨114, [⟨0,93⟩, ⟨117,480⟩]⟩, ⟨121, [⟨0,100⟩, ⟨117,478⟩]⟩,
    ⟨128, [⟨0,108⟩, ⟨117,120⟩, ⟨120,477⟩]⟩, ⟨135, [⟨0,108⟩, ⟨108,120⟩, ⟨120,144⟩, ⟨144,475⟩]⟩,
    ⟨142, [⟨0,120⟩, ⟨120,144⟩, ⟨144,474⟩]⟩, ⟨149, [⟨0,120⟩, ⟨120,144⟩, ⟨144,472⟩]⟩,
    ⟨155, [⟨0,120⟩, ⟨120,144⟩, ⟨144,470⟩]⟩, ⟨162, [⟨0,96⟩, ⟨96,144⟩, ⟨144,468⟩]⟩,
    ⟨168, [⟨0,144⟩, ⟨144,432⟩, ⟨432,466⟩]⟩, ⟨174, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩,
    ⟨180, [⟨0,144⟩, ⟨144,192⟩, ⟨192,462⟩]⟩, ⟨186, [⟨0,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩,
    ⟨192, [⟨0,144⟩, ⟨144,192⟩, ⟨192,458⟩]⟩, ⟨198, [⟨0,96⟩, ⟨96,192⟩, ⟨192,456⟩]⟩,
    ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,453⟩]⟩, ⟨208, [⟨0,96⟩, ⟨96,192⟩, ⟨192,451⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,441⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row074 : Segment quarter 74 0 512 148451 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment074_000 segment074_032) (Segment.join segment074_064 segment074_096)) (Segment.join (Segment.join segment074_128 segment074_160) (Segment.join segment074_192 segment074_224))) (Segment.join (Segment.join (Segment.join segment074_256 segment074_288) (Segment.join segment074_320 segment074_352)) (Segment.join (Segment.join segment074_384 segment074_416) (Segment.join segment074_448 segment074_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_000 : Segment quarter 75 0 32 21092 :=
  Segment.checked 0 32 21092 [
    ⟨235, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,384⟩, ⟨384,424⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,421⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,418⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,415⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,412⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,388⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,384⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,377⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,373⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,369⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,337⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,333⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,329⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,324⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_032 : Segment quarter 75 32 64 15884 :=
  Segment.checked 32 64 15884 [
    ⟨285, [⟨0,288⟩, ⟨288,320⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,315⟩]⟩,
    ⟨281, [⟨0,300⟩, ⟨300,311⟩]⟩, ⟨279, [⟨0,300⟩, ⟨300,306⟩]⟩,
    ⟨276, [⟨0,288⟩, ⟨288,301⟩]⟩, ⟨274, [⟨0,297⟩]⟩,
    ⟨271, [⟨0,292⟩]⟩, ⟨268, [⟨0,287⟩]⟩,
    ⟨265, [⟨0,282⟩]⟩, ⟨262, [⟨0,277⟩]⟩,
    ⟨258, [⟨0,272⟩]⟩, ⟨255, [⟨0,267⟩]⟩,
    ⟨251, [⟨0,262⟩]⟩, ⟨247, [⟨0,257⟩]⟩,
    ⟨242, [⟨0,252⟩]⟩, ⟨238, [⟨0,247⟩]⟩,
    ⟨233, [⟨0,241⟩]⟩, ⟨228, [⟨0,236⟩]⟩,
    ⟨223, [⟨0,231⟩]⟩, ⟨218, [⟨0,225⟩]⟩,
    ⟨212, [⟨0,220⟩]⟩, ⟨207, [⟨0,214⟩]⟩,
    ⟨201, [⟨0,208⟩, ⟨267,296⟩]⟩, ⟨194, [⟨0,202⟩, ⟨256,307⟩]⟩,
    ⟨188, [⟨0,196⟩, ⟨247,315⟩]⟩, ⟨181, [⟨0,190⟩, ⟨240,321⟩]⟩,
    ⟨174, [⟨0,183⟩, ⟨233,326⟩]⟩, ⟨167, [⟨0,176⟩, ⟨227,331⟩]⟩,
    ⟨159, [⟨0,169⟩, ⟨221,336⟩]⟩, ⟨151, [⟨0,161⟩, ⟨216,340⟩]⟩,
    ⟨143, [⟨0,153⟩, ⟨210,344⟩]⟩,
    ⟨134, [⟨0,145⟩, ⟨205,347⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_064 : Segment quarter 75 64 96 9501 :=
  Segment.checked 64 96 9501 [
    ⟨125, [⟨0,135⟩, ⟨200,351⟩]⟩, ⟨115, [⟨0,125⟩, ⟨194,354⟩]⟩,
    ⟨104, [⟨0,114⟩, ⟨189,357⟩]⟩, ⟨93, [⟨0,102⟩, ⟨184,360⟩]⟩,
    ⟨80, [⟨0,88⟩, ⟨179,363⟩]⟩, ⟨65, [⟨0,71⟩, ⟨175,366⟩]⟩,
    ⟨45, [⟨0,49⟩, ⟨170,369⟩]⟩, ⟨0, [⟨165,371⟩]⟩,
    ⟨0, [⟨160,374⟩]⟩, ⟨0, [⟨156,376⟩]⟩,
    ⟨0, [⟨151,378⟩]⟩, ⟨0, [⟨146,380⟩]⟩,
    ⟨0, [⟨142,382⟩]⟩, ⟨0, [⟨137,384⟩]⟩,
    ⟨0, [⟨133,386⟩]⟩, ⟨0, [⟨128,387⟩]⟩,
    ⟨0, [⟨124,389⟩]⟩, ⟨0, [⟨120,391⟩]⟩,
    ⟨0, [⟨115,392⟩]⟩, ⟨0, [⟨111,393⟩]⟩,
    ⟨0, [⟨107,394⟩]⟩, ⟨0, [⟨103,396⟩]⟩,
    ⟨0, [⟨99,397⟩]⟩, ⟨0, [⟨95,398⟩]⟩,
    ⟨0, [⟨91,398⟩]⟩, ⟨0, [⟨87,399⟩]⟩,
    ⟨0, [⟨83,400⟩]⟩, ⟨0, [⟨79,400⟩]⟩,
    ⟨0, [⟨75,401⟩]⟩, ⟨0, [⟨71,401⟩]⟩,
    ⟨0, [⟨68,402⟩]⟩,
    ⟨0, [⟨64,402⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_096 : Segment quarter 75 96 128 12152 :=
  Segment.checked 96 128 12152 [
    ⟨0, [⟨61,402⟩]⟩, ⟨0, [⟨57,402⟩]⟩,
    ⟨0, [⟨54,402⟩]⟩, ⟨0, [⟨50,402⟩]⟩,
    ⟨0, [⟨47,401⟩]⟩, ⟨0, [⟨44,401⟩]⟩,
    ⟨0, [⟨41,401⟩]⟩, ⟨0, [⟨38,400⟩]⟩,
    ⟨0, [⟨35,399⟩]⟩, ⟨0, [⟨32,399⟩]⟩,
    ⟨0, [⟨29,398⟩]⟩, ⟨0, [⟨26,397⟩]⟩,
    ⟨0, [⟨24,396⟩]⟩, ⟨0, [⟨22,395⟩]⟩,
    ⟨0, [⟨19,394⟩]⟩, ⟨0, [⟨17,392⟩]⟩,
    ⟨0, [⟨15,391⟩]⟩, ⟨0, [⟨13,389⟩]⟩,
    ⟨0, [⟨12,388⟩]⟩, ⟨0, [⟨10,386⟩]⟩,
    ⟨0, [⟨9,385⟩]⟩, ⟨0, [⟨9,383⟩]⟩,
    ⟨0, [⟨8,381⟩]⟩, ⟨0, [⟨8,379⟩]⟩,
    ⟨0, [⟨8,377⟩]⟩, ⟨22, [⟨8,374⟩]⟩,
    ⟨45, [⟨8,372⟩]⟩, ⟨60, [⟨8,370⟩]⟩,
    ⟨72, [⟨7,367⟩]⟩, ⟨83, [⟨6,364⟩]⟩,
    ⟨92, [⟨5,362⟩]⟩,
    ⟨100, [⟨0,359⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_128 : Segment quarter 75 128 160 14392 :=
  Segment.checked 128 160 14392 [
    ⟨107, [⟨0,356⟩]⟩, ⟨114, [⟨0,353⟩]⟩,
    ⟨120, [⟨0,350⟩]⟩, ⟨126, [⟨0,347⟩]⟩,
    ⟨132, [⟨0,343⟩]⟩, ⟨137, [⟨0,340⟩]⟩,
    ⟨141, [⟨0,336⟩]⟩, ⟨146, [⟨0,333⟩]⟩,
    ⟨150, [⟨0,329⟩]⟩, ⟨153, [⟨0,325⟩]⟩,
    ⟨157, [⟨0,321⟩]⟩, ⟨160, [⟨0,317⟩]⟩,
    ⟨163, [⟨0,313⟩]⟩, ⟨165, [⟨0,309⟩]⟩,
    ⟨167, [⟨0,305⟩]⟩, ⟨169, [⟨0,300⟩]⟩,
    ⟨171, [⟨0,295⟩]⟩, ⟨173, [⟨0,291⟩]⟩,
    ⟨174, [⟨0,286⟩]⟩, ⟨175, [⟨0,281⟩]⟩,
    ⟨175, [⟨0,276⟩]⟩, ⟨175, [⟨0,270⟩]⟩,
    ⟨175, [⟨0,265⟩]⟩, ⟨175, [⟨0,259⟩]⟩,
    ⟨174, [⟨0,254⟩]⟩, ⟨173, [⟨0,248⟩]⟩,
    ⟨171, [⟨0,242⟩]⟩, ⟨169, [⟨0,236⟩]⟩,
    ⟨167, [⟨0,229⟩]⟩, ⟨164, [⟨0,222⟩]⟩,
    ⟨161, [⟨0,216⟩]⟩,
    ⟨158, [⟨0,208⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_160 : Segment quarter 75 160 192 3420 :=
  Segment.checked 160 192 3420 [
    ⟨154, [⟨0,201⟩]⟩, ⟨150, [⟨0,193⟩]⟩,
    ⟨145, [⟨0,185⟩]⟩, ⟨140, [⟨0,177⟩]⟩,
    ⟨135, [⟨0,168⟩]⟩, ⟨129, [⟨0,159⟩]⟩,
    ⟨122, [⟨0,149⟩]⟩, ⟨114, [⟨0,138⟩]⟩,
    ⟨106, [⟨0,127⟩]⟩, ⟨96, [⟨0,114⟩]⟩,
    ⟨85, [⟨0,100⟩]⟩, ⟨72, [⟨0,83⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨29, [⟨0,31⟩]⟩,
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
theorem segment075_192 : Segment quarter 75 192 224 0 :=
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
theorem segment075_224 : Segment quarter 75 224 256 0 :=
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
theorem segment075_256 : Segment quarter 75 256 288 752 :=
  Segment.checked 256 288 752 [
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
    ⟨22, []⟩, ⟨32, []⟩,
    ⟨38, []⟩, ⟨43, [⟨26,47⟩]⟩,
    ⟨46, [⟨23,59⟩]⟩, ⟨47, [⟨22,68⟩]⟩,
    ⟨47, [⟨21,75⟩]⟩, ⟨45, [⟨21,81⟩]⟩,
    ⟨42, [⟨21,86⟩]⟩,
    ⟨37, [⟨20,91⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_288 : Segment quarter 75 288 320 1615 :=
  Segment.checked 288 320 1615 [
    ⟨30, [⟨20,96⟩]⟩, ⟨19, [⟨19,100⟩]⟩,
    ⟨0, [⟨19,104⟩]⟩, ⟨0, [⟨18,107⟩]⟩,
    ⟨0, [⟨18,110⟩]⟩, ⟨0, [⟨18,113⟩]⟩,
    ⟨0, [⟨18,115⟩]⟩, ⟨0, [⟨19,117⟩]⟩,
    ⟨0, [⟨21,119⟩]⟩, ⟨0, [⟨23,120⟩]⟩,
    ⟨0, [⟨26,122⟩]⟩, ⟨0, [⟨29,122⟩]⟩,
    ⟨0, [⟨33,123⟩]⟩, ⟨0, [⟨38,123⟩]⟩,
    ⟨0, [⟨43,122⟩]⟩, ⟨0, [⟨49,120⟩]⟩,
    ⟨0, [⟨56,118⟩]⟩, ⟨0, [⟨64,114⟩]⟩,
    ⟨0, [⟨75,107⟩]⟩, ⟨0, []⟩,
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
theorem segment075_320 : Segment quarter 75 320 352 0 :=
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
theorem segment075_352 : Segment quarter 75 352 384 569 :=
  Segment.checked 352 384 569 [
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
    ⟨32, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩,
    ⟨94, [⟨0,109⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_384 : Segment quarter 75 384 416 14649 :=
  Segment.checked 384 416 14649 [
    ⟨107, [⟨0,124⟩]⟩, ⟨119, [⟨0,138⟩]⟩,
    ⟨129, [⟨0,150⟩]⟩, ⟨138, [⟨0,162⟩]⟩,
    ⟨147, [⟨0,172⟩]⟩, ⟨155, [⟨0,182⟩]⟩,
    ⟨162, [⟨0,192⟩]⟩, ⟨169, [⟨0,201⟩]⟩,
    ⟨176, [⟨0,210⟩]⟩, ⟨182, [⟨0,218⟩]⟩,
    ⟨188, [⟨0,226⟩]⟩, ⟨193, [⟨0,234⟩]⟩,
    ⟨198, [⟨0,242⟩]⟩, ⟨203, [⟨0,249⟩]⟩,
    ⟨207, [⟨0,256⟩]⟩, ⟨211, [⟨0,263⟩]⟩,
    ⟨215, [⟨0,270⟩]⟩, ⟨219, [⟨0,276⟩]⟩,
    ⟨222, [⟨0,283⟩]⟩, ⟨225, [⟨0,289⟩]⟩,
    ⟨228, [⟨0,295⟩]⟩, ⟨230, [⟨0,301⟩]⟩,
    ⟨232, [⟨0,307⟩]⟩, ⟨234, [⟨0,312⟩]⟩,
    ⟨236, [⟨0,318⟩]⟩, ⟨238, [⟨0,324⟩]⟩,
    ⟨239, [⟨0,329⟩]⟩, ⟨240, [⟨0,334⟩]⟩,
    ⟨241, [⟨0,339⟩]⟩, ⟨241, [⟨0,344⟩]⟩,
    ⟨241, [⟨0,349⟩]⟩,
    ⟨241, [⟨0,354⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_416 : Segment quarter 75 416 448 19836 :=
  Segment.checked 416 448 19836 [
    ⟨241, [⟨0,359⟩]⟩, ⟨240, [⟨0,364⟩]⟩,
    ⟨240, [⟨0,368⟩]⟩, ⟨239, [⟨0,373⟩]⟩,
    ⟨237, [⟨0,377⟩]⟩, ⟨236, [⟨0,381⟩]⟩,
    ⟨234, [⟨0,386⟩]⟩, ⟨233, [⟨0,390⟩]⟩,
    ⟨231, [⟨0,394⟩]⟩, ⟨228, [⟨0,398⟩]⟩,
    ⟨226, [⟨0,402⟩]⟩, ⟨223, [⟨0,406⟩]⟩,
    ⟨221, [⟨0,409⟩]⟩, ⟨218, [⟨0,413⟩]⟩,
    ⟨215, [⟨0,416⟩]⟩, ⟨211, [⟨0,420⟩]⟩,
    ⟨208, [⟨0,423⟩]⟩, ⟨204, [⟨0,427⟩]⟩,
    ⟨200, [⟨0,430⟩]⟩, ⟨196, [⟨0,433⟩]⟩,
    ⟨192, [⟨0,436⟩]⟩, ⟨188, [⟨0,439⟩]⟩,
    ⟨183, [⟨0,442⟩]⟩, ⟨178, [⟨0,445⟩]⟩,
    ⟨173, [⟨0,447⟩]⟩, ⟨168, [⟨0,450⟩]⟩,
    ⟨163, [⟨0,453⟩]⟩, ⟨158, [⟨0,455⟩]⟩,
    ⟨152, [⟨0,458⟩]⟩, ⟨146, [⟨0,460⟩]⟩,
    ⟨140, [⟨0,462⟩]⟩,
    ⟨134, [⟨0,464⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_448 : Segment quarter 75 448 480 15957 :=
  Segment.checked 448 480 15957 [
    ⟨128, [⟨0,466⟩]⟩, ⟨122, [⟨0,468⟩]⟩,
    ⟨115, [⟨0,470⟩]⟩, ⟨108, [⟨0,472⟩]⟩,
    ⟨101, [⟨0,474⟩]⟩, ⟨93, [⟨0,476⟩]⟩,
    ⟨85, [⟨5,477⟩]⟩, ⟨77, [⟨9,479⟩]⟩,
    ⟨68, [⟨11,480⟩]⟩, ⟨59, [⟨12,482⟩]⟩,
    ⟨48, [⟨12,483⟩]⟩, ⟨35, [⟨13,484⟩]⟩,
    ⟨16, [⟨13,485⟩]⟩, ⟨0, [⟨13,487⟩]⟩,
    ⟨0, [⟨13,488⟩]⟩, ⟨0, [⟨14,488⟩]⟩,
    ⟨0, [⟨15,489⟩]⟩, ⟨0, [⟨16,490⟩]⟩,
    ⟨0, [⟨17,491⟩]⟩, ⟨0, [⟨19,491⟩]⟩,
    ⟨0, [⟨21,492⟩]⟩, ⟨0, [⟨23,492⟩]⟩,
    ⟨0, [⟨25,492⟩]⟩, ⟨0, [⟨28,493⟩]⟩,
    ⟨0, [⟨31,493⟩]⟩, ⟨0, [⟨34,493⟩]⟩,
    ⟨0, [⟨37,493⟩]⟩, ⟨0, [⟨41,493⟩]⟩,
    ⟨0, [⟨45,492⟩]⟩, ⟨0, [⟨49,492⟩]⟩,
    ⟨0, [⟨53,492⟩]⟩,
    ⟨0, [⟨57,491⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment075_480 : Segment quarter 75 480 512 18678 :=
  Segment.checked 480 512 18678 [
    ⟨0, [⟨62,491⟩]⟩, ⟨0, [⟨67,490⟩]⟩,
    ⟨0, [⟨72,489⟩]⟩, ⟨31, [⟨0,13⟩, ⟨77,489⟩]⟩,
    ⟨45, [⟨0,34⟩, ⟨83,488⟩]⟩, ⟨57, [⟨0,47⟩, ⟨88,487⟩]⟩,
    ⟨67, [⟨0,56⟩, ⟨94,486⟩]⟩, ⟨76, [⟨0,64⟩, ⟨99,485⟩]⟩,
    ⟨85, [⟨0,71⟩, ⟨104,484⟩]⟩, ⟨94, [⟨0,77⟩, ⟨109,483⟩]⟩,
    ⟨102, [⟨0,84⟩, ⟨113,481⟩]⟩, ⟨109, [⟨0,90⟩, ⟨116,480⟩]⟩,
    ⟨117, [⟨0,96⟩, ⟨119,479⟩]⟩, ⟨124, [⟨0,104⟩, ⟨119,477⟩]⟩,
    ⟨132, [⟨0,113⟩, ⟨117,120⟩, ⟨120,144⟩, ⟨144,475⟩]⟩, ⟨139, [⟨0,120⟩, ⟨120,144⟩, ⟨144,474⟩]⟩,
    ⟨145, [⟨0,120⟩, ⟨120,144⟩, ⟨144,472⟩]⟩, ⟨152, [⟨0,120⟩, ⟨120,144⟩, ⟨144,470⟩]⟩,
    ⟨159, [⟨0,96⟩, ⟨96,144⟩, ⟨144,469⟩]⟩, ⟨165, [⟨0,96⟩, ⟨96,144⟩, ⟨144,467⟩]⟩,
    ⟨171, [⟨0,144⟩, ⟨144,192⟩, ⟨192,465⟩]⟩, ⟨177, [⟨0,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩,
    ⟨183, [⟨0,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩, ⟨189, [⟨0,144⟩, ⟨144,192⟩, ⟨192,458⟩]⟩,
    ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,456⟩]⟩, ⟨200, [⟨0,96⟩, ⟨96,192⟩, ⟨192,454⟩]⟩,
    ⟨206, [⟨0,96⟩, ⟨96,192⟩, ⟨192,451⟩]⟩, ⟨211, [⟨0,96⟩, ⟨96,192⟩, ⟨192,449⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,439⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row075 : Segment quarter 75 0 512 148497 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment075_000 segment075_032) (Segment.join segment075_064 segment075_096)) (Segment.join (Segment.join segment075_128 segment075_160) (Segment.join segment075_192 segment075_224))) (Segment.join (Segment.join (Segment.join segment075_256 segment075_288) (Segment.join segment075_320 segment075_352)) (Segment.join (Segment.join segment075_384 segment075_416) (Segment.join segment075_448 segment075_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_000 : Segment quarter 76 0 32 21041 :=
  Segment.checked 0 32 21041 [
    ⟨237, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,384⟩, ⟨384,425⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,288⟩, ⟨288,407⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,389⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,386⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,375⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,355⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,351⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,334⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,330⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,321⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_032 : Segment quarter 76 32 64 15861 :=
  Segment.checked 32 64 15861 [
    ⟨284, [⟨0,288⟩, ⟨288,317⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,312⟩]⟩,
    ⟨280, [⟨0,300⟩, ⟨300,308⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,303⟩]⟩,
    ⟨275, [⟨0,298⟩, ⟨298,299⟩]⟩, ⟨273, [⟨0,294⟩]⟩,
    ⟨270, [⟨0,289⟩]⟩, ⟨267, [⟨0,284⟩]⟩,
    ⟨264, [⟨0,279⟩]⟩, ⟨260, [⟨0,274⟩]⟩,
    ⟨257, [⟨0,269⟩]⟩, ⟨253, [⟨0,264⟩]⟩,
    ⟨249, [⟨0,259⟩]⟩, ⟨245, [⟨0,254⟩]⟩,
    ⟨241, [⟨0,249⟩]⟩, ⟨236, [⟨0,244⟩]⟩,
    ⟨231, [⟨0,238⟩]⟩, ⟨226, [⟨0,233⟩]⟩,
    ⟨221, [⟨0,228⟩]⟩, ⟨216, [⟨0,222⟩]⟩,
    ⟨210, [⟨0,217⟩]⟩, ⟨204, [⟨0,211⟩, ⟨268,297⟩]⟩,
    ⟨198, [⟨0,205⟩, ⟨257,307⟩]⟩, ⟨192, [⟨0,199⟩, ⟨249,315⟩]⟩,
    ⟨185, [⟨0,193⟩, ⟨241,321⟩]⟩, ⟨178, [⟨0,187⟩, ⟨235,327⟩]⟩,
    ⟨171, [⟨0,180⟩, ⟨229,331⟩]⟩, ⟨164, [⟨0,173⟩, ⟨223,336⟩]⟩,
    ⟨156, [⟨0,166⟩, ⟨217,340⟩]⟩, ⟨148, [⟨0,158⟩, ⟨212,344⟩]⟩,
    ⟨139, [⟨0,150⟩, ⟨206,348⟩]⟩,
    ⟨130, [⟨0,141⟩, ⟨201,351⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_064 : Segment quarter 76 64 96 9588 :=
  Segment.checked 64 96 9588 [
    ⟨121, [⟨0,131⟩, ⟨196,355⟩]⟩, ⟨111, [⟨0,121⟩, ⟨191,358⟩]⟩,
    ⟨100, [⟨0,109⟩, ⟨186,361⟩]⟩, ⟨88, [⟨0,97⟩, ⟨181,364⟩]⟩,
    ⟨74, [⟨0,82⟩, ⟨176,367⟩]⟩, ⟨57, [⟨0,63⟩, ⟨171,369⟩]⟩,
    ⟨34, [⟨0,36⟩, ⟨166,372⟩]⟩, ⟨0, [⟨162,374⟩]⟩,
    ⟨0, [⟨157,376⟩]⟩, ⟨0, [⟨152,379⟩]⟩,
    ⟨0, [⟨148,381⟩]⟩, ⟨0, [⟨143,383⟩]⟩,
    ⟨0, [⟨139,385⟩]⟩, ⟨0, [⟨134,386⟩]⟩,
    ⟨0, [⟨130,388⟩]⟩, ⟨0, [⟨125,390⟩]⟩,
    ⟨0, [⟨121,391⟩]⟩, ⟨0, [⟨117,393⟩]⟩,
    ⟨0, [⟨113,394⟩]⟩, ⟨0, [⟨108,395⟩]⟩,
    ⟨0, [⟨104,396⟩]⟩, ⟨0, [⟨100,398⟩]⟩,
    ⟨0, [⟨96,399⟩]⟩, ⟨0, [⟨92,399⟩]⟩,
    ⟨0, [⟨88,400⟩]⟩, ⟨0, [⟨84,401⟩]⟩,
    ⟨0, [⟨80,402⟩]⟩, ⟨0, [⟨76,402⟩]⟩,
    ⟨0, [⟨73,402⟩]⟩, ⟨0, [⟨69,403⟩]⟩,
    ⟨0, [⟨65,403⟩]⟩,
    ⟨0, [⟨62,403⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_096 : Segment quarter 76 96 128 12263 :=
  Segment.checked 96 128 12263 [
    ⟨0, [⟨58,403⟩]⟩, ⟨0, [⟨55,403⟩]⟩,
    ⟨0, [⟨51,403⟩]⟩, ⟨0, [⟨48,403⟩]⟩,
    ⟨0, [⟨45,402⟩]⟩, ⟨0, [⟨42,402⟩]⟩,
    ⟨0, [⟨39,402⟩]⟩, ⟨0, [⟨36,401⟩]⟩,
    ⟨0, [⟨33,400⟩]⟩, ⟨0, [⟨30,399⟩]⟩,
    ⟨0, [⟨27,399⟩]⟩, ⟨0, [⟨25,398⟩]⟩,
    ⟨0, [⟨22,396⟩]⟩, ⟨0, [⟨20,395⟩]⟩,
    ⟨0, [⟨18,394⟩]⟩, ⟨0, [⟨16,393⟩]⟩,
    ⟨0, [⟨14,391⟩]⟩, ⟨0, [⟨12,390⟩]⟩,
    ⟨0, [⟨11,388⟩]⟩, ⟨0, [⟨10,386⟩]⟩,
    ⟨0, [⟨9,385⟩]⟩, ⟨0, [⟨8,383⟩]⟩,
    ⟨0, [⟨8,381⟩]⟩, ⟨0, [⟨8,379⟩]⟩,
    ⟨0, [⟨8,377⟩]⟩, ⟨39, [⟨8,374⟩]⟩,
    ⟨56, [⟨8,372⟩]⟩, ⟨69, [⟨7,369⟩]⟩,
    ⟨79, [⟨7,367⟩]⟩, ⟨89, [⟨5,364⟩]⟩,
    ⟨97, [⟨1,361⟩]⟩,
    ⟨105, [⟨0,358⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_128 : Segment quarter 76 128 160 14396 :=
  Segment.checked 128 160 14396 [
    ⟨112, [⟨0,355⟩]⟩, ⟨118, [⟨0,352⟩]⟩,
    ⟨124, [⟨0,349⟩]⟩, ⟨130, [⟨0,346⟩]⟩,
    ⟨135, [⟨0,343⟩]⟩, ⟨140, [⟨0,339⟩]⟩,
    ⟨144, [⟨0,336⟩]⟩, ⟨149, [⟨0,332⟩]⟩,
    ⟨152, [⟨0,328⟩]⟩, ⟨156, [⟨0,324⟩]⟩,
    ⟨159, [⟨0,320⟩]⟩, ⟨162, [⟨0,316⟩]⟩,
    ⟨165, [⟨0,312⟩]⟩, ⟨167, [⟨0,308⟩]⟩,
    ⟨169, [⟨0,303⟩]⟩, ⟨171, [⟨0,299⟩]⟩,
    ⟨173, [⟨0,294⟩]⟩, ⟨174, [⟨0,289⟩]⟩,
    ⟨175, [⟨0,284⟩]⟩, ⟨176, [⟨0,279⟩]⟩,
    ⟨176, [⟨0,274⟩]⟩, ⟨176, [⟨0,269⟩]⟩,
    ⟨176, [⟨0,263⟩]⟩, ⟨175, [⟨0,258⟩]⟩,
    ⟨174, [⟨0,252⟩]⟩, ⟨173, [⟨0,246⟩]⟩,
    ⟨171, [⟨0,240⟩]⟩, ⟨169, [⟨0,233⟩]⟩,
    ⟨166, [⟨0,227⟩]⟩, ⟨163, [⟨0,220⟩]⟩,
    ⟨160, [⟨0,213⟩]⟩,
    ⟨157, [⟨0,206⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_160 : Segment quarter 76 160 192 3254 :=
  Segment.checked 160 192 3254 [
    ⟨153, [⟨0,198⟩]⟩, ⟨148, [⟨0,190⟩]⟩,
    ⟨144, [⟨0,182⟩]⟩, ⟨138, [⟨0,174⟩]⟩,
    ⟨133, [⟨0,165⟩]⟩, ⟨126, [⟨0,155⟩]⟩,
    ⟨119, [⟨0,145⟩]⟩, ⟨111, [⟨0,134⟩]⟩,
    ⟨102, [⟨0,122⟩]⟩, ⟨92, [⟨0,109⟩]⟩,
    ⟨80, [⟨0,94⟩]⟩, ⟨66, [⟨0,76⟩]⟩,
    ⟨46, [⟨0,52⟩]⟩, ⟨0, []⟩,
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
theorem segment076_192 : Segment quarter 76 192 224 0 :=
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
theorem segment076_224 : Segment quarter 76 224 256 0 :=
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
theorem segment076_256 : Segment quarter 76 256 288 768 :=
  Segment.checked 256 288 768 [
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
    ⟨0, []⟩, ⟨9, []⟩,
    ⟨26, []⟩, ⟨34, []⟩,
    ⟨40, []⟩, ⟨44, [⟨25,51⟩]⟩,
    ⟨46, [⟨23,62⟩]⟩, ⟨46, [⟨22,70⟩]⟩,
    ⟨45, [⟨22,76⟩]⟩, ⟨42, [⟨21,82⟩]⟩,
    ⟨38, [⟨21,87⟩]⟩,
    ⟨32, [⟨20,92⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_288 : Segment quarter 76 288 320 1474 :=
  Segment.checked 288 320 1474 [
    ⟨23, [⟨20,96⟩]⟩, ⟨0, [⟨19,100⟩]⟩,
    ⟨0, [⟨19,104⟩]⟩, ⟨0, [⟨18,107⟩]⟩,
    ⟨0, [⟨18,110⟩]⟩, ⟨0, [⟨18,112⟩]⟩,
    ⟨0, [⟨19,114⟩]⟩, ⟨0, [⟨21,116⟩]⟩,
    ⟨0, [⟨23,118⟩]⟩, ⟨0, [⟨25,119⟩]⟩,
    ⟨0, [⟨29,120⟩]⟩, ⟨0, [⟨32,121⟩]⟩,
    ⟨0, [⟨37,120⟩]⟩, ⟨0, [⟨42,120⟩]⟩,
    ⟨0, [⟨48,118⟩]⟩, ⟨0, [⟨54,116⟩]⟩,
    ⟨0, [⟨62,112⟩]⟩, ⟨0, [⟨73,105⟩]⟩,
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
theorem segment076_320 : Segment quarter 76 320 352 0 :=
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
theorem segment076_352 : Segment quarter 76 352 384 644 :=
  Segment.checked 352 384 644 [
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
    ⟨45, [⟨0,51⟩]⟩, ⟨69, [⟨0,79⟩]⟩,
    ⟨86, [⟨0,99⟩]⟩,
    ⟨100, [⟨0,115⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_384 : Segment quarter 76 384 416 14792 :=
  Segment.checked 384 416 14792 [
    ⟨112, [⟨0,130⟩]⟩, ⟨123, [⟨0,143⟩]⟩,
    ⟨133, [⟨0,155⟩]⟩, ⟨142, [⟨0,166⟩]⟩,
    ⟨150, [⟨0,176⟩]⟩, ⟨158, [⟨0,186⟩]⟩,
    ⟨165, [⟨0,196⟩]⟩, ⟨172, [⟨0,205⟩]⟩,
    ⟨178, [⟨0,213⟩]⟩, ⟨184, [⟨0,221⟩]⟩,
    ⟨190, [⟨0,229⟩]⟩, ⟨195, [⟨0,237⟩]⟩,
    ⟨200, [⟨0,244⟩]⟩, ⟨204, [⟨0,252⟩]⟩,
    ⟨209, [⟨0,259⟩]⟩, ⟨213, [⟨0,266⟩]⟩,
    ⟨216, [⟨0,272⟩]⟩, ⟨220, [⟨0,279⟩]⟩,
    ⟨223, [⟨0,285⟩]⟩, ⟨226, [⟨0,291⟩]⟩,
    ⟨228, [⟨0,297⟩]⟩, ⟨231, [⟨0,303⟩]⟩,
    ⟨233, [⟨0,309⟩]⟩, ⟨235, [⟨0,315⟩]⟩,
    ⟨236, [⟨0,320⟩]⟩, ⟨238, [⟨0,326⟩]⟩,
    ⟨239, [⟨0,331⟩]⟩, ⟨240, [⟨0,336⟩]⟩,
    ⟨240, [⟨0,341⟩]⟩, ⟨241, [⟨0,346⟩]⟩,
    ⟨241, [⟨0,351⟩]⟩,
    ⟨241, [⟨0,356⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_416 : Segment quarter 76 416 448 19802 :=
  Segment.checked 416 448 19802 [
    ⟨240, [⟨0,361⟩]⟩, ⟨240, [⟨0,365⟩]⟩,
    ⟨239, [⟨0,370⟩]⟩, ⟨238, [⟨0,374⟩]⟩,
    ⟨236, [⟨0,379⟩]⟩, ⟨235, [⟨0,383⟩]⟩,
    ⟨233, [⟨0,387⟩]⟩, ⟨231, [⟨0,391⟩]⟩,
    ⟨229, [⟨0,395⟩]⟩, ⟨227, [⟨0,399⟩]⟩,
    ⟨224, [⟨0,403⟩]⟩, ⟨222, [⟨0,407⟩]⟩,
    ⟨219, [⟨0,411⟩]⟩, ⟨216, [⟨0,414⟩]⟩,
    ⟨212, [⟨0,418⟩]⟩, ⟨209, [⟨0,421⟩]⟩,
    ⟨205, [⟨0,424⟩]⟩, ⟨202, [⟨0,428⟩]⟩,
    ⟨198, [⟨0,431⟩]⟩, ⟨194, [⟨0,434⟩]⟩,
    ⟨189, [⟨0,437⟩]⟩, ⟨185, [⟨0,440⟩]⟩,
    ⟨180, [⟨0,443⟩]⟩, ⟨175, [⟨0,446⟩]⟩,
    ⟨170, [⟨0,448⟩]⟩, ⟨165, [⟨0,451⟩]⟩,
    ⟨160, [⟨0,453⟩]⟩, ⟨154, [⟨0,456⟩]⟩,
    ⟨149, [⟨0,458⟩]⟩, ⟨143, [⟨0,461⟩]⟩,
    ⟨137, [⟨0,463⟩]⟩,
    ⟨130, [⟨0,465⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_448 : Segment quarter 76 448 480 15837 :=
  Segment.checked 448 480 15837 [
    ⟨124, [⟨0,467⟩]⟩, ⟨117, [⟨0,469⟩]⟩,
    ⟨111, [⟨0,471⟩]⟩, ⟨103, [⟨0,473⟩]⟩,
    ⟨96, [⟨0,474⟩]⟩, ⟨88, [⟨0,476⟩]⟩,
    ⟨80, [⟨8,478⟩]⟩, ⟨72, [⟨10,479⟩]⟩,
    ⟨62, [⟨11,481⟩]⟩, ⟨52, [⟨12,482⟩]⟩,
    ⟨40, [⟨12,483⟩]⟩, ⟨24, [⟨13,484⟩]⟩,
    ⟨0, [⟨13,486⟩]⟩, ⟨0, [⟨13,487⟩]⟩,
    ⟨0, [⟨14,487⟩]⟩, ⟨0, [⟨14,488⟩]⟩,
    ⟨0, [⟨15,489⟩]⟩, ⟨0, [⟨16,490⟩]⟩,
    ⟨0, [⟨18,490⟩]⟩, ⟨0, [⟨20,491⟩]⟩,
    ⟨0, [⟨22,491⟩]⟩, ⟨0, [⟨24,492⟩]⟩,
    ⟨0, [⟨27,492⟩]⟩, ⟨0, [⟨30,492⟩]⟩,
    ⟨0, [⟨33,492⟩]⟩, ⟨0, [⟨36,492⟩]⟩,
    ⟨0, [⟨39,492⟩]⟩, ⟨0, [⟨43,492⟩]⟩,
    ⟨0, [⟨47,492⟩]⟩, ⟨0, [⟨51,491⟩]⟩,
    ⟨0, [⟨55,491⟩]⟩,
    ⟨0, [⟨60,490⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment076_480 : Segment quarter 76 480 512 18763 :=
  Segment.checked 480 512 18763 [
    ⟨0, [⟨64,490⟩]⟩, ⟨0, [⟨69,489⟩]⟩,
    ⟨19, [⟨75,488⟩]⟩, ⟨37, [⟨0,25⟩, ⟨80,488⟩]⟩,
    ⟨50, [⟨0,40⟩, ⟨86,487⟩]⟩, ⟨61, [⟨0,51⟩, ⟨91,486⟩]⟩,
    ⟨71, [⟨0,60⟩, ⟨97,485⟩]⟩, ⟨80, [⟨0,67⟩, ⟨102,484⟩]⟩,
    ⟨89, [⟨0,74⟩, ⟨107,483⟩]⟩, ⟨97, [⟨0,81⟩, ⟨111,481⟩]⟩,
    ⟨105, [⟨0,87⟩, ⟨115,480⟩]⟩, ⟨113, [⟨0,93⟩, ⟨118,479⟩]⟩,
    ⟨120, [⟨0,100⟩, ⟨120,477⟩]⟩, ⟨128, [⟨0,107⟩, ⟨120,144⟩, ⟨144,476⟩]⟩,
    ⟨135, [⟨0,114⟩, ⟨114,120⟩, ⟨120,144⟩, ⟨144,474⟩]⟩, ⟨142, [⟨0,120⟩, ⟨120,144⟩, ⟨144,472⟩]⟩,
    ⟨149, [⟨0,120⟩, ⟨120,144⟩, ⟨144,471⟩]⟩, ⟨155, [⟨0,120⟩, ⟨120,144⟩, ⟨144,469⟩]⟩,
    ⟨162, [⟨0,96⟩, ⟨96,144⟩, ⟨144,467⟩]⟩, ⟨168, [⟨0,144⟩, ⟨144,192⟩, ⟨192,465⟩]⟩,
    ⟨174, [⟨0,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩, ⟨180, [⟨0,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩,
    ⟨186, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩, ⟨192, [⟨0,144⟩, ⟨144,192⟩, ⟨192,457⟩]⟩,
    ⟨197, [⟨0,96⟩, ⟨96,192⟩, ⟨192,454⟩]⟩, ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,452⟩]⟩,
    ⟨208, [⟨0,96⟩, ⟨96,192⟩, ⟨192,450⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,437⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row076 : Segment quarter 76 0 512 148483 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment076_000 segment076_032) (Segment.join segment076_064 segment076_096)) (Segment.join (Segment.join segment076_128 segment076_160) (Segment.join segment076_192 segment076_224))) (Segment.join (Segment.join (Segment.join segment076_256 segment076_288) (Segment.join segment076_320 segment076_352)) (Segment.join (Segment.join segment076_384 segment076_416) (Segment.join segment076_448 segment076_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_000 : Segment quarter 77 0 32 21000 :=
  Segment.checked 0 32 21000 [
    ⟨239, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,384⟩, ⟨384,426⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,411⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,380⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,332⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,328⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,319⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_032 : Segment quarter 77 32 64 15841 :=
  Segment.checked 32 64 15841 [
    ⟨283, [⟨0,288⟩, ⟨288,314⟩]⟩, ⟨281, [⟨0,300⟩, ⟨300,310⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,305⟩]⟩, ⟨277, [⟨0,288⟩, ⟨288,300⟩]⟩,
    ⟨274, [⟨0,296⟩]⟩, ⟨272, [⟨0,291⟩]⟩,
    ⟨269, [⟨0,286⟩]⟩, ⟨266, [⟨0,281⟩]⟩,
    ⟨262, [⟨0,276⟩]⟩, ⟨259, [⟨0,271⟩]⟩,
    ⟨255, [⟨0,266⟩]⟩, ⟨251, [⟨0,261⟩]⟩,
    ⟨247, [⟨0,256⟩]⟩, ⟨243, [⟨0,251⟩]⟩,
    ⟨239, [⟨0,246⟩]⟩, ⟨234, [⟨0,241⟩]⟩,
    ⟨229, [⟨0,235⟩]⟩, ⟨224, [⟨0,230⟩]⟩,
    ⟨219, [⟨0,225⟩]⟩, ⟨213, [⟨0,219⟩]⟩,
    ⟨207, [⟨0,214⟩, ⟨270,297⟩]⟩, ⟨202, [⟨0,208⟩, ⟨258,308⟩]⟩,
    ⟨195, [⟨0,202⟩, ⟨250,315⟩]⟩, ⟨189, [⟨0,196⟩, ⟨243,321⟩]⟩,
    ⟨182, [⟨0,190⟩, ⟨236,327⟩]⟩, ⟨175, [⟨0,184⟩, ⟨230,332⟩]⟩,
    ⟨168, [⟨0,177⟩, ⟨224,336⟩]⟩, ⟨161, [⟨0,170⟩, ⟨218,340⟩]⟩,
    ⟨153, [⟨0,162⟩, ⟨213,344⟩]⟩, ⟨144, [⟨0,154⟩, ⟨208,348⟩]⟩,
    ⟨136, [⟨0,146⟩, ⟨202,352⟩]⟩,
    ⟨127, [⟨0,137⟩, ⟨197,355⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_064 : Segment quarter 77 64 96 9650 :=
  Segment.checked 64 96 9650 [
    ⟨117, [⟨0,127⟩, ⟨192,358⟩]⟩, ⟨106, [⟨0,116⟩, ⟨187,361⟩]⟩,
    ⟨95, [⟨0,104⟩, ⟨182,364⟩]⟩, ⟨82, [⟨0,91⟩, ⟨177,367⟩]⟩,
    ⟨68, [⟨0,75⟩, ⟨173,370⟩]⟩, ⟨49, [⟨0,54⟩, ⟨168,372⟩]⟩,
    ⟨19, [⟨0,16⟩, ⟨163,375⟩]⟩, ⟨0, [⟨158,377⟩]⟩,
    ⟨0, [⟨154,379⟩]⟩, ⟨0, [⟨149,381⟩]⟩,
    ⟨0, [⟨145,383⟩]⟩, ⟨0, [⟨140,385⟩]⟩,
    ⟨0, [⟨136,387⟩]⟩, ⟨0, [⟨131,389⟩]⟩,
    ⟨0, [⟨127,390⟩]⟩, ⟨0, [⟨122,392⟩]⟩,
    ⟨0, [⟨118,393⟩]⟩, ⟨0, [⟨114,395⟩]⟩,
    ⟨0, [⟨110,396⟩]⟩, ⟨0, [⟨105,397⟩]⟩,
    ⟨0, [⟨101,398⟩]⟩, ⟨0, [⟨97,399⟩]⟩,
    ⟨0, [⟨93,400⟩]⟩, ⟨0, [⟨89,401⟩]⟩,
    ⟨0, [⟨85,402⟩]⟩, ⟨0, [⟨81,403⟩]⟩,
    ⟨0, [⟨78,403⟩]⟩, ⟨0, [⟨74,404⟩]⟩,
    ⟨0, [⟨70,404⟩]⟩, ⟨0, [⟨66,404⟩]⟩,
    ⟨0, [⟨63,404⟩]⟩,
    ⟨0, [⟨59,405⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_096 : Segment quarter 77 96 128 12397 :=
  Segment.checked 96 128 12397 [
    ⟨0, [⟨56,405⟩]⟩, ⟨0, [⟨53,404⟩]⟩,
    ⟨0, [⟨49,404⟩]⟩, ⟨0, [⟨46,404⟩]⟩,
    ⟨0, [⟨43,403⟩]⟩, ⟨0, [⟨40,403⟩]⟩,
    ⟨0, [⟨37,402⟩]⟩, ⟨0, [⟨34,402⟩]⟩,
    ⟨0, [⟨31,401⟩]⟩, ⟨0, [⟨28,400⟩]⟩,
    ⟨0, [⟨26,399⟩]⟩, ⟨0, [⟨23,398⟩]⟩,
    ⟨0, [⟨21,397⟩]⟩, ⟨0, [⟨19,396⟩]⟩,
    ⟨0, [⟨16,395⟩]⟩, ⟨0, [⟨15,393⟩]⟩,
    ⟨0, [⟨13,392⟩]⟩, ⟨0, [⟨11,390⟩]⟩,
    ⟨0, [⟨10,388⟩]⟩, ⟨0, [⟨9,387⟩]⟩,
    ⟨0, [⟨8,385⟩]⟩, ⟨0, [⟨8,383⟩]⟩,
    ⟨0, [⟨8,381⟩]⟩, ⟨0, [⟨8,379⟩]⟩,
    ⟨32, [⟨8,376⟩]⟩, ⟨51, [⟨8,374⟩]⟩,
    ⟨65, [⟨7,372⟩]⟩, ⟨76, [⟨7,369⟩]⟩,
    ⟨86, [⟨6,366⟩]⟩, ⟨95, [⟨3,364⟩]⟩,
    ⟨102, [⟨0,361⟩]⟩,
    ⟨110, [⟨0,358⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_128 : Segment quarter 77 128 160 14399 :=
  Segment.checked 128 160 14399 [
    ⟨116, [⟨0,355⟩]⟩, ⟨123, [⟨0,352⟩]⟩,
    ⟨128, [⟨0,349⟩]⟩, ⟨134, [⟨0,345⟩]⟩,
    ⟨139, [⟨0,342⟩]⟩, ⟨143, [⟨0,338⟩]⟩,
    ⟨148, [⟨0,335⟩]⟩, ⟨151, [⟨0,331⟩]⟩,
    ⟨155, [⟨0,327⟩]⟩, ⟨158, [⟨0,323⟩]⟩,
    ⟨162, [⟨0,319⟩]⟩, ⟨164, [⟨0,315⟩]⟩,
    ⟨167, [⟨0,311⟩]⟩, ⟨169, [⟨0,306⟩]⟩,
    ⟨171, [⟨0,302⟩]⟩, ⟨173, [⟨0,297⟩]⟩,
    ⟨174, [⟨0,293⟩]⟩, ⟨175, [⟨0,288⟩]⟩,
    ⟨176, [⟨0,283⟩]⟩, ⟨177, [⟨0,278⟩]⟩,
    ⟨177, [⟨0,272⟩]⟩, ⟨177, [⟨0,267⟩]⟩,
    ⟨176, [⟨0,261⟩]⟩, ⟨175, [⟨0,256⟩]⟩,
    ⟨174, [⟨0,250⟩]⟩, ⟨172, [⟨0,244⟩]⟩,
    ⟨170, [⟨0,238⟩]⟩, ⟨168, [⟨0,231⟩]⟩,
    ⟨166, [⟨0,224⟩]⟩, ⟨163, [⟨0,218⟩]⟩,
    ⟨159, [⟨0,210⟩]⟩,
    ⟨156, [⟨0,203⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_160 : Segment quarter 77 160 192 3138 :=
  Segment.checked 160 192 3138 [
    ⟨152, [⟨0,195⟩]⟩, ⟨147, [⟨0,187⟩]⟩,
    ⟨142, [⟨0,179⟩]⟩, ⟨136, [⟨0,170⟩]⟩,
    ⟨130, [⟨0,161⟩]⟩, ⟨124, [⟨0,151⟩]⟩,
    ⟨116, [⟨0,141⟩]⟩, ⟨108, [⟨0,129⟩]⟩,
    ⟨98, [⟨0,117⟩]⟩, ⟨88, [⟨0,103⟩]⟩,
    ⟨75, [⟨0,87⟩]⟩, ⟨59, [⟨0,68⟩]⟩,
    ⟨36, [⟨0,39⟩]⟩, ⟨0, []⟩,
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
theorem segment077_192 : Segment quarter 77 192 224 0 :=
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
theorem segment077_224 : Segment quarter 77 224 256 0 :=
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
theorem segment077_256 : Segment quarter 77 256 288 778 :=
  Segment.checked 256 288 778 [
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
    ⟨0, []⟩, ⟨18, []⟩,
    ⟨30, []⟩, ⟨36, []⟩,
    ⟨41, []⟩, ⟨44, [⟨25,55⟩]⟩,
    ⟨46, [⟨24,64⟩]⟩, ⟨45, [⟨23,71⟩]⟩,
    ⟨43, [⟨22,78⟩]⟩, ⟨39, [⟨22,83⟩]⟩,
    ⟨34, [⟨21,88⟩]⟩,
    ⟨27, [⟨20,93⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_288 : Segment quarter 77 288 320 1349 :=
  Segment.checked 288 320 1349 [
    ⟨13, [⟨20,97⟩]⟩, ⟨0, [⟨19,100⟩]⟩,
    ⟨0, [⟨19,104⟩]⟩, ⟨0, [⟨18,107⟩]⟩,
    ⟨0, [⟨18,109⟩]⟩, ⟨0, [⟨19,111⟩]⟩,
    ⟨0, [⟨20,113⟩]⟩, ⟨0, [⟨22,115⟩]⟩,
    ⟨0, [⟨25,116⟩]⟩, ⟨0, [⟨28,117⟩]⟩,
    ⟨0, [⟨32,118⟩]⟩, ⟨0, [⟨36,118⟩]⟩,
    ⟨0, [⟨41,117⟩]⟩, ⟨0, [⟨46,116⟩]⟩,
    ⟨0, [⟨53,114⟩]⟩, ⟨0, [⟨61,110⟩]⟩,
    ⟨0, [⟨72,103⟩]⟩, ⟨0, []⟩,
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
theorem segment077_320 : Segment quarter 77 320 352 0 :=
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
theorem segment077_352 : Segment quarter 77 352 384 751 :=
  Segment.checked 352 384 751 [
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
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,64⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨91, [⟨0,106⟩]⟩,
    ⟨105, [⟨0,121⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_384 : Segment quarter 77 384 416 14927 :=
  Segment.checked 384 416 14927 [
    ⟨116, [⟨0,135⟩]⟩, ⟨127, [⟨0,148⟩]⟩,
    ⟨136, [⟨0,159⟩]⟩, ⟨145, [⟨0,170⟩]⟩,
    ⟨153, [⟨0,180⟩]⟩, ⟨161, [⟨0,190⟩]⟩,
    ⟨168, [⟨0,199⟩]⟩, ⟨174, [⟨0,208⟩]⟩,
    ⟨181, [⟨0,216⟩]⟩, ⟨186, [⟨0,225⟩]⟩,
    ⟨192, [⟨0,232⟩]⟩, ⟨197, [⟨0,240⟩]⟩,
    ⟨202, [⟨0,247⟩]⟩, ⟨206, [⟨0,255⟩]⟩,
    ⟨210, [⟨0,261⟩]⟩, ⟨214, [⟨0,268⟩]⟩,
    ⟨217, [⟨0,275⟩]⟩, ⟨221, [⟨0,281⟩]⟩,
    ⟨224, [⟨0,288⟩]⟩, ⟨227, [⟨0,294⟩]⟩,
    ⟨229, [⟨0,300⟩]⟩, ⟨231, [⟨0,306⟩]⟩,
    ⟨233, [⟨0,311⟩]⟩, ⟨235, [⟨0,317⟩]⟩,
    ⟨237, [⟨0,322⟩]⟩, ⟨238, [⟨0,328⟩]⟩,
    ⟨239, [⟨0,333⟩]⟩, ⟨240, [⟨0,338⟩]⟩,
    ⟨240, [⟨0,343⟩]⟩, ⟨240, [⟨0,348⟩]⟩,
    ⟨240, [⟨0,353⟩]⟩,
    ⟨240, [⟨0,358⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_416 : Segment quarter 77 416 448 19765 :=
  Segment.checked 416 448 19765 [
    ⟨239, [⟨0,363⟩]⟩, ⟨239, [⟨0,367⟩]⟩,
    ⟨238, [⟨0,372⟩]⟩, ⟨236, [⟨0,376⟩]⟩,
    ⟨235, [⟨0,380⟩]⟩, ⟨233, [⟨0,385⟩]⟩,
    ⟨232, [⟨0,389⟩]⟩, ⟨230, [⟨0,393⟩]⟩,
    ⟨227, [⟨0,397⟩]⟩, ⟨225, [⟨0,401⟩]⟩,
    ⟨222, [⟨0,405⟩]⟩, ⟨220, [⟨0,408⟩]⟩,
    ⟨217, [⟨0,412⟩]⟩, ⟨214, [⟨0,415⟩]⟩,
    ⟨210, [⟨0,419⟩]⟩, ⟨207, [⟨0,422⟩]⟩,
    ⟨203, [⟨0,426⟩]⟩, ⟨199, [⟨0,429⟩]⟩,
    ⟨195, [⟨0,432⟩]⟩, ⟨191, [⟨0,435⟩]⟩,
    ⟨186, [⟨0,438⟩]⟩, ⟨182, [⟨0,441⟩]⟩,
    ⟨177, [⟨0,444⟩]⟩, ⟨172, [⟨0,446⟩]⟩,
    ⟨167, [⟨0,449⟩]⟩, ⟨162, [⟨0,452⟩]⟩,
    ⟨156, [⟨0,454⟩]⟩, ⟨151, [⟨0,457⟩]⟩,
    ⟨145, [⟨0,459⟩]⟩, ⟨139, [⟨0,461⟩]⟩,
    ⟨133, [⟨0,463⟩]⟩,
    ⟨127, [⟨0,466⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_448 : Segment quarter 77 448 480 15717 :=
  Segment.checked 448 480 15717 [
    ⟨120, [⟨0,468⟩]⟩, ⟨113, [⟨0,469⟩]⟩,
    ⟨106, [⟨0,471⟩]⟩, ⟨99, [⟨0,473⟩]⟩,
    ⟨91, [⟨0,475⟩]⟩, ⟨83, [⟨6,476⟩]⟩,
    ⟨75, [⟨9,478⟩]⟩, ⟨66, [⟨11,479⟩]⟩,
    ⟨56, [⟨12,481⟩]⟩, ⟨45, [⟨12,482⟩]⟩,
    ⟨30, [⟨12,483⟩]⟩, ⟨0, [⟨13,485⟩]⟩,
    ⟨0, [⟨13,486⟩]⟩, ⟨0, [⟨13,487⟩]⟩,
    ⟨0, [⟨14,487⟩]⟩, ⟨0, [⟨15,488⟩]⟩,
    ⟨0, [⟨16,489⟩]⟩, ⟨0, [⟨17,490⟩]⟩,
    ⟨0, [⟨19,490⟩]⟩, ⟨0, [⟨21,491⟩]⟩,
    ⟨0, [⟨23,491⟩]⟩, ⟨0, [⟨26,491⟩]⟩,
    ⟨0, [⟨28,492⟩]⟩, ⟨0, [⟨31,492⟩]⟩,
    ⟨0, [⟨34,492⟩]⟩, ⟨0, [⟨38,492⟩]⟩,
    ⟨0, [⟨41,492⟩]⟩, ⟨0, [⟨45,491⟩]⟩,
    ⟨0, [⟨49,491⟩]⟩, ⟨0, [⟨53,491⟩]⟩,
    ⟨0, [⟨57,490⟩]⟩,
    ⟨0, [⟨62,490⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment077_480 : Segment quarter 77 480 512 18843 :=
  Segment.checked 480 512 18843 [
    ⟨0, [⟨67,489⟩]⟩, ⟨0, [⟨72,488⟩]⟩,
    ⟨28, [⟨0,3⟩, ⟨77,488⟩]⟩, ⟨43, [⟨0,33⟩, ⟨83,487⟩]⟩,
    ⟨55, [⟨0,46⟩, ⟨88,486⟩]⟩, ⟨66, [⟨0,56⟩, ⟨94,485⟩]⟩,
    ⟨75, [⟨0,64⟩, ⟨99,484⟩]⟩, ⟨84, [⟨0,71⟩, ⟨104,483⟩]⟩,
    ⟨93, [⟨0,77⟩, ⟨109,481⟩]⟩, ⟨101, [⟨0,84⟩, ⟨113,480⟩]⟩,
    ⟨109, [⟨0,90⟩, ⟨117,479⟩]⟩, ⟨116, [⟨0,96⟩, ⟨120,477⟩]⟩,
    ⟨124, [⟨0,103⟩, ⟨121,476⟩]⟩, ⟨131, [⟨0,111⟩, ⟨121,144⟩, ⟨144,474⟩]⟩,
    ⟨138, [⟨0,120⟩, ⟨120,132⟩, ⟨132,473⟩]⟩, ⟨145, [⟨0,120⟩, ⟨120,144⟩, ⟨144,471⟩]⟩,
    ⟨152, [⟨0,120⟩, ⟨120,144⟩, ⟨144,469⟩]⟩, ⟨158, [⟨0,120⟩, ⟨120,144⟩, ⟨144,467⟩]⟩,
    ⟨165, [⟨0,96⟩, ⟨96,144⟩, ⟨144,466⟩]⟩, ⟨171, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩,
    ⟨177, [⟨0,144⟩, ⟨144,192⟩, ⟨192,462⟩]⟩, ⟨183, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩,
    ⟨189, [⟨0,144⟩, ⟨144,192⟩, ⟨192,457⟩]⟩, ⟨195, [⟨0,144⟩, ⟨144,192⟩, ⟨192,455⟩]⟩,
    ⟨200, [⟨0,96⟩, ⟨96,192⟩, ⟨192,453⟩]⟩, ⟨205, [⟨0,96⟩, ⟨96,192⟩, ⟨192,450⟩]⟩,
    ⟨211, [⟨0,96⟩, ⟨96,192⟩, ⟨192,448⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,435⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row077 : Segment quarter 77 0 512 148555 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment077_000 segment077_032) (Segment.join segment077_064 segment077_096)) (Segment.join (Segment.join segment077_128 segment077_160) (Segment.join segment077_192 segment077_224))) (Segment.join (Segment.join (Segment.join segment077_256 segment077_288) (Segment.join segment077_320 segment077_352)) (Segment.join (Segment.join segment077_384 segment077_416) (Segment.join segment077_448 segment077_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_000 : Segment quarter 78 0 32 20947 :=
  Segment.checked 0 32 20947 [
    ⟨241, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,384⟩, ⟨384,427⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,421⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,418⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,415⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,412⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,388⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,385⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,377⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,346⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,329⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,325⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,316⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_032 : Segment quarter 78 32 64 15827 :=
  Segment.checked 32 64 15827 [
    ⟨282, [⟨0,288⟩, ⟨288,312⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,307⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,302⟩]⟩, ⟨276, [⟨0,297⟩, ⟨297,298⟩]⟩,
    ⟨273, [⟨0,293⟩]⟩, ⟨270, [⟨0,288⟩]⟩,
    ⟨267, [⟨0,283⟩]⟩, ⟨264, [⟨0,278⟩]⟩,
    ⟨261, [⟨0,273⟩]⟩, ⟨257, [⟨0,268⟩]⟩,
    ⟨254, [⟨0,263⟩]⟩, ⟨250, [⟨0,258⟩]⟩,
    ⟨246, [⟨0,253⟩]⟩, ⟨241, [⟨0,248⟩]⟩,
    ⟨237, [⟨0,243⟩]⟩, ⟨232, [⟨0,238⟩]⟩,
    ⟨227, [⟨0,232⟩]⟩, ⟨222, [⟨0,227⟩]⟩,
    ⟨216, [⟨0,222⟩]⟩, ⟨211, [⟨0,217⟩, ⟨271,297⟩]⟩,
    ⟨205, [⟨0,211⟩, ⟨259,308⟩]⟩, ⟨199, [⟨0,205⟩, ⟨251,316⟩]⟩,
    ⟨193, [⟨0,199⟩, ⟨244,322⟩]⟩, ⟨186, [⟨0,193⟩, ⟨237,327⟩]⟩,
    ⟨179, [⟨0,187⟩, ⟨231,332⟩]⟩, ⟨172, [⟨0,180⟩, ⟨225,337⟩]⟩,
    ⟨165, [⟨0,173⟩, ⟨220,341⟩]⟩, ⟨157, [⟨0,166⟩, ⟨214,345⟩]⟩,
    ⟨149, [⟨0,159⟩, ⟨209,349⟩]⟩, ⟨141, [⟨0,150⟩, ⟨204,352⟩]⟩,
    ⟨132, [⟨0,142⟩, ⟨199,355⟩]⟩,
    ⟨123, [⟨0,132⟩, ⟨194,359⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_064 : Segment quarter 78 64 96 9705 :=
  Segment.checked 64 96 9705 [
    ⟨113, [⟨0,122⟩, ⟨189,362⟩]⟩, ⟨102, [⟨0,111⟩, ⟨184,365⟩]⟩,
    ⟨90, [⟨0,99⟩, ⟨179,367⟩]⟩, ⟨76, [⟨0,84⟩, ⟨174,370⟩]⟩,
    ⟨61, [⟨0,67⟩, ⟨169,373⟩]⟩, ⟨40, [⟨0,43⟩, ⟨164,375⟩]⟩,
    ⟨0, [⟨160,378⟩]⟩, ⟨0, [⟨155,380⟩]⟩,
    ⟨0, [⟨150,382⟩]⟩, ⟨0, [⟨146,384⟩]⟩,
    ⟨0, [⟨141,386⟩]⟩, ⟨0, [⟨137,388⟩]⟩,
    ⟨0, [⟨133,390⟩]⟩, ⟨0, [⟨128,391⟩]⟩,
    ⟨0, [⟨124,393⟩]⟩, ⟨0, [⟨119,394⟩]⟩,
    ⟨0, [⟨115,396⟩]⟩, ⟨0, [⟨111,397⟩]⟩,
    ⟨0, [⟨107,398⟩]⟩, ⟨0, [⟨103,399⟩]⟩,
    ⟨0, [⟨99,400⟩]⟩, ⟨0, [⟨95,401⟩]⟩,
    ⟨0, [⟨91,402⟩]⟩, ⟨0, [⟨87,403⟩]⟩,
    ⟨0, [⟨83,404⟩]⟩, ⟨0, [⟨79,404⟩]⟩,
    ⟨0, [⟨75,405⟩]⟩, ⟨0, [⟨71,405⟩]⟩,
    ⟨0, [⟨68,405⟩]⟩, ⟨0, [⟨64,406⟩]⟩,
    ⟨0, [⟨61,406⟩]⟩,
    ⟨0, [⟨57,406⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_096 : Segment quarter 78 96 128 12525 :=
  Segment.checked 96 128 12525 [
    ⟨0, [⟨54,406⟩]⟩, ⟨0, [⟨50,406⟩]⟩,
    ⟨0, [⟨47,405⟩]⟩, ⟨0, [⟨44,405⟩]⟩,
    ⟨0, [⟨41,404⟩]⟩, ⟨0, [⟨38,404⟩]⟩,
    ⟨0, [⟨35,403⟩]⟩, ⟨0, [⟨32,403⟩]⟩,
    ⟨0, [⟨29,402⟩]⟩, ⟨0, [⟨26,401⟩]⟩,
    ⟨0, [⟨24,400⟩]⟩, ⟨0, [⟨22,399⟩]⟩,
    ⟨0, [⟨19,398⟩]⟩, ⟨0, [⟨17,396⟩]⟩,
    ⟨0, [⟨15,395⟩]⟩, ⟨0, [⟨13,393⟩]⟩,
    ⟨0, [⟨12,392⟩]⟩, ⟨0, [⟨10,390⟩]⟩,
    ⟨0, [⟨9,389⟩]⟩, ⟨0, [⟨9,387⟩]⟩,
    ⟨0, [⟨8,385⟩]⟩, ⟨0, [⟨8,383⟩]⟩,
    ⟨0, [⟨8,381⟩]⟩, ⟨22, [⟨8,379⟩]⟩,
    ⟨45, [⟨8,376⟩]⟩, ⟨60, [⟨8,374⟩]⟩,
    ⟨72, [⟨7,371⟩]⟩, ⟨83, [⟨6,369⟩]⟩,
    ⟨92, [⟨5,366⟩]⟩, ⟨100, [⟨0,363⟩]⟩,
    ⟨107, [⟨0,360⟩]⟩,
    ⟨114, [⟨0,357⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_128 : Segment quarter 78 128 160 14394 :=
  Segment.checked 128 160 14394 [
    ⟨121, [⟨0,354⟩]⟩, ⟨127, [⟨0,351⟩]⟩,
    ⟨132, [⟨0,348⟩]⟩, ⟨137, [⟨0,345⟩]⟩,
    ⟨142, [⟨0,341⟩]⟩, ⟨146, [⟨0,338⟩]⟩,
    ⟨150, [⟨0,334⟩]⟩, ⟨154, [⟨0,330⟩]⟩,
    ⟨158, [⟨0,326⟩]⟩, ⟨161, [⟨0,322⟩]⟩,
    ⟨164, [⟨0,318⟩]⟩, ⟨166, [⟨0,314⟩]⟩,
    ⟨169, [⟨0,310⟩]⟩, ⟨171, [⟨0,305⟩]⟩,
    ⟨173, [⟨0,301⟩]⟩, ⟨174, [⟨0,296⟩]⟩,
    ⟨175, [⟨0,291⟩]⟩, ⟨176, [⟨0,286⟩]⟩,
    ⟨177, [⟨0,281⟩]⟩, ⟨177, [⟨0,276⟩]⟩,
    ⟨177, [⟨0,271⟩]⟩, ⟨177, [⟨0,265⟩]⟩,
    ⟨176, [⟨0,260⟩]⟩, ⟨175, [⟨0,254⟩]⟩,
    ⟨174, [⟨0,248⟩]⟩, ⟨172, [⟨0,242⟩]⟩,
    ⟨170, [⟨0,235⟩]⟩, ⟨168, [⟨0,229⟩]⟩,
    ⟨165, [⟨0,222⟩]⟩, ⟨162, [⟨0,215⟩]⟩,
    ⟨158, [⟨0,208⟩]⟩,
    ⟨154, [⟨0,200⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_160 : Segment quarter 78 160 192 3004 :=
  Segment.checked 160 192 3004 [
    ⟨150, [⟨0,193⟩]⟩, ⟨145, [⟨0,184⟩]⟩,
    ⟨140, [⟨0,176⟩]⟩, ⟨134, [⟨0,167⟩]⟩,
    ⟨128, [⟨0,157⟩]⟩, ⟨121, [⟨0,147⟩]⟩,
    ⟨113, [⟨0,137⟩]⟩, ⟨104, [⟨0,125⟩]⟩,
    ⟨94, [⟨0,112⟩]⟩, ⟨83, [⟨0,97⟩]⟩,
    ⟨69, [⟨0,80⟩]⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨20, [⟨0,19⟩]⟩, ⟨0, []⟩,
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
theorem segment078_192 : Segment quarter 78 192 224 0 :=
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
theorem segment078_224 : Segment quarter 78 224 256 0 :=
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
theorem segment078_256 : Segment quarter 78 256 288 789 :=
  Segment.checked 256 288 789 [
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
    ⟨0, []⟩, ⟨23, []⟩,
    ⟨32, []⟩, ⟨38, []⟩,
    ⟨42, [⟨31,46⟩]⟩, ⟨44, [⟨26,58⟩]⟩,
    ⟨44, [⟨24,66⟩]⟩, ⟨43, [⟨23,73⟩]⟩,
    ⟨40, [⟨22,79⟩]⟩, ⟨36, [⟨22,84⟩]⟩,
    ⟨29, [⟨21,89⟩]⟩,
    ⟨19, [⟨20,93⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_288 : Segment quarter 78 288 320 1227 :=
  Segment.checked 288 320 1227 [
    ⟨0, [⟨20,97⟩]⟩, ⟨0, [⟨19,101⟩]⟩,
    ⟨0, [⟨19,104⟩]⟩, ⟨0, [⟨19,106⟩]⟩,
    ⟨0, [⟨19,109⟩]⟩, ⟨0, [⟨20,111⟩]⟩,
    ⟨0, [⟨22,112⟩]⟩, ⟨0, [⟨24,114⟩]⟩,
    ⟨0, [⟨27,115⟩]⟩, ⟨0, [⟨31,116⟩]⟩,
    ⟨0, [⟨35,116⟩]⟩, ⟨0, [⟨40,115⟩]⟩,
    ⟨0, [⟨45,114⟩]⟩, ⟨0, [⟨52,111⟩]⟩,
    ⟨0, [⟨60,108⟩]⟩, ⟨0, [⟨71,101⟩]⟩,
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
theorem segment078_320 : Segment quarter 78 320 352 0 :=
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
theorem segment078_352 : Segment quarter 78 352 384 845 :=
  Segment.checked 352 384 845 [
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
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨65, [⟨0,74⟩]⟩, ⟨82, [⟨0,95⟩]⟩,
    ⟨97, [⟨0,112⟩]⟩,
    ⟨110, [⟨0,127⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_384 : Segment quarter 78 384 416 15062 :=
  Segment.checked 384 416 15062 [
    ⟨121, [⟨0,140⟩]⟩, ⟨131, [⟨0,152⟩]⟩,
    ⟨140, [⟨0,164⟩]⟩, ⟨148, [⟨0,174⟩]⟩,
    ⟨156, [⟨0,184⟩]⟩, ⟨164, [⟨0,194⟩]⟩,
    ⟨170, [⟨0,203⟩]⟩, ⟨177, [⟨0,211⟩]⟩,
    ⟨183, [⟨0,220⟩]⟩, ⟨188, [⟨0,228⟩]⟩,
    ⟨194, [⟨0,235⟩]⟩, ⟨199, [⟨0,243⟩]⟩,
    ⟨203, [⟨0,250⟩]⟩, ⟨207, [⟨0,257⟩]⟩,
    ⟨211, [⟨0,264⟩]⟩, ⟨215, [⟨0,271⟩]⟩,
    ⟨219, [⟨0,277⟩]⟩, ⟨222, [⟨0,284⟩]⟩,
    ⟨225, [⟨0,290⟩]⟩, ⟨227, [⟨0,296⟩]⟩,
    ⟨230, [⟨0,302⟩]⟩, ⟨232, [⟨0,308⟩]⟩,
    ⟨234, [⟨0,313⟩]⟩, ⟨235, [⟨0,319⟩]⟩,
    ⟨237, [⟨0,325⟩]⟩, ⟨238, [⟨0,330⟩]⟩,
    ⟨239, [⟨0,335⟩]⟩, ⟨239, [⟨0,340⟩]⟩,
    ⟨240, [⟨0,345⟩]⟩, ⟨240, [⟨0,350⟩]⟩,
    ⟨240, [⟨0,355⟩]⟩,
    ⟨239, [⟨0,360⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_416 : Segment quarter 78 416 448 19721 :=
  Segment.checked 416 448 19721 [
    ⟨238, [⟨0,364⟩]⟩, ⟨238, [⟨0,369⟩]⟩,
    ⟨236, [⟨0,373⟩]⟩, ⟨235, [⟨0,378⟩]⟩,
    ⟨234, [⟨0,382⟩]⟩, ⟨232, [⟨0,386⟩]⟩,
    ⟨230, [⟨0,390⟩]⟩, ⟨228, [⟨0,394⟩]⟩,
    ⟨226, [⟨0,398⟩]⟩, ⟨223, [⟨0,402⟩]⟩,
    ⟨220, [⟨0,406⟩]⟩, ⟨218, [⟨0,410⟩]⟩,
    ⟨215, [⟨0,413⟩]⟩, ⟨211, [⟨0,417⟩]⟩,
    ⟨208, [⟨0,420⟩]⟩, ⟨204, [⟨0,423⟩]⟩,
    ⟨201, [⟨0,427⟩]⟩, ⟨197, [⟨0,430⟩]⟩,
    ⟨192, [⟨0,433⟩]⟩, ⟨188, [⟨0,436⟩]⟩,
    ⟨184, [⟨0,439⟩]⟩, ⟨179, [⟨0,442⟩]⟩,
    ⟨174, [⟨0,445⟩]⟩, ⟨169, [⟨0,447⟩]⟩,
    ⟨164, [⟨0,450⟩]⟩, ⟨159, [⟨0,452⟩]⟩,
    ⟨153, [⟨0,455⟩]⟩, ⟨147, [⟨0,457⟩]⟩,
    ⟨141, [⟨0,460⟩]⟩, ⟨135, [⟨0,462⟩]⟩,
    ⟨129, [⟨0,464⟩]⟩,
    ⟨123, [⟨0,466⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_448 : Segment quarter 78 448 480 15607 :=
  Segment.checked 448 480 15607 [
    ⟨116, [⟨0,468⟩]⟩, ⟨109, [⟨0,470⟩]⟩,
    ⟨102, [⟨0,472⟩]⟩, ⟨94, [⟨0,474⟩]⟩,
    ⟨86, [⟨5,475⟩]⟩, ⟨78, [⟨8,477⟩]⟩,
    ⟨69, [⟨10,478⟩]⟩, ⟨60, [⟨11,480⟩]⟩,
    ⟨49, [⟨12,481⟩]⟩, ⟨36, [⟨12,482⟩]⟩,
    ⟨17, [⟨12,483⟩]⟩, ⟨0, [⟨13,485⟩]⟩,
    ⟨0, [⟨13,486⟩]⟩, ⟨0, [⟨13,486⟩]⟩,
    ⟨0, [⟨14,487⟩]⟩, ⟨0, [⟨15,488⟩]⟩,
    ⟨0, [⟨16,489⟩]⟩, ⟨0, [⟨18,489⟩]⟩,
    ⟨0, [⟨20,490⟩]⟩, ⟨0, [⟨22,490⟩]⟩,
    ⟨0, [⟨25,491⟩]⟩, ⟨0, [⟨27,491⟩]⟩,
    ⟨0, [⟨30,491⟩]⟩, ⟨0, [⟨33,491⟩]⟩,
    ⟨0, [⟨36,491⟩]⟩, ⟨0, [⟨40,491⟩]⟩,
    ⟨0, [⟨43,491⟩]⟩, ⟨0, [⟨47,491⟩]⟩,
    ⟨0, [⟨51,490⟩]⟩, ⟨0, [⟨55,490⟩]⟩,
    ⟨0, [⟨60,489⟩]⟩,
    ⟨0, [⟨64,489⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment078_480 : Segment quarter 78 480 512 18936 :=
  Segment.checked 480 512 18936 [
    ⟨0, [⟨69,488⟩]⟩, ⟨12, [⟨75,487⟩]⟩,
    ⟨35, [⟨0,22⟩, ⟨80,487⟩]⟩, ⟨48, [⟨0,39⟩, ⟨86,486⟩]⟩,
    ⟨60, [⟨0,51⟩, ⟨91,485⟩]⟩, ⟨70, [⟨0,60⟩, ⟨97,484⟩]⟩,
    ⟨79, [⟨0,67⟩, ⟨102,483⟩]⟩, ⟨88, [⟨0,74⟩, ⟨107,482⟩]⟩,
    ⟨96, [⟨0,81⟩, ⟨112,480⟩]⟩, ⟨105, [⟨0,87⟩, ⟨116,479⟩]⟩,
    ⟨112, [⟨0,93⟩, ⟨119,478⟩]⟩, ⟨120, [⟨0,100⟩, ⟨122,476⟩]⟩,
    ⟨127, [⟨0,107⟩, ⟨122,475⟩]⟩, ⟨134, [⟨0,115⟩, ⟨121,132⟩, ⟨132,473⟩]⟩,
    ⟨141, [⟨0,120⟩, ⟨120,132⟩, ⟨132,471⟩]⟩, ⟨148, [⟨0,120⟩, ⟨120,144⟩, ⟨144,470⟩]⟩,
    ⟨155, [⟨0,120⟩, ⟨120,144⟩, ⟨144,468⟩]⟩, ⟨161, [⟨0,96⟩, ⟨96,144⟩, ⟨144,466⟩]⟩,
    ⟨168, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩, ⟨174, [⟨0,144⟩, ⟨144,192⟩, ⟨192,462⟩]⟩,
    ⟨180, [⟨0,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩, ⟨186, [⟨0,144⟩, ⟨144,192⟩, ⟨192,458⟩]⟩,
    ⟨192, [⟨0,144⟩, ⟨144,192⟩, ⟨192,456⟩]⟩, ⟨197, [⟨0,144⟩, ⟨144,192⟩, ⟨192,453⟩]⟩,
    ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,451⟩]⟩, ⟨208, [⟨0,96⟩, ⟨96,192⟩, ⟨192,449⟩]⟩,
    ⟨213, [⟨0,96⟩, ⟨96,192⟩, ⟨192,446⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,433⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row078 : Segment quarter 78 0 512 148589 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment078_000 segment078_032) (Segment.join segment078_064 segment078_096)) (Segment.join (Segment.join segment078_128 segment078_160) (Segment.join segment078_192 segment078_224))) (Segment.join (Segment.join (Segment.join segment078_256 segment078_288) (Segment.join segment078_320 segment078_352)) (Segment.join (Segment.join segment078_384 segment078_416) (Segment.join segment078_448 segment078_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_000 : Segment quarter 79 0 32 20894 :=
  Segment.checked 0 32 20894 [
    ⟨243, [⟨0,192⟩, ⟨192,408⟩, ⟨408,428⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,407⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,390⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,386⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,382⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,379⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,375⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,335⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,331⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,322⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,318⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,313⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_032 : Segment quarter 79 32 64 15813 :=
  Segment.checked 32 64 15813 [
    ⟨282, [⟨0,288⟩, ⟨288,309⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,304⟩]⟩,
    ⟨277, [⟨0,297⟩, ⟨297,299⟩]⟩, ⟨275, [⟨0,295⟩]⟩,
    ⟨272, [⟨0,290⟩]⟩, ⟨269, [⟨0,285⟩]⟩,
    ⟨266, [⟨0,280⟩]⟩, ⟨263, [⟨0,275⟩]⟩,
    ⟨259, [⟨0,270⟩]⟩, ⟨256, [⟨0,265⟩]⟩,
    ⟨252, [⟨0,260⟩]⟩, ⟨248, [⟨0,255⟩]⟩,
    ⟨244, [⟨0,250⟩]⟩, ⟨239, [⟨0,245⟩]⟩,
    ⟨235, [⟨0,240⟩]⟩, ⟨230, [⟨0,235⟩]⟩,
    ⟨225, [⟨0,230⟩]⟩, ⟨219, [⟨0,224⟩]⟩,
    ⟨214, [⟨0,219⟩, ⟨272,297⟩]⟩, ⟨208, [⟨0,214⟩, ⟨261,308⟩]⟩,
    ⟨202, [⟨0,208⟩, ⟨252,316⟩]⟩, ⟨196, [⟨0,202⟩, ⟨245,322⟩]⟩,
    ⟨190, [⟨0,196⟩, ⟨239,327⟩]⟩, ⟨183, [⟨0,190⟩, ⟨233,332⟩]⟩,
    ⟨176, [⟨0,184⟩, ⟨227,337⟩]⟩, ⟨169, [⟨0,177⟩, ⟨221,341⟩]⟩,
    ⟨162, [⟨0,170⟩, ⟨216,345⟩]⟩, ⟨154, [⟨0,163⟩, ⟨210,349⟩]⟩,
    ⟨146, [⟨0,155⟩, ⟨205,352⟩]⟩, ⟨137, [⟨0,147⟩, ⟨200,356⟩]⟩,
    ⟨128, [⟨0,138⟩, ⟨195,359⟩]⟩,
    ⟨118, [⟨0,128⟩, ⟨190,362⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_064 : Segment quarter 79 64 96 9779 :=
  Segment.checked 64 96 9779 [
    ⟨108, [⟨0,118⟩, ⟨185,365⟩]⟩, ⟨97, [⟨0,106⟩, ⟨180,368⟩]⟩,
    ⟨85, [⟨0,93⟩, ⟨175,371⟩]⟩, ⟨70, [⟨0,78⟩, ⟨171,373⟩]⟩,
    ⟨53, [⟨0,58⟩, ⟨166,376⟩]⟩, ⟨27, [⟨0,28⟩, ⟨161,378⟩]⟩,
    ⟨0, [⟨157,380⟩]⟩, ⟨0, [⟨152,382⟩]⟩,
    ⟨0, [⟨147,385⟩]⟩, ⟨0, [⟨143,386⟩]⟩,
    ⟨0, [⟨138,388⟩]⟩, ⟨0, [⟨134,390⟩]⟩,
    ⟨0, [⟨130,392⟩]⟩, ⟨0, [⟨125,393⟩]⟩,
    ⟨0, [⟨121,395⟩]⟩, ⟨0, [⟨117,396⟩]⟩,
    ⟨0, [⟨112,398⟩]⟩, ⟨0, [⟨108,399⟩]⟩,
    ⟨0, [⟨104,400⟩]⟩, ⟨0, [⟨100,401⟩]⟩,
    ⟨0, [⟨96,402⟩]⟩, ⟨0, [⟨92,403⟩]⟩,
    ⟨0, [⟨88,404⟩]⟩, ⟨0, [⟨84,405⟩]⟩,
    ⟨0, [⟨80,405⟩]⟩, ⟨0, [⟨76,406⟩]⟩,
    ⟨0, [⟨73,406⟩]⟩, ⟨0, [⟨69,407⟩]⟩,
    ⟨0, [⟨65,407⟩]⟩, ⟨0, [⟨62,407⟩]⟩,
    ⟨0, [⟨58,407⟩]⟩,
    ⟨0, [⟨55,407⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_096 : Segment quarter 79 96 128 12639 :=
  Segment.checked 96 128 12639 [
    ⟨0, [⟨51,407⟩]⟩, ⟨0, [⟨48,407⟩]⟩,
    ⟨0, [⟨45,406⟩]⟩, ⟨0, [⟨42,406⟩]⟩,
    ⟨0, [⟨39,405⟩]⟩, ⟨0, [⟨36,405⟩]⟩,
    ⟨0, [⟨33,404⟩]⟩, ⟨0, [⟨30,403⟩]⟩,
    ⟨0, [⟨27,402⟩]⟩, ⟨0, [⟨25,401⟩]⟩,
    ⟨0, [⟨22,400⟩]⟩, ⟨0, [⟨20,399⟩]⟩,
    ⟨0, [⟨18,398⟩]⟩, ⟨0, [⟨16,397⟩]⟩,
    ⟨0, [⟨14,395⟩]⟩, ⟨0, [⟨12,394⟩]⟩,
    ⟨0, [⟨11,392⟩]⟩, ⟨0, [⟨10,391⟩]⟩,
    ⟨0, [⟨9,389⟩]⟩, ⟨0, [⟨8,387⟩]⟩,
    ⟨0, [⟨8,385⟩]⟩, ⟨0, [⟨8,383⟩]⟩,
    ⟨0, [⟨8,381⟩]⟩, ⟨39, [⟨8,378⟩]⟩,
    ⟨56, [⟨8,376⟩]⟩, ⟨69, [⟨7,374⟩]⟩,
    ⟨79, [⟨7,371⟩]⟩, ⟨89, [⟨5,368⟩]⟩,
    ⟨97, [⟨1,366⟩]⟩, ⟨105, [⟨0,363⟩]⟩,
    ⟨112, [⟨0,360⟩]⟩,
    ⟨119, [⟨0,357⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_128 : Segment quarter 79 128 160 14392 :=
  Segment.checked 128 160 14392 [
    ⟨125, [⟨0,354⟩]⟩, ⟨130, [⟨0,351⟩]⟩,
    ⟨136, [⟨0,347⟩]⟩, ⟨141, [⟨0,344⟩]⟩,
    ⟨145, [⟨0,340⟩]⟩, ⟨149, [⟨0,337⟩]⟩,
    ⟨153, [⟨0,333⟩]⟩, ⟨157, [⟨0,329⟩]⟩,
    ⟨160, [⟨0,325⟩]⟩, ⟨163, [⟨0,321⟩]⟩,
    ⟨166, [⟨0,317⟩]⟩, ⟨168, [⟨0,313⟩]⟩,
    ⟨171, [⟨0,308⟩]⟩, ⟨173, [⟨0,304⟩]⟩,
    ⟨174, [⟨0,299⟩]⟩, ⟨176, [⟨0,295⟩]⟩,
    ⟨177, [⟨0,290⟩]⟩, ⟨177, [⟨0,285⟩]⟩,
    ⟨178, [⟨0,280⟩]⟩, ⟨178, [⟨0,274⟩]⟩,
    ⟨178, [⟨0,269⟩]⟩, ⟨177, [⟨0,263⟩]⟩,
    ⟨177, [⟨0,258⟩]⟩, ⟨175, [⟨0,252⟩]⟩,
    ⟨174, [⟨0,246⟩]⟩, ⟨172, [⟨0,240⟩]⟩,
    ⟨170, [⟨0,233⟩]⟩, ⟨167, [⟨0,227⟩]⟩,
    ⟨164, [⟨0,220⟩]⟩, ⟨161, [⟨0,213⟩]⟩,
    ⟨157, [⟨0,205⟩]⟩,
    ⟨153, [⟨0,198⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_160 : Segment quarter 79 160 192 2863 :=
  Segment.checked 160 192 2863 [
    ⟨149, [⟨0,190⟩]⟩, ⟨144, [⟨0,181⟩]⟩,
    ⟨138, [⟨0,173⟩]⟩, ⟨132, [⟨0,163⟩]⟩,
    ⟨126, [⟨0,154⟩]⟩, ⟨118, [⟨0,143⟩]⟩,
    ⟨110, [⟨0,132⟩]⟩, ⟨101, [⟨0,120⟩]⟩,
    ⟨90, [⟨0,106⟩]⟩, ⟨78, [⟨0,91⟩]⟩,
    ⟨63, [⟨0,72⟩]⟩, ⟨42, [⟨0,47⟩]⟩,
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
theorem segment079_192 : Segment quarter 79 192 224 0 :=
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
theorem segment079_224 : Segment quarter 79 224 256 0 :=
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
theorem segment079_256 : Segment quarter 79 256 288 789 :=
  Segment.checked 256 288 789 [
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
    ⟨14, []⟩, ⟨27, []⟩,
    ⟨34, []⟩, ⟨39, []⟩,
    ⟨42, [⟨29,50⟩]⟩, ⟨44, [⟨26,61⟩]⟩,
    ⟨43, [⟨24,68⟩]⟩, ⟨40, [⟨23,75⟩]⟩,
    ⟨37, [⟨23,80⟩]⟩, ⟨31, [⟨22,85⟩]⟩,
    ⟨23, [⟨21,90⟩]⟩,
    ⟨0, [⟨20,94⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_288 : Segment quarter 79 288 320 1114 :=
  Segment.checked 288 320 1114 [
    ⟨0, [⟨20,97⟩]⟩, ⟨0, [⟨19,100⟩]⟩,
    ⟨0, [⟨19,103⟩]⟩, ⟨0, [⟨19,106⟩]⟩,
    ⟨0, [⟨20,108⟩]⟩, ⟨0, [⟨22,110⟩]⟩,
    ⟨0, [⟨24,111⟩]⟩, ⟨0, [⟨27,112⟩]⟩,
    ⟨0, [⟨30,113⟩]⟩, ⟨0, [⟨34,113⟩]⟩,
    ⟨0, [⟨39,113⟩]⟩, ⟨0, [⟨44,111⟩]⟩,
    ⟨0, [⟨51,109⟩]⟩, ⟨0, [⟨59,106⟩]⟩,
    ⟨0, [⟨70,99⟩]⟩, ⟨0, []⟩,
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
theorem segment079_320 : Segment quarter 79 320 352 0 :=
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
theorem segment079_352 : Segment quarter 79 352 384 921 :=
  Segment.checked 352 384 921 [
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
    ⟨0, []⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨102, [⟨0,118⟩]⟩,
    ⟨114, [⟨0,132⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_384 : Segment quarter 79 384 416 15188 :=
  Segment.checked 384 416 15188 [
    ⟨125, [⟨0,145⟩]⟩, ⟨134, [⟨0,157⟩]⟩,
    ⟨143, [⟨0,168⟩]⟩, ⟨152, [⟨0,178⟩]⟩,
    ⟨159, [⟨0,188⟩]⟩, ⟨166, [⟨0,197⟩]⟩,
    ⟨173, [⟨0,206⟩]⟩, ⟨179, [⟨0,215⟩]⟩,
    ⟨185, [⟨0,223⟩]⟩, ⟨190, [⟨0,231⟩]⟩,
    ⟨195, [⟨0,238⟩]⟩, ⟨200, [⟨0,246⟩]⟩,
    ⟨205, [⟨0,253⟩]⟩, ⟨209, [⟨0,260⟩]⟩,
    ⟨213, [⟨0,267⟩]⟩, ⟨216, [⟨0,273⟩]⟩,
    ⟨220, [⟨0,280⟩]⟩, ⟨223, [⟨0,286⟩]⟩,
    ⟨225, [⟨0,292⟩]⟩, ⟨228, [⟨0,298⟩]⟩,
    ⟨230, [⟨0,304⟩]⟩, ⟨232, [⟨0,310⟩]⟩,
    ⟨234, [⟨0,316⟩]⟩, ⟨236, [⟨0,321⟩]⟩,
    ⟨237, [⟨0,327⟩]⟩, ⟨238, [⟨0,332⟩]⟩,
    ⟨239, [⟨0,337⟩]⟩, ⟨239, [⟨0,342⟩]⟩,
    ⟨239, [⟨0,347⟩]⟩, ⟨239, [⟨0,352⟩]⟩,
    ⟨239, [⟨0,357⟩]⟩,
    ⟨238, [⟨0,362⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_416 : Segment quarter 79 416 448 19681 :=
  Segment.checked 416 448 19681 [
    ⟨238, [⟨0,366⟩]⟩, ⟨237, [⟨0,371⟩]⟩,
    ⟨235, [⟨0,375⟩]⟩, ⟨234, [⟨0,379⟩]⟩,
    ⟨232, [⟨0,384⟩]⟩, ⟨231, [⟨0,388⟩]⟩,
    ⟨229, [⟨0,392⟩]⟩, ⟨226, [⟨0,396⟩]⟩,
    ⟨224, [⟨0,400⟩]⟩, ⟨221, [⟨0,403⟩]⟩,
    ⟨219, [⟨0,407⟩]⟩, ⟨216, [⟨0,411⟩]⟩,
    ⟨212, [⟨0,414⟩]⟩, ⟨209, [⟨0,418⟩]⟩,
    ⟨206, [⟨0,421⟩]⟩, ⟨202, [⟨0,425⟩]⟩,
    ⟨198, [⟨0,428⟩]⟩, ⟨194, [⟨0,431⟩]⟩,
    ⟨190, [⟨0,434⟩]⟩, ⟨185, [⟨0,437⟩]⟩,
    ⟨181, [⟨0,440⟩]⟩, ⟨176, [⟨0,443⟩]⟩,
    ⟨171, [⟨0,445⟩]⟩, ⟨166, [⟨0,448⟩]⟩,
    ⟨161, [⟨0,451⟩]⟩, ⟨155, [⟨0,453⟩]⟩,
    ⟨149, [⟨0,456⟩]⟩, ⟨144, [⟨0,458⟩]⟩,
    ⟨138, [⟨0,460⟩]⟩, ⟨131, [⟨0,462⟩]⟩,
    ⟨125, [⟨0,465⟩]⟩,
    ⟨118, [⟨0,467⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_448 : Segment quarter 79 448 480 15485 :=
  Segment.checked 448 480 15485 [
    ⟨112, [⟨0,469⟩]⟩, ⟨104, [⟨0,470⟩]⟩,
    ⟨97, [⟨0,472⟩]⟩, ⟨89, [⟨0,474⟩]⟩,
    ⟨81, [⟨7,475⟩]⟩, ⟨72, [⟨10,477⟩]⟩,
    ⟨63, [⟨11,478⟩]⟩, ⟨53, [⟨12,480⟩]⟩,
    ⟨41, [⟨12,481⟩]⟩, ⟨25, [⟨12,482⟩]⟩,
    ⟨0, [⟨12,484⟩]⟩, ⟨0, [⟨13,485⟩]⟩,
    ⟨0, [⟨13,486⟩]⟩, ⟨0, [⟨14,486⟩]⟩,
    ⟨0, [⟨15,487⟩]⟩, ⟨0, [⟨16,488⟩]⟩,
    ⟨0, [⟨17,489⟩]⟩, ⟨0, [⟨19,489⟩]⟩,
    ⟨0, [⟨21,490⟩]⟩, ⟨0, [⟨23,490⟩]⟩,
    ⟨0, [⟨26,490⟩]⟩, ⟨0, [⟨29,490⟩]⟩,
    ⟨0, [⟨32,491⟩]⟩, ⟨0, [⟨35,491⟩]⟩,
    ⟨0, [⟨38,491⟩]⟩, ⟨0, [⟨42,490⟩]⟩,
    ⟨0, [⟨45,490⟩]⟩, ⟨0, [⟨49,490⟩]⟩,
    ⟨0, [⟨53,490⟩]⟩, ⟨0, [⟨58,489⟩]⟩,
    ⟨0, [⟨62,489⟩]⟩,
    ⟨0, [⟨67,488⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment079_480 : Segment quarter 79 480 512 19021 :=
  Segment.checked 480 512 19021 [
    ⟨0, [⟨72,487⟩]⟩, ⟨24, [⟨77,487⟩]⟩,
    ⟨41, [⟨0,31⟩, ⟨83,486⟩]⟩, ⟨53, [⟨0,45⟩, ⟨88,485⟩]⟩,
    ⟨64, [⟨0,55⟩, ⟨94,484⟩]⟩, ⟨74, [⟨0,64⟩, ⟨99,483⟩]⟩,
    ⟨83, [⟨0,71⟩, ⟨105,482⟩]⟩, ⟨92, [⟨0,78⟩, ⟨109,480⟩]⟩,
    ⟨100, [⟨0,84⟩, ⟨114,479⟩]⟩, ⟨108, [⟨0,90⟩, ⟨118,478⟩]⟩,
    ⟨116, [⟨0,97⟩, ⟨122,476⟩]⟩, ⟨123, [⟨0,103⟩, ⟨124,475⟩]⟩,
    ⟨131, [⟨0,110⟩, ⟨124,473⟩]⟩, ⟨138, [⟨0,120⟩, ⟨120,126⟩, ⟨126,144⟩, ⟨144,472⟩]⟩,
    ⟨145, [⟨0,120⟩, ⟨120,132⟩, ⟨132,192⟩, ⟨192,470⟩]⟩, ⟨151, [⟨0,120⟩, ⟨120,144⟩, ⟨144,468⟩]⟩,
    ⟨158, [⟨0,120⟩, ⟨120,144⟩, ⟨144,466⟩]⟩, ⟨164, [⟨0,96⟩, ⟨96,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩,
    ⟨171, [⟨0,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩, ⟨177, [⟨0,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩,
    ⟨183, [⟨0,144⟩, ⟨144,192⟩, ⟨192,458⟩]⟩, ⟨189, [⟨0,144⟩, ⟨144,192⟩, ⟨192,456⟩]⟩,
    ⟨194, [⟨0,144⟩, ⟨144,192⟩, ⟨192,454⟩]⟩, ⟨200, [⟨0,144⟩, ⟨144,192⟩, ⟨192,452⟩]⟩,
    ⟨205, [⟨0,96⟩, ⟨96,192⟩, ⟨192,449⟩]⟩, ⟨211, [⟨0,96⟩, ⟨96,192⟩, ⟨192,447⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,431⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row079 : Segment quarter 79 0 512 148579 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment079_000 segment079_032) (Segment.join segment079_064 segment079_096)) (Segment.join (Segment.join segment079_128 segment079_160) (Segment.join segment079_192 segment079_224))) (Segment.join (Segment.join (Segment.join segment079_256 segment079_288) (Segment.join segment079_320 segment079_352)) (Segment.join (Segment.join segment079_384 segment079_416) (Segment.join segment079_448 segment079_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(72:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+72
  have hk0 : 72 ≤ k := by dsimp [k]; omega
  have hk1 : k < 80 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row072,by decide⟩
    · exact ⟨_,row073,by decide⟩
    · exact ⟨_,row074,by decide⟩
    · exact ⟨_,row075,by decide⟩
    · exact ⟨_,row076,by decide⟩
    · exact ⟨_,row077,by decide⟩
    · exact ⟨_,row078,by decide⟩
    · exact ⟨_,row079,by decide⟩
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

