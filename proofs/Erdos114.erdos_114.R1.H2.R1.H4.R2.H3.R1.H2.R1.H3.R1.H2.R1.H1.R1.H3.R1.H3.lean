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
theorem segment080_000 : Segment quarter 80 0 32 20841 :=
  Segment.checked 0 32 20841 [
    ⟨245, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,411⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,384⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,380⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,373⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,332⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,328⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,324⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,319⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,315⟩]⟩,
    ⟨283, [⟨0,300⟩, ⟨300,310⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_032 : Segment quarter 80 32 64 15800 :=
  Segment.checked 32 64 15800 [
    ⟨281, [⟨0,288⟩, ⟨288,306⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,301⟩]⟩,
    ⟨276, [⟨0,294⟩, ⟨294,297⟩]⟩, ⟨274, [⟨0,292⟩]⟩,
    ⟨271, [⟨0,287⟩]⟩, ⟨268, [⟨0,282⟩]⟩,
    ⟨265, [⟨0,277⟩]⟩, ⟨261, [⟨0,272⟩]⟩,
    ⟨258, [⟨0,267⟩]⟩, ⟨254, [⟨0,262⟩]⟩,
    ⟨250, [⟨0,257⟩]⟩, ⟨246, [⟨0,252⟩]⟩,
    ⟨242, [⟨0,247⟩]⟩, ⟨237, [⟨0,242⟩]⟩,
    ⟨232, [⟨0,237⟩]⟩, ⟨228, [⟨0,232⟩]⟩,
    ⟨222, [⟨0,227⟩]⟩, ⟨217, [⟨0,221⟩, ⟨273,297⟩]⟩,
    ⟨211, [⟨0,216⟩, ⟨262,309⟩]⟩, ⟨206, [⟨0,211⟩, ⟨254,316⟩]⟩,
    ⟨200, [⟨0,205⟩, ⟨246,322⟩]⟩, ⟨193, [⟨0,199⟩, ⟨240,328⟩]⟩,
    ⟨187, [⟨0,193⟩, ⟨234,333⟩]⟩, ⟨180, [⟨0,187⟩, ⟨228,337⟩]⟩,
    ⟨173, [⟨0,181⟩, ⟨223,341⟩]⟩, ⟨166, [⟨0,174⟩, ⟨217,345⟩]⟩,
    ⟨158, [⟨0,167⟩, ⟨212,349⟩]⟩, ⟨150, [⟨0,159⟩, ⟨207,353⟩]⟩,
    ⟨142, [⟨0,151⟩, ⟨202,356⟩]⟩, ⟨133, [⟨0,143⟩, ⟨196,359⟩]⟩,
    ⟨124, [⟨0,134⟩, ⟨191,362⟩]⟩,
    ⟨114, [⟨0,124⟩, ⟨187,365⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_064 : Segment quarter 80 64 96 9820 :=
  Segment.checked 64 96 9820 [
    ⟨104, [⟨0,113⟩, ⟨182,368⟩]⟩, ⟨92, [⟨0,101⟩, ⟨177,371⟩]⟩,
    ⟨79, [⟨0,87⟩, ⟨172,374⟩]⟩, ⟨64, [⟨0,71⟩, ⟨167,376⟩]⟩,
    ⟨44, [⟨0,48⟩, ⟨163,378⟩]⟩, ⟨0, [⟨158,381⟩]⟩,
    ⟨0, [⟨153,383⟩]⟩, ⟨0, [⟨149,385⟩]⟩,
    ⟨0, [⟨144,387⟩]⟩, ⟨0, [⟨140,389⟩]⟩,
    ⟨0, [⟨135,391⟩]⟩, ⟨0, [⟨131,392⟩]⟩,
    ⟨0, [⟨127,394⟩]⟩, ⟨0, [⟨122,396⟩]⟩,
    ⟨0, [⟨118,397⟩]⟩, ⟨0, [⟨114,398⟩]⟩,
    ⟨0, [⟨110,400⟩]⟩, ⟨0, [⟨105,401⟩]⟩,
    ⟨0, [⟨101,402⟩]⟩, ⟨0, [⟨97,403⟩]⟩,
    ⟨0, [⟨93,404⟩]⟩, ⟨0, [⟨89,405⟩]⟩,
    ⟨0, [⟨85,406⟩]⟩, ⟨0, [⟨81,406⟩]⟩,
    ⟨0, [⟨78,407⟩]⟩, ⟨0, [⟨74,407⟩]⟩,
    ⟨0, [⟨70,408⟩]⟩, ⟨0, [⟨66,408⟩]⟩,
    ⟨0, [⟨63,408⟩]⟩, ⟨0, [⟨59,408⟩]⟩,
    ⟨0, [⟨56,408⟩]⟩,
    ⟨0, [⟨53,408⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_096 : Segment quarter 80 96 128 12774 :=
  Segment.checked 96 128 12774 [
    ⟨0, [⟨49,408⟩]⟩, ⟨0, [⟨46,408⟩]⟩,
    ⟨0, [⟨43,407⟩]⟩, ⟨0, [⟨40,407⟩]⟩,
    ⟨0, [⟨37,406⟩]⟩, ⟨0, [⟨34,406⟩]⟩,
    ⟨0, [⟨31,405⟩]⟩, ⟨0, [⟨28,404⟩]⟩,
    ⟨0, [⟨26,403⟩]⟩, ⟨0, [⟨23,402⟩]⟩,
    ⟨0, [⟨21,401⟩]⟩, ⟨0, [⟨19,400⟩]⟩,
    ⟨0, [⟨16,398⟩]⟩, ⟨0, [⟨15,397⟩]⟩,
    ⟨0, [⟨13,396⟩]⟩, ⟨0, [⟨11,394⟩]⟩,
    ⟨0, [⟨10,392⟩]⟩, ⟨0, [⟨9,391⟩]⟩,
    ⟨0, [⟨8,389⟩]⟩, ⟨0, [⟨8,387⟩]⟩,
    ⟨0, [⟨8,385⟩]⟩, ⟨0, [⟨8,383⟩]⟩,
    ⟨32, [⟨8,381⟩]⟩, ⟨51, [⟨8,378⟩]⟩,
    ⟨65, [⟨7,376⟩]⟩, ⟨76, [⟨7,373⟩]⟩,
    ⟨86, [⟨6,371⟩]⟩, ⟨95, [⟨3,368⟩]⟩,
    ⟨103, [⟨0,365⟩]⟩, ⟨110, [⟨0,362⟩]⟩,
    ⟨117, [⟨0,359⟩]⟩,
    ⟨123, [⟨0,356⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_128 : Segment quarter 80 128 160 14382 :=
  Segment.checked 128 160 14382 [
    ⟨129, [⟨0,353⟩]⟩, ⟨134, [⟨0,350⟩]⟩,
    ⟨139, [⟨0,347⟩]⟩, ⟨144, [⟨0,343⟩]⟩,
    ⟨148, [⟨0,340⟩]⟩, ⟨152, [⟨0,336⟩]⟩,
    ⟨156, [⟨0,332⟩]⟩, ⟨159, [⟨0,328⟩]⟩,
    ⟨163, [⟨0,324⟩]⟩, ⟨165, [⟨0,320⟩]⟩,
    ⟨168, [⟨0,316⟩]⟩, ⟨170, [⟨0,312⟩]⟩,
    ⟨172, [⟨0,307⟩]⟩, ⟨174, [⟨0,303⟩]⟩,
    ⟨176, [⟨0,298⟩]⟩, ⟨177, [⟨0,293⟩]⟩,
    ⟨178, [⟨0,288⟩]⟩, ⟨179, [⟨0,283⟩]⟩,
    ⟨179, [⟨0,278⟩]⟩, ⟨179, [⟨0,273⟩]⟩,
    ⟨179, [⟨0,267⟩]⟩, ⟨178, [⟨0,262⟩]⟩,
    ⟨177, [⟨0,256⟩]⟩, ⟨175, [⟨0,250⟩]⟩,
    ⟨174, [⟨0,244⟩]⟩, ⟨172, [⟨0,237⟩]⟩,
    ⟨169, [⟨0,231⟩]⟩, ⟨166, [⟨0,224⟩]⟩,
    ⟨163, [⟨0,217⟩]⟩, ⟨160, [⟨0,210⟩]⟩,
    ⟨156, [⟨0,203⟩]⟩,
    ⟨152, [⟨0,195⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_160 : Segment quarter 80 160 192 2744 :=
  Segment.checked 160 192 2744 [
    ⟨147, [⟨0,187⟩]⟩, ⟨142, [⟨0,178⟩]⟩,
    ⟨136, [⟨0,169⟩]⟩, ⟨130, [⟨0,160⟩]⟩,
    ⟨123, [⟨0,150⟩]⟩, ⟨115, [⟨0,139⟩]⟩,
    ⟨107, [⟨0,128⟩]⟩, ⟨97, [⟨0,115⟩]⟩,
    ⟨86, [⟨0,101⟩]⟩, ⟨72, [⟨0,84⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨29, [⟨0,31⟩]⟩,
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
theorem segment080_192 : Segment quarter 80 192 224 0 :=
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
theorem segment080_224 : Segment quarter 80 224 256 0 :=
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
theorem segment080_256 : Segment quarter 80 256 288 784 :=
  Segment.checked 256 288 784 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨20, []⟩, ⟨30, []⟩,
    ⟨36, []⟩, ⟨40, []⟩,
    ⟨42, [⟨29,54⟩]⟩, ⟨42, [⟨26,63⟩]⟩,
    ⟨41, [⟨25,70⟩]⟩, ⟨38, [⟨24,76⟩]⟩,
    ⟨33, [⟨23,81⟩]⟩, ⟨26, [⟨22,86⟩]⟩,
    ⟨12, [⟨21,90⟩]⟩,
    ⟨0, [⟨20,94⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_288 : Segment quarter 80 288 320 1011 :=
  Segment.checked 288 320 1011 [
    ⟨0, [⟨20,97⟩]⟩, ⟨0, [⟨19,100⟩]⟩,
    ⟨0, [⟨19,103⟩]⟩, ⟨0, [⟨20,105⟩]⟩,
    ⟨0, [⟨22,107⟩]⟩, ⟨0, [⟨23,108⟩]⟩,
    ⟨0, [⟨26,110⟩]⟩, ⟨0, [⟨29,111⟩]⟩,
    ⟨0, [⟨33,111⟩]⟩, ⟨0, [⟨38,110⟩]⟩,
    ⟨0, [⟨43,109⟩]⟩, ⟨0, [⟨50,107⟩]⟩,
    ⟨0, [⟨57,103⟩]⟩, ⟨0, [⟨68,97⟩]⟩,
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
theorem segment080_320 : Segment quarter 80 320 352 0 :=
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
theorem segment080_352 : Segment quarter 80 352 384 1056 :=
  Segment.checked 352 384 1056 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨79, [⟨0,91⟩]⟩, ⟨94, [⟨0,109⟩]⟩,
    ⟨107, [⟨0,124⟩]⟩,
    ⟨118, [⟨0,138⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_384 : Segment quarter 80 384 416 15316 :=
  Segment.checked 384 416 15316 [
    ⟨129, [⟨0,150⟩]⟩, ⟨138, [⟨0,161⟩]⟩,
    ⟨147, [⟨0,172⟩]⟩, ⟨155, [⟨0,182⟩]⟩,
    ⟨162, [⟨0,192⟩]⟩, ⟨169, [⟨0,201⟩]⟩,
    ⟨175, [⟨0,210⟩]⟩, ⟨181, [⟨0,218⟩]⟩,
    ⟨187, [⟨0,226⟩]⟩, ⟨192, [⟨0,234⟩]⟩,
    ⟨197, [⟨0,241⟩]⟩, ⟨202, [⟨0,249⟩]⟩,
    ⟨206, [⟨0,256⟩]⟩, ⟨210, [⟨0,263⟩]⟩,
    ⟨214, [⟨0,269⟩]⟩, ⟨217, [⟨0,276⟩]⟩,
    ⟨221, [⟨0,282⟩]⟩, ⟨223, [⟨0,289⟩]⟩,
    ⟨226, [⟨0,295⟩]⟩, ⟨228, [⟨0,301⟩]⟩,
    ⟨231, [⟨0,307⟩]⟩, ⟨233, [⟨0,312⟩]⟩,
    ⟨234, [⟨0,318⟩]⟩, ⟨236, [⟨0,323⟩]⟩,
    ⟨237, [⟨0,329⟩]⟩, ⟨238, [⟨0,334⟩]⟩,
    ⟨238, [⟨0,339⟩]⟩, ⟨239, [⟨0,344⟩]⟩,
    ⟨239, [⟨0,349⟩]⟩, ⟨239, [⟨0,354⟩]⟩,
    ⟨238, [⟨0,359⟩]⟩,
    ⟨237, [⟨0,363⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_416 : Segment quarter 80 416 448 19633 :=
  Segment.checked 416 448 19633 [
    ⟨237, [⟨0,368⟩]⟩, ⟨235, [⟨0,372⟩]⟩,
    ⟨234, [⟨0,377⟩]⟩, ⟨233, [⟨0,381⟩]⟩,
    ⟨231, [⟨0,385⟩]⟩, ⟨229, [⟨0,389⟩]⟩,
    ⟨227, [⟨0,393⟩]⟩, ⟨225, [⟨0,397⟩]⟩,
    ⟨222, [⟨0,401⟩]⟩, ⟨219, [⟨0,405⟩]⟩,
    ⟨217, [⟨0,409⟩]⟩, ⟨214, [⟨0,412⟩]⟩,
    ⟨210, [⟨0,416⟩]⟩, ⟨207, [⟨0,419⟩]⟩,
    ⟨203, [⟨0,422⟩]⟩, ⟨199, [⟨0,426⟩]⟩,
    ⟨195, [⟨0,429⟩]⟩, ⟨191, [⟨0,432⟩]⟩,
    ⟨187, [⟨0,435⟩]⟩, ⟨182, [⟨0,438⟩]⟩,
    ⟨178, [⟨0,441⟩]⟩, ⟨173, [⟨0,444⟩]⟩,
    ⟨168, [⟨0,446⟩]⟩, ⟨163, [⟨0,449⟩]⟩,
    ⟨157, [⟨0,452⟩]⟩, ⟨152, [⟨0,454⟩]⟩,
    ⟨146, [⟨0,456⟩]⟩, ⟨140, [⟨0,459⟩]⟩,
    ⟨134, [⟨0,461⟩]⟩, ⟨127, [⟨0,463⟩]⟩,
    ⟨121, [⟨0,465⟩]⟩,
    ⟨114, [⟨0,467⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_448 : Segment quarter 80 448 480 15358 :=
  Segment.checked 448 480 15358 [
    ⟨107, [⟨0,469⟩]⟩, ⟨100, [⟨0,471⟩]⟩,
    ⟨92, [⟨0,473⟩]⟩, ⟨84, [⟨6,474⟩]⟩,
    ⟨76, [⟨9,476⟩]⟩, ⟨67, [⟨10,477⟩]⟩,
    ⟨57, [⟨11,479⟩]⟩, ⟨45, [⟨12,480⟩]⟩,
    ⟨31, [⟨12,481⟩]⟩, ⟨0, [⟨12,482⟩]⟩,
    ⟨0, [⟨12,484⟩]⟩, ⟨0, [⟨13,485⟩]⟩,
    ⟨0, [⟨13,485⟩]⟩, ⟨0, [⟨14,486⟩]⟩,
    ⟨0, [⟨15,487⟩]⟩, ⟨0, [⟨17,488⟩]⟩,
    ⟨0, [⟨18,488⟩]⟩, ⟨0, [⟨20,489⟩]⟩,
    ⟨0, [⟨22,489⟩]⟩, ⟨0, [⟨25,490⟩]⟩,
    ⟨0, [⟨28,490⟩]⟩, ⟨0, [⟨30,490⟩]⟩,
    ⟨0, [⟨34,490⟩]⟩, ⟨0, [⟨37,490⟩]⟩,
    ⟨0, [⟨40,490⟩]⟩, ⟨0, [⟨44,490⟩]⟩,
    ⟨0, [⟨48,490⟩]⟩, ⟨0, [⟨52,489⟩]⟩,
    ⟨0, [⟨56,489⟩]⟩, ⟨0, [⟨60,488⟩]⟩,
    ⟨0, [⟨65,488⟩]⟩,
    ⟨0, [⟨70,487⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment080_480 : Segment quarter 80 480 512 19109 :=
  Segment.checked 480 512 19109 [
    ⟨0, [⟨75,486⟩]⟩, ⟨32, [⟨0,18⟩, ⟨80,486⟩]⟩,
    ⟨46, [⟨0,38⟩, ⟨86,485⟩]⟩, ⟨58, [⟨0,50⟩, ⟨91,484⟩]⟩,
    ⟨69, [⟨0,59⟩, ⟨97,483⟩]⟩, ⟨78, [⟨0,67⟩, ⟨102,482⟩]⟩,
    ⟨87, [⟨0,74⟩, ⟨107,480⟩]⟩, ⟨96, [⟨0,81⟩, ⟨112,479⟩]⟩,
    ⟨104, [⟨0,87⟩, ⟨116,478⟩]⟩, ⟨112, [⟨0,93⟩, ⟨120,477⟩]⟩,
    ⟨119, [⟨0,100⟩, ⟨124,475⟩]⟩, ⟨127, [⟨0,106⟩, ⟨125,474⟩]⟩,
    ⟨134, [⟨0,114⟩, ⟨125,144⟩, ⟨144,472⟩]⟩, ⟨141, [⟨0,120⟩, ⟨120,126⟩, ⟨126,144⟩, ⟨144,470⟩]⟩,
    ⟨148, [⟨0,120⟩, ⟨120,132⟩, ⟨132,144⟩, ⟨144,469⟩]⟩, ⟨154, [⟨0,120⟩, ⟨120,144⟩, ⟨144,467⟩]⟩,
    ⟨161, [⟨0,96⟩, ⟨96,144⟩, ⟨144,465⟩]⟩, ⟨167, [⟨0,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩,
    ⟨174, [⟨0,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩, ⟨180, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩,
    ⟨186, [⟨0,144⟩, ⟨144,192⟩, ⟨192,457⟩]⟩, ⟨191, [⟨0,144⟩, ⟨144,192⟩, ⟨192,455⟩]⟩,
    ⟨197, [⟨0,144⟩, ⟨144,192⟩, ⟨192,452⟩]⟩, ⟨203, [⟨0,96⟩, ⟨96,192⟩, ⟨192,450⟩]⟩,
    ⟨208, [⟨0,96⟩, ⟨96,192⟩, ⟨192,448⟩]⟩, ⟨213, [⟨0,96⟩, ⟨96,192⟩, ⟨192,445⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,420⟩, ⟨420,429⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row080 : Segment quarter 80 0 512 148628 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment080_000 segment080_032) (Segment.join segment080_064 segment080_096)) (Segment.join (Segment.join segment080_128 segment080_160) (Segment.join segment080_192 segment080_224))) (Segment.join (Segment.join (Segment.join segment080_256 segment080_288) (Segment.join segment080_320 segment080_352)) (Segment.join (Segment.join segment080_384 segment080_416) (Segment.join segment080_448 segment080_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_000 : Segment quarter 81 0 32 20788 :=
  Segment.checked 0 32 20788 [
    ⟨247, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,421⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,418⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,415⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,412⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,388⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,385⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,381⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,325⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,321⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,317⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,312⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,308⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_032 : Segment quarter 81 32 64 15796 :=
  Segment.checked 32 64 15796 [
    ⟨280, [⟨0,288⟩, ⟨288,303⟩]⟩, ⟨278, [⟨0,294⟩, ⟨294,298⟩]⟩,
    ⟨275, [⟨0,294⟩]⟩, ⟨273, [⟨0,289⟩]⟩,
    ⟨270, [⟨0,284⟩]⟩, ⟨267, [⟨0,279⟩]⟩,
    ⟨263, [⟨0,274⟩]⟩, ⟨260, [⟨0,269⟩]⟩,
    ⟨256, [⟨0,264⟩]⟩, ⟨252, [⟨0,259⟩]⟩,
    ⟨248, [⟨0,254⟩]⟩, ⟨244, [⟨0,249⟩]⟩,
    ⟨240, [⟨0,244⟩]⟩, ⟨235, [⟨0,239⟩]⟩,
    ⟨230, [⟨0,234⟩]⟩, ⟨225, [⟨0,229⟩]⟩,
    ⟨220, [⟨0,224⟩, ⟨275,298⟩]⟩, ⟨215, [⟨0,218⟩, ⟨263,309⟩]⟩,
    ⟨209, [⟨0,213⟩, ⟨255,316⟩]⟩, ⟨203, [⟨0,208⟩, ⟨248,323⟩]⟩,
    ⟨197, [⟨0,202⟩, ⟨241,328⟩]⟩, ⟨191, [⟨0,196⟩, ⟨235,333⟩]⟩,
    ⟨184, [⟨0,190⟩, ⟨230,337⟩]⟩, ⟨177, [⟨0,184⟩, ⟨224,342⟩]⟩,
    ⟨170, [⟨0,177⟩, ⟨219,346⟩]⟩, ⟨163, [⟨0,171⟩, ⟨213,349⟩]⟩,
    ⟨155, [⟨0,163⟩, ⟨208,353⟩]⟩, ⟨147, [⟨0,156⟩, ⟨203,356⟩]⟩,
    ⟨138, [⟨0,148⟩, ⟨198,360⟩]⟩, ⟨129, [⟨0,139⟩, ⟨193,363⟩]⟩,
    ⟨120, [⟨0,130⟩, ⟨188,366⟩]⟩,
    ⟨110, [⟨0,119⟩, ⟨183,369⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_064 : Segment quarter 81 64 96 9904 :=
  Segment.checked 64 96 9904 [
    ⟨99, [⟨0,108⟩, ⟨178,371⟩]⟩, ⟨87, [⟨0,95⟩, ⟨173,374⟩]⟩,
    ⟨73, [⟨0,81⟩, ⟨169,377⟩]⟩, ⟨57, [⟨0,62⟩, ⟨164,379⟩]⟩,
    ⟨34, [⟨0,36⟩, ⟨159,381⟩]⟩, ⟨0, [⟨155,383⟩]⟩,
    ⟨0, [⟨150,386⟩]⟩, ⟨0, [⟨146,388⟩]⟩,
    ⟨0, [⟨141,390⟩]⟩, ⟨0, [⟨137,391⟩]⟩,
    ⟨0, [⟨132,393⟩]⟩, ⟨0, [⟨128,395⟩]⟩,
    ⟨0, [⟨124,396⟩]⟩, ⟨0, [⟨119,398⟩]⟩,
    ⟨0, [⟨115,399⟩]⟩, ⟨0, [⟨111,401⟩]⟩,
    ⟨0, [⟨107,402⟩]⟩, ⟨0, [⟨103,403⟩]⟩,
    ⟨0, [⟨99,404⟩]⟩, ⟨0, [⟨94,405⟩]⟩,
    ⟨0, [⟨90,406⟩]⟩, ⟨0, [⟨87,406⟩]⟩,
    ⟨0, [⟨83,407⟩]⟩, ⟨0, [⟨79,408⟩]⟩,
    ⟨0, [⟨75,408⟩]⟩, ⟨0, [⟨71,409⟩]⟩,
    ⟨0, [⟨68,409⟩]⟩, ⟨0, [⟨64,409⟩]⟩,
    ⟨0, [⟨61,409⟩]⟩, ⟨0, [⟨57,410⟩]⟩,
    ⟨0, [⟨54,409⟩]⟩,
    ⟨0, [⟨50,409⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_096 : Segment quarter 81 96 128 12903 :=
  Segment.checked 96 128 12903 [
    ⟨0, [⟨47,409⟩]⟩, ⟨0, [⟨44,409⟩]⟩,
    ⟨0, [⟨41,408⟩]⟩, ⟨0, [⟨38,408⟩]⟩,
    ⟨0, [⟨35,407⟩]⟩, ⟨0, [⟨32,406⟩]⟩,
    ⟨0, [⟨29,406⟩]⟩, ⟨0, [⟨27,405⟩]⟩,
    ⟨0, [⟨24,404⟩]⟩, ⟨0, [⟨22,403⟩]⟩,
    ⟨0, [⟨19,401⟩]⟩, ⟨0, [⟨17,400⟩]⟩,
    ⟨0, [⟨15,399⟩]⟩, ⟨0, [⟨13,397⟩]⟩,
    ⟨0, [⟨12,396⟩]⟩, ⟨0, [⟨10,394⟩]⟩,
    ⟨0, [⟨9,393⟩]⟩, ⟨0, [⟨9,391⟩]⟩,
    ⟨0, [⟨8,389⟩]⟩, ⟨0, [⟨8,387⟩]⟩,
    ⟨0, [⟨8,385⟩]⟩, ⟨22, [⟨8,383⟩]⟩,
    ⟨45, [⟨8,381⟩]⟩, ⟨60, [⟨8,378⟩]⟩,
    ⟨72, [⟨7,376⟩]⟩, ⟨83, [⟨6,373⟩]⟩,
    ⟨92, [⟨5,370⟩]⟩, ⟨100, [⟨0,368⟩]⟩,
    ⟨108, [⟨0,365⟩]⟩, ⟨114, [⟨0,362⟩]⟩,
    ⟨121, [⟨0,359⟩]⟩,
    ⟨127, [⟨0,356⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_128 : Segment quarter 81 128 160 14366 :=
  Segment.checked 128 160 14366 [
    ⟨132, [⟨0,353⟩]⟩, ⟨138, [⟨0,349⟩]⟩,
    ⟨142, [⟨0,346⟩]⟩, ⟨147, [⟨0,342⟩]⟩,
    ⟨151, [⟨0,339⟩]⟩, ⟨155, [⟨0,335⟩]⟩,
    ⟨159, [⟨0,331⟩]⟩, ⟨162, [⟨0,327⟩]⟩,
    ⟨165, [⟨0,323⟩]⟩, ⟨168, [⟨0,319⟩]⟩,
    ⟨170, [⟨0,315⟩]⟩, ⟨172, [⟨0,310⟩]⟩,
    ⟨174, [⟨0,306⟩]⟩, ⟨176, [⟨0,301⟩]⟩,
    ⟨177, [⟨0,296⟩]⟩, ⟨178, [⟨0,292⟩]⟩,
    ⟨179, [⟨0,287⟩]⟩, ⟨179, [⟨0,282⟩]⟩,
    ⟨180, [⟨0,276⟩]⟩, ⟨179, [⟨0,271⟩]⟩,
    ⟨179, [⟨0,265⟩]⟩, ⟨178, [⟨0,260⟩]⟩,
    ⟨177, [⟨0,254⟩]⟩, ⟨175, [⟨0,248⟩]⟩,
    ⟨173, [⟨0,242⟩]⟩, ⟨171, [⟨0,235⟩]⟩,
    ⟨169, [⟨0,229⟩]⟩, ⟨166, [⟨0,222⟩]⟩,
    ⟨162, [⟨0,215⟩]⟩, ⟨159, [⟨0,207⟩]⟩,
    ⟨155, [⟨0,200⟩]⟩,
    ⟨150, [⟨0,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_160 : Segment quarter 81 160 192 2588 :=
  Segment.checked 160 192 2588 [
    ⟨145, [⟨0,184⟩]⟩, ⟨140, [⟨0,175⟩]⟩,
    ⟨134, [⟨0,166⟩]⟩, ⟨127, [⟨0,156⟩]⟩,
    ⟨120, [⟨0,146⟩]⟩, ⟨112, [⟨0,135⟩]⟩,
    ⟨103, [⟨0,123⟩]⟩, ⟨93, [⟨0,110⟩]⟩,
    ⟨81, [⟨0,95⟩]⟩, ⟨66, [⟨0,77⟩]⟩,
    ⟨47, [⟨0,53⟩]⟩, ⟨0, []⟩,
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
theorem segment081_192 : Segment quarter 81 192 224 0 :=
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
theorem segment081_224 : Segment quarter 81 224 256 0 :=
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
theorem segment081_256 : Segment quarter 81 256 288 785 :=
  Segment.checked 256 288 785 [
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
    ⟨25, []⟩, ⟨32, []⟩,
    ⟨37, []⟩, ⟨40, [⟨36,42⟩]⟩,
    ⟨42, [⟨28,57⟩]⟩, ⟨41, [⟨26,65⟩]⟩,
    ⟨38, [⟨25,71⟩]⟩, ⟨34, [⟨24,77⟩]⟩,
    ⟨28, [⟨23,82⟩]⟩, ⟨18, [⟨22,87⟩]⟩,
    ⟨0, [⟨21,91⟩]⟩,
    ⟨0, [⟨20,94⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_288 : Segment quarter 81 288 320 907 :=
  Segment.checked 288 320 907 [
    ⟨0, [⟨20,97⟩]⟩, ⟨0, [⟨20,100⟩]⟩,
    ⟨0, [⟨20,102⟩]⟩, ⟨0, [⟨21,104⟩]⟩,
    ⟨0, [⟨23,106⟩]⟩, ⟨0, [⟨26,107⟩]⟩,
    ⟨0, [⟨29,108⟩]⟩, ⟨0, [⟨32,108⟩]⟩,
    ⟨0, [⟨37,108⟩]⟩, ⟨0, [⟨42,107⟩]⟩,
    ⟨0, [⟨48,105⟩]⟩, ⟨0, [⟨56,101⟩]⟩,
    ⟨0, [⟨67,95⟩]⟩, ⟨0, []⟩,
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
theorem segment081_320 : Segment quarter 81 320 352 0 :=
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
theorem segment081_352 : Segment quarter 81 352 384 1150 :=
  Segment.checked 352 384 1150 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨68, [⟨0,79⟩]⟩,
    ⟨85, [⟨0,99⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨112, [⟨0,130⟩]⟩,
    ⟨123, [⟨0,143⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_384 : Segment quarter 81 384 416 15432 :=
  Segment.checked 384 416 15432 [
    ⟨132, [⟨0,155⟩]⟩, ⟨141, [⟨0,166⟩]⟩,
    ⟨150, [⟨0,176⟩]⟩, ⟨157, [⟨0,186⟩]⟩,
    ⟨165, [⟨0,195⟩]⟩, ⟨171, [⟨0,204⟩]⟩,
    ⟨178, [⟨0,213⟩]⟩, ⟨183, [⟨0,221⟩]⟩,
    ⟨189, [⟨0,229⟩]⟩, ⟨194, [⟨0,237⟩]⟩,
    ⟨199, [⟨0,244⟩]⟩, ⟨203, [⟨0,252⟩]⟩,
    ⟨208, [⟨0,259⟩]⟩, ⟨211, [⟨0,265⟩]⟩,
    ⟨215, [⟨0,272⟩]⟩, ⟨218, [⟨0,279⟩]⟩,
    ⟨221, [⟨0,285⟩]⟩, ⟨224, [⟨0,291⟩]⟩,
    ⟨227, [⟨0,297⟩]⟩, ⟨229, [⟨0,303⟩]⟩,
    ⟨231, [⟨0,309⟩]⟩, ⟨233, [⟨0,314⟩]⟩,
    ⟨234, [⟨0,320⟩]⟩, ⟨236, [⟨0,325⟩]⟩,
    ⟨237, [⟨0,331⟩]⟩, ⟨237, [⟨0,336⟩]⟩,
    ⟨238, [⟨0,341⟩]⟩, ⟨238, [⟨0,346⟩]⟩,
    ⟨238, [⟨0,351⟩]⟩, ⟨238, [⟨0,356⟩]⟩,
    ⟨237, [⟨0,360⟩]⟩,
    ⟨237, [⟨0,365⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_416 : Segment quarter 81 416 448 19585 :=
  Segment.checked 416 448 19585 [
    ⟨236, [⟨0,370⟩]⟩, ⟨234, [⟨0,374⟩]⟩,
    ⟨233, [⟨0,378⟩]⟩, ⟨231, [⟨0,383⟩]⟩,
    ⟨229, [⟨0,387⟩]⟩, ⟨227, [⟨0,391⟩]⟩,
    ⟨225, [⟨0,395⟩]⟩, ⟨223, [⟨0,399⟩]⟩,
    ⟨220, [⟨0,402⟩]⟩, ⟨217, [⟨0,406⟩]⟩,
    ⟨215, [⟨0,410⟩]⟩, ⟨211, [⟨0,413⟩]⟩,
    ⟨208, [⟨0,417⟩]⟩, ⟨204, [⟨0,420⟩]⟩,
    ⟨201, [⟨0,424⟩]⟩, ⟨197, [⟨0,427⟩]⟩,
    ⟨193, [⟨0,430⟩]⟩, ⟨189, [⟨0,433⟩]⟩,
    ⟨184, [⟨0,436⟩]⟩, ⟨179, [⟨0,439⟩]⟩,
    ⟨175, [⟨0,442⟩]⟩, ⟨170, [⟨0,445⟩]⟩,
    ⟨165, [⟨0,447⟩]⟩, ⟨159, [⟨0,450⟩]⟩,
    ⟨154, [⟨0,452⟩]⟩, ⟨148, [⟨0,455⟩]⟩,
    ⟨142, [⟨0,457⟩]⟩, ⟨136, [⟨0,459⟩]⟩,
    ⟨130, [⟨0,461⟩]⟩, ⟨123, [⟨0,464⟩]⟩,
    ⟨117, [⟨0,466⟩]⟩,
    ⟨110, [⟨0,468⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_448 : Segment quarter 81 448 480 15242 :=
  Segment.checked 448 480 15242 [
    ⟨103, [⟨0,469⟩]⟩, ⟨95, [⟨0,471⟩]⟩,
    ⟨87, [⟨4,473⟩]⟩, ⟨79, [⟨8,474⟩]⟩,
    ⟨70, [⟨10,476⟩]⟩, ⟨60, [⟨11,477⟩]⟩,
    ⟨49, [⟨12,479⟩]⟩, ⟨36, [⟨12,480⟩]⟩,
    ⟨17, [⟨12,481⟩]⟩, ⟨0, [⟨12,483⟩]⟩,
    ⟨0, [⟨13,484⟩]⟩, ⟨0, [⟨13,485⟩]⟩,
    ⟨0, [⟨14,485⟩]⟩, ⟨0, [⟨15,486⟩]⟩,
    ⟨0, [⟨16,487⟩]⟩, ⟨0, [⟨18,487⟩]⟩,
    ⟨0, [⟨19,488⟩]⟩, ⟨0, [⟨22,488⟩]⟩,
    ⟨0, [⟨24,489⟩]⟩, ⟨0, [⟨26,489⟩]⟩,
    ⟨0, [⟨29,489⟩]⟩, ⟨0, [⟨32,490⟩]⟩,
    ⟨0, [⟨35,490⟩]⟩, ⟨0, [⟨39,490⟩]⟩,
    ⟨0, [⟨42,489⟩]⟩, ⟨0, [⟨46,489⟩]⟩,
    ⟨0, [⟨50,489⟩]⟩, ⟨0, [⟨54,488⟩]⟩,
    ⟨0, [⟨58,488⟩]⟩, ⟨0, [⟨63,488⟩]⟩,
    ⟨0, [⟨67,487⟩]⟩,
    ⟨0, [⟨72,486⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment081_480 : Segment quarter 81 480 512 19200 :=
  Segment.checked 480 512 19200 [
    ⟨19, [⟨77,485⟩]⟩, ⟨38, [⟨0,28⟩, ⟨83,485⟩]⟩,
    ⟨52, [⟨0,44⟩, ⟨88,484⟩]⟩, ⟨63, [⟨0,55⟩, ⟨94,483⟩]⟩,
    ⟨73, [⟨0,63⟩, ⟨99,482⟩]⟩, ⟨82, [⟨0,71⟩, ⟨105,481⟩]⟩,
    ⟨91, [⟨0,78⟩, ⟨110,479⟩]⟩, ⟨99, [⟨0,84⟩, ⟨115,478⟩]⟩,
    ⟨107, [⟨0,90⟩, ⟨119,477⟩]⟩, ⟨115, [⟨0,97⟩, ⟨123,475⟩]⟩,
    ⟨123, [⟨0,103⟩, ⟨126,474⟩]⟩, ⟨130, [⟨0,110⟩, ⟨126,472⟩]⟩,
    ⟨137, [⟨0,118⟩, ⟨125,144⟩, ⟨144,471⟩]⟩, ⟨144, [⟨0,120⟩, ⟨120,132⟩, ⟨132,192⟩, ⟨192,469⟩]⟩,
    ⟨151, [⟨0,120⟩, ⟨120,144⟩, ⟨144,467⟩]⟩, ⟨158, [⟨0,120⟩, ⟨120,144⟩, ⟨144,465⟩]⟩,
    ⟨164, [⟨0,96⟩, ⟨96,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩, ⟨170, [⟨0,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩,
    ⟨177, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩, ⟨183, [⟨0,144⟩, ⟨144,192⟩, ⟨192,457⟩]⟩,
    ⟨188, [⟨0,144⟩, ⟨144,192⟩, ⟨192,455⟩]⟩, ⟨194, [⟨0,144⟩, ⟨144,192⟩, ⟨192,453⟩]⟩,
    ⟨200, [⟨0,144⟩, ⟨144,192⟩, ⟨192,451⟩]⟩, ⟨205, [⟨0,96⟩, ⟨96,192⟩, ⟨192,448⟩]⟩,
    ⟨210, [⟨0,96⟩, ⟨96,192⟩, ⟨192,446⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,384⟩, ⟨384,427⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row081 : Segment quarter 81 0 512 148646 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment081_000 segment081_032) (Segment.join segment081_064 segment081_096)) (Segment.join (Segment.join segment081_128 segment081_160) (Segment.join segment081_192 segment081_224))) (Segment.join (Segment.join (Segment.join segment081_256 segment081_288) (Segment.join segment081_320 segment081_352)) (Segment.join (Segment.join segment081_384 segment081_416) (Segment.join segment081_448 segment081_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_000 : Segment quarter 82 0 32 20726 :=
  Segment.checked 0 32 20726 [
    ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,288⟩, ⟨288,406⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,390⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,386⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,382⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,379⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,375⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,331⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,318⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,309⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,305⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_032 : Segment quarter 82 32 64 15790 :=
  Segment.checked 32 64 15790 [
    ⟨279, [⟨0,288⟩, ⟨288,300⟩]⟩, ⟨277, [⟨0,295⟩]⟩,
    ⟨274, [⟨0,290⟩]⟩, ⟨271, [⟨0,286⟩]⟩,
    ⟨268, [⟨0,281⟩]⟩, ⟨265, [⟨0,276⟩]⟩,
    ⟨262, [⟨0,271⟩]⟩, ⟨258, [⟨0,266⟩]⟩,
    ⟨255, [⟨0,261⟩]⟩, ⟨251, [⟨0,256⟩]⟩,
    ⟨247, [⟨0,251⟩]⟩, ⟨242, [⟨0,246⟩]⟩,
    ⟨238, [⟨0,241⟩]⟩, ⟨233, [⟨0,236⟩]⟩,
    ⟨228, [⟨0,231⟩]⟩, ⟨223, [⟨0,226⟩, ⟨276,298⟩]⟩,
    ⟨218, [⟨0,221⟩, ⟨264,309⟩]⟩, ⟨212, [⟨0,216⟩, ⟨256,317⟩]⟩,
    ⟨206, [⟨0,210⟩, ⟨249,323⟩]⟩, ⟨201, [⟨0,205⟩, ⟨243,328⟩]⟩,
    ⟨194, [⟨0,199⟩, ⟨237,333⟩]⟩, ⟨188, [⟨0,193⟩, ⟨231,338⟩]⟩,
    ⟨181, [⟨0,187⟩, ⟨226,342⟩]⟩, ⟨174, [⟨0,181⟩, ⟨220,346⟩]⟩,
    ⟨167, [⟨0,174⟩, ⟨215,350⟩]⟩, ⟨159, [⟨0,167⟩, ⟨210,353⟩]⟩,
    ⟨152, [⟨0,160⟩, ⟨205,357⟩]⟩, ⟨143, [⟨0,152⟩, ⟨199,360⟩]⟩,
    ⟨135, [⟨0,144⟩, ⟨194,363⟩]⟩, ⟨126, [⟨0,135⟩, ⟨189,366⟩]⟩,
    ⟨116, [⟨0,125⟩, ⟨185,369⟩]⟩,
    ⟨105, [⟨0,115⟩, ⟨180,372⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_064 : Segment quarter 82 64 96 9971 :=
  Segment.checked 64 96 9971 [
    ⟨94, [⟨0,103⟩, ⟨175,374⟩]⟩, ⟨81, [⟨0,90⟩, ⟨170,377⟩]⟩,
    ⟨67, [⟨0,74⟩, ⟨165,379⟩]⟩, ⟨49, [⟨0,53⟩, ⟨161,382⟩]⟩,
    ⟨19, [⟨0,15⟩, ⟨156,384⟩]⟩, ⟨0, [⟨152,386⟩]⟩,
    ⟨0, [⟨147,388⟩]⟩, ⟨0, [⟨143,390⟩]⟩,
    ⟨0, [⟨138,392⟩]⟩, ⟨0, [⟨134,394⟩]⟩,
    ⟨0, [⟨129,395⟩]⟩, ⟨0, [⟨125,397⟩]⟩,
    ⟨0, [⟨121,399⟩]⟩, ⟨0, [⟨116,400⟩]⟩,
    ⟨0, [⟨112,401⟩]⟩, ⟨0, [⟨108,402⟩]⟩,
    ⟨0, [⟨104,404⟩]⟩, ⟨0, [⟨100,405⟩]⟩,
    ⟨0, [⟨96,406⟩]⟩, ⟨0, [⟨92,407⟩]⟩,
    ⟨0, [⟨88,407⟩]⟩, ⟨0, [⟨84,408⟩]⟩,
    ⟨0, [⟨80,409⟩]⟩, ⟨0, [⟨76,409⟩]⟩,
    ⟨0, [⟨73,410⟩]⟩, ⟨0, [⟨69,410⟩]⟩,
    ⟨0, [⟨65,410⟩]⟩, ⟨0, [⟨62,411⟩]⟩,
    ⟨0, [⟨58,411⟩]⟩, ⟨0, [⟨55,411⟩]⟩,
    ⟨0, [⟨51,411⟩]⟩,
    ⟨0, [⟨48,410⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_096 : Segment quarter 82 96 128 13014 :=
  Segment.checked 96 128 13014 [
    ⟨0, [⟨45,410⟩]⟩, ⟨0, [⟨42,410⟩]⟩,
    ⟨0, [⟨39,409⟩]⟩, ⟨0, [⟨36,408⟩]⟩,
    ⟨0, [⟨33,408⟩]⟩, ⟨0, [⟨30,407⟩]⟩,
    ⟨0, [⟨27,406⟩]⟩, ⟨0, [⟨25,405⟩]⟩,
    ⟨0, [⟨22,404⟩]⟩, ⟨0, [⟨20,403⟩]⟩,
    ⟨0, [⟨18,402⟩]⟩, ⟨0, [⟨16,401⟩]⟩,
    ⟨0, [⟨14,399⟩]⟩, ⟨0, [⟨12,398⟩]⟩,
    ⟨0, [⟨11,396⟩]⟩, ⟨0, [⟨10,395⟩]⟩,
    ⟨0, [⟨9,393⟩]⟩, ⟨0, [⟨8,391⟩]⟩,
    ⟨0, [⟨8,389⟩]⟩, ⟨0, [⟨8,387⟩]⟩,
    ⟨0, [⟨8,385⟩]⟩, ⟨39, [⟨8,383⟩]⟩,
    ⟨56, [⟨8,380⟩]⟩, ⟨69, [⟨7,378⟩]⟩,
    ⟨79, [⟨7,375⟩]⟩, ⟨89, [⟨5,373⟩]⟩,
    ⟨97, [⟨1,370⟩]⟩, ⟨105, [⟨0,367⟩]⟩,
    ⟨112, [⟨0,364⟩]⟩, ⟨119, [⟨0,361⟩]⟩,
    ⟨125, [⟨0,358⟩]⟩,
    ⟨131, [⟨0,355⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_128 : Segment quarter 82 128 160 14344 :=
  Segment.checked 128 160 14344 [
    ⟨136, [⟨0,352⟩]⟩, ⟨141, [⟨0,349⟩]⟩,
    ⟨146, [⟨0,345⟩]⟩, ⟨150, [⟨0,341⟩]⟩,
    ⟨154, [⟨0,338⟩]⟩, ⟨158, [⟨0,334⟩]⟩,
    ⟨161, [⟨0,330⟩]⟩, ⟨164, [⟨0,326⟩]⟩,
    ⟨167, [⟨0,322⟩]⟩, ⟨170, [⟨0,318⟩]⟩,
    ⟨172, [⟨0,313⟩]⟩, ⟨174, [⟨0,309⟩]⟩,
    ⟨176, [⟨0,304⟩]⟩, ⟨177, [⟨0,300⟩]⟩,
    ⟨178, [⟨0,295⟩]⟩, ⟨179, [⟨0,290⟩]⟩,
    ⟨180, [⟨0,285⟩]⟩, ⟨180, [⟨0,280⟩]⟩,
    ⟨180, [⟨0,275⟩]⟩, ⟨180, [⟨0,269⟩]⟩,
    ⟨179, [⟨0,263⟩]⟩, ⟨178, [⟨0,258⟩]⟩,
    ⟨177, [⟨0,252⟩]⟩, ⟨175, [⟨0,246⟩]⟩,
    ⟨173, [⟨0,239⟩]⟩, ⟨171, [⟨0,233⟩]⟩,
    ⟨168, [⟨0,226⟩]⟩, ⟨165, [⟨0,219⟩]⟩,
    ⟨161, [⟨0,212⟩]⟩, ⟨158, [⟨0,205⟩]⟩,
    ⟨153, [⟨0,197⟩]⟩,
    ⟨149, [⟨0,189⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_160 : Segment quarter 82 160 192 2478 :=
  Segment.checked 160 192 2478 [
    ⟨144, [⟨0,180⟩]⟩, ⟨138, [⟨0,172⟩]⟩,
    ⟨132, [⟨0,162⟩]⟩, ⟨125, [⟨0,152⟩]⟩,
    ⟨117, [⟨0,142⟩]⟩, ⟨109, [⟨0,130⟩]⟩,
    ⟨99, [⟨0,118⟩]⟩, ⟨88, [⟨0,104⟩]⟩,
    ⟨75, [⟨0,88⟩]⟩, ⟨59, [⟨0,68⟩]⟩,
    ⟨36, [⟨0,40⟩]⟩, ⟨0, []⟩,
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
theorem segment082_192 : Segment quarter 82 192 224 0 :=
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
theorem segment082_224 : Segment quarter 82 224 256 0 :=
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
theorem segment082_256 : Segment quarter 82 256 288 780 :=
  Segment.checked 256 288 780 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨17, []⟩,
    ⟨28, []⟩, ⟨34, []⟩,
    ⟨38, []⟩, ⟨40, [⟨33,48⟩]⟩,
    ⟨40, [⟨28,59⟩]⟩, ⟨39, [⟨26,67⟩]⟩,
    ⟨35, [⟨25,73⟩]⟩, ⟨30, [⟨24,78⟩]⟩,
    ⟨22, [⟨23,83⟩]⟩, ⟨0, [⟨22,87⟩]⟩,
    ⟨0, [⟨21,91⟩]⟩,
    ⟨0, [⟨21,94⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_288 : Segment quarter 82 288 320 807 :=
  Segment.checked 288 320 807 [
    ⟨0, [⟨20,97⟩]⟩, ⟨0, [⟨20,99⟩]⟩,
    ⟨0, [⟨21,101⟩]⟩, ⟨0, [⟨23,103⟩]⟩,
    ⟨0, [⟨25,104⟩]⟩, ⟨0, [⟨28,105⟩]⟩,
    ⟨0, [⟨32,106⟩]⟩, ⟨0, [⟨36,106⟩]⟩,
    ⟨0, [⟨41,105⟩]⟩, ⟨0, [⟨47,103⟩]⟩,
    ⟨0, [⟨55,99⟩]⟩, ⟨0, [⟨66,93⟩]⟩,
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
theorem segment082_320 : Segment quarter 82 320 352 0 :=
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
theorem segment082_352 : Segment quarter 82 352 384 1276 :=
  Segment.checked 352 384 1276 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨91, [⟨0,105⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨116, [⟨0,135⟩]⟩,
    ⟨127, [⟨0,148⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_384 : Segment quarter 82 384 416 15554 :=
  Segment.checked 384 416 15554 [
    ⟨136, [⟨0,159⟩]⟩, ⟨145, [⟨0,170⟩]⟩,
    ⟨153, [⟨0,180⟩]⟩, ⟨160, [⟨0,190⟩]⟩,
    ⟨167, [⟨0,199⟩]⟩, ⟨174, [⟨0,208⟩]⟩,
    ⟨180, [⟨0,216⟩]⟩, ⟨186, [⟨0,224⟩]⟩,
    ⟨191, [⟨0,232⟩]⟩, ⟨196, [⟨0,240⟩]⟩,
    ⟨201, [⟨0,247⟩]⟩, ⟨205, [⟨0,254⟩]⟩,
    ⟨209, [⟨0,261⟩]⟩, ⟨213, [⟨0,268⟩]⟩,
    ⟨216, [⟨0,275⟩]⟩, ⟨219, [⟨0,281⟩]⟩,
    ⟨222, [⟨0,287⟩]⟩, ⟨225, [⟨0,293⟩]⟩,
    ⟨227, [⟨0,299⟩]⟩, ⟨230, [⟨0,305⟩]⟩,
    ⟨231, [⟨0,311⟩]⟩, ⟨233, [⟨0,317⟩]⟩,
    ⟨235, [⟨0,322⟩]⟩, ⟨236, [⟨0,327⟩]⟩,
    ⟨237, [⟨0,333⟩]⟩, ⟨237, [⟨0,338⟩]⟩,
    ⟨238, [⟨0,343⟩]⟩, ⟨238, [⟨0,348⟩]⟩,
    ⟨238, [⟨0,353⟩]⟩, ⟨237, [⟨0,358⟩]⟩,
    ⟨236, [⟨0,362⟩]⟩,
    ⟨236, [⟨0,367⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_416 : Segment quarter 82 416 448 19533 :=
  Segment.checked 416 448 19533 [
    ⟨234, [⟨0,371⟩]⟩, ⟨233, [⟨0,376⟩]⟩,
    ⟨232, [⟨0,380⟩]⟩, ⟨230, [⟨0,384⟩]⟩,
    ⟨228, [⟨0,388⟩]⟩, ⟨226, [⟨0,392⟩]⟩,
    ⟨224, [⟨0,396⟩]⟩, ⟨221, [⟨0,400⟩]⟩,
    ⟨218, [⟨0,404⟩]⟩, ⟨215, [⟨0,408⟩]⟩,
    ⟨212, [⟨0,411⟩]⟩, ⟨209, [⟨0,415⟩]⟩,
    ⟨206, [⟨0,418⟩]⟩, ⟨202, [⟨0,421⟩]⟩,
    ⟨198, [⟨0,425⟩]⟩, ⟨194, [⟨0,428⟩]⟩,
    ⟨190, [⟨0,431⟩]⟩, ⟨186, [⟨0,434⟩]⟩,
    ⟨181, [⟨0,437⟩]⟩, ⟨177, [⟨0,440⟩]⟩,
    ⟨172, [⟨0,443⟩]⟩, ⟨167, [⟨0,445⟩]⟩,
    ⟨161, [⟨0,448⟩]⟩, ⟨156, [⟨0,451⟩]⟩,
    ⟨150, [⟨0,453⟩]⟩, ⟨145, [⟨0,455⟩]⟩,
    ⟨139, [⟨0,458⟩]⟩, ⟨132, [⟨0,460⟩]⟩,
    ⟨126, [⟨0,462⟩]⟩, ⟨119, [⟨0,464⟩]⟩,
    ⟨113, [⟨0,466⟩]⟩,
    ⟨105, [⟨0,468⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_448 : Segment quarter 82 448 480 15129 :=
  Segment.checked 448 480 15129 [
    ⟨98, [⟨0,470⟩]⟩, ⟨90, [⟨0,472⟩]⟩,
    ⟨82, [⟨7,473⟩]⟩, ⟨73, [⟨9,475⟩]⟩,
    ⟨64, [⟨11,476⟩]⟩, ⟨54, [⟨11,478⟩]⟩,
    ⟨41, [⟨12,479⟩]⟩, ⟨25, [⟨12,480⟩]⟩,
    ⟨0, [⟨12,481⟩]⟩, ⟨0, [⟨12,483⟩]⟩,
    ⟨0, [⟨13,484⟩]⟩, ⟨0, [⟨13,484⟩]⟩,
    ⟨0, [⟨14,485⟩]⟩, ⟨0, [⟨15,486⟩]⟩,
    ⟨0, [⟨17,487⟩]⟩, ⟨0, [⟨19,487⟩]⟩,
    ⟨0, [⟨21,488⟩]⟩, ⟨0, [⟨23,488⟩]⟩,
    ⟨0, [⟨25,489⟩]⟩, ⟨0, [⟨28,489⟩]⟩,
    ⟨0, [⟨31,489⟩]⟩, ⟨0, [⟨34,489⟩]⟩,
    ⟨0, [⟨37,489⟩]⟩, ⟨0, [⟨41,489⟩]⟩,
    ⟨0, [⟨44,489⟩]⟩, ⟨0, [⟨48,489⟩]⟩,
    ⟨0, [⟨52,488⟩]⟩, ⟨0, [⟨56,488⟩]⟩,
    ⟨0, [⟨60,487⟩]⟩, ⟨0, [⟨65,487⟩]⟩,
    ⟨0, [⟨70,486⟩]⟩,
    ⟨0, [⟨75,485⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment082_480 : Segment quarter 82 480 512 19291 :=
  Segment.checked 480 512 19291 [
    ⟨28, [⟨0,12⟩, ⟨80,484⟩]⟩, ⟨44, [⟨0,36⟩, ⟨86,484⟩]⟩,
    ⟨57, [⟨0,49⟩, ⟨91,483⟩]⟩, ⟨67, [⟨0,59⟩, ⟨97,482⟩]⟩,
    ⟨77, [⟨0,67⟩, ⟨102,481⟩]⟩, ⟨86, [⟨0,74⟩, ⟨107,479⟩]⟩,
    ⟨95, [⟨0,81⟩, ⟨112,478⟩]⟩, ⟨103, [⟨0,87⟩, ⟨117,477⟩]⟩,
    ⟨111, [⟨0,94⟩, ⟨121,475⟩]⟩, ⟨119, [⟨0,100⟩, ⟨125,474⟩]⟩,
    ⟨126, [⟨0,106⟩, ⟨127,472⟩]⟩, ⟨133, [⟨0,113⟩, ⟨127,471⟩]⟩,
    ⟨141, [⟨0,124⟩, ⟨125,132⟩, ⟨132,469⟩]⟩, ⟨147, [⟨0,120⟩, ⟨120,132⟩, ⟨132,144⟩, ⟨144,467⟩]⟩,
    ⟨154, [⟨0,120⟩, ⟨120,144⟩, ⟨144,466⟩]⟩, ⟨161, [⟨0,120⟩, ⟨120,144⟩, ⟨144,464⟩]⟩,
    ⟨167, [⟨0,144⟩, ⟨144,192⟩, ⟨192,462⟩]⟩, ⟨173, [⟨0,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩,
    ⟨179, [⟨0,144⟩, ⟨144,192⟩, ⟨192,458⟩]⟩, ⟨185, [⟨0,144⟩, ⟨144,192⟩, ⟨192,456⟩]⟩,
    ⟨191, [⟨0,144⟩, ⟨144,192⟩, ⟨192,453⟩]⟩, ⟨197, [⟨0,144⟩, ⟨144,192⟩, ⟨192,451⟩]⟩,
    ⟨202, [⟨0,144⟩, ⟨144,192⟩, ⟨192,449⟩]⟩, ⟨208, [⟨0,96⟩, ⟨96,192⟩, ⟨192,446⟩]⟩,
    ⟨213, [⟨0,96⟩, ⟨96,192⟩, ⟨192,444⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,384⟩, ⟨384,428⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row082 : Segment quarter 82 0 512 148693 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment082_000 segment082_032) (Segment.join segment082_064 segment082_096)) (Segment.join (Segment.join segment082_128 segment082_160) (Segment.join segment082_192 segment082_224))) (Segment.join (Segment.join (Segment.join segment082_256 segment082_288) (Segment.join segment082_320 segment082_352)) (Segment.join (Segment.join segment082_384 segment082_416) (Segment.join segment082_448 segment082_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_000 : Segment quarter 83 0 32 20665 :=
  Segment.checked 0 32 20665 [
    ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,411⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,384⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,380⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,373⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,329⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,324⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,311⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,306⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,302⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_032 : Segment quarter 83 32 64 15780 :=
  Segment.checked 32 64 15780 [
    ⟨278, [⟨0,294⟩, ⟨294,297⟩]⟩, ⟨276, [⟨0,292⟩]⟩,
    ⟨273, [⟨0,287⟩]⟩, ⟨270, [⟨0,282⟩]⟩,
    ⟨267, [⟨0,277⟩]⟩, ⟨264, [⟨0,272⟩]⟩,
    ⟨260, [⟨0,267⟩]⟩, ⟨257, [⟨0,262⟩]⟩,
    ⟨253, [⟨0,257⟩]⟩, ⟨249, [⟨0,252⟩]⟩,
    ⟨245, [⟨0,248⟩]⟩, ⟨240, [⟨0,243⟩]⟩,
    ⟨236, [⟨0,238⟩]⟩, ⟨231, [⟨0,233⟩]⟩,
    ⟨226, [⟨0,228⟩, ⟨278,298⟩]⟩, ⟨221, [⟨0,223⟩, ⟨266,309⟩]⟩,
    ⟨215, [⟨0,218⟩, ⟨257,317⟩]⟩, ⟨210, [⟨0,213⟩, ⟨251,323⟩]⟩,
    ⟨204, [⟨0,207⟩, ⟨244,328⟩]⟩, ⟨198, [⟨0,202⟩, ⟨238,333⟩]⟩,
    ⟨192, [⟨0,196⟩, ⟨233,338⟩]⟩, ⟨185, [⟨0,190⟩, ⟨227,342⟩]⟩,
    ⟨178, [⟨0,184⟩, ⟨222,346⟩]⟩, ⟨171, [⟨0,178⟩, ⟨216,350⟩]⟩,
    ⟨164, [⟨0,171⟩, ⟨211,354⟩]⟩, ⟨156, [⟨0,164⟩, ⟨206,357⟩]⟩,
    ⟨148, [⟨0,156⟩, ⟨201,360⟩]⟩, ⟨140, [⟨0,148⟩, ⟨196,363⟩]⟩,
    ⟨131, [⟨0,140⟩, ⟨191,366⟩]⟩, ⟨122, [⟨0,131⟩, ⟨186,369⟩]⟩,
    ⟨112, [⟨0,121⟩, ⟨181,372⟩]⟩,
    ⟨101, [⟨0,110⟩, ⟨176,375⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_064 : Segment quarter 83 64 96 10029 :=
  Segment.checked 64 96 10029 [
    ⟨89, [⟨0,98⟩, ⟨172,377⟩]⟩, ⟨76, [⟨0,83⟩, ⟨167,380⟩]⟩,
    ⟨60, [⟨0,66⟩, ⟨162,382⟩]⟩, ⟨39, [⟨0,42⟩, ⟨158,384⟩]⟩,
    ⟨0, [⟨153,387⟩]⟩, ⟨0, [⟨149,389⟩]⟩,
    ⟨0, [⟨144,391⟩]⟩, ⟨0, [⟨140,393⟩]⟩,
    ⟨0, [⟨135,394⟩]⟩, ⟨0, [⟨131,396⟩]⟩,
    ⟨0, [⟨126,398⟩]⟩, ⟨0, [⟨122,399⟩]⟩,
    ⟨0, [⟨118,401⟩]⟩, ⟨0, [⟨114,402⟩]⟩,
    ⟨0, [⟨109,403⟩]⟩, ⟨0, [⟨105,404⟩]⟩,
    ⟨0, [⟨101,406⟩]⟩, ⟨0, [⟨97,407⟩]⟩,
    ⟨0, [⟨93,407⟩]⟩, ⟨0, [⟨89,408⟩]⟩,
    ⟨0, [⟨85,409⟩]⟩, ⟨0, [⟨81,410⟩]⟩,
    ⟨0, [⟨78,410⟩]⟩, ⟨0, [⟨74,411⟩]⟩,
    ⟨0, [⟨70,411⟩]⟩, ⟨0, [⟨66,411⟩]⟩,
    ⟨0, [⟨63,412⟩]⟩, ⟨0, [⟨59,412⟩]⟩,
    ⟨0, [⟨56,412⟩]⟩, ⟨0, [⟨53,412⟩]⟩,
    ⟨0, [⟨49,412⟩]⟩,
    ⟨0, [⟨46,411⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_096 : Segment quarter 83 96 128 13151 :=
  Segment.checked 96 128 13151 [
    ⟨0, [⟨43,411⟩]⟩, ⟨0, [⟨40,410⟩]⟩,
    ⟨0, [⟨37,410⟩]⟩, ⟨0, [⟨34,409⟩]⟩,
    ⟨0, [⟨31,409⟩]⟩, ⟨0, [⟨28,408⟩]⟩,
    ⟨0, [⟨26,407⟩]⟩, ⟨0, [⟨23,406⟩]⟩,
    ⟨0, [⟨21,405⟩]⟩, ⟨0, [⟨19,404⟩]⟩,
    ⟨0, [⟨17,402⟩]⟩, ⟨0, [⟨15,401⟩]⟩,
    ⟨0, [⟨13,400⟩]⟩, ⟨0, [⟨11,398⟩]⟩,
    ⟨0, [⟨10,396⟩]⟩, ⟨0, [⟨9,395⟩]⟩,
    ⟨0, [⟨8,393⟩]⟩, ⟨0, [⟨8,391⟩]⟩,
    ⟨0, [⟨8,389⟩]⟩, ⟨0, [⟨8,387⟩]⟩,
    ⟨32, [⟨8,385⟩]⟩, ⟨51, [⟨8,383⟩]⟩,
    ⟨65, [⟨7,380⟩]⟩, ⟨76, [⟨7,378⟩]⟩,
    ⟨86, [⟨6,375⟩]⟩, ⟨95, [⟨3,372⟩]⟩,
    ⟨103, [⟨0,370⟩]⟩, ⟨110, [⟨0,367⟩]⟩,
    ⟨117, [⟨0,364⟩]⟩, ⟨123, [⟨0,361⟩]⟩,
    ⟨129, [⟨0,358⟩]⟩,
    ⟨134, [⟨0,354⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_128 : Segment quarter 83 128 160 14323 :=
  Segment.checked 128 160 14323 [
    ⟨140, [⟨0,351⟩]⟩, ⟨144, [⟨0,348⟩]⟩,
    ⟨149, [⟨0,344⟩]⟩, ⟨153, [⟨0,341⟩]⟩,
    ⟨157, [⟨0,337⟩]⟩, ⟨160, [⟨0,333⟩]⟩,
    ⟨163, [⟨0,329⟩]⟩, ⟨166, [⟨0,325⟩]⟩,
    ⟨169, [⟨0,321⟩]⟩, ⟨172, [⟨0,317⟩]⟩,
    ⟨174, [⟨0,312⟩]⟩, ⟨176, [⟨0,308⟩]⟩,
    ⟨177, [⟨0,303⟩]⟩, ⟨179, [⟨0,298⟩]⟩,
    ⟨180, [⟨0,294⟩]⟩, ⟨180, [⟨0,289⟩]⟩,
    ⟨181, [⟨0,283⟩]⟩, ⟨181, [⟨0,278⟩]⟩,
    ⟨181, [⟨0,273⟩]⟩, ⟨180, [⟨0,267⟩]⟩,
    ⟨179, [⟨0,262⟩]⟩, ⟨178, [⟨0,256⟩]⟩,
    ⟨177, [⟨0,250⟩]⟩, ⟨175, [⟨0,244⟩]⟩,
    ⟨173, [⟨0,237⟩]⟩, ⟨170, [⟨0,231⟩]⟩,
    ⟨167, [⟨0,224⟩]⟩, ⟨164, [⟨0,217⟩]⟩,
    ⟨160, [⟨0,209⟩]⟩, ⟨156, [⟨0,202⟩]⟩,
    ⟨152, [⟨0,194⟩]⟩,
    ⟨147, [⟨0,186⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_160 : Segment quarter 83 160 192 2355 :=
  Segment.checked 160 192 2355 [
    ⟨142, [⟨0,177⟩]⟩, ⟨136, [⟨0,168⟩]⟩,
    ⟨129, [⟨0,159⟩]⟩, ⟨122, [⟨0,148⟩]⟩,
    ⟨114, [⟨0,138⟩]⟩, ⟨105, [⟨0,126⟩]⟩,
    ⟨95, [⟨0,113⟩]⟩, ⟨84, [⟨0,98⟩]⟩,
    ⟨70, [⟨0,81⟩]⟩, ⟨51, [⟨0,59⟩]⟩,
    ⟨20, [⟨0,20⟩]⟩, ⟨0, []⟩,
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
theorem segment083_192 : Segment quarter 83 192 224 0 :=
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
theorem segment083_224 : Segment quarter 83 224 256 0 :=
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
theorem segment083_256 : Segment quarter 83 256 288 777 :=
  Segment.checked 256 288 777 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, []⟩,
    ⟨30, []⟩, ⟨35, []⟩,
    ⟨39, []⟩, ⟨40, [⟨32,52⟩]⟩,
    ⟨39, [⟨28,61⟩]⟩, ⟨36, [⟨26,68⟩]⟩,
    ⟨32, [⟨25,74⟩]⟩, ⟨25, [⟨24,79⟩]⟩,
    ⟨12, [⟨23,83⟩]⟩, ⟨0, [⟨22,87⟩]⟩,
    ⟨0, [⟨21,91⟩]⟩,
    ⟨0, [⟨21,94⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_288 : Segment quarter 83 288 320 707 :=
  Segment.checked 288 320 707 [
    ⟨0, [⟨21,96⟩]⟩, ⟨0, [⟨21,98⟩]⟩,
    ⟨0, [⟨23,100⟩]⟩, ⟨0, [⟨25,102⟩]⟩,
    ⟨0, [⟨27,103⟩]⟩, ⟨0, [⟨31,103⟩]⟩,
    ⟨0, [⟨35,103⟩]⟩, ⟨0, [⟨40,102⟩]⟩,
    ⟨0, [⟨46,100⟩]⟩, ⟨0, [⟨54,97⟩]⟩,
    ⟨0, [⟨65,91⟩]⟩, ⟨0, []⟩,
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
theorem segment083_320 : Segment quarter 83 320 352 0 :=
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
theorem segment083_352 : Segment quarter 83 352 384 1385 :=
  Segment.checked 352 384 1385 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨64, [⟨0,74⟩]⟩, ⟨82, [⟨0,95⟩]⟩,
    ⟨97, [⟨0,112⟩]⟩, ⟨109, [⟨0,127⟩]⟩,
    ⟨120, [⟨0,140⟩]⟩,
    ⟨130, [⟨0,152⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_384 : Segment quarter 83 384 416 15672 :=
  Segment.checked 384 416 15672 [
    ⟨140, [⟨0,164⟩]⟩, ⟨148, [⟨0,174⟩]⟩,
    ⟨156, [⟨0,184⟩]⟩, ⟨163, [⟨0,194⟩]⟩,
    ⟨170, [⟨0,203⟩]⟩, ⟨176, [⟨0,211⟩]⟩,
    ⟨182, [⟨0,220⟩]⟩, ⟨188, [⟨0,228⟩]⟩,
    ⟨193, [⟨0,235⟩]⟩, ⟨198, [⟨0,243⟩]⟩,
    ⟨202, [⟨0,250⟩]⟩, ⟨206, [⟨0,257⟩]⟩,
    ⟨210, [⟨0,264⟩]⟩, ⟨214, [⟨0,271⟩]⟩,
    ⟨217, [⟨0,277⟩]⟩, ⟨220, [⟨0,284⟩]⟩,
    ⟨223, [⟨0,290⟩]⟩, ⟨226, [⟨0,296⟩]⟩,
    ⟨228, [⟨0,302⟩]⟩, ⟨230, [⟨0,308⟩]⟩,
    ⟨232, [⟨0,313⟩]⟩, ⟨233, [⟨0,319⟩]⟩,
    ⟨235, [⟨0,324⟩]⟩, ⟨236, [⟨0,330⟩]⟩,
    ⟨236, [⟨0,335⟩]⟩, ⟨237, [⟨0,340⟩]⟩,
    ⟨237, [⟨0,345⟩]⟩, ⟨237, [⟨0,350⟩]⟩,
    ⟨237, [⟨0,355⟩]⟩, ⟨236, [⟨0,359⟩]⟩,
    ⟨235, [⟨0,364⟩]⟩,
    ⟨234, [⟨0,368⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_416 : Segment quarter 83 416 448 19475 :=
  Segment.checked 416 448 19475 [
    ⟨233, [⟨0,373⟩]⟩, ⟨232, [⟨0,377⟩]⟩,
    ⟨230, [⟨0,381⟩]⟩, ⟨228, [⟨0,386⟩]⟩,
    ⟨226, [⟨0,390⟩]⟩, ⟨224, [⟨0,394⟩]⟩,
    ⟨222, [⟨0,398⟩]⟩, ⟨219, [⟨0,401⟩]⟩,
    ⟨216, [⟨0,405⟩]⟩, ⟨213, [⟨0,409⟩]⟩,
    ⟨210, [⟨0,412⟩]⟩, ⟨207, [⟨0,416⟩]⟩,
    ⟨203, [⟨0,419⟩]⟩, ⟨200, [⟨0,423⟩]⟩,
    ⟨196, [⟨0,426⟩]⟩, ⟨192, [⟨0,429⟩]⟩,
    ⟨187, [⟨0,432⟩]⟩, ⟨183, [⟨0,435⟩]⟩,
    ⟨178, [⟨0,438⟩]⟩, ⟨173, [⟨0,441⟩]⟩,
    ⟨168, [⟨0,443⟩]⟩, ⟨163, [⟨0,446⟩]⟩,
    ⟨158, [⟨0,449⟩]⟩, ⟨152, [⟨0,451⟩]⟩,
    ⟨147, [⟨0,454⟩]⟩, ⟨141, [⟨0,456⟩]⟩,
    ⟨135, [⟨0,458⟩]⟩, ⟨128, [⟨0,460⟩]⟩,
    ⟨122, [⟨0,463⟩]⟩, ⟨115, [⟨0,465⟩]⟩,
    ⟨108, [⟨0,467⟩]⟩,
    ⟨101, [⟨0,468⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_448 : Segment quarter 83 448 480 15009 :=
  Segment.checked 448 480 15009 [
    ⟨93, [⟨0,470⟩]⟩, ⟨85, [⟨6,472⟩]⟩,
    ⟨77, [⟨9,473⟩]⟩, ⟨67, [⟨10,475⟩]⟩,
    ⟨57, [⟨11,476⟩]⟩, ⟨46, [⟨11,478⟩]⟩,
    ⟨31, [⟨12,479⟩]⟩, ⟨0, [⟨12,480⟩]⟩,
    ⟨0, [⟨12,481⟩]⟩, ⟨0, [⟨12,483⟩]⟩,
    ⟨0, [⟨13,483⟩]⟩, ⟨0, [⟨14,484⟩]⟩,
    ⟨0, [⟨15,485⟩]⟩, ⟨0, [⟨16,486⟩]⟩,
    ⟨0, [⟨18,486⟩]⟩, ⟨0, [⟨20,487⟩]⟩,
    ⟨0, [⟨22,487⟩]⟩, ⟨0, [⟨24,488⟩]⟩,
    ⟨0, [⟨27,488⟩]⟩, ⟨0, [⟨30,488⟩]⟩,
    ⟨0, [⟨33,489⟩]⟩, ⟨0, [⟨36,489⟩]⟩,
    ⟨0, [⟨39,488⟩]⟩, ⟨0, [⟨43,488⟩]⟩,
    ⟨0, [⟨46,488⟩]⟩, ⟨0, [⟨50,488⟩]⟩,
    ⟨0, [⟨54,487⟩]⟩, ⟨0, [⟨58,487⟩]⟩,
    ⟨0, [⟨63,486⟩]⟩, ⟨0, [⟨68,486⟩]⟩,
    ⟨0, [⟨72,485⟩]⟩,
    ⟨13, [⟨78,484⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment083_480 : Segment quarter 83 480 512 19376 :=
  Segment.checked 480 512 19376 [
    ⟨36, [⟨0,25⟩, ⟨83,483⟩]⟩, ⟨50, [⟨0,42⟩, ⟨88,483⟩]⟩,
    ⟨61, [⟨0,54⟩, ⟨94,482⟩]⟩, ⟨72, [⟨0,63⟩, ⟨100,481⟩]⟩,
    ⟨81, [⟨0,71⟩, ⟨105,479⟩]⟩, ⟨90, [⟨0,78⟩, ⟨110,478⟩]⟩,
    ⟨99, [⟨0,84⟩, ⟨115,477⟩]⟩, ⟨107, [⟨0,91⟩, ⟨119,476⟩]⟩,
    ⟨115, [⟨0,97⟩, ⟨123,474⟩]⟩, ⟨122, [⟨0,103⟩, ⟨127,473⟩]⟩,
    ⟨130, [⟨0,109⟩, ⟨129,471⟩]⟩, ⟨137, [⟨0,117⟩, ⟨129,192⟩, ⟨192,469⟩]⟩,
    ⟨144, [⟨0,126⟩, ⟨126,132⟩, ⟨132,144⟩, ⟨144,468⟩]⟩, ⟨151, [⟨0,132⟩, ⟨132,144⟩, ⟨144,466⟩]⟩,
    ⟨157, [⟨0,120⟩, ⟨120,144⟩, ⟨144,464⟩]⟩, ⟨164, [⟨0,96⟩, ⟨96,144⟩, ⟨144,192⟩, ⟨192,462⟩]⟩,
    ⟨170, [⟨0,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩, ⟨176, [⟨0,144⟩, ⟨144,192⟩, ⟨192,458⟩]⟩,
    ⟨182, [⟨0,144⟩, ⟨144,192⟩, ⟨192,456⟩]⟩, ⟨188, [⟨0,144⟩, ⟨144,192⟩, ⟨192,454⟩]⟩,
    ⟨194, [⟨0,144⟩, ⟨144,192⟩, ⟨192,452⟩]⟩, ⟨200, [⟨0,144⟩, ⟨144,192⟩, ⟨192,449⟩]⟩,
    ⟨205, [⟨0,144⟩, ⟨144,192⟩, ⟨192,447⟩]⟩, ⟨210, [⟨0,96⟩, ⟨96,192⟩, ⟨192,445⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,384⟩, ⟨384,429⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row083 : Segment quarter 83 0 512 148704 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment083_000 segment083_032) (Segment.join segment083_064 segment083_096)) (Segment.join (Segment.join segment083_128 segment083_160) (Segment.join segment083_192 segment083_224))) (Segment.join (Segment.join (Segment.join segment083_256 segment083_288) (Segment.join segment083_320 segment083_352)) (Segment.join (Segment.join segment083_384 segment083_416) (Segment.join segment083_448 segment083_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_000 : Segment quarter 84 0 32 20603 :=
  Segment.checked 0 32 20603 [
    ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,418⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,415⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,412⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,388⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,385⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,381⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,322⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,317⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,313⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,308⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,303⟩]⟩,
    ⟨279, [⟨0,294⟩, ⟨294,299⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_032 : Segment quarter 84 32 64 15773 :=
  Segment.checked 32 64 15773 [
    ⟨277, [⟨0,294⟩]⟩, ⟨274, [⟨0,289⟩]⟩,
    ⟨272, [⟨0,284⟩]⟩, ⟨269, [⟨0,279⟩]⟩,
    ⟨266, [⟨0,274⟩]⟩, ⟨262, [⟨0,269⟩]⟩,
    ⟨259, [⟨0,264⟩]⟩, ⟨255, [⟨0,259⟩]⟩,
    ⟨251, [⟨0,254⟩]⟩, ⟨247, [⟨0,249⟩]⟩,
    ⟨243, [⟨0,244⟩]⟩, ⟨238, [⟨0,240⟩]⟩,
    ⟨234, [⟨0,235⟩]⟩, ⟨229, [⟨0,230⟩, ⟨279,298⟩]⟩,
    ⟨224, [⟨0,225⟩, ⟨267,309⟩]⟩, ⟨218, [⟨0,220⟩, ⟨259,317⟩]⟩,
    ⟨213, [⟨0,215⟩, ⟨252,323⟩]⟩, ⟨207, [⟨0,210⟩, ⟨246,329⟩]⟩,
    ⟨201, [⟨0,204⟩, ⟨240,334⟩]⟩, ⟨195, [⟨0,199⟩, ⟨234,338⟩]⟩,
    ⟨189, [⟨0,193⟩, ⟨229,342⟩]⟩, ⟨182, [⟨0,187⟩, ⟨223,346⟩]⟩,
    ⟨175, [⟨0,181⟩, ⟨218,350⟩]⟩, ⟨168, [⟨0,174⟩, ⟨213,354⟩]⟩,
    ⟨161, [⟨0,168⟩, ⟨208,357⟩]⟩, ⟨153, [⟨0,160⟩, ⟨203,361⟩]⟩,
    ⟨145, [⟨0,153⟩, ⟨197,364⟩]⟩, ⟨136, [⟨0,145⟩, ⟨193,367⟩]⟩,
    ⟨127, [⟨0,136⟩, ⟨188,370⟩]⟩, ⟨117, [⟨0,127⟩, ⟨183,372⟩]⟩,
    ⟨107, [⟨0,116⟩, ⟨178,375⟩]⟩,
    ⟨96, [⟨0,105⟩, ⟨173,378⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_064 : Segment quarter 84 64 96 10108 :=
  Segment.checked 64 96 10108 [
    ⟨84, [⟨0,92⟩, ⟨168,380⟩]⟩, ⟨70, [⟨0,77⟩, ⟨164,383⟩]⟩,
    ⟨53, [⟨0,58⟩, ⟨159,385⟩]⟩, ⟨27, [⟨0,27⟩, ⟨155,387⟩]⟩,
    ⟨0, [⟨150,389⟩]⟩, ⟨0, [⟨145,391⟩]⟩,
    ⟨0, [⟨141,393⟩]⟩, ⟨0, [⟨137,395⟩]⟩,
    ⟨0, [⟨132,397⟩]⟩, ⟨0, [⟨128,398⟩]⟩,
    ⟨0, [⟨124,400⟩]⟩, ⟨0, [⟨119,401⟩]⟩,
    ⟨0, [⟨115,403⟩]⟩, ⟨0, [⟨111,404⟩]⟩,
    ⟨0, [⟨107,405⟩]⟩, ⟨0, [⟨103,406⟩]⟩,
    ⟨0, [⟨98,407⟩]⟩, ⟨0, [⟨94,408⟩]⟩,
    ⟨0, [⟨90,409⟩]⟩, ⟨0, [⟨87,410⟩]⟩,
    ⟨0, [⟨83,411⟩]⟩, ⟨0, [⟨79,411⟩]⟩,
    ⟨0, [⟨75,412⟩]⟩, ⟨0, [⟨71,412⟩]⟩,
    ⟨0, [⟨68,413⟩]⟩, ⟨0, [⟨64,413⟩]⟩,
    ⟨0, [⟨61,413⟩]⟩, ⟨0, [⟨57,413⟩]⟩,
    ⟨0, [⟨54,413⟩]⟩, ⟨0, [⟨50,413⟩]⟩,
    ⟨0, [⟨47,413⟩]⟩,
    ⟨0, [⟨44,412⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_096 : Segment quarter 84 96 128 13274 :=
  Segment.checked 96 128 13274 [
    ⟨0, [⟨41,412⟩]⟩, ⟨0, [⟨38,411⟩]⟩,
    ⟨0, [⟨35,411⟩]⟩, ⟨0, [⟨32,410⟩]⟩,
    ⟨0, [⟨29,409⟩]⟩, ⟨0, [⟨27,408⟩]⟩,
    ⟨0, [⟨24,407⟩]⟩, ⟨0, [⟨22,406⟩]⟩,
    ⟨0, [⟨19,405⟩]⟩, ⟨0, [⟨17,404⟩]⟩,
    ⟨0, [⟨15,403⟩]⟩, ⟨0, [⟨13,401⟩]⟩,
    ⟨0, [⟨12,400⟩]⟩, ⟨0, [⟨11,398⟩]⟩,
    ⟨0, [⟨9,397⟩]⟩, ⟨0, [⟨9,395⟩]⟩,
    ⟨0, [⟨8,393⟩]⟩, ⟨0, [⟨8,391⟩]⟩,
    ⟨0, [⟨8,389⟩]⟩, ⟨22, [⟨8,387⟩]⟩,
    ⟨45, [⟨8,385⟩]⟩, ⟨60, [⟨8,382⟩]⟩,
    ⟨72, [⟨7,380⟩]⟩, ⟨83, [⟨6,377⟩]⟩,
    ⟨92, [⟨5,375⟩]⟩, ⟨100, [⟨0,372⟩]⟩,
    ⟨108, [⟨0,369⟩]⟩, ⟨115, [⟨0,366⟩]⟩,
    ⟨121, [⟨0,363⟩]⟩, ⟨127, [⟨0,360⟩]⟩,
    ⟨133, [⟨0,357⟩]⟩,
    ⟨138, [⟨0,354⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_128 : Segment quarter 84 128 160 14292 :=
  Segment.checked 128 160 14292 [
    ⟨143, [⟨0,350⟩]⟩, ⟨147, [⟨0,347⟩]⟩,
    ⟨152, [⟨0,343⟩]⟩, ⟨156, [⟨0,340⟩]⟩,
    ⟨159, [⟨0,336⟩]⟩, ⟨163, [⟨0,332⟩]⟩,
    ⟨166, [⟨0,328⟩]⟩, ⟨169, [⟨0,324⟩]⟩,
    ⟨171, [⟨0,320⟩]⟩, ⟨173, [⟨0,315⟩]⟩,
    ⟨175, [⟨0,311⟩]⟩, ⟨177, [⟨0,306⟩]⟩,
    ⟨179, [⟨0,302⟩]⟩, ⟨180, [⟨0,297⟩]⟩,
    ⟨181, [⟨0,292⟩]⟩, ⟨181, [⟨0,287⟩]⟩,
    ⟨182, [⟨0,282⟩]⟩, ⟨182, [⟨0,276⟩]⟩,
    ⟨181, [⟨0,271⟩]⟩, ⟨181, [⟨0,265⟩]⟩,
    ⟨180, [⟨0,260⟩]⟩, ⟨178, [⟨0,254⟩]⟩,
    ⟨177, [⟨0,248⟩]⟩, ⟨175, [⟨0,241⟩]⟩,
    ⟨172, [⟨0,235⟩]⟩, ⟨169, [⟨0,228⟩]⟩,
    ⟨166, [⟨0,221⟩]⟩, ⟨163, [⟨0,214⟩]⟩,
    ⟨159, [⟨0,207⟩]⟩, ⟨155, [⟨0,199⟩]⟩,
    ⟨150, [⟨0,191⟩]⟩,
    ⟨145, [⟨0,183⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_160 : Segment quarter 84 160 192 2219 :=
  Segment.checked 160 192 2219 [
    ⟨140, [⟨0,174⟩]⟩, ⟨134, [⟨0,165⟩]⟩,
    ⟨127, [⟨0,155⟩]⟩, ⟨119, [⟨0,144⟩]⟩,
    ⟨111, [⟨0,133⟩]⟩, ⟨102, [⟨0,121⟩]⟩,
    ⟨91, [⟨0,107⟩]⟩, ⟨79, [⟨0,92⟩]⟩,
    ⟨63, [⟨0,73⟩]⟩, ⟨42, [⟨0,47⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment084_192 : Segment quarter 84 192 224 0 :=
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
theorem segment084_224 : Segment quarter 84 224 256 0 :=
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
theorem segment084_256 : Segment quarter 84 256 288 771 :=
  Segment.checked 256 288 771 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨13, []⟩, ⟨25, []⟩,
    ⟨32, []⟩, ⟨36, []⟩,
    ⟨39, []⟩, ⟨38, [⟨31,55⟩]⟩,
    ⟨36, [⟨28,63⟩]⟩, ⟨33, [⟨26,69⟩]⟩,
    ⟨27, [⟨25,75⟩]⟩, ⟨17, [⟨24,80⟩]⟩,
    ⟨0, [⟨23,84⟩]⟩, ⟨0, [⟨22,87⟩]⟩,
    ⟨0, [⟨21,90⟩]⟩,
    ⟨0, [⟨21,93⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_288 : Segment quarter 84 288 320 615 :=
  Segment.checked 288 320 615 [
    ⟨0, [⟨21,95⟩]⟩, ⟨0, [⟨23,97⟩]⟩,
    ⟨0, [⟨24,99⟩]⟩, ⟨0, [⟨27,100⟩]⟩,
    ⟨0, [⟨30,101⟩]⟩, ⟨0, [⟨34,101⟩]⟩,
    ⟨0, [⟨39,100⟩]⟩, ⟨0, [⟨45,98⟩]⟩,
    ⟨0, [⟨53,95⟩]⟩, ⟨0, [⟨63,88⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment084_320 : Segment quarter 84 320 352 0 :=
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
theorem segment084_352 : Segment quarter 84 352 384 1480 :=
  Segment.checked 352 384 1480 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨72, [⟨0,83⟩]⟩, ⟨88, [⟨0,102⟩]⟩,
    ⟨102, [⟨0,118⟩]⟩, ⟨114, [⟨0,132⟩]⟩,
    ⟨124, [⟨0,145⟩]⟩,
    ⟨134, [⟨0,157⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_384 : Segment quarter 84 384 416 15778 :=
  Segment.checked 384 416 15778 [
    ⟨143, [⟨0,168⟩]⟩, ⟨151, [⟨0,178⟩]⟩,
    ⟨159, [⟨0,188⟩]⟩, ⟨166, [⟨0,197⟩]⟩,
    ⟨172, [⟨0,206⟩]⟩, ⟨178, [⟨0,215⟩]⟩,
    ⟨184, [⟨0,223⟩]⟩, ⟨189, [⟨0,231⟩]⟩,
    ⟨194, [⟨0,238⟩]⟩, ⟨199, [⟨0,246⟩]⟩,
    ⟨204, [⟨0,253⟩]⟩, ⟨208, [⟨0,260⟩]⟩,
    ⟨211, [⟨0,267⟩]⟩, ⟨215, [⟨0,273⟩]⟩,
    ⟨218, [⟨0,280⟩]⟩, ⟨221, [⟨0,286⟩]⟩,
    ⟨224, [⟨0,292⟩]⟩, ⟨226, [⟨0,298⟩]⟩,
    ⟨228, [⟨0,304⟩]⟩, ⟨230, [⟨0,310⟩]⟩,
    ⟨232, [⟨0,315⟩]⟩, ⟨233, [⟨0,321⟩]⟩,
    ⟨235, [⟨0,326⟩]⟩, ⟨236, [⟨0,332⟩]⟩,
    ⟨236, [⟨0,337⟩]⟩, ⟨237, [⟨0,342⟩]⟩,
    ⟨237, [⟨0,347⟩]⟩, ⟨236, [⟨0,352⟩]⟩,
    ⟨236, [⟨0,356⟩]⟩, ⟨235, [⟨0,361⟩]⟩,
    ⟨234, [⟨0,366⟩]⟩,
    ⟨233, [⟨0,370⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_416 : Segment quarter 84 416 448 19421 :=
  Segment.checked 416 448 19421 [
    ⟨232, [⟨0,374⟩]⟩, ⟨231, [⟨0,379⟩]⟩,
    ⟨229, [⟨0,383⟩]⟩, ⟨227, [⟨0,387⟩]⟩,
    ⟨225, [⟨0,391⟩]⟩, ⟨223, [⟨0,395⟩]⟩,
    ⟨220, [⟨0,399⟩]⟩, ⟨217, [⟨0,403⟩]⟩,
    ⟨214, [⟨0,406⟩]⟩, ⟨211, [⟨0,410⟩]⟩,
    ⟨208, [⟨0,414⟩]⟩, ⟨205, [⟨0,417⟩]⟩,
    ⟨201, [⟨0,420⟩]⟩, ⟨197, [⟨0,424⟩]⟩,
    ⟨193, [⟨0,427⟩]⟩, ⟨189, [⟨0,430⟩]⟩,
    ⟨185, [⟨0,433⟩]⟩, ⟨180, [⟨0,436⟩]⟩,
    ⟨175, [⟨0,439⟩]⟩, ⟨170, [⟨0,442⟩]⟩,
    ⟨165, [⟨0,444⟩]⟩, ⟨160, [⟨0,447⟩]⟩,
    ⟨155, [⟨0,449⟩]⟩, ⟨149, [⟨0,452⟩]⟩,
    ⟨143, [⟨0,454⟩]⟩, ⟨137, [⟨0,457⟩]⟩,
    ⟨131, [⟨0,459⟩]⟩, ⟨124, [⟨0,461⟩]⟩,
    ⟨118, [⟨0,463⟩]⟩, ⟨111, [⟨0,465⟩]⟩,
    ⟨104, [⟨0,467⟩]⟩,
    ⟨96, [⟨0,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_448 : Segment quarter 84 448 480 14912 :=
  Segment.checked 448 480 14912 [
    ⟨88, [⟨4,470⟩]⟩, ⟨80, [⟨8,472⟩]⟩,
    ⟨71, [⟨10,474⟩]⟩, ⟨61, [⟨11,475⟩]⟩,
    ⟨50, [⟨11,477⟩]⟩, ⟨37, [⟨12,478⟩]⟩,
    ⟨17, [⟨12,479⟩]⟩, ⟨0, [⟨12,480⟩]⟩,
    ⟨0, [⟨12,481⟩]⟩, ⟨0, [⟨13,482⟩]⟩,
    ⟨0, [⟨13,483⟩]⟩, ⟨0, [⟨14,484⟩]⟩,
    ⟨0, [⟨15,485⟩]⟩, ⟨0, [⟨17,486⟩]⟩,
    ⟨0, [⟨19,486⟩]⟩, ⟨0, [⟨21,487⟩]⟩,
    ⟨0, [⟨23,487⟩]⟩, ⟨0, [⟨26,487⟩]⟩,
    ⟨0, [⟨29,488⟩]⟩, ⟨0, [⟨32,488⟩]⟩,
    ⟨0, [⟨35,488⟩]⟩, ⟨0, [⟨38,488⟩]⟩,
    ⟨0, [⟨41,488⟩]⟩, ⟨0, [⟨45,488⟩]⟩,
    ⟨0, [⟨49,487⟩]⟩, ⟨0, [⟨52,487⟩]⟩,
    ⟨0, [⟨57,487⟩]⟩, ⟨0, [⟨61,486⟩]⟩,
    ⟨0, [⟨65,486⟩]⟩, ⟨0, [⟨70,485⟩]⟩,
    ⟨0, [⟨75,484⟩]⟩,
    ⟨24, [⟨80,483⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment084_480 : Segment quarter 84 480 512 19446 :=
  Segment.checked 480 512 19446 [
    ⟨42, [⟨0,34⟩, ⟨86,482⟩]⟩, ⟨55, [⟨0,48⟩, ⟨91,482⟩]⟩,
    ⟨66, [⟨0,59⟩, ⟨97,480⟩]⟩, ⟨76, [⟨0,67⟩, ⟨102,479⟩]⟩,
    ⟨85, [⟨0,74⟩, ⟨108,478⟩]⟩, ⟨94, [⟨0,81⟩, ⟨113,477⟩]⟩,
    ⟨102, [⟨0,88⟩, ⟨118,476⟩]⟩, ⟨110, [⟨0,94⟩, ⟨122,474⟩]⟩,
    ⟨118, [⟨0,100⟩, ⟨126,473⟩]⟩, ⟨126, [⟨0,106⟩, ⟨129,471⟩]⟩,
    ⟨133, [⟨0,113⟩, ⟨130,470⟩]⟩, ⟨140, [⟨0,120⟩, ⟨130,144⟩, ⟨144,468⟩]⟩,
    ⟨147, [⟨0,120⟩, ⟨120,132⟩, ⟨132,144⟩, ⟨144,466⟩]⟩, ⟨154, [⟨0,120⟩, ⟨120,144⟩, ⟨144,464⟩]⟩,
    ⟨160, [⟨0,120⟩, ⟨120,144⟩, ⟨144,192⟩, ⟨192,463⟩]⟩, ⟨167, [⟨0,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩,
    ⟨173, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩, ⟨179, [⟨0,144⟩, ⟨144,192⟩, ⟨192,457⟩]⟩,
    ⟨185, [⟨0,144⟩, ⟨144,192⟩, ⟨192,454⟩]⟩, ⟨191, [⟨0,144⟩, ⟨144,192⟩, ⟨192,452⟩]⟩,
    ⟨197, [⟨0,144⟩, ⟨144,192⟩, ⟨192,450⟩]⟩, ⟨202, [⟨0,144⟩, ⟨144,192⟩, ⟨192,448⟩]⟩,
    ⟨208, [⟨0,96⟩, ⟨96,192⟩, ⟨192,445⟩]⟩, ⟨213, [⟨0,96⟩, ⟨96,192⟩, ⟨192,443⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,408⟩, ⟨408,429⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,288⟩, ⟨288,427⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,421⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row084 : Segment quarter 84 0 512 148692 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment084_000 segment084_032) (Segment.join segment084_064 segment084_096)) (Segment.join (Segment.join segment084_128 segment084_160) (Segment.join segment084_192 segment084_224))) (Segment.join (Segment.join (Segment.join segment084_256 segment084_288) (Segment.join segment084_320 segment084_352)) (Segment.join (Segment.join segment084_384 segment084_416) (Segment.join segment084_448 segment084_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_000 : Segment quarter 85 0 32 20539 :=
  Segment.checked 0 32 20539 [
    ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,406⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,390⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,386⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,382⟩]⟩, ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,379⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,375⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,332⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,310⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,305⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,300⟩]⟩,
    ⟨278, [⟨0,295⟩, ⟨295,296⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_032 : Segment quarter 85 32 64 15780 :=
  Segment.checked 32 64 15780 [
    ⟨276, [⟨0,291⟩]⟩, ⟨273, [⟨0,286⟩]⟩,
    ⟨271, [⟨0,281⟩]⟩, ⟨268, [⟨0,276⟩]⟩,
    ⟨264, [⟨0,271⟩]⟩, ⟨261, [⟨0,266⟩]⟩,
    ⟨257, [⟨0,261⟩]⟩, ⟨254, [⟨0,256⟩]⟩,
    ⟨250, [⟨0,251⟩]⟩, ⟨245, [⟨0,246⟩]⟩,
    ⟨241, [⟨0,241⟩]⟩, ⟨236, [⟨0,237⟩]⟩,
    ⟨232, [⟨0,232⟩, ⟨280,298⟩]⟩, ⟨227, [⟨0,227⟩, ⟨268,310⟩]⟩,
    ⟨221, [⟨0,222⟩, ⟨260,317⟩]⟩, ⟨216, [⟨0,217⟩, ⟨253,323⟩]⟩,
    ⟨210, [⟨0,212⟩, ⟨247,329⟩]⟩, ⟨205, [⟨0,207⟩, ⟨241,334⟩]⟩,
    ⟨199, [⟨0,201⟩, ⟨236,338⟩]⟩, ⟨192, [⟨0,196⟩, ⟨230,343⟩]⟩,
    ⟨186, [⟨0,190⟩, ⟨225,347⟩]⟩, ⟨179, [⟨0,184⟩, ⟨220,350⟩]⟩,
    ⟨172, [⟨0,178⟩, ⟨214,354⟩]⟩, ⟨165, [⟨0,171⟩, ⟨209,358⟩]⟩,
    ⟨157, [⟨0,164⟩, ⟨204,361⟩]⟩, ⟨149, [⟨0,157⟩, ⟨199,364⟩]⟩,
    ⟨141, [⟨0,149⟩, ⟨194,367⟩]⟩, ⟨132, [⟨0,141⟩, ⟨189,370⟩]⟩,
    ⟨123, [⟨0,132⟩, ⟨184,373⟩]⟩, ⟨113, [⟨0,122⟩, ⟨179,376⟩]⟩,
    ⟨103, [⟨0,112⟩, ⟨175,378⟩]⟩,
    ⟨91, [⟨0,100⟩, ⟨170,381⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_064 : Segment quarter 85 64 96 10155 :=
  Segment.checked 64 96 10155 [
    ⟨78, [⟨0,86⟩, ⟨165,383⟩]⟩, ⟨63, [⟨0,70⟩, ⟨161,385⟩]⟩,
    ⟨44, [⟨0,48⟩, ⟨156,388⟩]⟩, ⟨0, [⟨151,390⟩]⟩,
    ⟨0, [⟨147,392⟩]⟩, ⟨0, [⟨142,394⟩]⟩,
    ⟨0, [⟨138,395⟩]⟩, ⟨0, [⟨134,397⟩]⟩,
    ⟨0, [⟨129,399⟩]⟩, ⟨0, [⟨125,400⟩]⟩,
    ⟨0, [⟨121,402⟩]⟩, ⟨0, [⟨116,403⟩]⟩,
    ⟨0, [⟨112,405⟩]⟩, ⟨0, [⟨108,406⟩]⟩,
    ⟨0, [⟨104,407⟩]⟩, ⟨0, [⟨100,408⟩]⟩,
    ⟨0, [⟨96,409⟩]⟩, ⟨0, [⟨92,410⟩]⟩,
    ⟨0, [⟨88,411⟩]⟩, ⟨0, [⟨84,412⟩]⟩,
    ⟨0, [⟨80,412⟩]⟩, ⟨0, [⟨76,413⟩]⟩,
    ⟨0, [⟨73,413⟩]⟩, ⟨0, [⟨69,414⟩]⟩,
    ⟨0, [⟨65,414⟩]⟩, ⟨0, [⟨62,414⟩]⟩,
    ⟨0, [⟨58,414⟩]⟩, ⟨0, [⟨55,414⟩]⟩,
    ⟨0, [⟨51,414⟩]⟩, ⟨0, [⟨48,414⟩]⟩,
    ⟨0, [⟨45,414⟩]⟩,
    ⟨0, [⟨42,413⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_096 : Segment quarter 85 96 128 13392 :=
  Segment.checked 96 128 13392 [
    ⟨0, [⟨39,413⟩]⟩, ⟨0, [⟨36,412⟩]⟩,
    ⟨0, [⟨33,411⟩]⟩, ⟨0, [⟨30,411⟩]⟩,
    ⟨0, [⟨27,410⟩]⟩, ⟨0, [⟨25,409⟩]⟩,
    ⟨0, [⟨22,408⟩]⟩, ⟨0, [⟨20,407⟩]⟩,
    ⟨0, [⟨18,406⟩]⟩, ⟨0, [⟨16,404⟩]⟩,
    ⟨0, [⟨14,403⟩]⟩, ⟨0, [⟨12,402⟩]⟩,
    ⟨0, [⟨11,400⟩]⟩, ⟨0, [⟨10,399⟩]⟩,
    ⟨0, [⟨9,397⟩]⟩, ⟨0, [⟨8,395⟩]⟩,
    ⟨0, [⟨8,393⟩]⟩, ⟨0, [⟨8,391⟩]⟩,
    ⟨0, [⟨8,389⟩]⟩, ⟨39, [⟨8,387⟩]⟩,
    ⟨56, [⟨8,385⟩]⟩, ⟨69, [⟨7,382⟩]⟩,
    ⟨79, [⟨7,380⟩]⟩, ⟨89, [⟨5,377⟩]⟩,
    ⟨97, [⟨1,374⟩]⟩, ⟨105, [⟨0,372⟩]⟩,
    ⟨112, [⟨0,369⟩]⟩, ⟨119, [⟨0,366⟩]⟩,
    ⟨125, [⟨0,363⟩]⟩, ⟨131, [⟨0,360⟩]⟩,
    ⟨136, [⟨0,356⟩]⟩,
    ⟨141, [⟨0,353⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_128 : Segment quarter 85 128 160 14261 :=
  Segment.checked 128 160 14261 [
    ⟨146, [⟨0,350⟩]⟩, ⟨150, [⟨0,346⟩]⟩,
    ⟨155, [⟨0,342⟩]⟩, ⟨158, [⟨0,339⟩]⟩,
    ⟨162, [⟨0,335⟩]⟩, ⟨165, [⟨0,331⟩]⟩,
    ⟨168, [⟨0,327⟩]⟩, ⟨171, [⟨0,323⟩]⟩,
    ⟨173, [⟨0,318⟩]⟩, ⟨175, [⟨0,314⟩]⟩,
    ⟨177, [⟨0,310⟩]⟩, ⟨179, [⟨0,305⟩]⟩,
    ⟨180, [⟨0,300⟩]⟩, ⟨181, [⟨0,295⟩]⟩,
    ⟨182, [⟨0,290⟩]⟩, ⟨182, [⟨0,285⟩]⟩,
    ⟨183, [⟨0,280⟩]⟩, ⟨182, [⟨0,275⟩]⟩,
    ⟨182, [⟨0,269⟩]⟩, ⟨181, [⟨0,263⟩]⟩,
    ⟨180, [⟨0,258⟩]⟩, ⟨178, [⟨0,252⟩]⟩,
    ⟨176, [⟨0,245⟩]⟩, ⟨174, [⟨0,239⟩]⟩,
    ⟨172, [⟨0,233⟩]⟩, ⟨169, [⟨0,226⟩]⟩,
    ⟨166, [⟨0,219⟩]⟩, ⟨162, [⟨0,212⟩]⟩,
    ⟨158, [⟨0,204⟩]⟩, ⟨154, [⟨0,196⟩]⟩,
    ⟨149, [⟨0,188⟩]⟩,
    ⟨143, [⟨0,179⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_160 : Segment quarter 85 160 192 2108 :=
  Segment.checked 160 192 2108 [
    ⟨138, [⟨0,170⟩]⟩, ⟨131, [⟨0,161⟩]⟩,
    ⟨124, [⟨0,151⟩]⟩, ⟨116, [⟨0,140⟩]⟩,
    ⟨108, [⟨0,129⟩]⟩, ⟨98, [⟨0,116⟩]⟩,
    ⟨86, [⟨0,101⟩]⟩, ⟨73, [⟨0,85⟩]⟩,
    ⟨56, [⟨0,64⟩]⟩, ⟨29, [⟨0,32⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment085_192 : Segment quarter 85 192 224 0 :=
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
theorem segment085_224 : Segment quarter 85 224 256 0 :=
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
theorem segment085_256 : Segment quarter 85 256 288 761 :=
  Segment.checked 256 288 761 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨19, []⟩, ⟨28, []⟩,
    ⟨33, []⟩, ⟨37, []⟩,
    ⟨38, [⟨38,44⟩]⟩, ⟨37, [⟨31,57⟩]⟩,
    ⟨34, [⟨28,64⟩]⟩, ⟨29, [⟨26,70⟩]⟩,
    ⟨21, [⟨25,76⟩]⟩, ⟨0, [⟨24,80⟩]⟩,
    ⟨0, [⟨23,84⟩]⟩, ⟨0, [⟨22,87⟩]⟩,
    ⟨0, [⟨21,90⟩]⟩,
    ⟨0, [⟨22,93⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_288 : Segment quarter 85 288 320 522 :=
  Segment.checked 288 320 522 [
    ⟨0, [⟨23,95⟩]⟩, ⟨0, [⟨24,96⟩]⟩,
    ⟨0, [⟨27,97⟩]⟩, ⟨0, [⟨30,98⟩]⟩,
    ⟨0, [⟨34,98⟩]⟩, ⟨0, [⟨38,98⟩]⟩,
    ⟨0, [⟨44,96⟩]⟩, ⟨0, [⟨52,92⟩]⟩,
    ⟨0, [⟨62,86⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment085_320 : Segment quarter 85 320 352 0 :=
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
theorem segment085_352 : Segment quarter 85 352 384 1633 :=
  Segment.checked 352 384 1633 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨79, [⟨0,91⟩]⟩, ⟨94, [⟨0,109⟩]⟩,
    ⟨107, [⟨0,124⟩]⟩, ⟨118, [⟨0,138⟩]⟩,
    ⟨128, [⟨0,150⟩]⟩,
    ⟨138, [⟨0,161⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_384 : Segment quarter 85 384 416 15885 :=
  Segment.checked 384 416 15885 [
    ⟨146, [⟨0,172⟩]⟩, ⟨154, [⟨0,182⟩]⟩,
    ⟨161, [⟨0,192⟩]⟩, ⟨168, [⟨0,201⟩]⟩,
    ⟨175, [⟨0,209⟩]⟩, ⟨181, [⟨0,218⟩]⟩,
    ⟨186, [⟨0,226⟩]⟩, ⟨191, [⟨0,234⟩]⟩,
    ⟨196, [⟨0,241⟩]⟩, ⟨201, [⟨0,249⟩]⟩,
    ⟨205, [⟨0,256⟩]⟩, ⟨209, [⟨0,262⟩]⟩,
    ⟨213, [⟨0,269⟩]⟩, ⟨216, [⟨0,276⟩]⟩,
    ⟨219, [⟨0,282⟩]⟩, ⟨222, [⟨0,288⟩]⟩,
    ⟨224, [⟨0,294⟩]⟩, ⟨227, [⟨0,300⟩]⟩,
    ⟨229, [⟨0,306⟩]⟩, ⟨231, [⟨0,312⟩]⟩,
    ⟨232, [⟨0,318⟩]⟩, ⟨234, [⟨0,323⟩]⟩,
    ⟨235, [⟨0,328⟩]⟩, ⟨235, [⟨0,334⟩]⟩,
    ⟨236, [⟨0,339⟩]⟩, ⟨236, [⟨0,344⟩]⟩,
    ⟨236, [⟨0,349⟩]⟩, ⟨236, [⟨0,353⟩]⟩,
    ⟨235, [⟨0,358⟩]⟩, ⟨234, [⟨0,363⟩]⟩,
    ⟨233, [⟨0,367⟩]⟩,
    ⟨232, [⟨0,372⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_416 : Segment quarter 85 416 448 19357 :=
  Segment.checked 416 448 19357 [
    ⟨231, [⟨0,376⟩]⟩, ⟨229, [⟨0,380⟩]⟩,
    ⟨227, [⟨0,385⟩]⟩, ⟨225, [⟨0,389⟩]⟩,
    ⟨223, [⟨0,393⟩]⟩, ⟨221, [⟨0,397⟩]⟩,
    ⟨218, [⟨0,400⟩]⟩, ⟨215, [⟨0,404⟩]⟩,
    ⟨212, [⟨0,408⟩]⟩, ⟨209, [⟨0,411⟩]⟩,
    ⟨206, [⟨0,415⟩]⟩, ⟨202, [⟨0,418⟩]⟩,
    ⟨198, [⟨0,422⟩]⟩, ⟨195, [⟨0,425⟩]⟩,
    ⟨190, [⟨0,428⟩]⟩, ⟨186, [⟨0,431⟩]⟩,
    ⟨182, [⟨0,434⟩]⟩, ⟨177, [⟨0,437⟩]⟩,
    ⟨172, [⟨0,440⟩]⟩, ⟨167, [⟨0,442⟩]⟩,
    ⟨162, [⟨0,445⟩]⟩, ⟨157, [⟨0,448⟩]⟩,
    ⟨151, [⟨0,450⟩]⟩, ⟨145, [⟨0,453⟩]⟩,
    ⟨139, [⟨0,455⟩]⟩, ⟨133, [⟨0,457⟩]⟩,
    ⟨127, [⟨0,459⟩]⟩, ⟨120, [⟨0,462⟩]⟩,
    ⟨113, [⟨0,464⟩]⟩, ⟨106, [⟨0,465⟩]⟩,
    ⟨99, [⟨0,467⟩]⟩,
    ⟨91, [⟨0,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_448 : Segment quarter 85 448 480 14825 :=
  Segment.checked 448 480 14825 [
    ⟨83, [⟨7,471⟩]⟩, ⟨74, [⟨9,472⟩]⟩,
    ⟨65, [⟨10,474⟩]⟩, ⟨54, [⟨11,475⟩]⟩,
    ⟨42, [⟨11,477⟩]⟩, ⟨25, [⟨12,478⟩]⟩,
    ⟨0, [⟨12,479⟩]⟩, ⟨0, [⟨12,480⟩]⟩,
    ⟨0, [⟨12,481⟩]⟩, ⟨0, [⟨13,482⟩]⟩,
    ⟨0, [⟨14,483⟩]⟩, ⟨0, [⟨15,484⟩]⟩,
    ⟨0, [⟨16,485⟩]⟩, ⟨0, [⟨18,485⟩]⟩,
    ⟨0, [⟨20,486⟩]⟩, ⟨0, [⟨22,486⟩]⟩,
    ⟨0, [⟨25,487⟩]⟩, ⟨0, [⟨27,487⟩]⟩,
    ⟨0, [⟨30,487⟩]⟩, ⟨0, [⟨33,487⟩]⟩,
    ⟨0, [⟨36,487⟩]⟩, ⟨0, [⟨40,487⟩]⟩,
    ⟨0, [⟨43,487⟩]⟩, ⟨0, [⟨47,487⟩]⟩,
    ⟨0, [⟨51,487⟩]⟩, ⟨0, [⟨55,486⟩]⟩,
    ⟨0, [⟨59,486⟩]⟩, ⟨0, [⟨63,485⟩]⟩,
    ⟨0, [⟨68,485⟩]⟩, ⟨0, [⟨73,484⟩]⟩,
    ⟨0, [⟨78,483⟩]⟩,
    ⟨33, [⟨0,22⟩, ⟨83,482⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment085_480 : Segment quarter 85 480 512 19513 :=
  Segment.checked 480 512 19513 [
    ⟨48, [⟨0,41⟩, ⟨88,481⟩]⟩, ⟨60, [⟨0,53⟩, ⟨94,480⟩]⟩,
    ⟨70, [⟨0,63⟩, ⟨100,479⟩]⟩, ⟨80, [⟨0,71⟩, ⟨105,478⟩]⟩,
    ⟨89, [⟨0,78⟩, ⟨110,477⟩]⟩, ⟨98, [⟨0,84⟩, ⟨115,476⟩]⟩,
    ⟨106, [⟨0,91⟩, ⟨120,474⟩]⟩, ⟨114, [⟨0,97⟩, ⟨124,473⟩]⟩,
    ⟨122, [⟨0,103⟩, ⟨128,471⟩]⟩, ⟨129, [⟨0,109⟩, ⟨131,470⟩]⟩,
    ⟨136, [⟨0,116⟩, ⟨131,468⟩]⟩, ⟨143, [⟨0,125⟩, ⟨130,144⟩, ⟨144,467⟩]⟩,
    ⟨150, [⟨0,132⟩, ⟨132,144⟩, ⟨144,465⟩]⟩, ⟨157, [⟨0,120⟩, ⟨120,144⟩, ⟨144,463⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩, ⟨170, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩,
    ⟨176, [⟨0,144⟩, ⟨144,192⟩, ⟨192,457⟩]⟩, ⟨182, [⟨0,144⟩, ⟨144,192⟩, ⟨192,455⟩]⟩,
    ⟨188, [⟨0,144⟩, ⟨144,192⟩, ⟨192,453⟩]⟩, ⟨194, [⟨0,144⟩, ⟨144,192⟩, ⟨192,450⟩]⟩,
    ⟨199, [⟨0,144⟩, ⟨144,192⟩, ⟨192,448⟩]⟩, ⟨205, [⟨0,144⟩, ⟨144,192⟩, ⟨192,446⟩]⟩,
    ⟨210, [⟨0,96⟩, ⟨96,192⟩, ⟨192,443⟩]⟩, ⟨215, [⟨0,96⟩, ⟨96,192⟩, ⟨192,441⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,288⟩, ⟨288,427⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row085 : Segment quarter 85 0 512 148731 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment085_000 segment085_032) (Segment.join segment085_064 segment085_096)) (Segment.join (Segment.join segment085_128 segment085_160) (Segment.join segment085_192 segment085_224))) (Segment.join (Segment.join (Segment.join segment085_256 segment085_288) (Segment.join segment085_320 segment085_352)) (Segment.join (Segment.join segment085_384 segment085_416) (Segment.join segment085_448 segment085_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_000 : Segment quarter 86 0 32 20471 :=
  Segment.checked 0 32 20471 [
    ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,407⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,397⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,384⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,380⟩]⟩, ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,376⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,373⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,329⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,311⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,307⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,302⟩]⟩,
    ⟨280, [⟨0,294⟩, ⟨294,297⟩]⟩,
    ⟨277, [⟨0,292⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_032 : Segment quarter 86 32 64 15766 :=
  Segment.checked 32 64 15766 [
    ⟨275, [⟨0,287⟩]⟩, ⟨272, [⟨0,282⟩]⟩,
    ⟨269, [⟨0,277⟩]⟩, ⟨266, [⟨0,272⟩]⟩,
    ⟨263, [⟨0,267⟩]⟩, ⟨259, [⟨0,262⟩]⟩,
    ⟨256, [⟨0,257⟩]⟩, ⟨252, [⟨0,253⟩]⟩,
    ⟨248, [⟨0,248⟩]⟩, ⟨243, [⟨0,243⟩]⟩,
    ⟨239, [⟨0,238⟩]⟩, ⟨234, [⟨0,234⟩, ⟨282,297⟩]⟩,
    ⟨229, [⟨0,229⟩, ⟨270,310⟩]⟩, ⟨224, [⟨0,224⟩, ⟨262,317⟩]⟩,
    ⟨219, [⟨0,219⟩, ⟨255,324⟩]⟩, ⟨214, [⟨0,214⟩, ⟨249,329⟩]⟩,
    ⟨208, [⟨0,209⟩, ⟨243,334⟩]⟩, ⟨202, [⟨0,204⟩, ⟨237,339⟩]⟩,
    ⟨196, [⟨0,198⟩, ⟨232,343⟩]⟩, ⟨190, [⟨0,193⟩, ⟨226,347⟩]⟩,
    ⟨183, [⟨0,187⟩, ⟨221,351⟩]⟩, ⟨176, [⟨0,181⟩, ⟨216,354⟩]⟩,
    ⟨169, [⟨0,175⟩, ⟨211,358⟩]⟩, ⟨162, [⟨0,168⟩, ⟨206,361⟩]⟩,
    ⟨154, [⟨0,161⟩, ⟨201,364⟩]⟩, ⟨146, [⟨0,153⟩, ⟨196,367⟩]⟩,
    ⟨137, [⟨0,146⟩, ⟨191,370⟩]⟩, ⟨128, [⟨0,137⟩, ⟨186,373⟩]⟩,
    ⟨119, [⟨0,128⟩, ⟨181,376⟩]⟩, ⟨109, [⟨0,118⟩, ⟨176,378⟩]⟩,
    ⟨98, [⟨0,107⟩, ⟨172,381⟩]⟩,
    ⟨86, [⟨0,94⟩, ⟨167,383⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_064 : Segment quarter 86 64 96 10246 :=
  Segment.checked 64 96 10246 [
    ⟨72, [⟨0,80⟩, ⟨162,386⟩]⟩, ⟨56, [⟨0,62⟩, ⟨158,388⟩]⟩,
    ⟨34, [⟨0,35⟩, ⟨153,390⟩]⟩, ⟨0, [⟨148,392⟩]⟩,
    ⟨0, [⟨144,394⟩]⟩, ⟨0, [⟨139,396⟩]⟩,
    ⟨0, [⟨135,398⟩]⟩, ⟨0, [⟨131,399⟩]⟩,
    ⟨0, [⟨126,401⟩]⟩, ⟨0, [⟨122,403⟩]⟩,
    ⟨0, [⟨118,404⟩]⟩, ⟨0, [⟨114,405⟩]⟩,
    ⟨0, [⟨109,407⟩]⟩, ⟨0, [⟨105,408⟩]⟩,
    ⟨0, [⟨101,409⟩]⟩, ⟨0, [⟨97,410⟩]⟩,
    ⟨0, [⟨93,411⟩]⟩, ⟨0, [⟨89,412⟩]⟩,
    ⟨0, [⟨85,412⟩]⟩, ⟨0, [⟨81,413⟩]⟩,
    ⟨0, [⟨78,414⟩]⟩, ⟨0, [⟨74,414⟩]⟩,
    ⟨0, [⟨70,415⟩]⟩, ⟨0, [⟨67,415⟩]⟩,
    ⟨0, [⟨63,415⟩]⟩, ⟨0, [⟨59,415⟩]⟩,
    ⟨0, [⟨56,415⟩]⟩, ⟨0, [⟨53,415⟩]⟩,
    ⟨0, [⟨49,415⟩]⟩, ⟨0, [⟨46,415⟩]⟩,
    ⟨0, [⟨43,415⟩]⟩,
    ⟨0, [⟨40,414⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_096 : Segment quarter 86 96 128 13522 :=
  Segment.checked 96 128 13522 [
    ⟨0, [⟨37,414⟩]⟩, ⟨0, [⟨34,413⟩]⟩,
    ⟨0, [⟨31,412⟩]⟩, ⟨0, [⟨28,411⟩]⟩,
    ⟨0, [⟨26,411⟩]⟩, ⟨0, [⟨23,410⟩]⟩,
    ⟨0, [⟨21,409⟩]⟩, ⟨0, [⟨19,407⟩]⟩,
    ⟨0, [⟨17,406⟩]⟩, ⟨0, [⟨15,405⟩]⟩,
    ⟨0, [⟨13,403⟩]⟩, ⟨0, [⟨11,402⟩]⟩,
    ⟨0, [⟨10,400⟩]⟩, ⟨0, [⟨9,399⟩]⟩,
    ⟨0, [⟨9,397⟩]⟩, ⟨0, [⟨8,395⟩]⟩,
    ⟨0, [⟨8,393⟩]⟩, ⟨0, [⟨8,391⟩]⟩,
    ⟨31, [⟨8,389⟩]⟩, ⟨51, [⟨8,387⟩]⟩,
    ⟨65, [⟨8,384⟩]⟩, ⟨76, [⟨7,382⟩]⟩,
    ⟨86, [⟨6,379⟩]⟩, ⟨95, [⟨3,377⟩]⟩,
    ⟨103, [⟨0,374⟩]⟩, ⟨110, [⟨0,371⟩]⟩,
    ⟨117, [⟨0,368⟩]⟩, ⟨123, [⟨0,365⟩]⟩,
    ⟨129, [⟨0,362⟩]⟩, ⟨135, [⟨0,359⟩]⟩,
    ⟨140, [⟨0,356⟩]⟩,
    ⟨145, [⟨0,352⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_128 : Segment quarter 86 128 160 14226 :=
  Segment.checked 128 160 14226 [
    ⟨149, [⟨0,349⟩]⟩, ⟨153, [⟨0,345⟩]⟩,
    ⟨157, [⟨0,342⟩]⟩, ⟨161, [⟨0,338⟩]⟩,
    ⟨164, [⟨0,334⟩]⟩, ⟨167, [⟨0,330⟩]⟩,
    ⟨170, [⟨0,326⟩]⟩, ⟨173, [⟨0,322⟩]⟩,
    ⟨175, [⟨0,317⟩]⟩, ⟨177, [⟨0,313⟩]⟩,
    ⟨179, [⟨0,308⟩]⟩, ⟨180, [⟨0,304⟩]⟩,
    ⟨181, [⟨0,299⟩]⟩, ⟨182, [⟨0,294⟩]⟩,
    ⟨183, [⟨0,289⟩]⟩, ⟨183, [⟨0,284⟩]⟩,
    ⟨183, [⟨0,278⟩]⟩, ⟨183, [⟨0,273⟩]⟩,
    ⟨182, [⟨0,267⟩]⟩, ⟨181, [⟨0,262⟩]⟩,
    ⟨180, [⟨0,256⟩]⟩, ⟨178, [⟨0,250⟩]⟩,
    ⟨176, [⟨0,243⟩]⟩, ⟨174, [⟨0,237⟩]⟩,
    ⟨171, [⟨0,230⟩]⟩, ⟨168, [⟨0,223⟩]⟩,
    ⟨165, [⟨0,216⟩]⟩, ⟨161, [⟨0,209⟩]⟩,
    ⟨157, [⟨0,201⟩]⟩, ⟨152, [⟨0,193⟩]⟩,
    ⟨147, [⟨0,185⟩]⟩,
    ⟨141, [⟨0,176⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_160 : Segment quarter 86 160 192 1957 :=
  Segment.checked 160 192 1957 [
    ⟨135, [⟨0,167⟩]⟩, ⟨129, [⟨0,157⟩]⟩,
    ⟨121, [⟨0,147⟩]⟩, ⟨113, [⟨0,136⟩]⟩,
    ⟨104, [⟨0,124⟩]⟩, ⟨94, [⟨0,110⟩]⟩,
    ⟨81, [⟨0,95⟩]⟩, ⟨67, [⟨0,77⟩]⟩,
    ⟨47, [⟨0,53⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment086_192 : Segment quarter 86 192 224 0 :=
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
theorem segment086_224 : Segment quarter 86 224 256 0 :=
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
theorem segment086_256 : Segment quarter 86 256 288 762 :=
  Segment.checked 256 288 762 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨8, []⟩,
    ⟨23, []⟩, ⟨30, []⟩,
    ⟨34, []⟩, ⟨37, []⟩,
    ⟨36, [⟨35,49⟩]⟩, ⟨34, [⟨30,59⟩]⟩,
    ⟨30, [⟨28,66⟩]⟩, ⟨24, [⟨26,71⟩]⟩,
    ⟨11, [⟨25,76⟩]⟩, ⟨0, [⟨24,80⟩]⟩,
    ⟨0, [⟨23,84⟩]⟩, ⟨0, [⟨22,87⟩]⟩,
    ⟨0, [⟨22,89⟩]⟩,
    ⟨0, [⟨23,92⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_288 : Segment quarter 86 288 320 437 :=
  Segment.checked 288 320 437 [
    ⟨0, [⟨24,93⟩]⟩, ⟨0, [⟨26,95⟩]⟩,
    ⟨0, [⟨29,96⟩]⟩, ⟨0, [⟨33,96⟩]⟩,
    ⟨0, [⟨38,95⟩]⟩, ⟨0, [⟨43,93⟩]⟩,
    ⟨0, [⟨51,90⟩]⟩, ⟨0, [⟨61,84⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment086_320 : Segment quarter 86 320 352 0 :=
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
theorem segment086_352 : Segment quarter 86 352 384 1739 :=
  Segment.checked 352 384 1739 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨68, [⟨0,78⟩]⟩,
    ⟨85, [⟨0,98⟩]⟩, ⟨99, [⟨0,115⟩]⟩,
    ⟨111, [⟨0,130⟩]⟩, ⟨122, [⟨0,143⟩]⟩,
    ⟨132, [⟨0,155⟩]⟩,
    ⟨141, [⟨0,166⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_384 : Segment quarter 86 384 416 15986 :=
  Segment.checked 384 416 15986 [
    ⟨149, [⟨0,176⟩]⟩, ⟨157, [⟨0,186⟩]⟩,
    ⟨164, [⟨0,195⟩]⟩, ⟨171, [⟨0,204⟩]⟩,
    ⟨177, [⟨0,213⟩]⟩, ⟨183, [⟨0,221⟩]⟩,
    ⟨188, [⟨0,229⟩]⟩, ⟨193, [⟨0,237⟩]⟩,
    ⟨198, [⟨0,244⟩]⟩, ⟨202, [⟨0,251⟩]⟩,
    ⟨206, [⟨0,258⟩]⟩, ⟨210, [⟨0,265⟩]⟩,
    ⟨214, [⟨0,272⟩]⟩, ⟨217, [⟨0,278⟩]⟩,
    ⟨220, [⟨0,285⟩]⟩, ⟨223, [⟨0,291⟩]⟩,
    ⟨225, [⟨0,297⟩]⟩, ⟨227, [⟨0,303⟩]⟩,
    ⟨229, [⟨0,308⟩]⟩, ⟨231, [⟨0,314⟩]⟩,
    ⟨232, [⟨0,320⟩]⟩, ⟨234, [⟨0,325⟩]⟩,
    ⟨234, [⟨0,330⟩]⟩, ⟨235, [⟨0,336⟩]⟩,
    ⟨235, [⟨0,341⟩]⟩, ⟨236, [⟨0,346⟩]⟩,
    ⟨235, [⟨0,350⟩]⟩, ⟨235, [⟨0,355⟩]⟩,
    ⟨234, [⟨0,360⟩]⟩, ⟨233, [⟨0,364⟩]⟩,
    ⟨232, [⟨0,369⟩]⟩,
    ⟨231, [⟨0,373⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_416 : Segment quarter 86 416 448 19293 :=
  Segment.checked 416 448 19293 [
    ⟨229, [⟨0,378⟩]⟩, ⟨228, [⟨0,382⟩]⟩,
    ⟨226, [⟨0,386⟩]⟩, ⟨224, [⟨0,390⟩]⟩,
    ⟨221, [⟨0,394⟩]⟩, ⟨219, [⟨0,398⟩]⟩,
    ⟨216, [⟨0,402⟩]⟩, ⟨213, [⟨0,405⟩]⟩,
    ⟨210, [⟨0,409⟩]⟩, ⟨207, [⟨0,413⟩]⟩,
    ⟨203, [⟨0,416⟩]⟩, ⟨200, [⟨0,419⟩]⟩,
    ⟨196, [⟨0,423⟩]⟩, ⟨192, [⟨0,426⟩]⟩,
    ⟨188, [⟨0,429⟩]⟩, ⟨183, [⟨0,432⟩]⟩,
    ⟨179, [⟨0,435⟩]⟩, ⟨174, [⟨0,438⟩]⟩,
    ⟨169, [⟨0,441⟩]⟩, ⟨164, [⟨0,443⟩]⟩,
    ⟨159, [⟨0,446⟩]⟩, ⟨153, [⟨0,448⟩]⟩,
    ⟨148, [⟨0,451⟩]⟩, ⟨142, [⟨0,453⟩]⟩,
    ⟨136, [⟨0,456⟩]⟩, ⟨129, [⟨0,458⟩]⟩,
    ⟨123, [⟨0,460⟩]⟩, ⟨116, [⟨0,462⟩]⟩,
    ⟨109, [⟨0,464⟩]⟩, ⟨102, [⟨0,466⟩]⟩,
    ⟨94, [⟨0,468⟩]⟩,
    ⟨86, [⟨5,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_448 : Segment quarter 86 448 480 14747 :=
  Segment.checked 448 480 14747 [
    ⟨77, [⟨8,471⟩]⟩, ⟨68, [⟨10,473⟩]⟩,
    ⟨58, [⟨11,474⟩]⟩, ⟨47, [⟨11,476⟩]⟩,
    ⟨32, [⟨11,477⟩]⟩, ⟨0, [⟨12,478⟩]⟩,
    ⟨0, [⟨12,479⟩]⟩, ⟨0, [⟨12,480⟩]⟩,
    ⟨0, [⟨13,481⟩]⟩, ⟨0, [⟨13,482⟩]⟩,
    ⟨0, [⟨14,483⟩]⟩, ⟨0, [⟨16,484⟩]⟩,
    ⟨0, [⟨17,484⟩]⟩, ⟨0, [⟨19,485⟩]⟩,
    ⟨0, [⟨21,486⟩]⟩, ⟨0, [⟨24,486⟩]⟩,
    ⟨0, [⟨26,486⟩]⟩, ⟨0, [⟨29,487⟩]⟩,
    ⟨0, [⟨32,487⟩]⟩, ⟨0, [⟨35,487⟩]⟩,
    ⟨0, [⟨38,487⟩]⟩, ⟨0, [⟨42,487⟩]⟩,
    ⟨0, [⟨45,487⟩]⟩, ⟨0, [⟨49,486⟩]⟩,
    ⟨0, [⟨53,486⟩]⟩, ⟨0, [⟨57,485⟩]⟩,
    ⟨0, [⟨61,485⟩]⟩, ⟨0, [⟨66,484⟩]⟩,
    ⟨0, [⟨70,484⟩]⟩, ⟨0, [⟨75,483⟩]⟩,
    ⟨20, [⟨80,482⟩]⟩,
    ⟨39, [⟨0,31⟩, ⟨86,481⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment086_480 : Segment quarter 86 480 512 19579 :=
  Segment.checked 480 512 19579 [
    ⟨53, [⟨0,47⟩, ⟨91,480⟩]⟩, ⟨64, [⟨0,58⟩, ⟨97,479⟩]⟩,
    ⟨75, [⟨0,67⟩, ⟨102,478⟩]⟩, ⟨84, [⟨0,74⟩, ⟨108,477⟩]⟩,
    ⟨93, [⟨0,81⟩, ⟨113,476⟩]⟩, ⟨101, [⟨0,88⟩, ⟨118,474⟩]⟩,
    ⟨110, [⟨0,94⟩, ⟨123,473⟩]⟩, ⟨117, [⟨0,100⟩, ⟨127,472⟩]⟩,
    ⟨125, [⟨0,106⟩, ⟨130,470⟩]⟩, ⟨132, [⟨0,113⟩, ⟨132,468⟩]⟩,
    ⟨140, [⟨0,120⟩, ⟨132,144⟩, ⟨144,467⟩]⟩, ⟨147, [⟨0,126⟩, ⟨126,132⟩, ⟨132,144⟩, ⟨144,465⟩]⟩,
    ⟨153, [⟨0,132⟩, ⟨132,144⟩, ⟨144,463⟩]⟩, ⟨160, [⟨0,120⟩, ⟨120,144⟩, ⟨144,192⟩, ⟨192,461⟩]⟩,
    ⟨166, [⟨0,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩, ⟨173, [⟨0,144⟩, ⟨144,192⟩, ⟨192,457⟩]⟩,
    ⟨179, [⟨0,144⟩, ⟨144,192⟩, ⟨192,455⟩]⟩, ⟨185, [⟨0,144⟩, ⟨144,192⟩, ⟨192,453⟩]⟩,
    ⟨191, [⟨0,144⟩, ⟨144,192⟩, ⟨192,451⟩]⟩, ⟨197, [⟨0,144⟩, ⟨144,192⟩, ⟨192,449⟩]⟩,
    ⟨202, [⟨0,144⟩, ⟨144,192⟩, ⟨192,446⟩]⟩, ⟨207, [⟨0,144⟩, ⟨144,192⟩, ⟨192,444⟩]⟩,
    ⟨213, [⟨0,96⟩, ⟨96,192⟩, ⟨192,441⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,384⟩, ⟨384,428⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row086 : Segment quarter 86 0 512 148731 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment086_000 segment086_032) (Segment.join segment086_064 segment086_096)) (Segment.join (Segment.join segment086_128 segment086_160) (Segment.join segment086_192 segment086_224))) (Segment.join (Segment.join (Segment.join segment086_256 segment086_288) (Segment.join segment086_320 segment086_352)) (Segment.join (Segment.join segment086_384 segment086_416) (Segment.join segment086_448 segment086_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_000 : Segment quarter 87 0 32 20397 :=
  Segment.checked 0 32 20397 [
    ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,411⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,388⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,385⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,381⟩]⟩,
    ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,378⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,367⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,335⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,322⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,317⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,313⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,308⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,304⟩]⟩, ⟨281, [⟨0,294⟩, ⟨294,299⟩]⟩,
    ⟨279, [⟨0,294⟩]⟩,
    ⟨276, [⟨0,289⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_032 : Segment quarter 87 32 64 15771 :=
  Segment.checked 32 64 15771 [
    ⟨274, [⟨0,284⟩]⟩, ⟨271, [⟨0,279⟩]⟩,
    ⟨268, [⟨0,274⟩]⟩, ⟨265, [⟨0,269⟩]⟩,
    ⟨261, [⟨0,264⟩]⟩, ⟨258, [⟨0,259⟩]⟩,
    ⟨254, [⟨0,254⟩]⟩, ⟨250, [⟨0,249⟩]⟩,
    ⟨246, [⟨0,245⟩]⟩, ⟨242, [⟨0,240⟩]⟩,
    ⟨237, [⟨0,235⟩, ⟨284,297⟩]⟩, ⟨232, [⟨0,231⟩, ⟨271,310⟩]⟩,
    ⟨227, [⟨0,226⟩, ⟨263,318⟩]⟩, ⟨222, [⟨0,221⟩, ⟨256,324⟩]⟩,
    ⟨217, [⟨0,216⟩, ⟨250,329⟩]⟩, ⟨211, [⟨0,211⟩, ⟨244,334⟩]⟩,
    ⟨205, [⟨0,206⟩, ⟨239,339⟩]⟩, ⟨199, [⟨0,201⟩, ⟨233,343⟩]⟩,
    ⟨193, [⟨0,195⟩, ⟨228,347⟩]⟩, ⟨187, [⟨0,190⟩, ⟨223,351⟩]⟩,
    ⟨180, [⟨0,184⟩, ⟨218,354⟩]⟩, ⟨173, [⟨0,178⟩, ⟨213,358⟩]⟩,
    ⟨166, [⟨0,171⟩, ⟨207,361⟩]⟩, ⟨158, [⟨0,165⟩, ⟨202,365⟩]⟩,
    ⟨150, [⟨0,158⟩, ⟨197,368⟩]⟩, ⟨142, [⟨0,150⟩, ⟨192,371⟩]⟩,
    ⟨134, [⟨0,142⟩, ⟨187,373⟩]⟩, ⟨124, [⟨0,133⟩, ⟨183,376⟩]⟩,
    ⟨115, [⟨0,124⟩, ⟨178,379⟩]⟩, ⟨104, [⟨0,113⟩, ⟨173,381⟩]⟩,
    ⟨93, [⟨0,102⟩, ⟨168,384⟩]⟩,
    ⟨81, [⟨0,88⟩, ⟨164,386⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_064 : Segment quarter 87 64 96 10319 :=
  Segment.checked 64 96 10319 [
    ⟨66, [⟨0,73⟩, ⟨159,388⟩]⟩, ⟨48, [⟨0,52⟩, ⟨154,391⟩]⟩,
    ⟨18, [⟨0,15⟩, ⟨150,393⟩]⟩, ⟨0, [⟨145,395⟩]⟩,
    ⟨0, [⟨141,397⟩]⟩, ⟨0, [⟨137,398⟩]⟩,
    ⟨0, [⟨132,400⟩]⟩, ⟨0, [⟨128,402⟩]⟩,
    ⟨0, [⟨123,403⟩]⟩, ⟨0, [⟨119,405⟩]⟩,
    ⟨0, [⟨115,406⟩]⟩, ⟨0, [⟨111,407⟩]⟩,
    ⟨0, [⟨107,409⟩]⟩, ⟨0, [⟨103,410⟩]⟩,
    ⟨0, [⟨98,411⟩]⟩, ⟨0, [⟨94,412⟩]⟩,
    ⟨0, [⟨91,413⟩]⟩, ⟨0, [⟨87,413⟩]⟩,
    ⟨0, [⟨83,414⟩]⟩, ⟨0, [⟨79,415⟩]⟩,
    ⟨0, [⟨75,415⟩]⟩, ⟨0, [⟨71,416⟩]⟩,
    ⟨0, [⟨68,416⟩]⟩, ⟨0, [⟨64,416⟩]⟩,
    ⟨0, [⟨61,416⟩]⟩, ⟨0, [⟨57,417⟩]⟩,
    ⟨0, [⟨54,417⟩]⟩, ⟨0, [⟨50,416⟩]⟩,
    ⟨0, [⟨47,416⟩]⟩, ⟨0, [⟨44,416⟩]⟩,
    ⟨0, [⟨41,415⟩]⟩,
    ⟨0, [⟨38,415⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_096 : Segment quarter 87 96 128 13652 :=
  Segment.checked 96 128 13652 [
    ⟨0, [⟨35,414⟩]⟩, ⟨0, [⟨32,414⟩]⟩,
    ⟨0, [⟨29,413⟩]⟩, ⟨0, [⟨27,412⟩]⟩,
    ⟨0, [⟨24,411⟩]⟩, ⟨0, [⟨22,410⟩]⟩,
    ⟨0, [⟨19,409⟩]⟩, ⟨0, [⟨17,408⟩]⟩,
    ⟨0, [⟨15,407⟩]⟩, ⟨0, [⟨13,405⟩]⟩,
    ⟨0, [⟨12,404⟩]⟩, ⟨0, [⟨11,402⟩]⟩,
    ⟨0, [⟨10,401⟩]⟩, ⟨0, [⟨9,399⟩]⟩,
    ⟨0, [⟨8,397⟩]⟩, ⟨0, [⟨8,395⟩]⟩,
    ⟨0, [⟨8,393⟩]⟩, ⟨22, [⟨8,391⟩]⟩,
    ⟨45, [⟨8,389⟩]⟩, ⟨60, [⟨8,386⟩]⟩,
    ⟨72, [⟨7,384⟩]⟩, ⟨83, [⟨6,382⟩]⟩,
    ⟨92, [⟨5,379⟩]⟩, ⟨100, [⟨0,376⟩]⟩,
    ⟨108, [⟨0,374⟩]⟩, ⟨115, [⟨0,371⟩]⟩,
    ⟨121, [⟨0,368⟩]⟩, ⟨127, [⟨0,365⟩]⟩,
    ⟨133, [⟨0,362⟩]⟩, ⟨138, [⟨0,358⟩]⟩,
    ⟨143, [⟨0,355⟩]⟩,
    ⟨148, [⟨0,352⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_128 : Segment quarter 87 128 160 14185 :=
  Segment.checked 128 160 14185 [
    ⟨152, [⟨0,348⟩]⟩, ⟨156, [⟨0,344⟩]⟩,
    ⟨160, [⟨0,341⟩]⟩, ⟨163, [⟨0,337⟩]⟩,
    ⟨167, [⟨0,333⟩]⟩, ⟨170, [⟨0,329⟩]⟩,
    ⟨172, [⟨0,325⟩]⟩, ⟨175, [⟨0,320⟩]⟩,
    ⟨177, [⟨0,316⟩]⟩, ⟨179, [⟨0,311⟩]⟩,
    ⟨180, [⟨0,307⟩]⟩, ⟨181, [⟨0,302⟩]⟩,
    ⟨183, [⟨0,297⟩]⟩, ⟨183, [⟨0,292⟩]⟩,
    ⟨184, [⟨0,287⟩]⟩, ⟨184, [⟨0,282⟩]⟩,
    ⟨184, [⟨0,277⟩]⟩, ⟨183, [⟨0,271⟩]⟩,
    ⟨182, [⟨0,265⟩]⟩, ⟨181, [⟨0,260⟩]⟩,
    ⟨180, [⟨0,254⟩]⟩, ⟨178, [⟨0,247⟩]⟩,
    ⟨176, [⟨0,241⟩]⟩, ⟨173, [⟨0,235⟩]⟩,
    ⟨170, [⟨0,228⟩]⟩, ⟨167, [⟨0,221⟩]⟩,
    ⟨163, [⟨0,214⟩]⟩, ⟨160, [⟨0,206⟩]⟩,
    ⟨155, [⟨0,198⟩]⟩, ⟨150, [⟨0,190⟩]⟩,
    ⟨145, [⟨0,182⟩]⟩,
    ⟨139, [⟨0,173⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_160 : Segment quarter 87 160 192 1860 :=
  Segment.checked 160 192 1860 [
    ⟨133, [⟨0,163⟩]⟩, ⟨126, [⟨0,153⟩]⟩,
    ⟨118, [⟨0,143⟩]⟩, ⟨110, [⟨0,131⟩]⟩,
    ⟨100, [⟨0,119⟩]⟩, ⟨89, [⟨0,105⟩]⟩,
    ⟨76, [⟨0,89⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨36, [⟨0,40⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment087_192 : Segment quarter 87 192 224 0 :=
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
theorem segment087_224 : Segment quarter 87 224 256 0 :=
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
theorem segment087_256 : Segment quarter 87 256 288 753 :=
  Segment.checked 256 288 753 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨16, []⟩,
    ⟨26, []⟩, ⟨32, []⟩,
    ⟨35, []⟩, ⟨36, []⟩,
    ⟨34, [⟨34,52⟩]⟩, ⟨31, [⟨30,61⟩]⟩,
    ⟨26, [⟨28,67⟩]⟩, ⟨16, [⟨26,72⟩]⟩,
    ⟨0, [⟨25,77⟩]⟩, ⟨0, [⟨24,81⟩]⟩,
    ⟨0, [⟨23,84⟩]⟩, ⟨0, [⟨22,86⟩]⟩,
    ⟨0, [⟨23,89⟩]⟩,
    ⟨0, [⟨24,91⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_288 : Segment quarter 87 288 320 356 :=
  Segment.checked 288 320 356 [
    ⟨0, [⟨26,92⟩]⟩, ⟨0, [⟨29,93⟩]⟩,
    ⟨0, [⟨32,94⟩]⟩, ⟨0, [⟨37,93⟩]⟩,
    ⟨0, [⟨42,91⟩]⟩, ⟨0, [⟨50,88⟩]⟩,
    ⟨0, [⟨60,81⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment087_320 : Segment quarter 87 320 352 0 :=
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
theorem segment087_352 : Segment quarter 87 352 384 1881 :=
  Segment.checked 352 384 1881 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨56, [⟨0,63⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨91, [⟨0,105⟩]⟩, ⟨104, [⟨0,121⟩]⟩,
    ⟨116, [⟨0,135⟩]⟩, ⟨126, [⟨0,147⟩]⟩,
    ⟨136, [⟨0,159⟩]⟩,
    ⟨144, [⟨0,170⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_384 : Segment quarter 87 384 416 16088 :=
  Segment.checked 384 416 16088 [
    ⟨152, [⟨0,180⟩]⟩, ⟨160, [⟨0,190⟩]⟩,
    ⟨167, [⟨0,199⟩]⟩, ⟨173, [⟨0,208⟩]⟩,
    ⟨179, [⟨0,216⟩]⟩, ⟨185, [⟨0,224⟩]⟩,
    ⟨190, [⟨0,232⟩]⟩, ⟨195, [⟨0,240⟩]⟩,
    ⟨199, [⟨0,247⟩]⟩, ⟨204, [⟨0,254⟩]⟩,
    ⟨208, [⟨0,261⟩]⟩, ⟨211, [⟨0,268⟩]⟩,
    ⟨215, [⟨0,274⟩]⟩, ⟨218, [⟨0,281⟩]⟩,
    ⟨221, [⟨0,287⟩]⟩, ⟨223, [⟨0,293⟩]⟩,
    ⟨226, [⟨0,299⟩]⟩, ⟨228, [⟨0,305⟩]⟩,
    ⟨229, [⟨0,311⟩]⟩, ⟨231, [⟨0,316⟩]⟩,
    ⟨232, [⟨0,322⟩]⟩, ⟨233, [⟨0,327⟩]⟩,
    ⟨234, [⟨0,332⟩]⟩, ⟨235, [⟨0,337⟩]⟩,
    ⟨235, [⟨0,342⟩]⟩, ⟨235, [⟨0,347⟩]⟩,
    ⟨235, [⟨0,352⟩]⟩, ⟨234, [⟨0,357⟩]⟩,
    ⟨233, [⟨0,362⟩]⟩, ⟨232, [⟨0,366⟩]⟩,
    ⟨231, [⟨0,371⟩]⟩,
    ⟨230, [⟨0,375⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_416 : Segment quarter 87 416 448 19214 :=
  Segment.checked 416 448 19214 [
    ⟨228, [⟨0,379⟩]⟩, ⟨226, [⟨0,383⟩]⟩,
    ⟨224, [⟨0,387⟩]⟩, ⟨222, [⟨0,391⟩]⟩,
    ⟨220, [⟨0,395⟩]⟩, ⟨217, [⟨0,399⟩]⟩,
    ⟨214, [⟨0,403⟩]⟩, ⟨211, [⟨0,407⟩]⟩,
    ⟨208, [⟨0,410⟩]⟩, ⟨205, [⟨0,414⟩]⟩,
    ⟨201, [⟨0,417⟩]⟩, ⟨197, [⟨0,420⟩]⟩,
    ⟨193, [⟨0,424⟩]⟩, ⟨189, [⟨0,427⟩]⟩,
    ⟨185, [⟨0,430⟩]⟩, ⟨180, [⟨0,433⟩]⟩,
    ⟨176, [⟨0,436⟩]⟩, ⟨171, [⟨0,439⟩]⟩,
    ⟨166, [⟨0,441⟩]⟩, ⟨161, [⟨0,444⟩]⟩,
    ⟨155, [⟨0,447⟩]⟩, ⟨150, [⟨0,449⟩]⟩,
    ⟨144, [⟨0,452⟩]⟩, ⟨138, [⟨0,454⟩]⟩,
    ⟨132, [⟨0,456⟩]⟩, ⟨125, [⟨0,458⟩]⟩,
    ⟨119, [⟨0,460⟩]⟩, ⟨112, [⟨0,462⟩]⟩,
    ⟨104, [⟨0,464⟩]⟩, ⟨97, [⟨0,466⟩]⟩,
    ⟨89, [⟨3,468⟩]⟩,
    ⟨81, [⟨8,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_448 : Segment quarter 87 448 480 14682 :=
  Segment.checked 448 480 14682 [
    ⟨72, [⟨9,471⟩]⟩, ⟨62, [⟨10,473⟩]⟩,
    ⟨51, [⟨11,474⟩]⟩, ⟨37, [⟨11,476⟩]⟩,
    ⟨17, [⟨11,477⟩]⟩, ⟨0, [⟨12,478⟩]⟩,
    ⟨0, [⟨12,479⟩]⟩, ⟨0, [⟨12,480⟩]⟩,
    ⟨0, [⟨13,481⟩]⟩, ⟨0, [⟨14,482⟩]⟩,
    ⟨0, [⟨15,483⟩]⟩, ⟨0, [⟨17,484⟩]⟩,
    ⟨0, [⟨18,484⟩]⟩, ⟨0, [⟨20,485⟩]⟩,
    ⟨0, [⟨23,485⟩]⟩, ⟨0, [⟨25,486⟩]⟩,
    ⟨0, [⟨28,486⟩]⟩, ⟨0, [⟨31,486⟩]⟩,
    ⟨0, [⟨34,486⟩]⟩, ⟨0, [⟨37,486⟩]⟩,
    ⟨0, [⟨40,486⟩]⟩, ⟨0, [⟨44,486⟩]⟩,
    ⟨0, [⟨48,486⟩]⟩, ⟨0, [⟨51,486⟩]⟩,
    ⟨0, [⟨55,485⟩]⟩, ⟨0, [⟨59,485⟩]⟩,
    ⟨0, [⟨64,484⟩]⟩, ⟨0, [⟨68,483⟩]⟩,
    ⟨0, [⟨73,483⟩]⟩, ⟨0, [⟨78,482⟩]⟩,
    ⟨29, [⟨0,16⟩, ⟨83,481⟩]⟩,
    ⟨45, [⟨0,39⟩, ⟨89,480⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment087_480 : Segment quarter 87 480 512 19635 :=
  Segment.checked 480 512 19635 [
    ⟨58, [⟨0,52⟩, ⟨94,479⟩]⟩, ⟨69, [⟨0,62⟩, ⟨100,478⟩]⟩,
    ⟨79, [⟨0,71⟩, ⟨105,477⟩]⟩, ⟨88, [⟨0,78⟩, ⟨111,476⟩]⟩,
    ⟨97, [⟨0,85⟩, ⟨116,475⟩]⟩, ⟨105, [⟨0,91⟩, ⟨121,473⟩]⟩,
    ⟨113, [⟨0,97⟩, ⟨125,472⟩]⟩, ⟨121, [⟨0,103⟩, ⟨129,470⟩]⟩,
    ⟨128, [⟨0,109⟩, ⟨132,469⟩]⟩, ⟨136, [⟨0,116⟩, ⟨134,467⟩]⟩,
    ⟨143, [⟨0,123⟩, ⟨134,144⟩, ⟨144,465⟩]⟩, ⟨150, [⟨0,132⟩, ⟨132,144⟩, ⟨144,464⟩]⟩,
    ⟨156, [⟨0,132⟩, ⟨132,144⟩, ⟨144,462⟩]⟩, ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩,
    ⟨169, [⟨0,144⟩, ⟨144,168⟩, ⟨168,458⟩]⟩, ⟨176, [⟨0,144⟩, ⟨144,168⟩, ⟨168,456⟩]⟩,
    ⟨182, [⟨0,144⟩, ⟨144,168⟩, ⟨168,454⟩]⟩, ⟨188, [⟨0,144⟩, ⟨144,192⟩, ⟨192,451⟩]⟩,
    ⟨194, [⟨0,144⟩, ⟨144,192⟩, ⟨192,449⟩]⟩, ⟨199, [⟨0,144⟩, ⟨144,192⟩, ⟨192,447⟩]⟩,
    ⟨205, [⟨0,144⟩, ⟨144,192⟩, ⟨192,445⟩]⟩, ⟨210, [⟨0,96⟩, ⟨96,192⟩, ⟨192,442⟩]⟩,
    ⟨215, [⟨0,96⟩, ⟨96,192⟩, ⟨192,440⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,384⟩, ⟨384,429⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row087 : Segment quarter 87 0 512 148793 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment087_000 segment087_032) (Segment.join segment087_064 segment087_096)) (Segment.join (Segment.join segment087_128 segment087_160) (Segment.join segment087_192 segment087_224))) (Segment.join (Segment.join (Segment.join segment087_256 segment087_288) (Segment.join segment087_320 segment087_352)) (Segment.join (Segment.join segment087_384 segment087_416) (Segment.join segment087_448 segment087_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(80:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+80
  have hk0 : 80 ≤ k := by dsimp [k]; omega
  have hk1 : k < 88 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row080,by decide⟩
    · exact ⟨_,row081,by decide⟩
    · exact ⟨_,row082,by decide⟩
    · exact ⟨_,row083,by decide⟩
    · exact ⟨_,row084,by decide⟩
    · exact ⟨_,row085,by decide⟩
    · exact ⟨_,row086,by decide⟩
    · exact ⟨_,row087,by decide⟩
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

