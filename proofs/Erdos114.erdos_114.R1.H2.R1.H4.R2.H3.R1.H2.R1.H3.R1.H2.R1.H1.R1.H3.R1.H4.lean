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
theorem segment088_000 : Segment quarter 88 0 32 20324 :=
  Segment.checked 0 32 20324 [
    ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,406⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,389⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,386⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,382⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,379⟩]⟩,
    ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,375⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,332⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,328⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,315⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,310⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,305⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,300⟩]⟩, ⟨280, [⟨0,295⟩, ⟨295,296⟩]⟩,
    ⟨278, [⟨0,291⟩]⟩,
    ⟨275, [⟨0,286⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_032 : Segment quarter 88 32 64 15769 :=
  Segment.checked 32 64 15769 [
    ⟨273, [⟨0,280⟩]⟩, ⟨270, [⟨0,275⟩]⟩,
    ⟨267, [⟨0,270⟩]⟩, ⟨263, [⟨0,265⟩]⟩,
    ⟨260, [⟨0,260⟩]⟩, ⟨256, [⟨0,256⟩]⟩,
    ⟨252, [⟨0,251⟩]⟩, ⟨248, [⟨0,246⟩]⟩,
    ⟨244, [⟨0,242⟩]⟩, ⟨240, [⟨0,237⟩, ⟨286,297⟩]⟩,
    ⟨235, [⟨0,232⟩, ⟨272,310⟩]⟩, ⟨230, [⟨0,228⟩, ⟨264,318⟩]⟩,
    ⟨225, [⟨0,223⟩, ⟨258,324⟩]⟩, ⟨220, [⟨0,218⟩, ⟨252,329⟩]⟩,
    ⟨214, [⟨0,213⟩, ⟨246,334⟩]⟩, ⟨209, [⟨0,208⟩, ⟨240,339⟩]⟩,
    ⟨203, [⟨0,203⟩, ⟨235,343⟩]⟩, ⟨197, [⟨0,198⟩, ⟨230,347⟩]⟩,
    ⟨190, [⟨0,193⟩, ⟨225,351⟩]⟩, ⟨184, [⟨0,187⟩, ⟨219,355⟩]⟩,
    ⟨177, [⟨0,181⟩, ⟨214,358⟩]⟩, ⟨170, [⟨0,175⟩, ⟨209,362⟩]⟩,
    ⟨163, [⟨0,168⟩, ⟨204,365⟩]⟩, ⟨155, [⟨0,161⟩, ⟨199,368⟩]⟩,
    ⟨147, [⟨0,154⟩, ⟨194,371⟩]⟩, ⟨139, [⟨0,146⟩, ⟨189,374⟩]⟩,
    ⟨130, [⟨0,138⟩, ⟨184,376⟩]⟩, ⟨120, [⟨0,129⟩, ⟨179,379⟩]⟩,
    ⟨111, [⟨0,119⟩, ⟨175,382⟩]⟩, ⟨100, [⟨0,108⟩, ⟨170,384⟩]⟩,
    ⟨88, [⟨0,96⟩, ⟨165,387⟩]⟩,
    ⟨75, [⟨0,82⟩, ⟨161,389⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_064 : Segment quarter 88 64 96 10388 :=
  Segment.checked 64 96 10388 [
    ⟨59, [⟨0,65⟩, ⟨156,391⟩]⟩, ⟨39, [⟨0,42⟩, ⟨151,393⟩]⟩,
    ⟨0, [⟨147,395⟩]⟩, ⟨0, [⟨142,397⟩]⟩,
    ⟨0, [⟨138,399⟩]⟩, ⟨0, [⟨134,401⟩]⟩,
    ⟨0, [⟨129,402⟩]⟩, ⟨0, [⟨125,404⟩]⟩,
    ⟨0, [⟨121,405⟩]⟩, ⟨0, [⟨116,407⟩]⟩,
    ⟨0, [⟨112,408⟩]⟩, ⟨0, [⟨108,409⟩]⟩,
    ⟨0, [⟨104,410⟩]⟩, ⟨0, [⟨100,412⟩]⟩,
    ⟨0, [⟨96,413⟩]⟩, ⟨0, [⟨92,413⟩]⟩,
    ⟨0, [⟨88,414⟩]⟩, ⟨0, [⟨84,415⟩]⟩,
    ⟨0, [⟨80,416⟩]⟩, ⟨0, [⟨76,416⟩]⟩,
    ⟨0, [⟨73,417⟩]⟩, ⟨0, [⟨69,417⟩]⟩,
    ⟨0, [⟨65,417⟩]⟩, ⟨0, [⟨62,418⟩]⟩,
    ⟨0, [⟨58,418⟩]⟩, ⟨0, [⟨55,418⟩]⟩,
    ⟨0, [⟨52,418⟩]⟩, ⟨0, [⟨48,417⟩]⟩,
    ⟨0, [⟨45,417⟩]⟩, ⟨0, [⟨42,417⟩]⟩,
    ⟨0, [⟨39,416⟩]⟩,
    ⟨0, [⟨36,416⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_096 : Segment quarter 88 96 128 13767 :=
  Segment.checked 96 128 13767 [
    ⟨0, [⟨33,415⟩]⟩, ⟨0, [⟨30,414⟩]⟩,
    ⟨0, [⟨27,414⟩]⟩, ⟨0, [⟨25,413⟩]⟩,
    ⟨0, [⟨22,412⟩]⟩, ⟨0, [⟨20,411⟩]⟩,
    ⟨0, [⟨18,410⟩]⟩, ⟨0, [⟨16,408⟩]⟩,
    ⟨0, [⟨14,407⟩]⟩, ⟨0, [⟨12,406⟩]⟩,
    ⟨0, [⟨11,404⟩]⟩, ⟨0, [⟨10,402⟩]⟩,
    ⟨0, [⟨9,401⟩]⟩, ⟨0, [⟨8,399⟩]⟩,
    ⟨0, [⟨8,397⟩]⟩, ⟨0, [⟨8,395⟩]⟩,
    ⟨0, [⟨8,393⟩]⟩, ⟨39, [⟨8,391⟩]⟩,
    ⟨56, [⟨8,389⟩]⟩, ⟨68, [⟨7,386⟩]⟩,
    ⟨79, [⟨7,384⟩]⟩, ⟨89, [⟨5,381⟩]⟩,
    ⟨97, [⟨1,379⟩]⟩, ⟨105, [⟨0,376⟩]⟩,
    ⟨112, [⟨0,373⟩]⟩, ⟨119, [⟨0,370⟩]⟩,
    ⟨125, [⟨0,367⟩]⟩, ⟨131, [⟨0,364⟩]⟩,
    ⟨137, [⟨0,361⟩]⟩, ⟨142, [⟨0,358⟩]⟩,
    ⟨147, [⟨0,354⟩]⟩,
    ⟨151, [⟨0,351⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_128 : Segment quarter 88 128 160 14138 :=
  Segment.checked 128 160 14138 [
    ⟨155, [⟨0,347⟩]⟩, ⟨159, [⟨0,343⟩]⟩,
    ⟨163, [⟨0,340⟩]⟩, ⟨166, [⟨0,336⟩]⟩,
    ⟨169, [⟨0,332⟩]⟩, ⟨172, [⟨0,328⟩]⟩,
    ⟨174, [⟨0,323⟩]⟩, ⟨176, [⟨0,319⟩]⟩,
    ⟨178, [⟨0,315⟩]⟩, ⟨180, [⟨0,310⟩]⟩,
    ⟨182, [⟨0,305⟩]⟩, ⟨183, [⟨0,301⟩]⟩,
    ⟨184, [⟨0,296⟩]⟩, ⟨184, [⟨0,291⟩]⟩,
    ⟨185, [⟨0,286⟩]⟩, ⟨185, [⟨0,280⟩]⟩,
    ⟨184, [⟨0,275⟩]⟩, ⟨184, [⟨0,269⟩]⟩,
    ⟨183, [⟨0,263⟩]⟩, ⟨181, [⟨0,258⟩]⟩,
    ⟨179, [⟨0,251⟩]⟩, ⟨177, [⟨0,245⟩]⟩,
    ⟨175, [⟨0,239⟩]⟩, ⟨172, [⟨0,232⟩]⟩,
    ⟨169, [⟨0,225⟩]⟩, ⟨166, [⟨0,218⟩]⟩,
    ⟨162, [⟨0,211⟩]⟩, ⟨158, [⟨0,203⟩]⟩,
    ⟨154, [⟨0,195⟩]⟩, ⟨149, [⟨0,187⟩]⟩,
    ⟨143, [⟨0,178⟩]⟩,
    ⟨137, [⟨0,169⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_160 : Segment quarter 88 160 192 1745 :=
  Segment.checked 160 192 1745 [
    ⟨131, [⟨0,160⟩]⟩, ⟨123, [⟨0,149⟩]⟩,
    ⟨115, [⟨0,139⟩]⟩, ⟨106, [⟨0,127⟩]⟩,
    ⟨96, [⟨0,114⟩]⟩, ⟨84, [⟨0,99⟩]⟩,
    ⟨70, [⟨0,81⟩]⟩, ⟨52, [⟨0,59⟩]⟩,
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
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_192 : Segment quarter 88 192 224 0 :=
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
theorem segment088_224 : Segment quarter 88 224 256 0 :=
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
theorem segment088_256 : Segment quarter 88 256 288 727 :=
  Segment.checked 256 288 727 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨20, []⟩,
    ⟨28, []⟩, ⟨33, []⟩,
    ⟨35, []⟩, ⟨34, []⟩,
    ⟨32, [⟨33,54⟩]⟩, ⟨27, [⟨30,62⟩]⟩,
    ⟨20, [⟨28,68⟩]⟩, ⟨0, [⟨26,73⟩]⟩,
    ⟨0, [⟨25,77⟩]⟩, ⟨0, [⟨24,80⟩]⟩,
    ⟨0, [⟨23,83⟩]⟩, ⟨0, [⟨23,86⟩]⟩,
    ⟨0, [⟨24,88⟩]⟩,
    ⟨0, [⟨26,89⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_288 : Segment quarter 88 288 320 279 :=
  Segment.checked 288 320 279 [
    ⟨0, [⟨28,90⟩]⟩, ⟨0, [⟨32,91⟩]⟩,
    ⟨0, [⟨36,90⟩]⟩, ⟨0, [⟨41,89⟩]⟩,
    ⟨0, [⟨49,86⟩]⟩, ⟨0, [⟨60,79⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment088_320 : Segment quarter 88 320 352 0 :=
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
theorem segment088_352 : Segment quarter 88 352 384 2008 :=
  Segment.checked 352 384 2008 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨120, [⟨0,140⟩]⟩, ⟨130, [⟨0,152⟩]⟩,
    ⟨139, [⟨0,163⟩]⟩,
    ⟨147, [⟨0,174⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_384 : Segment quarter 88 384 416 16179 :=
  Segment.checked 384 416 16179 [
    ⟨155, [⟨0,184⟩]⟩, ⟨162, [⟨0,193⟩]⟩,
    ⟨169, [⟨0,202⟩]⟩, ⟨175, [⟨0,211⟩]⟩,
    ⟨181, [⟨0,219⟩]⟩, ⟨187, [⟨0,227⟩]⟩,
    ⟨192, [⟨0,235⟩]⟩, ⟨196, [⟨0,243⟩]⟩,
    ⟨201, [⟨0,250⟩]⟩, ⟨205, [⟨0,257⟩]⟩,
    ⟨209, [⟨0,264⟩]⟩, ⟨212, [⟨0,270⟩]⟩,
    ⟨216, [⟨0,277⟩]⟩, ⟨219, [⟨0,283⟩]⟩,
    ⟨221, [⟨0,289⟩]⟩, ⟨224, [⟨0,295⟩]⟩,
    ⟨226, [⟨0,301⟩]⟩, ⟨228, [⟨0,307⟩]⟩,
    ⟨230, [⟨0,313⟩]⟩, ⟨231, [⟨0,318⟩]⟩,
    ⟨232, [⟨0,324⟩]⟩, ⟨233, [⟨0,329⟩]⟩,
    ⟨234, [⟨0,334⟩]⟩, ⟨234, [⟨0,339⟩]⟩,
    ⟨235, [⟨0,344⟩]⟩, ⟨234, [⟨0,349⟩]⟩,
    ⟨234, [⟨0,354⟩]⟩, ⟨233, [⟨0,359⟩]⟩,
    ⟨232, [⟨0,363⟩]⟩, ⟨231, [⟨0,368⟩]⟩,
    ⟨230, [⟨0,372⟩]⟩,
    ⟨228, [⟨0,377⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_416 : Segment quarter 88 416 448 19146 :=
  Segment.checked 416 448 19146 [
    ⟨227, [⟨0,381⟩]⟩, ⟨225, [⟨0,385⟩]⟩,
    ⟨223, [⟨0,389⟩]⟩, ⟨220, [⟨0,393⟩]⟩,
    ⟨218, [⟨0,397⟩]⟩, ⟨215, [⟨0,401⟩]⟩,
    ⟨212, [⟨0,404⟩]⟩, ⟨209, [⟨0,408⟩]⟩,
    ⟨206, [⟨0,411⟩]⟩, ⟨202, [⟨0,415⟩]⟩,
    ⟨199, [⟨0,418⟩]⟩, ⟨195, [⟨0,422⟩]⟩,
    ⟨191, [⟨0,425⟩]⟩, ⟨187, [⟨0,428⟩]⟩,
    ⟨182, [⟨0,431⟩]⟩, ⟨178, [⟨0,434⟩]⟩,
    ⟨173, [⟨0,437⟩]⟩, ⟨168, [⟨0,439⟩]⟩,
    ⟨163, [⟨0,442⟩]⟩, ⟨157, [⟨0,445⟩]⟩,
    ⟨152, [⟨0,447⟩]⟩, ⟨146, [⟨0,450⟩]⟩,
    ⟨140, [⟨0,452⟩]⟩, ⟨134, [⟨0,455⟩]⟩,
    ⟨128, [⟨0,457⟩]⟩, ⟨121, [⟨0,459⟩]⟩,
    ⟨114, [⟨0,461⟩]⟩, ⟨107, [⟨0,463⟩]⟩,
    ⟨100, [⟨0,465⟩]⟩, ⟨92, [⟨0,467⟩]⟩,
    ⟨84, [⟨7,468⟩]⟩,
    ⟨75, [⟨9,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_448 : Segment quarter 88 448 480 14612 :=
  Segment.checked 448 480 14612 [
    ⟨65, [⟨10,472⟩]⟩, ⟨55, [⟨11,473⟩]⟩,
    ⟨42, [⟨11,474⟩]⟩, ⟨26, [⟨11,476⟩]⟩,
    ⟨0, [⟨11,477⟩]⟩, ⟨0, [⟨12,478⟩]⟩,
    ⟨0, [⟨12,479⟩]⟩, ⟨0, [⟨13,480⟩]⟩,
    ⟨0, [⟨13,481⟩]⟩, ⟨0, [⟨14,482⟩]⟩,
    ⟨0, [⟨16,483⟩]⟩, ⟨0, [⟨18,483⟩]⟩,
    ⟨0, [⟨20,484⟩]⟩, ⟨0, [⟨22,484⟩]⟩,
    ⟨0, [⟨24,485⟩]⟩, ⟨0, [⟨27,485⟩]⟩,
    ⟨0, [⟨30,485⟩]⟩, ⟨0, [⟨33,486⟩]⟩,
    ⟨0, [⟨36,486⟩]⟩, ⟨0, [⟨39,486⟩]⟩,
    ⟨0, [⟨42,486⟩]⟩, ⟨0, [⟨46,485⟩]⟩,
    ⟨0, [⟨50,485⟩]⟩, ⟨0, [⟨54,485⟩]⟩,
    ⟨0, [⟨58,484⟩]⟩, ⟨0, [⟨62,484⟩]⟩,
    ⟨0, [⟨66,483⟩]⟩, ⟨0, [⟨71,483⟩]⟩,
    ⟨0, [⟨76,482⟩]⟩, ⟨13, [⟨81,481⟩]⟩,
    ⟨37, [⟨0,28⟩, ⟨86,480⟩]⟩,
    ⟨51, [⟨0,45⟩, ⟨91,479⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment088_480 : Segment quarter 88 480 512 19694 :=
  Segment.checked 480 512 19694 [
    ⟨63, [⟨0,57⟩, ⟨97,478⟩]⟩, ⟨73, [⟨0,66⟩, ⟨102,477⟩]⟩,
    ⟨83, [⟨0,74⟩, ⟨108,476⟩]⟩, ⟨92, [⟨0,81⟩, ⟨113,475⟩]⟩,
    ⟨101, [⟨0,88⟩, ⟨118,473⟩]⟩, ⟨109, [⟨0,94⟩, ⟨123,472⟩]⟩,
    ⟨117, [⟨0,100⟩, ⟨127,470⟩]⟩, ⟨124, [⟨0,106⟩, ⟨131,469⟩]⟩,
    ⟨132, [⟨0,112⟩, ⟨134,467⟩]⟩, ⟨139, [⟨0,119⟩, ⟨134,466⟩]⟩,
    ⟨146, [⟨0,127⟩, ⟨134,144⟩, ⟨144,464⟩]⟩, ⟨153, [⟨0,132⟩, ⟨132,144⟩, ⟨144,462⟩]⟩,
    ⟨160, [⟨0,120⟩, ⟨120,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩, ⟨166, [⟨0,144⟩, ⟨144,168⟩, ⟨168,458⟩]⟩,
    ⟨172, [⟨0,144⟩, ⟨144,168⟩, ⟨168,456⟩]⟩, ⟨179, [⟨0,144⟩, ⟨144,168⟩, ⟨168,454⟩]⟩,
    ⟨185, [⟨0,144⟩, ⟨144,168⟩, ⟨168,452⟩]⟩, ⟨191, [⟨0,144⟩, ⟨144,192⟩, ⟨192,450⟩]⟩,
    ⟨196, [⟨0,144⟩, ⟨144,192⟩, ⟨192,447⟩]⟩, ⟨202, [⟨0,144⟩, ⟨144,192⟩, ⟨192,445⟩]⟩,
    ⟨207, [⟨0,144⟩, ⟨144,192⟩, ⟨192,443⟩]⟩, ⟨213, [⟨0,96⟩, ⟨96,192⟩, ⟨192,440⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,408⟩, ⟨408,430⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,288⟩, ⟨288,427⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,288⟩, ⟨288,421⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,418⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,415⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,412⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row088 : Segment quarter 88 0 512 148776 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment088_000 segment088_032) (Segment.join segment088_064 segment088_096)) (Segment.join (Segment.join segment088_128 segment088_160) (Segment.join segment088_192 segment088_224))) (Segment.join (Segment.join (Segment.join segment088_256 segment088_288) (Segment.join segment088_320 segment088_352)) (Segment.join (Segment.join segment088_384 segment088_416) (Segment.join segment088_448 segment088_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_000 : Segment quarter 89 0 32 20246 :=
  Segment.checked 0 32 20246 [
    ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,407⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,397⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,390⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,383⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,380⟩]⟩, ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,376⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,373⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,329⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,311⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,307⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,302⟩]⟩,
    ⟨281, [⟨0,294⟩, ⟨294,297⟩]⟩, ⟨279, [⟨0,292⟩]⟩,
    ⟨277, [⟨0,287⟩]⟩,
    ⟨274, [⟨0,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_032 : Segment quarter 89 32 64 15766 :=
  Segment.checked 32 64 15766 [
    ⟨271, [⟨0,277⟩]⟩, ⟨268, [⟨0,272⟩]⟩,
    ⟨265, [⟨0,267⟩]⟩, ⟨262, [⟨0,262⟩]⟩,
    ⟨258, [⟨0,257⟩]⟩, ⟨254, [⟨0,252⟩]⟩,
    ⟨251, [⟨0,248⟩]⟩, ⟨246, [⟨0,243⟩]⟩,
    ⟨242, [⟨0,239⟩, ⟨288,296⟩]⟩, ⟨238, [⟨0,234⟩, ⟨274,310⟩]⟩,
    ⟨233, [⟨0,230⟩, ⟨266,318⟩]⟩, ⟨228, [⟨0,225⟩, ⟨259,324⟩]⟩,
    ⟨223, [⟨0,220⟩, ⟨253,329⟩]⟩, ⟨217, [⟨0,215⟩, ⟨247,334⟩]⟩,
    ⟨212, [⟨0,211⟩, ⟨242,339⟩]⟩, ⟨206, [⟨0,206⟩, ⟨237,343⟩]⟩,
    ⟨200, [⟨0,200⟩, ⟨231,347⟩]⟩, ⟨194, [⟨0,195⟩, ⟨226,351⟩]⟩,
    ⟨188, [⟨0,190⟩, ⟨221,355⟩]⟩, ⟨181, [⟨0,184⟩, ⟨216,358⟩]⟩,
    ⟨174, [⟨0,178⟩, ⟨211,362⟩]⟩, ⟨167, [⟨0,172⟩, ⟨206,365⟩]⟩,
    ⟨159, [⟨0,165⟩, ⟨201,368⟩]⟩, ⟨152, [⟨0,158⟩, ⟨196,371⟩]⟩,
    ⟨143, [⟨0,151⟩, ⟨191,374⟩]⟩, ⟨135, [⟨0,143⟩, ⟨186,377⟩]⟩,
    ⟨126, [⟨0,134⟩, ⟨181,379⟩]⟩, ⟨116, [⟨0,125⟩, ⟨176,382⟩]⟩,
    ⟨106, [⟨0,115⟩, ⟨172,384⟩]⟩, ⟨95, [⟨0,103⟩, ⟨167,387⟩]⟩,
    ⟨83, [⟨0,91⟩, ⟨162,389⟩]⟩,
    ⟨69, [⟨0,76⟩, ⟨158,391⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_064 : Segment quarter 89 64 96 10483 :=
  Segment.checked 64 96 10483 [
    ⟨52, [⟨0,57⟩, ⟨153,394⟩]⟩, ⟨27, [⟨0,27⟩, ⟨148,396⟩]⟩,
    ⟨0, [⟨144,398⟩]⟩, ⟨0, [⟨139,399⟩]⟩,
    ⟨0, [⟨135,401⟩]⟩, ⟨0, [⟨131,403⟩]⟩,
    ⟨0, [⟨126,404⟩]⟩, ⟨0, [⟨122,406⟩]⟩,
    ⟨0, [⟨118,407⟩]⟩, ⟨0, [⟨114,409⟩]⟩,
    ⟨0, [⟨109,410⟩]⟩, ⟨0, [⟨105,411⟩]⟩,
    ⟨0, [⟨101,412⟩]⟩, ⟨0, [⟨97,413⟩]⟩,
    ⟨0, [⟨93,414⟩]⟩, ⟨0, [⟨89,415⟩]⟩,
    ⟨0, [⟨85,416⟩]⟩, ⟨0, [⟨81,417⟩]⟩,
    ⟨0, [⟨78,417⟩]⟩, ⟨0, [⟨74,418⟩]⟩,
    ⟨0, [⟨70,418⟩]⟩, ⟨0, [⟨67,418⟩]⟩,
    ⟨0, [⟨63,419⟩]⟩, ⟨0, [⟨59,419⟩]⟩,
    ⟨0, [⟨56,419⟩]⟩, ⟨0, [⟨53,419⟩]⟩,
    ⟨0, [⟨49,419⟩]⟩, ⟨0, [⟨46,418⟩]⟩,
    ⟨0, [⟨43,418⟩]⟩, ⟨0, [⟨40,418⟩]⟩,
    ⟨0, [⟨37,417⟩]⟩,
    ⟨0, [⟨34,417⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_096 : Segment quarter 89 96 128 13894 :=
  Segment.checked 96 128 13894 [
    ⟨0, [⟨31,416⟩]⟩, ⟨0, [⟨28,415⟩]⟩,
    ⟨0, [⟨26,414⟩]⟩, ⟨0, [⟨23,413⟩]⟩,
    ⟨0, [⟨21,412⟩]⟩, ⟨0, [⟨19,411⟩]⟩,
    ⟨0, [⟨17,410⟩]⟩, ⟨0, [⟨15,409⟩]⟩,
    ⟨0, [⟨13,407⟩]⟩, ⟨0, [⟨11,406⟩]⟩,
    ⟨0, [⟨10,404⟩]⟩, ⟨0, [⟨9,403⟩]⟩,
    ⟨0, [⟨9,401⟩]⟩, ⟨0, [⟨8,399⟩]⟩,
    ⟨0, [⟨8,397⟩]⟩, ⟨0, [⟨8,395⟩]⟩,
    ⟨31, [⟨8,393⟩]⟩, ⟨51, [⟨8,391⟩]⟩,
    ⟨64, [⟨8,388⟩]⟩, ⟨76, [⟨7,386⟩]⟩,
    ⟨86, [⟨6,384⟩]⟩, ⟨95, [⟨3,381⟩]⟩,
    ⟨103, [⟨0,378⟩]⟩, ⟨110, [⟨0,375⟩]⟩,
    ⟨117, [⟨0,373⟩]⟩, ⟨123, [⟨0,370⟩]⟩,
    ⟨129, [⟨0,367⟩]⟩, ⟨135, [⟨0,363⟩]⟩,
    ⟨140, [⟨0,360⟩]⟩, ⟨145, [⟨0,357⟩]⟩,
    ⟨150, [⟨0,353⟩]⟩,
    ⟨154, [⟨0,350⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_128 : Segment quarter 89 128 160 14092 :=
  Segment.checked 128 160 14092 [
    ⟨158, [⟨0,346⟩]⟩, ⟨162, [⟨0,342⟩]⟩,
    ⟨165, [⟨0,339⟩]⟩, ⟨168, [⟨0,335⟩]⟩,
    ⟨171, [⟨0,331⟩]⟩, ⟨174, [⟨0,326⟩]⟩,
    ⟨176, [⟨0,322⟩]⟩, ⟨178, [⟨0,318⟩]⟩,
    ⟨180, [⟨0,313⟩]⟩, ⟨182, [⟨0,309⟩]⟩,
    ⟨183, [⟨0,304⟩]⟩, ⟨184, [⟨0,299⟩]⟩,
    ⟨185, [⟨0,294⟩]⟩, ⟨185, [⟨0,289⟩]⟩,
    ⟨185, [⟨0,284⟩]⟩, ⟨185, [⟨0,278⟩]⟩,
    ⟨185, [⟨0,273⟩]⟩, ⟨184, [⟨0,267⟩]⟩,
    ⟨183, [⟨0,261⟩]⟩, ⟨181, [⟨0,256⟩]⟩,
    ⟨179, [⟨0,249⟩]⟩, ⟨177, [⟨0,243⟩]⟩,
    ⟨175, [⟨0,236⟩]⟩, ⟨172, [⟨0,230⟩]⟩,
    ⟨169, [⟨0,223⟩]⟩, ⟨165, [⟨0,216⟩]⟩,
    ⟨161, [⟨0,208⟩]⟩, ⟨157, [⟨0,200⟩]⟩,
    ⟨152, [⟨0,192⟩]⟩, ⟨147, [⟨0,184⟩]⟩,
    ⟨141, [⟨0,175⟩]⟩,
    ⟨135, [⟨0,166⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_160 : Segment quarter 89 160 192 1618 :=
  Segment.checked 160 192 1618 [
    ⟨128, [⟨0,156⟩]⟩, ⟨120, [⟨0,145⟩]⟩,
    ⟨112, [⟨0,134⟩]⟩, ⟨103, [⟨0,122⟩]⟩,
    ⟨92, [⟨0,108⟩]⟩, ⟨79, [⟨0,92⟩]⟩,
    ⟨64, [⟨0,73⟩]⟩, ⟨42, [⟨0,48⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment089_192 : Segment quarter 89 192 224 0 :=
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
theorem segment089_224 : Segment quarter 89 224 256 0 :=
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
theorem segment089_256 : Segment quarter 89 256 288 724 :=
  Segment.checked 256 288 724 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨12, []⟩, ⟨24, []⟩,
    ⟨30, []⟩, ⟨33, []⟩,
    ⟨34, []⟩, ⟨32, [⟨42,43⟩]⟩,
    ⟨29, [⟨32,56⟩]⟩, ⟨23, [⟨29,63⟩]⟩,
    ⟨11, [⟨27,69⟩]⟩, ⟨0, [⟨26,73⟩]⟩,
    ⟨0, [⟨25,77⟩]⟩, ⟨0, [⟨24,80⟩]⟩,
    ⟨0, [⟨24,83⟩]⟩, ⟨0, [⟨24,85⟩]⟩,
    ⟨0, [⟨26,86⟩]⟩,
    ⟨0, [⟨28,88⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_288 : Segment quarter 89 288 320 207 :=
  Segment.checked 288 320 207 [
    ⟨0, [⟨31,88⟩]⟩, ⟨0, [⟨35,88⟩]⟩,
    ⟨0, [⟨41,86⟩]⟩, ⟨0, [⟨48,83⟩]⟩,
    ⟨0, [⟨59,76⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment089_320 : Segment quarter 89 320 352 0 :=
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
theorem segment089_352 : Segment quarter 89 352 384 2118 :=
  Segment.checked 352 384 2118 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨124, [⟨0,145⟩]⟩, ⟨134, [⟨0,157⟩]⟩,
    ⟨142, [⟨0,168⟩]⟩,
    ⟨150, [⟨0,178⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_384 : Segment quarter 89 384 416 16275 :=
  Segment.checked 384 416 16275 [
    ⟨158, [⟨0,188⟩]⟩, ⟨165, [⟨0,197⟩]⟩,
    ⟨171, [⟨0,206⟩]⟩, ⟨178, [⟨0,214⟩]⟩,
    ⟨183, [⟨0,222⟩]⟩, ⟨189, [⟨0,230⟩]⟩,
    ⟨193, [⟨0,238⟩]⟩, ⟨198, [⟨0,245⟩]⟩,
    ⟨202, [⟨0,253⟩]⟩, ⟨206, [⟨0,260⟩]⟩,
    ⟨210, [⟨0,266⟩]⟩, ⟨213, [⟨0,273⟩]⟩,
    ⟨217, [⟨0,279⟩]⟩, ⟨219, [⟨0,286⟩]⟩,
    ⟨222, [⟨0,292⟩]⟩, ⟨224, [⟨0,298⟩]⟩,
    ⟨227, [⟨0,304⟩]⟩, ⟨228, [⟨0,309⟩]⟩,
    ⟨230, [⟨0,315⟩]⟩, ⟨231, [⟨0,320⟩]⟩,
    ⟨232, [⟨0,326⟩]⟩, ⟨233, [⟨0,331⟩]⟩,
    ⟨234, [⟨0,336⟩]⟩, ⟨234, [⟨0,341⟩]⟩,
    ⟨234, [⟨0,346⟩]⟩, ⟨234, [⟨0,351⟩]⟩,
    ⟨233, [⟨0,356⟩]⟩, ⟨232, [⟨0,360⟩]⟩,
    ⟨231, [⟨0,365⟩]⟩, ⟨230, [⟨0,369⟩]⟩,
    ⟨229, [⟨0,374⟩]⟩,
    ⟨227, [⟨0,378⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_416 : Segment quarter 89 416 448 19060 :=
  Segment.checked 416 448 19060 [
    ⟨225, [⟨0,382⟩]⟩, ⟨223, [⟨0,386⟩]⟩,
    ⟨221, [⟨0,390⟩]⟩, ⟨219, [⟨0,394⟩]⟩,
    ⟨216, [⟨0,398⟩]⟩, ⟨213, [⟨0,402⟩]⟩,
    ⟨210, [⟨0,406⟩]⟩, ⟨207, [⟨0,409⟩]⟩,
    ⟨204, [⟨0,413⟩]⟩, ⟨200, [⟨0,416⟩]⟩,
    ⟨196, [⟨0,419⟩]⟩, ⟨192, [⟨0,423⟩]⟩,
    ⟨188, [⟨0,426⟩]⟩, ⟨184, [⟨0,429⟩]⟩,
    ⟨179, [⟨0,432⟩]⟩, ⟨175, [⟨0,435⟩]⟩,
    ⟨170, [⟨0,438⟩]⟩, ⟨165, [⟨0,440⟩]⟩,
    ⟨159, [⟨0,443⟩]⟩, ⟨154, [⟨0,446⟩]⟩,
    ⟨148, [⟨0,448⟩]⟩, ⟨142, [⟨0,450⟩]⟩,
    ⟨136, [⟨0,453⟩]⟩, ⟨130, [⟨0,455⟩]⟩,
    ⟨124, [⟨0,457⟩]⟩, ⟨117, [⟨0,459⟩]⟩,
    ⟨110, [⟨0,461⟩]⟩, ⟨103, [⟨0,463⟩]⟩,
    ⟨95, [⟨0,465⟩]⟩, ⟨87, [⟨5,467⟩]⟩,
    ⟨78, [⟨8,469⟩]⟩,
    ⟨69, [⟨10,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_448 : Segment quarter 89 448 480 14550 :=
  Segment.checked 448 480 14550 [
    ⟨59, [⟨10,472⟩]⟩, ⟨47, [⟨11,473⟩]⟩,
    ⟨32, [⟨11,475⟩]⟩, ⟨0, [⟨11,476⟩]⟩,
    ⟨0, [⟨11,477⟩]⟩, ⟨0, [⟨12,478⟩]⟩,
    ⟨0, [⟨12,479⟩]⟩, ⟨0, [⟨13,480⟩]⟩,
    ⟨0, [⟨14,481⟩]⟩, ⟨0, [⟨15,482⟩]⟩,
    ⟨0, [⟨17,482⟩]⟩, ⟨0, [⟨19,483⟩]⟩,
    ⟨0, [⟨21,484⟩]⟩, ⟨0, [⟨23,484⟩]⟩,
    ⟨0, [⟨26,484⟩]⟩, ⟨0, [⟨29,485⟩]⟩,
    ⟨0, [⟨31,485⟩]⟩, ⟨0, [⟨34,485⟩]⟩,
    ⟨0, [⟨38,485⟩]⟩, ⟨0, [⟨41,485⟩]⟩,
    ⟨0, [⟨44,485⟩]⟩, ⟨0, [⟨48,485⟩]⟩,
    ⟨0, [⟨52,484⟩]⟩, ⟨0, [⟨56,484⟩]⟩,
    ⟨0, [⟨60,483⟩]⟩, ⟨0, [⟨64,483⟩]⟩,
    ⟨0, [⟨69,482⟩]⟩, ⟨0, [⟨73,482⟩]⟩,
    ⟨0, [⟨78,481⟩]⟩, ⟨25, [⟨0,8⟩, ⟨83,480⟩]⟩,
    ⟨43, [⟨0,37⟩, ⟨89,479⟩]⟩,
    ⟨56, [⟨0,51⟩, ⟨94,478⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment089_480 : Segment quarter 89 480 512 19744 :=
  Segment.checked 480 512 19744 [
    ⟨67, [⟨0,62⟩, ⟨100,477⟩]⟩, ⟨78, [⟨0,70⟩, ⟨105,476⟩]⟩,
    ⟨87, [⟨0,78⟩, ⟨111,475⟩]⟩, ⟨96, [⟨0,85⟩, ⟨116,473⟩]⟩,
    ⟨104, [⟨0,91⟩, ⟨121,472⟩]⟩, ⟨112, [⟨0,97⟩, ⟨126,471⟩]⟩,
    ⟨120, [⟨0,103⟩, ⟨130,469⟩]⟩, ⟨128, [⟨0,109⟩, ⟨133,467⟩]⟩,
    ⟨135, [⟨0,116⟩, ⟨136,466⟩]⟩, ⟨142, [⟨0,122⟩, ⟨136,464⟩]⟩,
    ⟨149, [⟨0,133⟩, ⟨133,135⟩, ⟨135,144⟩, ⟨144,462⟩]⟩, ⟨156, [⟨0,132⟩, ⟨132,144⟩, ⟨144,192⟩, ⟨192,460⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,168⟩, ⟨168,459⟩]⟩, ⟨169, [⟨0,144⟩, ⟨144,168⟩, ⟨168,457⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,168⟩, ⟨168,454⟩]⟩, ⟨182, [⟨0,144⟩, ⟨144,168⟩, ⟨168,452⟩]⟩,
    ⟨187, [⟨0,144⟩, ⟨144,168⟩, ⟨168,450⟩]⟩, ⟨193, [⟨0,144⟩, ⟨144,192⟩, ⟨192,448⟩]⟩,
    ⟨199, [⟨0,144⟩, ⟨144,192⟩, ⟨192,446⟩]⟩, ⟨204, [⟨0,144⟩, ⟨144,192⟩, ⟨192,443⟩]⟩,
    ⟨210, [⟨0,144⟩, ⟨144,192⟩, ⟨192,441⟩]⟩, ⟨215, [⟨0,96⟩, ⟨96,192⟩, ⟨192,438⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,288⟩, ⟨288,428⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row089 : Segment quarter 89 0 512 148777 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment089_000 segment089_032) (Segment.join segment089_064 segment089_096)) (Segment.join (Segment.join segment089_128 segment089_160) (Segment.join segment089_192 segment089_224))) (Segment.join (Segment.join (Segment.join segment089_256 segment089_288) (Segment.join segment089_320 segment089_352)) (Segment.join (Segment.join segment089_384 segment089_416) (Segment.join segment089_448 segment089_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_000 : Segment quarter 90 0 32 20168 :=
  Segment.checked 0 32 20168 [
    ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,388⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,385⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,381⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,377⟩]⟩, ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,374⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,335⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,331⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,322⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,318⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,313⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,308⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,304⟩]⟩, ⟨283, [⟨0,294⟩, ⟨294,299⟩]⟩,
    ⟨280, [⟨0,294⟩]⟩, ⟨278, [⟨0,289⟩]⟩,
    ⟨276, [⟨0,283⟩]⟩,
    ⟨273, [⟨0,278⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_032 : Segment quarter 90 32 64 15764 :=
  Segment.checked 32 64 15764 [
    ⟨270, [⟨0,273⟩]⟩, ⟨267, [⟨0,268⟩]⟩,
    ⟨264, [⟨0,263⟩]⟩, ⟨260, [⟨0,258⟩]⟩,
    ⟨257, [⟨0,254⟩]⟩, ⟨253, [⟨0,249⟩]⟩,
    ⟨249, [⟨0,245⟩]⟩, ⟨245, [⟨0,240⟩, ⟨291,294⟩]⟩,
    ⟨240, [⟨0,236⟩, ⟨275,310⟩]⟩, ⟨235, [⟨0,231⟩, ⟨267,318⟩]⟩,
    ⟨231, [⟨0,227⟩, ⟨261,324⟩]⟩, ⟨226, [⟨0,222⟩, ⟨255,330⟩]⟩,
    ⟨220, [⟨0,217⟩, ⟨249,335⟩]⟩, ⟨215, [⟨0,213⟩, ⟨244,339⟩]⟩,
    ⟨209, [⟨0,208⟩, ⟨238,343⟩]⟩, ⟨204, [⟨0,203⟩, ⟨233,347⟩]⟩,
    ⟨197, [⟨0,197⟩, ⟨228,351⟩]⟩, ⟨191, [⟨0,192⟩, ⟨223,355⟩]⟩,
    ⟨185, [⟨0,187⟩, ⟨218,359⟩]⟩, ⟨178, [⟨0,181⟩, ⟨213,362⟩]⟩,
    ⟨171, [⟨0,175⟩, ⟨208,365⟩]⟩, ⟨164, [⟨0,168⟩, ⟨203,368⟩]⟩,
    ⟨156, [⟨0,162⟩, ⟨197,371⟩]⟩, ⟨148, [⟨0,155⟩, ⟨193,374⟩]⟩,
    ⟨140, [⟨0,147⟩, ⟨188,377⟩]⟩, ⟨131, [⟨0,139⟩, ⟨183,380⟩]⟩,
    ⟨122, [⟨0,130⟩, ⟨178,382⟩]⟩, ⟨112, [⟨0,121⟩, ⟨173,385⟩]⟩,
    ⟨102, [⟨0,110⟩, ⟨168,387⟩]⟩, ⟨90, [⟨0,98⟩, ⟨164,390⟩]⟩,
    ⟨77, [⟨0,85⟩, ⟨159,392⟩]⟩,
    ⟨63, [⟨0,69⟩, ⟨154,394⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_064 : Segment quarter 90 64 96 10538 :=
  Segment.checked 64 96 10538 [
    ⟨44, [⟨0,47⟩, ⟨150,396⟩]⟩, ⟨0, [⟨145,398⟩]⟩,
    ⟨0, [⟨141,400⟩]⟩, ⟨0, [⟨137,402⟩]⟩,
    ⟨0, [⟨132,403⟩]⟩, ⟨0, [⟨128,405⟩]⟩,
    ⟨0, [⟨124,407⟩]⟩, ⟨0, [⟨119,408⟩]⟩,
    ⟨0, [⟨115,409⟩]⟩, ⟨0, [⟨111,411⟩]⟩,
    ⟨0, [⟨107,412⟩]⟩, ⟨0, [⟨103,413⟩]⟩,
    ⟨0, [⟨99,414⟩]⟩, ⟨0, [⟨95,415⟩]⟩,
    ⟨0, [⟨91,416⟩]⟩, ⟨0, [⟨87,417⟩]⟩,
    ⟨0, [⟨83,417⟩]⟩, ⟨0, [⟨79,418⟩]⟩,
    ⟨0, [⟨75,419⟩]⟩, ⟨0, [⟨71,419⟩]⟩,
    ⟨0, [⟨68,419⟩]⟩, ⟨0, [⟨64,420⟩]⟩,
    ⟨0, [⟨61,420⟩]⟩, ⟨0, [⟨57,420⟩]⟩,
    ⟨0, [⟨54,420⟩]⟩, ⟨0, [⟨50,420⟩]⟩,
    ⟨0, [⟨47,420⟩]⟩, ⟨0, [⟨44,419⟩]⟩,
    ⟨0, [⟨41,419⟩]⟩, ⟨0, [⟨38,419⟩]⟩,
    ⟨0, [⟨35,418⟩]⟩,
    ⟨0, [⟨32,417⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_096 : Segment quarter 90 96 128 14026 :=
  Segment.checked 96 128 14026 [
    ⟨0, [⟨29,417⟩]⟩, ⟨0, [⟨27,416⟩]⟩,
    ⟨0, [⟨24,415⟩]⟩, ⟨0, [⟨22,414⟩]⟩,
    ⟨0, [⟨19,413⟩]⟩, ⟨0, [⟨17,412⟩]⟩,
    ⟨0, [⟨15,410⟩]⟩, ⟨0, [⟨14,409⟩]⟩,
    ⟨0, [⟨12,408⟩]⟩, ⟨0, [⟨11,406⟩]⟩,
    ⟨0, [⟨10,404⟩]⟩, ⟨0, [⟨9,403⟩]⟩,
    ⟨0, [⟨8,401⟩]⟩, ⟨0, [⟨8,399⟩]⟩,
    ⟨0, [⟨8,397⟩]⟩, ⟨22, [⟨8,395⟩]⟩,
    ⟨45, [⟨8,393⟩]⟩, ⟨60, [⟨8,391⟩]⟩,
    ⟨72, [⟨7,388⟩]⟩, ⟨83, [⟨6,386⟩]⟩,
    ⟨92, [⟨5,383⟩]⟩, ⟨100, [⟨0,381⟩]⟩,
    ⟨108, [⟨0,378⟩]⟩, ⟨115, [⟨0,375⟩]⟩,
    ⟨121, [⟨0,372⟩]⟩, ⟨128, [⟨0,369⟩]⟩,
    ⟨133, [⟨0,366⟩]⟩, ⟨139, [⟨0,363⟩]⟩,
    ⟨144, [⟨0,359⟩]⟩, ⟨148, [⟨0,356⟩]⟩,
    ⟨153, [⟨0,353⟩]⟩,
    ⟨157, [⟨0,349⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_128 : Segment quarter 90 128 160 14039 :=
  Segment.checked 128 160 14039 [
    ⟨161, [⟨0,345⟩]⟩, ⟨164, [⟨0,341⟩]⟩,
    ⟨168, [⟨0,338⟩]⟩, ⟨171, [⟨0,334⟩]⟩,
    ⟨173, [⟨0,329⟩]⟩, ⟨176, [⟨0,325⟩]⟩,
    ⟨178, [⟨0,321⟩]⟩, ⟨180, [⟨0,316⟩]⟩,
    ⟨182, [⟨0,312⟩]⟩, ⟨183, [⟨0,307⟩]⟩,
    ⟨184, [⟨0,302⟩]⟩, ⟨185, [⟨0,298⟩]⟩,
    ⟨186, [⟨0,293⟩]⟩, ⟨186, [⟨0,287⟩]⟩,
    ⟨186, [⟨0,282⟩]⟩, ⟨186, [⟨0,277⟩]⟩,
    ⟨185, [⟨0,271⟩]⟩, ⟨184, [⟨0,265⟩]⟩,
    ⟨183, [⟨0,259⟩]⟩, ⟨181, [⟨0,253⟩]⟩,
    ⟨179, [⟨0,247⟩]⟩, ⟨177, [⟨0,241⟩]⟩,
    ⟨174, [⟨0,234⟩]⟩, ⟨171, [⟨0,227⟩]⟩,
    ⟨168, [⟨0,220⟩]⟩, ⟨164, [⟨0,213⟩]⟩,
    ⟨160, [⟨0,205⟩]⟩, ⟨155, [⟨0,197⟩]⟩,
    ⟨150, [⟨0,189⟩]⟩, ⟨145, [⟨0,181⟩]⟩,
    ⟨139, [⟨0,172⟩]⟩,
    ⟨132, [⟨0,162⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_160 : Segment quarter 90 160 192 1519 :=
  Segment.checked 160 192 1519 [
    ⟨125, [⟨0,152⟩]⟩, ⟨117, [⟨0,141⟩]⟩,
    ⟨109, [⟨0,129⟩]⟩, ⟨99, [⟨0,117⟩]⟩,
    ⟨87, [⟨0,102⟩]⟩, ⟨74, [⟨0,85⟩]⟩,
    ⟨56, [⟨0,64⟩]⟩, ⟨30, [⟨0,32⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment090_192 : Segment quarter 90 192 224 0 :=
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
theorem segment090_224 : Segment quarter 90 224 256 0 :=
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
theorem segment090_256 : Segment quarter 90 256 288 704 :=
  Segment.checked 256 288 704 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨18, []⟩, ⟨26, []⟩,
    ⟨31, []⟩, ⟨33, []⟩,
    ⟨32, []⟩, ⟨30, [⟨38,48⟩]⟩,
    ⟨25, [⟨32,58⟩]⟩, ⟨16, [⟨29,64⟩]⟩,
    ⟨0, [⟨27,69⟩]⟩, ⟨0, [⟨26,73⟩]⟩,
    ⟨0, [⟨25,77⟩]⟩, ⟨0, [⟨24,79⟩]⟩,
    ⟨0, [⟨25,82⟩]⟩, ⟨0, [⟨26,83⟩]⟩,
    ⟨0, [⟨28,85⟩]⟩,
    ⟨0, [⟨31,86⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_288 : Segment quarter 90 288 320 144 :=
  Segment.checked 288 320 144 [
    ⟨0, [⟨35,85⟩]⟩, ⟨0, [⟨40,84⟩]⟩,
    ⟨0, [⟨47,81⟩]⟩, ⟨0, [⟨58,74⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment090_320 : Segment quarter 90 320 352 0 :=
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
theorem segment090_352 : Segment quarter 90 352 384 2284 :=
  Segment.checked 352 384 2284 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨107, [⟨0,124⟩]⟩, ⟨118, [⟨0,137⟩]⟩,
    ⟨128, [⟨0,150⟩]⟩, ⟨137, [⟨0,161⟩]⟩,
    ⟨146, [⟨0,172⟩]⟩,
    ⟨153, [⟨0,182⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_384 : Segment quarter 90 384 416 16367 :=
  Segment.checked 384 416 16367 [
    ⟨161, [⟨0,191⟩]⟩, ⟨167, [⟨0,200⟩]⟩,
    ⟨174, [⟨0,209⟩]⟩, ⟨180, [⟨0,218⟩]⟩,
    ⟨185, [⟨0,226⟩]⟩, ⟨190, [⟨0,233⟩]⟩,
    ⟨195, [⟨0,241⟩]⟩, ⟨200, [⟨0,248⟩]⟩,
    ⟨204, [⟨0,255⟩]⟩, ⟨208, [⟨0,262⟩]⟩,
    ⟨211, [⟨0,269⟩]⟩, ⟨214, [⟨0,275⟩]⟩,
    ⟨217, [⟨0,282⟩]⟩, ⟨220, [⟨0,288⟩]⟩,
    ⟨223, [⟨0,294⟩]⟩, ⟨225, [⟨0,300⟩]⟩,
    ⟨227, [⟨0,306⟩]⟩, ⟨229, [⟨0,312⟩]⟩,
    ⟨230, [⟨0,317⟩]⟩, ⟨231, [⟨0,322⟩]⟩,
    ⟨232, [⟨0,328⟩]⟩, ⟨233, [⟨0,333⟩]⟩,
    ⟨233, [⟨0,338⟩]⟩, ⟨233, [⟨0,343⟩]⟩,
    ⟨233, [⟨0,348⟩]⟩, ⟨233, [⟨0,353⟩]⟩,
    ⟨232, [⟨0,358⟩]⟩, ⟨231, [⟨0,362⟩]⟩,
    ⟨230, [⟨0,367⟩]⟩, ⟨229, [⟨0,371⟩]⟩,
    ⟨227, [⟨0,375⟩]⟩,
    ⟨226, [⟨0,380⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_416 : Segment quarter 90 416 448 18978 :=
  Segment.checked 416 448 18978 [
    ⟨224, [⟨0,384⟩]⟩, ⟨222, [⟨0,388⟩]⟩,
    ⟨219, [⟨0,392⟩]⟩, ⟨217, [⟨0,396⟩]⟩,
    ⟨214, [⟨0,399⟩]⟩, ⟨211, [⟨0,403⟩]⟩,
    ⟨208, [⟨0,407⟩]⟩, ⟨205, [⟨0,410⟩]⟩,
    ⟨201, [⟨0,414⟩]⟩, ⟨197, [⟨0,417⟩]⟩,
    ⟨194, [⟨0,420⟩]⟩, ⟨190, [⟨0,424⟩]⟩,
    ⟨185, [⟨0,427⟩]⟩, ⟨181, [⟨0,430⟩]⟩,
    ⟨176, [⟨0,433⟩]⟩, ⟨171, [⟨0,436⟩]⟩,
    ⟨167, [⟨0,438⟩]⟩, ⟨161, [⟨0,441⟩]⟩,
    ⟨156, [⟨0,444⟩]⟩, ⟨150, [⟨0,446⟩]⟩,
    ⟨145, [⟨0,449⟩]⟩, ⟨139, [⟨0,451⟩]⟩,
    ⟨133, [⟨0,453⟩]⟩, ⟨126, [⟨0,456⟩]⟩,
    ⟨119, [⟨0,458⟩]⟩, ⟨113, [⟨0,460⟩]⟩,
    ⟨105, [⟨0,462⟩]⟩, ⟨98, [⟨0,464⟩]⟩,
    ⟨90, [⟨3,466⟩]⟩, ⟨81, [⟨7,467⟩]⟩,
    ⟨72, [⟨9,469⟩]⟩,
    ⟨63, [⟨10,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_448 : Segment quarter 90 448 480 14503 :=
  Segment.checked 448 480 14503 [
    ⟨51, [⟨11,472⟩]⟩, ⟨38, [⟨11,473⟩]⟩,
    ⟨18, [⟨11,475⟩]⟩, ⟨0, [⟨11,476⟩]⟩,
    ⟨0, [⟨12,477⟩]⟩, ⟨0, [⟨12,478⟩]⟩,
    ⟨0, [⟨13,479⟩]⟩, ⟨0, [⟨13,480⟩]⟩,
    ⟨0, [⟨15,481⟩]⟩, ⟨0, [⟨16,482⟩]⟩,
    ⟨0, [⟨18,482⟩]⟩, ⟨0, [⟨20,483⟩]⟩,
    ⟨0, [⟨22,483⟩]⟩, ⟨0, [⟨25,484⟩]⟩,
    ⟨0, [⟨27,484⟩]⟩, ⟨0, [⟨30,484⟩]⟩,
    ⟨0, [⟨33,484⟩]⟩, ⟨0, [⟨36,485⟩]⟩,
    ⟨0, [⟨40,485⟩]⟩, ⟨0, [⟨43,484⟩]⟩,
    ⟨0, [⟨47,484⟩]⟩, ⟨0, [⟨50,484⟩]⟩,
    ⟨0, [⟨54,484⟩]⟩, ⟨0, [⟨58,483⟩]⟩,
    ⟨0, [⟨62,483⟩]⟩, ⟨0, [⟨67,482⟩]⟩,
    ⟨0, [⟨71,481⟩]⟩, ⟨0, [⟨76,481⟩]⟩,
    ⟨0, [⟨81,480⟩]⟩, ⟨33, [⟨0,25⟩, ⟨86,479⟩]⟩,
    ⟨49, [⟨0,44⟩, ⟨91,478⟩]⟩,
    ⟨61, [⟨0,56⟩, ⟨97,477⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment090_480 : Segment quarter 90 480 512 19793 :=
  Segment.checked 480 512 19793 [
    ⟨72, [⟨0,66⟩, ⟨103,476⟩]⟩, ⟨82, [⟨0,74⟩, ⟨108,475⟩]⟩,
    ⟨91, [⟨0,81⟩, ⟨114,473⟩]⟩, ⟨100, [⟨0,88⟩, ⟨119,472⟩]⟩,
    ⟨108, [⟨0,94⟩, ⟨124,471⟩]⟩, ⟨116, [⟨0,100⟩, ⟨128,469⟩]⟩,
    ⟨124, [⟨0,106⟩, ⟨132,468⟩]⟩, ⟨131, [⟨0,112⟩, ⟨136,466⟩]⟩,
    ⟨138, [⟨0,119⟩, ⟨138,464⟩]⟩, ⟨146, [⟨0,126⟩, ⟨138,192⟩, ⟨192,463⟩]⟩,
    ⟨152, [⟨0,132⟩, ⟨132,138⟩, ⟨138,144⟩, ⟨144,461⟩]⟩, ⟨159, [⟨0,120⟩, ⟨120,144⟩, ⟨144,168⟩, ⟨168,459⟩]⟩,
    ⟨166, [⟨0,144⟩, ⟨144,168⟩, ⟨168,457⟩]⟩, ⟨172, [⟨0,144⟩, ⟨144,168⟩, ⟨168,455⟩]⟩,
    ⟨178, [⟨0,144⟩, ⟨144,168⟩, ⟨168,453⟩]⟩, ⟨184, [⟨0,144⟩, ⟨144,168⟩, ⟨168,451⟩]⟩,
    ⟨190, [⟨0,144⟩, ⟨144,192⟩, ⟨192,448⟩]⟩, ⟨196, [⟨0,144⟩, ⟨144,192⟩, ⟨192,446⟩]⟩,
    ⟨202, [⟨0,144⟩, ⟨144,192⟩, ⟨192,444⟩]⟩, ⟨207, [⟨0,144⟩, ⟨144,192⟩, ⟨192,441⟩]⟩,
    ⟨212, [⟨0,96⟩, ⟨96,192⟩, ⟨192,439⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,288⟩, ⟨288,428⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,411⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row090 : Segment quarter 90 0 512 148827 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment090_000 segment090_032) (Segment.join segment090_064 segment090_096)) (Segment.join (Segment.join segment090_128 segment090_160) (Segment.join segment090_192 segment090_224))) (Segment.join (Segment.join (Segment.join segment090_256 segment090_288) (Segment.join segment090_320 segment090_352)) (Segment.join (Segment.join segment090_384 segment090_416) (Segment.join segment090_448 segment090_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_000 : Segment quarter 91 0 32 20080 :=
  Segment.checked 0 32 20080 [
    ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,389⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,386⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,382⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,379⟩]⟩,
    ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,375⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,332⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,328⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,315⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,310⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,305⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,300⟩]⟩, ⟨282, [⟨0,294⟩, ⟨294,295⟩]⟩,
    ⟨279, [⟨0,290⟩]⟩, ⟨277, [⟨0,285⟩]⟩,
    ⟨274, [⟨0,279⟩]⟩,
    ⟨272, [⟨0,274⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_032 : Segment quarter 91 32 64 15761 :=
  Segment.checked 32 64 15761 [
    ⟨269, [⟨0,269⟩]⟩, ⟨266, [⟨0,264⟩]⟩,
    ⟨262, [⟨0,260⟩]⟩, ⟨259, [⟨0,255⟩]⟩,
    ⟨255, [⟨0,250⟩]⟩, ⟨251, [⟨0,246⟩]⟩,
    ⟨247, [⟨0,242⟩]⟩, ⟨243, [⟨0,237⟩, ⟨277,310⟩]⟩,
    ⟨238, [⟨0,233⟩, ⟨269,318⟩]⟩, ⟨233, [⟨0,228⟩, ⟨262,324⟩]⟩,
    ⟨228, [⟨0,224⟩, ⟨256,330⟩]⟩, ⟨223, [⟨0,219⟩, ⟨251,335⟩]⟩,
    ⟨218, [⟨0,215⟩, ⟨245,339⟩]⟩, ⟨213, [⟨0,210⟩, ⟨240,344⟩]⟩,
    ⟨207, [⟨0,205⟩, ⟨235,348⟩]⟩, ⟨201, [⟨0,200⟩, ⟨230,351⟩]⟩,
    ⟨195, [⟨0,195⟩, ⟨225,355⟩]⟩, ⟨188, [⟨0,189⟩, ⟨219,359⟩]⟩,
    ⟨182, [⟨0,184⟩, ⟨214,362⟩]⟩, ⟨175, [⟨0,178⟩, ⟨209,365⟩]⟩,
    ⟨168, [⟨0,172⟩, ⟨204,368⟩]⟩, ⟨160, [⟨0,165⟩, ⟨199,371⟩]⟩,
    ⟨153, [⟨0,158⟩, ⟨194,374⟩]⟩, ⟨145, [⟨0,151⟩, ⟨189,377⟩]⟩,
    ⟨136, [⟨0,143⟩, ⟨184,380⟩]⟩, ⟨127, [⟨0,135⟩, ⟨180,383⟩]⟩,
    ⟨118, [⟨0,126⟩, ⟨175,385⟩]⟩, ⟨108, [⟨0,116⟩, ⟨170,388⟩]⟩,
    ⟨97, [⟨0,105⟩, ⟨165,390⟩]⟩, ⟨85, [⟨0,93⟩, ⟨161,392⟩]⟩,
    ⟨72, [⟨0,78⟩, ⟨156,394⟩]⟩,
    ⟨56, [⟨0,61⟩, ⟨152,396⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_064 : Segment quarter 91 64 96 10647 :=
  Segment.checked 64 96 10647 [
    ⟨33, [⟨0,34⟩, ⟨147,398⟩]⟩, ⟨0, [⟨143,400⟩]⟩,
    ⟨0, [⟨138,402⟩]⟩, ⟨0, [⟨134,404⟩]⟩,
    ⟨0, [⟨129,406⟩]⟩, ⟨0, [⟨125,407⟩]⟩,
    ⟨0, [⟨121,409⟩]⟩, ⟨0, [⟨116,410⟩]⟩,
    ⟨0, [⟨112,411⟩]⟩, ⟨0, [⟨108,413⟩]⟩,
    ⟨0, [⟨104,414⟩]⟩, ⟨0, [⟨100,415⟩]⟩,
    ⟨0, [⟨96,416⟩]⟩, ⟨0, [⟨92,417⟩]⟩,
    ⟨0, [⟨88,418⟩]⟩, ⟨0, [⟨84,418⟩]⟩,
    ⟨0, [⟨80,419⟩]⟩, ⟨0, [⟨76,420⟩]⟩,
    ⟨0, [⟨73,420⟩]⟩, ⟨0, [⟨69,420⟩]⟩,
    ⟨0, [⟨65,421⟩]⟩, ⟨0, [⟨62,421⟩]⟩,
    ⟨0, [⟨58,421⟩]⟩, ⟨0, [⟨55,421⟩]⟩,
    ⟨0, [⟨52,421⟩]⟩, ⟨0, [⟨48,421⟩]⟩,
    ⟨0, [⟨45,421⟩]⟩, ⟨0, [⟨42,420⟩]⟩,
    ⟨0, [⟨39,420⟩]⟩, ⟨0, [⟨36,419⟩]⟩,
    ⟨0, [⟨33,419⟩]⟩,
    ⟨0, [⟨30,418⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_096 : Segment quarter 91 96 128 14134 :=
  Segment.checked 96 128 14134 [
    ⟨0, [⟨28,417⟩]⟩, ⟨0, [⟨25,416⟩]⟩,
    ⟨0, [⟨23,415⟩]⟩, ⟨0, [⟨20,414⟩]⟩,
    ⟨0, [⟨18,413⟩]⟩, ⟨0, [⟨16,412⟩]⟩,
    ⟨0, [⟨14,411⟩]⟩, ⟨0, [⟨12,409⟩]⟩,
    ⟨0, [⟨11,408⟩]⟩, ⟨0, [⟨10,406⟩]⟩,
    ⟨0, [⟨9,405⟩]⟩, ⟨0, [⟨8,403⟩]⟩,
    ⟨0, [⟨8,401⟩]⟩, ⟨0, [⟨8,399⟩]⟩,
    ⟨0, [⟨8,397⟩]⟩, ⟨39, [⟨8,395⟩]⟩,
    ⟨56, [⟨8,393⟩]⟩, ⟨68, [⟨7,390⟩]⟩,
    ⟨79, [⟨7,388⟩]⟩, ⟨89, [⟨5,385⟩]⟩,
    ⟨97, [⟨1,383⟩]⟩, ⟨105, [⟨0,380⟩]⟩,
    ⟨113, [⟨0,377⟩]⟩, ⟨119, [⟨0,374⟩]⟩,
    ⟨126, [⟨0,372⟩]⟩, ⟨131, [⟨0,368⟩]⟩,
    ⟨137, [⟨0,365⟩]⟩, ⟨142, [⟨0,362⟩]⟩,
    ⟨147, [⟨0,359⟩]⟩, ⟨152, [⟨0,355⟩]⟩,
    ⟨156, [⟨0,352⟩]⟩,
    ⟨160, [⟨0,348⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_128 : Segment quarter 91 128 160 13984 :=
  Segment.checked 128 160 13984 [
    ⟨163, [⟨0,344⟩]⟩, ⟨167, [⟨0,340⟩]⟩,
    ⟨170, [⟨0,337⟩]⟩, ⟨173, [⟨0,332⟩]⟩,
    ⟨175, [⟨0,328⟩]⟩, ⟨178, [⟨0,324⟩]⟩,
    ⟨180, [⟨0,320⟩]⟩, ⟨181, [⟨0,315⟩]⟩,
    ⟨183, [⟨0,311⟩]⟩, ⟨184, [⟨0,306⟩]⟩,
    ⟨185, [⟨0,301⟩]⟩, ⟨186, [⟨0,296⟩]⟩,
    ⟨187, [⟨0,291⟩]⟩, ⟨187, [⟨0,286⟩]⟩,
    ⟨187, [⟨0,280⟩]⟩, ⟨186, [⟨0,275⟩]⟩,
    ⟨185, [⟨0,269⟩]⟩, ⟨184, [⟨0,263⟩]⟩,
    ⟨183, [⟨0,257⟩]⟩, ⟨181, [⟨0,251⟩]⟩,
    ⟨179, [⟨0,245⟩]⟩, ⟨176, [⟨0,238⟩]⟩,
    ⟨173, [⟨0,232⟩]⟩, ⟨170, [⟨0,225⟩]⟩,
    ⟨167, [⟨0,218⟩]⟩, ⟨163, [⟨0,210⟩]⟩,
    ⟨158, [⟨0,203⟩]⟩, ⟨154, [⟨0,194⟩]⟩,
    ⟨149, [⟨0,186⟩]⟩, ⟨143, [⟨0,177⟩]⟩,
    ⟨137, [⟨0,168⟩]⟩,
    ⟨130, [⟨0,158⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_160 : Segment quarter 91 160 192 1380 :=
  Segment.checked 160 192 1380 [
    ⟨122, [⟨0,148⟩]⟩, ⟨114, [⟨0,137⟩]⟩,
    ⟨105, [⟨0,125⟩]⟩, ⟨94, [⟨0,111⟩]⟩,
    ⟨82, [⟨0,96⟩]⟩, ⟨67, [⟨0,78⟩]⟩,
    ⟨47, [⟨0,54⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment091_192 : Segment quarter 91 192 224 0 :=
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
theorem segment091_224 : Segment quarter 91 224 256 0 :=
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
theorem segment091_256 : Segment quarter 91 256 288 676 :=
  Segment.checked 256 288 676 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨7, []⟩,
    ⟨21, []⟩, ⟨28, []⟩,
    ⟨31, []⟩, ⟨32, []⟩,
    ⟨30, []⟩, ⟨26, [⟨36,51⟩]⟩,
    ⟨19, [⟨32,59⟩]⟩, ⟨0, [⟨29,65⟩]⟩,
    ⟨0, [⟨27,69⟩]⟩, ⟨0, [⟨26,73⟩]⟩,
    ⟨0, [⟨25,76⟩]⟩, ⟨0, [⟨25,79⟩]⟩,
    ⟨0, [⟨26,81⟩]⟩, ⟨0, [⟨28,82⟩]⟩,
    ⟨0, [⟨31,83⟩]⟩,
    ⟨0, [⟨34,83⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_288 : Segment quarter 91 288 320 87 :=
  Segment.checked 288 320 87 [
    ⟨0, [⟨39,81⟩]⟩, ⟨0, [⟨46,78⟩]⟩,
    ⟨0, [⟨58,71⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment091_320 : Segment quarter 91 320 352 0 :=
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
theorem segment091_352 : Segment quarter 91 352 384 2402 :=
  Segment.checked 352 384 2402 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨111, [⟨0,129⟩]⟩, ⟨122, [⟨0,142⟩]⟩,
    ⟨132, [⟨0,154⟩]⟩, ⟨141, [⟨0,165⟩]⟩,
    ⟨149, [⟨0,176⟩]⟩,
    ⟨156, [⟨0,186⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_384 : Segment quarter 91 384 416 16457 :=
  Segment.checked 384 416 16457 [
    ⟨163, [⟨0,195⟩]⟩, ⟨170, [⟨0,204⟩]⟩,
    ⟨176, [⟨0,213⟩]⟩, ⟨182, [⟨0,221⟩]⟩,
    ⟨187, [⟨0,229⟩]⟩, ⟨192, [⟨0,236⟩]⟩,
    ⟨197, [⟨0,244⟩]⟩, ⟨201, [⟨0,251⟩]⟩,
    ⟨205, [⟨0,258⟩]⟩, ⟨209, [⟨0,265⟩]⟩,
    ⟨212, [⟨0,271⟩]⟩, ⟨215, [⟨0,278⟩]⟩,
    ⟨218, [⟨0,284⟩]⟩, ⟨221, [⟨0,290⟩]⟩,
    ⟨223, [⟨0,296⟩]⟩, ⟨225, [⟨0,302⟩]⟩,
    ⟨227, [⟨0,308⟩]⟩, ⟨229, [⟨0,314⟩]⟩,
    ⟨230, [⟨0,319⟩]⟩, ⟨231, [⟨0,325⟩]⟩,
    ⟨232, [⟨0,330⟩]⟩, ⟨233, [⟨0,335⟩]⟩,
    ⟨233, [⟨0,340⟩]⟩, ⟨233, [⟨0,345⟩]⟩,
    ⟨233, [⟨0,350⟩]⟩, ⟨232, [⟨0,355⟩]⟩,
    ⟨231, [⟨0,359⟩]⟩, ⟨230, [⟨0,364⟩]⟩,
    ⟨229, [⟨0,368⟩]⟩, ⟨228, [⟨0,373⟩]⟩,
    ⟨226, [⟨0,377⟩]⟩,
    ⟨224, [⟨0,381⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_416 : Segment quarter 91 416 448 18887 :=
  Segment.checked 416 448 18887 [
    ⟨222, [⟨0,385⟩]⟩, ⟨220, [⟨0,389⟩]⟩,
    ⟨217, [⟨0,393⟩]⟩, ⟨215, [⟨0,397⟩]⟩,
    ⟨212, [⟨0,401⟩]⟩, ⟨209, [⟨0,404⟩]⟩,
    ⟨206, [⟨0,408⟩]⟩, ⟨202, [⟨0,411⟩]⟩,
    ⟨199, [⟨0,415⟩]⟩, ⟨195, [⟨0,418⟩]⟩,
    ⟨191, [⟨0,421⟩]⟩, ⟨187, [⟨0,425⟩]⟩,
    ⟨183, [⟨0,428⟩]⟩, ⟨178, [⟨0,431⟩]⟩,
    ⟨173, [⟨0,434⟩]⟩, ⟨168, [⟨0,436⟩]⟩,
    ⟨163, [⟨0,439⟩]⟩, ⟨158, [⟨0,442⟩]⟩,
    ⟨153, [⟨0,444⟩]⟩, ⟨147, [⟨0,447⟩]⟩,
    ⟨141, [⟨0,449⟩]⟩, ⟨135, [⟨0,452⟩]⟩,
    ⟨129, [⟨0,454⟩]⟩, ⟨122, [⟨0,456⟩]⟩,
    ⟨115, [⟨0,458⟩]⟩, ⟨108, [⟨0,460⟩]⟩,
    ⟨101, [⟨0,462⟩]⟩, ⟨93, [⟨0,464⟩]⟩,
    ⟨85, [⟨6,466⟩]⟩, ⟨76, [⟨9,468⟩]⟩,
    ⟨66, [⟨10,469⟩]⟩,
    ⟨56, [⟨10,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_448 : Segment quarter 91 448 480 14455 :=
  Segment.checked 448 480 14455 [
    ⟨43, [⟨11,472⟩]⟩, ⟨26, [⟨11,473⟩]⟩,
    ⟨0, [⟨11,475⟩]⟩, ⟨0, [⟨11,476⟩]⟩,
    ⟨0, [⟨12,477⟩]⟩, ⟨0, [⟨12,478⟩]⟩,
    ⟨0, [⟨13,479⟩]⟩, ⟨0, [⟨14,480⟩]⟩,
    ⟨0, [⟨16,481⟩]⟩, ⟨0, [⟨17,481⟩]⟩,
    ⟨0, [⟨19,482⟩]⟩, ⟨0, [⟨21,482⟩]⟩,
    ⟨0, [⟨24,483⟩]⟩, ⟨0, [⟨26,483⟩]⟩,
    ⟨0, [⟨29,484⟩]⟩, ⟨0, [⟨32,484⟩]⟩,
    ⟨0, [⟨35,484⟩]⟩, ⟨0, [⟨38,484⟩]⟩,
    ⟨0, [⟨42,484⟩]⟩, ⟨0, [⟨45,484⟩]⟩,
    ⟨0, [⟨49,483⟩]⟩, ⟨0, [⟨52,483⟩]⟩,
    ⟨0, [⟨56,483⟩]⟩, ⟨0, [⟨60,482⟩]⟩,
    ⟨0, [⟨65,482⟩]⟩, ⟨0, [⟨69,481⟩]⟩,
    ⟨0, [⟨74,480⟩]⟩, ⟨0, [⟨78,480⟩]⟩,
    ⟨20, [⟨84,479⟩]⟩, ⟨40, [⟨0,34⟩, ⟨89,478⟩]⟩,
    ⟨54, [⟨0,50⟩, ⟨94,477⟩]⟩,
    ⟨66, [⟨0,61⟩, ⟨100,476⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment091_480 : Segment quarter 91 480 512 19843 :=
  Segment.checked 480 512 19843 [
    ⟨76, [⟨0,70⟩, ⟨105,475⟩]⟩, ⟨86, [⟨0,78⟩, ⟨111,473⟩]⟩,
    ⟨95, [⟨0,85⟩, ⟨116,472⟩]⟩, ⟨103, [⟨0,91⟩, ⟨121,471⟩]⟩,
    ⟨112, [⟨0,97⟩, ⟨126,469⟩]⟩, ⟨119, [⟨0,103⟩, ⟨130,468⟩]⟩,
    ⟨127, [⟨0,109⟩, ⟨134,466⟩]⟩, ⟨135, [⟨0,116⟩, ⟨138,465⟩]⟩,
    ⟨142, [⟨0,122⟩, ⟨139,463⟩]⟩, ⟨149, [⟨0,129⟩, ⟨139,144⟩, ⟨144,461⟩]⟩,
    ⟨156, [⟨0,132⟩, ⟨132,144⟩, ⟨144,192⟩, ⟨192,459⟩]⟩, ⟨162, [⟨0,96⟩, ⟨96,144⟩, ⟨144,168⟩, ⟨168,457⟩]⟩,
    ⟨169, [⟨0,144⟩, ⟨144,168⟩, ⟨168,455⟩]⟩, ⟨175, [⟨0,144⟩, ⟨144,168⟩, ⟨168,453⟩]⟩,
    ⟨181, [⟨0,144⟩, ⟨144,168⟩, ⟨168,451⟩]⟩, ⟨187, [⟨0,144⟩, ⟨144,168⟩, ⟨168,449⟩]⟩,
    ⟨193, [⟨0,144⟩, ⟨144,192⟩, ⟨192,447⟩]⟩, ⟨199, [⟨0,144⟩, ⟨144,192⟩, ⟨192,444⟩]⟩,
    ⟨204, [⟨0,144⟩, ⟨144,192⟩, ⟨192,442⟩]⟩, ⟨210, [⟨0,144⟩, ⟨144,192⟩, ⟨192,440⟩]⟩,
    ⟨215, [⟨0,96⟩, ⟨96,192⟩, ⟨192,437⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,384⟩, ⟨384,429⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,288⟩, ⟨288,421⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,288⟩, ⟨288,418⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,415⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,412⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,409⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,406⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row091 : Segment quarter 91 0 512 148793 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment091_000 segment091_032) (Segment.join segment091_064 segment091_096)) (Segment.join (Segment.join segment091_128 segment091_160) (Segment.join segment091_192 segment091_224))) (Segment.join (Segment.join (Segment.join segment091_256 segment091_288) (Segment.join segment091_320 segment091_352)) (Segment.join (Segment.join segment091_384 segment091_416) (Segment.join segment091_448 segment091_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_000 : Segment quarter 92 0 32 19995 :=
  Segment.checked 0 32 19995 [
    ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,397⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,390⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,383⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,380⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,376⟩]⟩,
    ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,372⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,329⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,311⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,307⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,302⟩]⟩,
    ⟨283, [⟨0,294⟩, ⟨294,297⟩]⟩, ⟨281, [⟨0,291⟩]⟩,
    ⟨278, [⟨0,286⟩]⟩, ⟨276, [⟨0,281⟩]⟩,
    ⟨273, [⟨0,275⟩]⟩,
    ⟨270, [⟨0,270⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_032 : Segment quarter 92 32 64 15759 :=
  Segment.checked 32 64 15759 [
    ⟨267, [⟨0,265⟩]⟩, ⟨264, [⟨0,261⟩]⟩,
    ⟨261, [⟨0,256⟩]⟩, ⟨257, [⟨0,252⟩]⟩,
    ⟨253, [⟨0,247⟩]⟩, ⟨249, [⟨0,243⟩]⟩,
    ⟨245, [⟨0,239⟩, ⟨278,310⟩]⟩, ⟨241, [⟨0,234⟩, ⟨270,318⟩]⟩,
    ⟨236, [⟨0,230⟩, ⟨264,324⟩]⟩, ⟨231, [⟨0,225⟩, ⟨258,330⟩]⟩,
    ⟨226, [⟨0,221⟩, ⟨252,335⟩]⟩, ⟨221, [⟨0,216⟩, ⟨247,339⟩]⟩,
    ⟨216, [⟨0,212⟩, ⟨242,344⟩]⟩, ⟨210, [⟨0,207⟩, ⟨237,348⟩]⟩,
    ⟨204, [⟨0,202⟩, ⟨231,352⟩]⟩, ⟨198, [⟨0,197⟩, ⟨226,355⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨221,359⟩]⟩, ⟨186, [⟨0,186⟩, ⟨216,362⟩]⟩,
    ⟨179, [⟨0,181⟩, ⟨211,365⟩]⟩, ⟨172, [⟨0,175⟩, ⟨206,369⟩]⟩,
    ⟨165, [⟨0,168⟩, ⟨201,372⟩]⟩, ⟨157, [⟨0,162⟩, ⟨196,375⟩]⟩,
    ⟨149, [⟨0,155⟩, ⟨191,377⟩]⟩, ⟨141, [⟨0,148⟩, ⟨186,380⟩]⟩,
    ⟨132, [⟨0,140⟩, ⟨181,383⟩]⟩, ⟨123, [⟨0,131⟩, ⟨176,385⟩]⟩,
    ⟨114, [⟨0,122⟩, ⟨172,388⟩]⟩, ⟨103, [⟨0,112⟩, ⟨167,390⟩]⟩,
    ⟨92, [⟨0,100⟩, ⟨162,392⟩]⟩, ⟨80, [⟨0,87⟩, ⟨158,395⟩]⟩,
    ⟨65, [⟨0,72⟩, ⟨153,397⟩]⟩,
    ⟨48, [⟨0,52⟩, ⟨149,399⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_064 : Segment quarter 92 64 96 10737 :=
  Segment.checked 64 96 10737 [
    ⟨18, [⟨0,14⟩, ⟨144,401⟩]⟩, ⟨0, [⟨140,403⟩]⟩,
    ⟨0, [⟨135,404⟩]⟩, ⟨0, [⟨131,406⟩]⟩,
    ⟨0, [⟨126,408⟩]⟩, ⟨0, [⟨122,409⟩]⟩,
    ⟨0, [⟨118,411⟩]⟩, ⟨0, [⟨114,412⟩]⟩,
    ⟨0, [⟨110,413⟩]⟩, ⟨0, [⟨105,414⟩]⟩,
    ⟨0, [⟨101,416⟩]⟩, ⟨0, [⟨97,417⟩]⟩,
    ⟨0, [⟨93,417⟩]⟩, ⟨0, [⟨89,418⟩]⟩,
    ⟨0, [⟨85,419⟩]⟩, ⟨0, [⟨82,420⟩]⟩,
    ⟨0, [⟨78,420⟩]⟩, ⟨0, [⟨74,421⟩]⟩,
    ⟨0, [⟨70,421⟩]⟩, ⟨0, [⟨67,422⟩]⟩,
    ⟨0, [⟨63,422⟩]⟩, ⟨0, [⟨60,422⟩]⟩,
    ⟨0, [⟨56,422⟩]⟩, ⟨0, [⟨53,422⟩]⟩,
    ⟨0, [⟨49,422⟩]⟩, ⟨0, [⟨46,422⟩]⟩,
    ⟨0, [⟨43,422⟩]⟩, ⟨0, [⟨40,421⟩]⟩,
    ⟨0, [⟨37,421⟩]⟩, ⟨0, [⟨34,420⟩]⟩,
    ⟨0, [⟨31,419⟩]⟩,
    ⟨0, [⟨28,419⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_096 : Segment quarter 92 96 128 14265 :=
  Segment.checked 96 128 14265 [
    ⟨0, [⟨26,418⟩]⟩, ⟨0, [⟨23,417⟩]⟩,
    ⟨0, [⟨21,416⟩]⟩, ⟨0, [⟨19,415⟩]⟩,
    ⟨0, [⟨17,414⟩]⟩, ⟨0, [⟨15,412⟩]⟩,
    ⟨0, [⟨13,411⟩]⟩, ⟨0, [⟨12,410⟩]⟩,
    ⟨0, [⟨10,408⟩]⟩, ⟨0, [⟨9,406⟩]⟩,
    ⟨0, [⟨9,405⟩]⟩, ⟨0, [⟨8,403⟩]⟩,
    ⟨0, [⟨8,401⟩]⟩, ⟨0, [⟨8,399⟩]⟩,
    ⟨31, [⟨8,397⟩]⟩, ⟨50, [⟨8,395⟩]⟩,
    ⟨64, [⟨8,392⟩]⟩, ⟨76, [⟨7,390⟩]⟩,
    ⟨86, [⟨6,388⟩]⟩, ⟨95, [⟨4,385⟩]⟩,
    ⟨103, [⟨0,382⟩]⟩, ⟨110, [⟨0,380⟩]⟩,
    ⟨117, [⟨0,377⟩]⟩, ⟨124, [⟨0,374⟩]⟩,
    ⟨130, [⟨0,371⟩]⟩, ⟨135, [⟨0,368⟩]⟩,
    ⟨141, [⟨0,365⟩]⟩, ⟨146, [⟨0,361⟩]⟩,
    ⟨150, [⟨0,358⟩]⟩, ⟨155, [⟨0,354⟩]⟩,
    ⟨159, [⟨0,351⟩]⟩,
    ⟨162, [⟨0,347⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_128 : Segment quarter 92 128 160 13914 :=
  Segment.checked 128 160 13914 [
    ⟨166, [⟨0,343⟩]⟩, ⟨169, [⟨0,339⟩]⟩,
    ⟨172, [⟨0,335⟩]⟩, ⟨175, [⟨0,331⟩]⟩,
    ⟨177, [⟨0,327⟩]⟩, ⟨179, [⟨0,323⟩]⟩,
    ⟨181, [⟨0,318⟩]⟩, ⟨183, [⟨0,314⟩]⟩,
    ⟨184, [⟨0,309⟩]⟩, ⟨186, [⟨0,304⟩]⟩,
    ⟨187, [⟨0,299⟩]⟩, ⟨187, [⟨0,294⟩]⟩,
    ⟨188, [⟨0,289⟩]⟩, ⟨187, [⟨0,284⟩]⟩,
    ⟨187, [⟨0,279⟩]⟩, ⟨186, [⟨0,273⟩]⟩,
    ⟨185, [⟨0,267⟩]⟩, ⟨184, [⟨0,261⟩]⟩,
    ⟨182, [⟨0,255⟩]⟩, ⟨180, [⟨0,249⟩]⟩,
    ⟨178, [⟨0,243⟩]⟩, ⟨175, [⟨0,236⟩]⟩,
    ⟨172, [⟨0,229⟩]⟩, ⟨169, [⟨0,222⟩]⟩,
    ⟨165, [⟨0,215⟩]⟩, ⟨161, [⟨0,207⟩]⟩,
    ⟨157, [⟨0,200⟩]⟩, ⟨152, [⟨0,191⟩]⟩,
    ⟨147, [⟨0,183⟩]⟩, ⟨141, [⟨0,174⟩]⟩,
    ⟨134, [⟨0,164⟩]⟩,
    ⟨127, [⟨0,154⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_160 : Segment quarter 92 160 192 1295 :=
  Segment.checked 160 192 1295 [
    ⟨119, [⟨0,144⟩]⟩, ⟨111, [⟨0,132⟩]⟩,
    ⟨101, [⟨0,120⟩]⟩, ⟨90, [⟨0,105⟩]⟩,
    ⟨77, [⟨0,89⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨37, [⟨0,41⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment092_192 : Segment quarter 92 192 224 0 :=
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
theorem segment092_224 : Segment quarter 92 224 256 0 :=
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
theorem segment092_256 : Segment quarter 92 256 288 647 :=
  Segment.checked 256 288 647 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨15, []⟩,
    ⟨24, []⟩, ⟨29, []⟩,
    ⟨31, []⟩, ⟨30, []⟩,
    ⟨27, []⟩, ⟨22, [⟨35,53⟩]⟩,
    ⟨10, [⟨31,60⟩]⟩, ⟨0, [⟨29,65⟩]⟩,
    ⟨0, [⟨27,69⟩]⟩, ⟨0, [⟨26,73⟩]⟩,
    ⟨0, [⟨26,75⟩]⟩, ⟨0, [⟨26,77⟩]⟩,
    ⟨0, [⟨28,79⟩]⟩, ⟨0, [⟨30,80⟩]⟩,
    ⟨0, [⟨34,80⟩]⟩,
    ⟨0, [⟨39,79⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_288 : Segment quarter 92 288 320 39 :=
  Segment.checked 288 320 39 [
    ⟨0, [⟨46,76⟩]⟩, ⟨0, [⟨58,67⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment092_320 : Segment quarter 92 320 352 0 :=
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
theorem segment092_352 : Segment quarter 92 352 384 2559 :=
  Segment.checked 352 384 2559 [
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨56, [⟨0,63⟩]⟩, ⟨75, [⟨0,87⟩]⟩,
    ⟨91, [⟨0,105⟩]⟩, ⟨104, [⟨0,121⟩]⟩,
    ⟨116, [⟨0,135⟩]⟩, ⟨126, [⟨0,147⟩]⟩,
    ⟨135, [⟨0,159⟩]⟩, ⟨144, [⟨0,170⟩]⟩,
    ⟨152, [⟨0,180⟩]⟩,
    ⟨159, [⟨0,189⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_384 : Segment quarter 92 384 416 16541 :=
  Segment.checked 384 416 16541 [
    ⟨166, [⟨0,199⟩]⟩, ⟨172, [⟨0,207⟩]⟩,
    ⟨178, [⟨0,216⟩]⟩, ⟨184, [⟨0,224⟩]⟩,
    ⟨189, [⟨0,232⟩]⟩, ⟨194, [⟨0,239⟩]⟩,
    ⟨198, [⟨0,247⟩]⟩, ⟨202, [⟨0,254⟩]⟩,
    ⟨206, [⟨0,261⟩]⟩, ⟨210, [⟨0,267⟩]⟩,
    ⟨213, [⟨0,274⟩]⟩, ⟨216, [⟨0,280⟩]⟩,
    ⟨219, [⟨0,287⟩]⟩, ⟨221, [⟨0,293⟩]⟩,
    ⟨224, [⟨0,299⟩]⟩, ⟨226, [⟨0,304⟩]⟩,
    ⟨227, [⟨0,310⟩]⟩, ⟨229, [⟨0,316⟩]⟩,
    ⟨230, [⟨0,321⟩]⟩, ⟨231, [⟨0,327⟩]⟩,
    ⟨232, [⟨0,332⟩]⟩, ⟨232, [⟨0,337⟩]⟩,
    ⟨232, [⟨0,342⟩]⟩, ⟨232, [⟨0,347⟩]⟩,
    ⟨232, [⟨0,352⟩]⟩, ⟨231, [⟨0,356⟩]⟩,
    ⟨230, [⟨0,361⟩]⟩, ⟨229, [⟨0,365⟩]⟩,
    ⟨228, [⟨0,370⟩]⟩, ⟨226, [⟨0,374⟩]⟩,
    ⟨225, [⟨0,378⟩]⟩,
    ⟨223, [⟨0,383⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_416 : Segment quarter 92 416 448 18793 :=
  Segment.checked 416 448 18793 [
    ⟨220, [⟨0,387⟩]⟩, ⟨218, [⟨0,391⟩]⟩,
    ⟨216, [⟨0,395⟩]⟩, ⟨213, [⟨0,398⟩]⟩,
    ⟨210, [⟨0,402⟩]⟩, ⟨207, [⟨0,406⟩]⟩,
    ⟨204, [⟨0,409⟩]⟩, ⟨200, [⟨0,413⟩]⟩,
    ⟨196, [⟨0,416⟩]⟩, ⟨192, [⟨0,419⟩]⟩,
    ⟨188, [⟨0,422⟩]⟩, ⟨184, [⟨0,426⟩]⟩,
    ⟨180, [⟨0,429⟩]⟩, ⟨175, [⟨0,432⟩]⟩,
    ⟨170, [⟨0,434⟩]⟩, ⟨165, [⟨0,437⟩]⟩,
    ⟨160, [⟨0,440⟩]⟩, ⟨155, [⟨0,443⟩]⟩,
    ⟨149, [⟨0,445⟩]⟩, ⟨143, [⟨0,448⟩]⟩,
    ⟨137, [⟨0,450⟩]⟩, ⟨131, [⟨0,452⟩]⟩,
    ⟨124, [⟨0,455⟩]⟩, ⟨118, [⟨0,457⟩]⟩,
    ⟨111, [⟨0,459⟩]⟩, ⟨103, [⟨0,461⟩]⟩,
    ⟨96, [⟨0,463⟩]⟩, ⟨88, [⟨5,464⟩]⟩,
    ⟨79, [⟨8,466⟩]⟩, ⟨70, [⟨9,468⟩]⟩,
    ⟨59, [⟨10,469⟩]⟩,
    ⟨48, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_448 : Segment quarter 92 448 480 14410 :=
  Segment.checked 448 480 14410 [
    ⟨33, [⟨11,472⟩]⟩, ⟨0, [⟨11,474⟩]⟩,
    ⟨0, [⟨11,475⟩]⟩, ⟨0, [⟨11,476⟩]⟩,
    ⟨0, [⟨12,477⟩]⟩, ⟨0, [⟨13,478⟩]⟩,
    ⟨0, [⟨14,479⟩]⟩, ⟨0, [⟨15,480⟩]⟩,
    ⟨0, [⟨17,480⟩]⟩, ⟨0, [⟨18,481⟩]⟩,
    ⟨0, [⟨20,482⟩]⟩, ⟨0, [⟨23,482⟩]⟩,
    ⟨0, [⟨25,483⟩]⟩, ⟨0, [⟨28,483⟩]⟩,
    ⟨0, [⟨31,483⟩]⟩, ⟨0, [⟨34,483⟩]⟩,
    ⟨0, [⟨37,483⟩]⟩, ⟨0, [⟨40,483⟩]⟩,
    ⟨0, [⟨44,483⟩]⟩, ⟨0, [⟨47,483⟩]⟩,
    ⟨0, [⟨51,483⟩]⟩, ⟨0, [⟨55,482⟩]⟩,
    ⟨0, [⟨59,482⟩]⟩, ⟨0, [⟨63,481⟩]⟩,
    ⟨0, [⟨67,481⟩]⟩, ⟨0, [⟨72,480⟩]⟩,
    ⟨0, [⟨76,479⟩]⟩, ⟨0, [⟨81,479⟩]⟩,
    ⟨30, [⟨0,20⟩, ⟨86,478⟩]⟩, ⟨47, [⟨0,42⟩, ⟨92,477⟩]⟩,
    ⟨59, [⟨0,55⟩, ⟨97,476⟩]⟩,
    ⟨70, [⟨0,65⟩, ⟨103,475⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment092_480 : Segment quarter 92 480 512 19878 :=
  Segment.checked 480 512 19878 [
    ⟨80, [⟨0,74⟩, ⟨108,473⟩]⟩, ⟨90, [⟨0,81⟩, ⟨114,472⟩]⟩,
    ⟨99, [⟨0,88⟩, ⟨119,471⟩]⟩, ⟨107, [⟨0,94⟩, ⟨124,469⟩]⟩,
    ⟨115, [⟨0,100⟩, ⟨129,468⟩]⟩, ⟨123, [⟨0,106⟩, ⟨133,466⟩]⟩,
    ⟨131, [⟨0,112⟩, ⟨137,465⟩]⟩, ⟨138, [⟨0,119⟩, ⟨140,463⟩]⟩,
    ⟨145, [⟨0,125⟩, ⟨140,461⟩]⟩, ⟨152, [⟨0,133⟩, ⟨139,144⟩, ⟨144,459⟩]⟩,
    ⟨159, [⟨0,132⟩, ⟨132,144⟩, ⟨144,168⟩, ⟨168,458⟩]⟩, ⟨165, [⟨0,144⟩, ⟨144,168⟩, ⟨168,456⟩]⟩,
    ⟨172, [⟨0,144⟩, ⟨144,168⟩, ⟨168,454⟩]⟩, ⟨178, [⟨0,144⟩, ⟨144,168⟩, ⟨168,451⟩]⟩,
    ⟨184, [⟨0,144⟩, ⟨144,168⟩, ⟨168,449⟩]⟩, ⟨190, [⟨0,144⟩, ⟨144,168⟩, ⟨168,447⟩]⟩,
    ⟨196, [⟨0,144⟩, ⟨144,192⟩, ⟨192,445⟩]⟩, ⟨201, [⟨0,144⟩, ⟨144,192⟩, ⟨192,442⟩]⟩,
    ⟨207, [⟨0,144⟩, ⟨144,192⟩, ⟨192,440⟩]⟩, ⟨212, [⟨0,96⟩, ⟨96,192⟩, ⟨192,438⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,288⟩, ⟨288,427⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,288⟩, ⟨288,421⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,406⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row092 : Segment quarter 92 0 512 148832 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment092_000 segment092_032) (Segment.join segment092_064 segment092_096)) (Segment.join (Segment.join segment092_128 segment092_160) (Segment.join segment092_192 segment092_224))) (Segment.join (Segment.join (Segment.join segment092_256 segment092_288) (Segment.join segment092_320 segment092_352)) (Segment.join (Segment.join segment092_384 segment092_416) (Segment.join segment092_448 segment092_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_000 : Segment quarter 93 0 32 19903 :=
  Segment.checked 0 32 19903 [
    ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,398⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,388⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,384⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,381⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,377⟩]⟩, ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,374⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,335⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,322⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,317⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,313⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,308⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,303⟩]⟩, ⟨284, [⟨0,294⟩, ⟨294,298⟩]⟩,
    ⟨282, [⟨0,293⟩]⟩, ⟨280, [⟨0,287⟩]⟩,
    ⟨277, [⟨0,282⟩]⟩, ⟨275, [⟨0,277⟩]⟩,
    ⟨272, [⟨0,271⟩]⟩,
    ⟨269, [⟨0,267⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_032 : Segment quarter 93 32 64 15756 :=
  Segment.checked 32 64 15756 [
    ⟨266, [⟨0,262⟩]⟩, ⟨263, [⟨0,257⟩]⟩,
    ⟨259, [⟨0,253⟩]⟩, ⟨255, [⟨0,249⟩]⟩,
    ⟨251, [⟨0,244⟩]⟩, ⟨247, [⟨0,240⟩, ⟨279,310⟩]⟩,
    ⟨243, [⟨0,236⟩, ⟨272,318⟩]⟩, ⟨239, [⟨0,231⟩, ⟨265,324⟩]⟩,
    ⟨234, [⟨0,227⟩, ⟨259,330⟩]⟩, ⟨229, [⟨0,223⟩, ⟨254,335⟩]⟩,
    ⟨224, [⟨0,218⟩, ⟨248,339⟩]⟩, ⟨219, [⟨0,214⟩, ⟨243,344⟩]⟩,
    ⟨213, [⟨0,209⟩, ⟨238,348⟩]⟩, ⟨208, [⟨0,204⟩, ⟨233,352⟩]⟩,
    ⟨202, [⟨0,199⟩, ⟨228,355⟩]⟩, ⟨196, [⟨0,194⟩, ⟨223,359⟩]⟩,
    ⟨189, [⟨0,189⟩, ⟨218,362⟩]⟩, ⟨183, [⟨0,183⟩, ⟨213,366⟩]⟩,
    ⟨176, [⟨0,178⟩, ⟨208,369⟩]⟩, ⟨169, [⟨0,172⟩, ⟨203,372⟩]⟩,
    ⟨161, [⟨0,165⟩, ⟨198,375⟩]⟩, ⟨154, [⟨0,159⟩, ⟨193,378⟩]⟩,
    ⟨146, [⟨0,152⟩, ⟨188,380⟩]⟩, ⟨137, [⟨0,144⟩, ⟨183,383⟩]⟩,
    ⟨129, [⟨0,136⟩, ⟨178,386⟩]⟩, ⟨119, [⟨0,127⟩, ⟨173,388⟩]⟩,
    ⟨109, [⟨0,117⟩, ⟨169,391⟩]⟩, ⟨99, [⟨0,107⟩, ⟨164,393⟩]⟩,
    ⟨87, [⟨0,95⟩, ⟨159,395⟩]⟩, ⟨74, [⟨0,81⟩, ⟨155,397⟩]⟩,
    ⟨59, [⟨0,64⟩, ⟨150,399⟩]⟩,
    ⟨38, [⟨0,41⟩, ⟨146,401⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_064 : Segment quarter 93 64 96 10825 :=
  Segment.checked 64 96 10825 [
    ⟨0, [⟨141,403⟩]⟩, ⟨0, [⟨137,405⟩]⟩,
    ⟨0, [⟨132,407⟩]⟩, ⟨0, [⟨128,408⟩]⟩,
    ⟨0, [⟨124,410⟩]⟩, ⟨0, [⟨119,411⟩]⟩,
    ⟨0, [⟨115,413⟩]⟩, ⟨0, [⟨111,414⟩]⟩,
    ⟨0, [⟨107,415⟩]⟩, ⟨0, [⟨103,416⟩]⟩,
    ⟨0, [⟨99,417⟩]⟩, ⟨0, [⟨95,418⟩]⟩,
    ⟨0, [⟨91,419⟩]⟩, ⟨0, [⟨87,420⟩]⟩,
    ⟨0, [⟨83,421⟩]⟩, ⟨0, [⟨79,421⟩]⟩,
    ⟨0, [⟨75,422⟩]⟩, ⟨0, [⟨72,422⟩]⟩,
    ⟨0, [⟨68,423⟩]⟩, ⟨0, [⟨64,423⟩]⟩,
    ⟨0, [⟨61,423⟩]⟩, ⟨0, [⟨57,423⟩]⟩,
    ⟨0, [⟨54,423⟩]⟩, ⟨0, [⟨51,423⟩]⟩,
    ⟨0, [⟨47,423⟩]⟩, ⟨0, [⟨44,423⟩]⟩,
    ⟨0, [⟨41,422⟩]⟩, ⟨0, [⟨38,422⟩]⟩,
    ⟨0, [⟨35,421⟩]⟩, ⟨0, [⟨32,421⟩]⟩,
    ⟨0, [⟨29,420⟩]⟩,
    ⟨0, [⟨27,419⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_096 : Segment quarter 93 96 128 14389 :=
  Segment.checked 96 128 14389 [
    ⟨0, [⟨24,418⟩]⟩, ⟨0, [⟨22,417⟩]⟩,
    ⟨0, [⟨19,416⟩]⟩, ⟨0, [⟨17,415⟩]⟩,
    ⟨0, [⟨15,414⟩]⟩, ⟨0, [⟨14,413⟩]⟩,
    ⟨0, [⟨12,411⟩]⟩, ⟨0, [⟨11,410⟩]⟩,
    ⟨0, [⟨10,408⟩]⟩, ⟨0, [⟨9,407⟩]⟩,
    ⟨0, [⟨8,405⟩]⟩, ⟨0, [⟨8,403⟩]⟩,
    ⟨0, [⟨8,401⟩]⟩, ⟨22, [⟨8,399⟩]⟩,
    ⟨45, [⟨8,397⟩]⟩, ⟨60, [⟨8,395⟩]⟩,
    ⟨72, [⟨7,392⟩]⟩, ⟨82, [⟨6,390⟩]⟩,
    ⟨92, [⟨5,387⟩]⟩, ⟨100, [⟨0,385⟩]⟩,
    ⟨108, [⟨0,382⟩]⟩, ⟨115, [⟨0,379⟩]⟩,
    ⟨121, [⟨0,376⟩]⟩, ⟨128, [⟨0,373⟩]⟩,
    ⟨133, [⟨0,370⟩]⟩, ⟨139, [⟨0,367⟩]⟩,
    ⟨144, [⟨0,364⟩]⟩, ⟨149, [⟨0,361⟩]⟩,
    ⟨153, [⟨0,357⟩]⟩, ⟨157, [⟨0,354⟩]⟩,
    ⟨161, [⟨0,350⟩]⟩,
    ⟨165, [⟨0,346⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_128 : Segment quarter 93 128 160 13857 :=
  Segment.checked 128 160 13857 [
    ⟨168, [⟨0,342⟩]⟩, ⟨171, [⟨0,338⟩]⟩,
    ⟨174, [⟨0,334⟩]⟩, ⟨177, [⟨0,330⟩]⟩,
    ⟨179, [⟨0,326⟩]⟩, ⟨181, [⟨0,321⟩]⟩,
    ⟨183, [⟨0,317⟩]⟩, ⟨185, [⟨0,312⟩]⟩,
    ⟨186, [⟨0,308⟩]⟩, ⟨187, [⟨0,303⟩]⟩,
    ⟨188, [⟨0,298⟩]⟩, ⟨188, [⟨0,293⟩]⟩,
    ⟨188, [⟨0,288⟩]⟩, ⟨188, [⟨0,282⟩]⟩,
    ⟨187, [⟨0,277⟩]⟩, ⟨187, [⟨0,271⟩]⟩,
    ⟨185, [⟨0,265⟩]⟩, ⟨184, [⟨0,259⟩]⟩,
    ⟨182, [⟨0,253⟩]⟩, ⟨180, [⟨0,247⟩]⟩,
    ⟨177, [⟨0,240⟩]⟩, ⟨175, [⟨0,234⟩]⟩,
    ⟨172, [⟨0,227⟩]⟩, ⟨168, [⟨0,220⟩]⟩,
    ⟨164, [⟨0,212⟩]⟩, ⟨160, [⟨0,205⟩]⟩,
    ⟨155, [⟨0,197⟩]⟩, ⟨150, [⟨0,188⟩]⟩,
    ⟨145, [⟨0,180⟩]⟩, ⟨139, [⟨0,170⟩]⟩,
    ⟨132, [⟨0,161⟩]⟩,
    ⟨124, [⟨0,150⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_160 : Segment quarter 93 160 192 1189 :=
  Segment.checked 160 192 1189 [
    ⟨116, [⟨0,139⟩]⟩, ⟨107, [⟨0,127⟩]⟩,
    ⟨97, [⟨0,114⟩]⟩, ⟨85, [⟨0,99⟩]⟩,
    ⟨71, [⟨0,82⟩]⟩, ⟨52, [⟨0,60⟩]⟩,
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
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_192 : Segment quarter 93 192 224 0 :=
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
theorem segment093_224 : Segment quarter 93 224 256 0 :=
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
theorem segment093_256 : Segment quarter 93 256 288 595 :=
  Segment.checked 256 288 595 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨19, []⟩,
    ⟨26, []⟩, ⟨29, []⟩,
    ⟨30, []⟩, ⟨28, []⟩,
    ⟨23, []⟩, ⟨15, [⟨34,54⟩]⟩,
    ⟨0, [⟨31,61⟩]⟩, ⟨0, [⟨29,66⟩]⟩,
    ⟨0, [⟨27,69⟩]⟩, ⟨0, [⟨27,72⟩]⟩,
    ⟨0, [⟨27,74⟩]⟩, ⟨0, [⟨28,76⟩]⟩,
    ⟨0, [⟨30,77⟩]⟩, ⟨0, [⟨34,77⟩]⟩,
    ⟨0, [⟨38,76⟩]⟩,
    ⟨0, [⟨45,73⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_288 : Segment quarter 93 288 320 4 :=
  Segment.checked 288 320 4 [
    ⟨0, [⟨59,63⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment093_320 : Segment quarter 93 320 352 0 :=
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
theorem segment093_352 : Segment quarter 93 352 384 2700 :=
  Segment.checked 352 384 2700 [
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨96, [⟨0,112⟩]⟩, ⟨109, [⟨0,126⟩]⟩,
    ⟨120, [⟨0,140⟩]⟩, ⟨130, [⟨0,152⟩]⟩,
    ⟨139, [⟨0,163⟩]⟩, ⟨147, [⟨0,174⟩]⟩,
    ⟨155, [⟨0,184⟩]⟩,
    ⟨162, [⟨0,193⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_384 : Segment quarter 93 384 416 16622 :=
  Segment.checked 384 416 16622 [
    ⟨168, [⟨0,202⟩]⟩, ⟨174, [⟨0,211⟩]⟩,
    ⟨180, [⟨0,219⟩]⟩, ⟨186, [⟨0,227⟩]⟩,
    ⟨191, [⟨0,235⟩]⟩, ⟨195, [⟨0,242⟩]⟩,
    ⟨200, [⟨0,249⟩]⟩, ⟨204, [⟨0,256⟩]⟩,
    ⟨208, [⟨0,263⟩]⟩, ⟨211, [⟨0,270⟩]⟩,
    ⟨214, [⟨0,276⟩]⟩, ⟨217, [⟨0,283⟩]⟩,
    ⟨220, [⟨0,289⟩]⟩, ⟨222, [⟨0,295⟩]⟩,
    ⟨224, [⟨0,301⟩]⟩, ⟨226, [⟨0,307⟩]⟩,
    ⟨228, [⟨0,312⟩]⟩, ⟨229, [⟨0,318⟩]⟩,
    ⟨230, [⟨0,323⟩]⟩, ⟨231, [⟨0,329⟩]⟩,
    ⟨231, [⟨0,334⟩]⟩, ⟨232, [⟨0,339⟩]⟩,
    ⟨232, [⟨0,344⟩]⟩, ⟨231, [⟨0,349⟩]⟩,
    ⟨231, [⟨0,353⟩]⟩, ⟨230, [⟨0,358⟩]⟩,
    ⟨229, [⟨0,363⟩]⟩, ⟨228, [⟨0,367⟩]⟩,
    ⟨226, [⟨0,371⟩]⟩, ⟨225, [⟨0,376⟩]⟩,
    ⟨223, [⟨0,380⟩]⟩,
    ⟨221, [⟨0,384⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_416 : Segment quarter 93 416 448 18689 :=
  Segment.checked 416 448 18689 [
    ⟨219, [⟨0,388⟩]⟩, ⟨216, [⟨0,392⟩]⟩,
    ⟨214, [⟨0,396⟩]⟩, ⟨211, [⟨0,400⟩]⟩,
    ⟨208, [⟨0,403⟩]⟩, ⟨205, [⟨0,407⟩]⟩,
    ⟨201, [⟨0,410⟩]⟩, ⟨198, [⟨0,414⟩]⟩,
    ⟨194, [⟨0,417⟩]⟩, ⟨190, [⟨0,420⟩]⟩,
    ⟨186, [⟨0,423⟩]⟩, ⟨181, [⟨0,427⟩]⟩,
    ⟨177, [⟨0,430⟩]⟩, ⟨172, [⟨0,432⟩]⟩,
    ⟨167, [⟨0,435⟩]⟩, ⟨162, [⟨0,438⟩]⟩,
    ⟨157, [⟨0,441⟩]⟩, ⟨151, [⟨0,443⟩]⟩,
    ⟨145, [⟨0,446⟩]⟩, ⟨139, [⟨0,448⟩]⟩,
    ⟨133, [⟨0,451⟩]⟩, ⟨127, [⟨0,453⟩]⟩,
    ⟨120, [⟨0,455⟩]⟩, ⟨113, [⟨0,457⟩]⟩,
    ⟨106, [⟨0,459⟩]⟩, ⟨99, [⟨0,461⟩]⟩,
    ⟨91, [⟨3,463⟩]⟩, ⟨82, [⟨7,465⟩]⟩,
    ⟨73, [⟨9,466⟩]⟩, ⟨63, [⟨10,468⟩]⟩,
    ⟨52, [⟨10,470⟩]⟩,
    ⟨38, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_448 : Segment quarter 93 448 480 14385 :=
  Segment.checked 448 480 14385 [
    ⟨18, [⟨11,472⟩]⟩, ⟨0, [⟨11,474⟩]⟩,
    ⟨0, [⟨11,475⟩]⟩, ⟨0, [⟨12,476⟩]⟩,
    ⟨0, [⟨12,477⟩]⟩, ⟨0, [⟨13,478⟩]⟩,
    ⟨0, [⟨14,479⟩]⟩, ⟨0, [⟨16,479⟩]⟩,
    ⟨0, [⟨18,480⟩]⟩, ⟨0, [⟨20,481⟩]⟩,
    ⟨0, [⟨22,481⟩]⟩, ⟨0, [⟨24,482⟩]⟩,
    ⟨0, [⟨27,482⟩]⟩, ⟨0, [⟨30,482⟩]⟩,
    ⟨0, [⟨33,483⟩]⟩, ⟨0, [⟨36,483⟩]⟩,
    ⟨0, [⟨39,483⟩]⟩, ⟨0, [⟨42,483⟩]⟩,
    ⟨0, [⟨46,482⟩]⟩, ⟨0, [⟨49,482⟩]⟩,
    ⟨0, [⟨53,482⟩]⟩, ⟨0, [⟨57,481⟩]⟩,
    ⟨0, [⟨61,481⟩]⟩, ⟨0, [⟨65,480⟩]⟩,
    ⟨0, [⟨70,480⟩]⟩, ⟨0, [⟨74,479⟩]⟩,
    ⟨0, [⟨79,478⟩]⟩, ⟨14, [⟨84,477⟩]⟩,
    ⟨38, [⟨0,31⟩, ⟨89,477⟩]⟩, ⟨52, [⟨0,48⟩, ⟨94,476⟩]⟩,
    ⟨64, [⟨0,60⟩, ⟨100,474⟩]⟩,
    ⟨75, [⟨0,70⟩, ⟨105,473⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment093_480 : Segment quarter 93 480 512 19929 :=
  Segment.checked 480 512 19929 [
    ⟨85, [⟨0,78⟩, ⟨111,472⟩]⟩, ⟨94, [⟨0,85⟩, ⟨116,471⟩]⟩,
    ⟨102, [⟨0,91⟩, ⟨122,469⟩]⟩, ⟨111, [⟨0,98⟩, ⟨127,468⟩]⟩,
    ⟨119, [⟨0,104⟩, ⟨131,466⟩]⟩, ⟨126, [⟨0,110⟩, ⟨135,465⟩]⟩,
    ⟨134, [⟨0,116⟩, ⟨139,463⟩]⟩, ⟨141, [⟨0,122⟩, ⟨141,461⟩]⟩,
    ⟨148, [⟨0,129⟩, ⟨141,144⟩, ⟨144,460⟩]⟩, ⟨155, [⟨0,138⟩, ⟨138,144⟩, ⟨144,168⟩, ⟨168,458⟩]⟩,
    ⟨162, [⟨0,144⟩, ⟨144,168⟩, ⟨168,456⟩]⟩, ⟨168, [⟨0,144⟩, ⟨144,168⟩, ⟨168,454⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,168⟩, ⟨168,452⟩]⟩, ⟨181, [⟨0,144⟩, ⟨144,168⟩, ⟨168,450⟩]⟩,
    ⟨187, [⟨0,144⟩, ⟨144,168⟩, ⟨168,448⟩]⟩, ⟨193, [⟨0,168⟩, ⟨168,192⟩, ⟨192,445⟩]⟩,
    ⟨198, [⟨0,144⟩, ⟨144,192⟩, ⟨192,443⟩]⟩, ⟨204, [⟨0,144⟩, ⟨144,192⟩, ⟨192,441⟩]⟩,
    ⟨209, [⟨0,144⟩, ⟨144,192⟩, ⟨192,438⟩]⟩, ⟨215, [⟨0,96⟩, ⟨96,192⟩, ⟨192,436⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,288⟩, ⟨288,428⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,288⟩, ⟨288,416⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,288⟩, ⟨288,413⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,288⟩, ⟨288,410⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,288⟩, ⟨288,407⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,404⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,401⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row093 : Segment quarter 93 0 512 148843 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment093_000 segment093_032) (Segment.join segment093_064 segment093_096)) (Segment.join (Segment.join segment093_128 segment093_160) (Segment.join segment093_192 segment093_224))) (Segment.join (Segment.join (Segment.join segment093_256 segment093_288) (Segment.join segment093_320 segment093_352)) (Segment.join (Segment.join segment093_384 segment093_416) (Segment.join segment093_448 segment093_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_000 : Segment quarter 94 0 32 19811 :=
  Segment.checked 0 32 19811 [
    ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,395⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,389⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,385⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,382⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,378⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,375⟩]⟩, ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,371⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,332⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,328⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,310⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,305⟩]⟩,
    ⟨285, [⟨0,294⟩, ⟨294,299⟩]⟩, ⟨283, [⟨0,294⟩]⟩,
    ⟨281, [⟨0,289⟩]⟩, ⟨279, [⟨0,283⟩]⟩,
    ⟨276, [⟨0,278⟩]⟩, ⟨274, [⟨0,273⟩]⟩,
    ⟨271, [⟨0,268⟩]⟩,
    ⟨268, [⟨0,263⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_032 : Segment quarter 94 32 64 15741 :=
  Segment.checked 32 64 15741 [
    ⟨265, [⟨0,258⟩]⟩, ⟨261, [⟨0,254⟩]⟩,
    ⟨257, [⟨0,250⟩]⟩, ⟨254, [⟨0,246⟩]⟩,
    ⟨250, [⟨0,242⟩, ⟨281,310⟩]⟩, ⟨246, [⟨0,237⟩, ⟨273,318⟩]⟩,
    ⟨241, [⟨0,233⟩, ⟨266,324⟩]⟩, ⟨237, [⟨0,229⟩, ⟨261,330⟩]⟩,
    ⟨232, [⟨0,224⟩, ⟨255,335⟩]⟩, ⟨227, [⟨0,220⟩, ⟨250,339⟩]⟩,
    ⟨222, [⟨0,215⟩, ⟨245,344⟩]⟩, ⟨216, [⟨0,211⟩, ⟨240,348⟩]⟩,
    ⟨211, [⟨0,206⟩, ⟨235,352⟩]⟩, ⟨205, [⟨0,201⟩, ⟨230,355⟩]⟩,
    ⟨199, [⟨0,196⟩, ⟨225,359⟩]⟩, ⟨193, [⟨0,191⟩, ⟨220,362⟩]⟩,
    ⟨186, [⟨0,186⟩, ⟨215,366⟩]⟩, ⟨180, [⟨0,180⟩, ⟨210,369⟩]⟩,
    ⟨173, [⟨0,175⟩, ⟨205,372⟩]⟩, ⟨166, [⟨0,169⟩, ⟨200,375⟩]⟩,
    ⟨158, [⟨0,162⟩, ⟨195,378⟩]⟩, ⟨150, [⟨0,155⟩, ⟨190,381⟩]⟩,
    ⟨142, [⟨0,148⟩, ⟨185,383⟩]⟩, ⟨134, [⟨0,140⟩, ⟨180,386⟩]⟩,
    ⟨125, [⟨0,132⟩, ⟨175,388⟩]⟩, ⟨115, [⟨0,123⟩, ⟨170,391⟩]⟩,
    ⟨105, [⟨0,113⟩, ⟨166,393⟩]⟩, ⟨94, [⟨0,102⟩, ⟨161,395⟩]⟩,
    ⟨82, [⟨0,89⟩, ⟨156,398⟩]⟩, ⟨68, [⟨0,75⟩, ⟨152,400⟩]⟩,
    ⟨51, [⟨0,56⟩, ⟨147,402⟩]⟩,
    ⟨27, [⟨0,26⟩, ⟨143,403⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_064 : Segment quarter 94 64 96 10953 :=
  Segment.checked 64 96 10953 [
    ⟨0, [⟨138,405⟩]⟩, ⟨0, [⟨134,407⟩]⟩,
    ⟨0, [⟨129,409⟩]⟩, ⟨0, [⟨125,410⟩]⟩,
    ⟨0, [⟨121,412⟩]⟩, ⟨0, [⟨117,413⟩]⟩,
    ⟨0, [⟨112,415⟩]⟩, ⟨0, [⟨108,416⟩]⟩,
    ⟨0, [⟨104,417⟩]⟩, ⟨0, [⟨100,418⟩]⟩,
    ⟨0, [⟨96,419⟩]⟩, ⟨0, [⟨92,420⟩]⟩,
    ⟨0, [⟨88,421⟩]⟩, ⟨0, [⟨84,421⟩]⟩,
    ⟨0, [⟨80,422⟩]⟩, ⟨0, [⟨77,423⟩]⟩,
    ⟨0, [⟨73,423⟩]⟩, ⟨0, [⟨69,424⟩]⟩,
    ⟨0, [⟨66,424⟩]⟩, ⟨0, [⟨62,424⟩]⟩,
    ⟨0, [⟨58,424⟩]⟩, ⟨0, [⟨55,425⟩]⟩,
    ⟨0, [⟨52,424⟩]⟩, ⟨0, [⟨48,424⟩]⟩,
    ⟨0, [⟨45,424⟩]⟩, ⟨0, [⟨42,424⟩]⟩,
    ⟨0, [⟨39,423⟩]⟩, ⟨0, [⟨36,423⟩]⟩,
    ⟨0, [⟨33,422⟩]⟩, ⟨0, [⟨30,422⟩]⟩,
    ⟨0, [⟨28,421⟩]⟩,
    ⟨0, [⟨25,420⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_096 : Segment quarter 94 96 128 14503 :=
  Segment.checked 96 128 14503 [
    ⟨0, [⟨23,419⟩]⟩, ⟨0, [⟨20,418⟩]⟩,
    ⟨0, [⟨18,417⟩]⟩, ⟨0, [⟨16,416⟩]⟩,
    ⟨0, [⟨14,414⟩]⟩, ⟨0, [⟨13,413⟩]⟩,
    ⟨0, [⟨11,412⟩]⟩, ⟨0, [⟨10,410⟩]⟩,
    ⟨0, [⟨9,408⟩]⟩, ⟨0, [⟨8,407⟩]⟩,
    ⟨0, [⟨8,405⟩]⟩, ⟨0, [⟨8,403⟩]⟩,
    ⟨0, [⟨8,401⟩]⟩, ⟨39, [⟨8,399⟩]⟩,
    ⟨55, [⟨8,397⟩]⟩, ⟨68, [⟨7,394⟩]⟩,
    ⟨79, [⟨7,392⟩]⟩, ⟨89, [⟨5,390⟩]⟩,
    ⟨97, [⟨1,387⟩]⟩, ⟨105, [⟨0,384⟩]⟩,
    ⟨113, [⟨0,382⟩]⟩, ⟨119, [⟨0,379⟩]⟩,
    ⟨126, [⟨0,376⟩]⟩, ⟨132, [⟨0,373⟩]⟩,
    ⟨137, [⟨0,370⟩]⟩, ⟨142, [⟨0,366⟩]⟩,
    ⟨147, [⟨0,363⟩]⟩, ⟨152, [⟨0,360⟩]⟩,
    ⟨156, [⟨0,356⟩]⟩, ⟨160, [⟨0,353⟩]⟩,
    ⟨164, [⟨0,349⟩]⟩,
    ⟨167, [⟨0,345⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_128 : Segment quarter 94 128 160 13790 :=
  Segment.checked 128 160 13790 [
    ⟨171, [⟨0,341⟩]⟩, ⟨174, [⟨0,337⟩]⟩,
    ⟨176, [⟨0,333⟩]⟩, ⟨179, [⟨0,329⟩]⟩,
    ⟨181, [⟨0,325⟩]⟩, ⟨183, [⟨0,320⟩]⟩,
    ⟨184, [⟨0,316⟩]⟩, ⟨186, [⟨0,311⟩]⟩,
    ⟨187, [⟨0,306⟩]⟩, ⟨188, [⟨0,301⟩]⟩,
    ⟨189, [⟨0,296⟩]⟩, ⟨189, [⟨0,291⟩]⟩,
    ⟨189, [⟨0,286⟩]⟩, ⟨188, [⟨0,280⟩]⟩,
    ⟨188, [⟨0,275⟩]⟩, ⟨187, [⟨0,269⟩]⟩,
    ⟨185, [⟨0,263⟩]⟩, ⟨184, [⟨0,257⟩]⟩,
    ⟨182, [⟨0,251⟩]⟩, ⟨179, [⟨0,245⟩]⟩,
    ⟨177, [⟨0,238⟩]⟩, ⟨174, [⟨0,231⟩]⟩,
    ⟨171, [⟨0,224⟩]⟩, ⟨167, [⟨0,217⟩]⟩,
    ⟨163, [⟨0,209⟩]⟩, ⟨159, [⟨0,202⟩]⟩,
    ⟨154, [⟨0,194⟩]⟩, ⟨148, [⟨0,185⟩]⟩,
    ⟨143, [⟨0,176⟩]⟩, ⟨136, [⟨0,167⟩]⟩,
    ⟨129, [⟨0,157⟩]⟩,
    ⟨122, [⟨0,146⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_160 : Segment quarter 94 160 192 1077 :=
  Segment.checked 160 192 1077 [
    ⟨113, [⟨0,135⟩]⟩, ⟨103, [⟨0,123⟩]⟩,
    ⟨92, [⟨0,109⟩]⟩, ⟨80, [⟨0,93⟩]⟩,
    ⟨64, [⟨0,74⟩]⟩, ⟨43, [⟨0,48⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment094_192 : Segment quarter 94 192 224 0 :=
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
theorem segment094_224 : Segment quarter 94 224 256 0 :=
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
theorem segment094_256 : Segment quarter 94 256 288 520 :=
  Segment.checked 256 288 520 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨11, []⟩, ⟨22, []⟩,
    ⟨27, []⟩, ⟨29, []⟩,
    ⟨28, []⟩, ⟨25, []⟩,
    ⟨18, []⟩, ⟨0, [⟨34,55⟩]⟩,
    ⟨0, [⟨31,61⟩]⟩, ⟨0, [⟨29,65⟩]⟩,
    ⟨0, [⟨28,68⟩]⟩, ⟨0, [⟨27,71⟩]⟩,
    ⟨0, [⟨29,73⟩]⟩, ⟨0, [⟨30,74⟩]⟩,
    ⟨0, [⟨34,75⟩]⟩, ⟨0, [⟨38,73⟩]⟩,
    ⟨0, [⟨45,70⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_288 : Segment quarter 94 288 320 0 :=
  Segment.checked 288 320 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment094_320 : Segment quarter 94 320 352 0 :=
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
theorem segment094_352 : Segment quarter 94 352 384 2818 :=
  Segment.checked 352 384 2818 [
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨101, [⟨0,118⟩]⟩, ⟨113, [⟨0,132⟩]⟩,
    ⟨124, [⟨0,145⟩]⟩, ⟨133, [⟨0,156⟩]⟩,
    ⟨142, [⟨0,167⟩]⟩, ⟨150, [⟨0,178⟩]⟩,
    ⟨157, [⟨0,187⟩]⟩,
    ⟨164, [⟨0,197⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_384 : Segment quarter 94 384 416 16698 :=
  Segment.checked 384 416 16698 [
    ⟨171, [⟨0,206⟩]⟩, ⟨177, [⟨0,214⟩]⟩,
    ⟨182, [⟨0,222⟩]⟩, ⟨187, [⟨0,230⟩]⟩,
    ⟨192, [⟨0,238⟩]⟩, ⟨197, [⟨0,245⟩]⟩,
    ⟨201, [⟨0,252⟩]⟩, ⟨205, [⟨0,259⟩]⟩,
    ⟨209, [⟨0,266⟩]⟩, ⟨212, [⟨0,272⟩]⟩,
    ⟨215, [⟨0,279⟩]⟩, ⟨218, [⟨0,285⟩]⟩,
    ⟨220, [⟨0,291⟩]⟩, ⟨223, [⟨0,297⟩]⟩,
    ⟨225, [⟨0,303⟩]⟩, ⟨226, [⟨0,309⟩]⟩,
    ⟨228, [⟨0,314⟩]⟩, ⟨229, [⟨0,320⟩]⟩,
    ⟨230, [⟨0,325⟩]⟩, ⟨231, [⟨0,330⟩]⟩,
    ⟨231, [⟨0,336⟩]⟩, ⟨231, [⟨0,341⟩]⟩,
    ⟨231, [⟨0,346⟩]⟩, ⟨231, [⟨0,350⟩]⟩,
    ⟨230, [⟨0,355⟩]⟩, ⟨229, [⟨0,360⟩]⟩,
    ⟨228, [⟨0,364⟩]⟩, ⟨227, [⟨0,369⟩]⟩,
    ⟨225, [⟨0,373⟩]⟩, ⟨223, [⟨0,377⟩]⟩,
    ⟨221, [⟨0,381⟩]⟩,
    ⟨219, [⟨0,385⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_416 : Segment quarter 94 416 448 18579 :=
  Segment.checked 416 448 18579 [
    ⟨217, [⟨0,389⟩]⟩, ⟨214, [⟨0,393⟩]⟩,
    ⟨212, [⟨0,397⟩]⟩, ⟨209, [⟨0,401⟩]⟩,
    ⟨206, [⟨0,404⟩]⟩, ⟨202, [⟨0,408⟩]⟩,
    ⟨199, [⟨0,411⟩]⟩, ⟨195, [⟨0,415⟩]⟩,
    ⟨191, [⟨0,418⟩]⟩, ⟨187, [⟨0,421⟩]⟩,
    ⟨183, [⟨0,424⟩]⟩, ⟨178, [⟨0,428⟩]⟩,
    ⟨174, [⟨0,430⟩]⟩, ⟨169, [⟨0,433⟩]⟩,
    ⟨164, [⟨0,436⟩]⟩, ⟨159, [⟨0,439⟩]⟩,
    ⟨153, [⟨0,441⟩]⟩, ⟨148, [⟨0,444⟩]⟩,
    ⟨142, [⟨0,446⟩]⟩, ⟨136, [⟨0,449⟩]⟩,
    ⟨129, [⟨0,451⟩]⟩, ⟨123, [⟨0,453⟩]⟩,
    ⟨116, [⟨0,456⟩]⟩, ⟨109, [⟨0,458⟩]⟩,
    ⟨101, [⟨0,460⟩]⟩, ⟨94, [⟨0,461⟩]⟩,
    ⟨85, [⟨6,463⟩]⟩, ⟨76, [⟨8,465⟩]⟩,
    ⟨67, [⟨10,467⟩]⟩, ⟨56, [⟨10,468⟩]⟩,
    ⟨44, [⟨11,470⟩]⟩,
    ⟨27, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_448 : Segment quarter 94 448 480 14360 :=
  Segment.checked 448 480 14360 [
    ⟨0, [⟨11,472⟩]⟩, ⟨0, [⟨11,474⟩]⟩,
    ⟨0, [⟨11,475⟩]⟩, ⟨0, [⟨12,476⟩]⟩,
    ⟨0, [⟨13,477⟩]⟩, ⟨0, [⟨14,478⟩]⟩,
    ⟨0, [⟨15,478⟩]⟩, ⟨0, [⟨17,479⟩]⟩,
    ⟨0, [⟨19,480⟩]⟩, ⟨0, [⟨21,480⟩]⟩,
    ⟨0, [⟨23,481⟩]⟩, ⟨0, [⟨26,481⟩]⟩,
    ⟨0, [⟨29,482⟩]⟩, ⟨0, [⟨31,482⟩]⟩,
    ⟨0, [⟨34,482⟩]⟩, ⟨0, [⟨38,482⟩]⟩,
    ⟨0, [⟨41,482⟩]⟩, ⟨0, [⟨44,482⟩]⟩,
    ⟨0, [⟨48,482⟩]⟩, ⟨0, [⟨52,481⟩]⟩,
    ⟨0, [⟨55,481⟩]⟩, ⟨0, [⟨59,481⟩]⟩,
    ⟨0, [⟨63,480⟩]⟩, ⟨0, [⟨68,479⟩]⟩,
    ⟨0, [⟨72,479⟩]⟩, ⟨0, [⟨77,478⟩]⟩,
    ⟨0, [⟨81,477⟩]⟩, ⟨26, [⟨0,13⟩, ⟨86,476⟩]⟩,
    ⟨44, [⟨0,39⟩, ⟨92,475⟩]⟩, ⟨57, [⟨0,54⟩, ⟨97,474⟩]⟩,
    ⟨69, [⟨0,65⟩, ⟨103,473⟩]⟩,
    ⟨79, [⟨0,74⟩, ⟨108,472⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment094_480 : Segment quarter 94 480 512 19964 :=
  Segment.checked 480 512 19964 [
    ⟨89, [⟨0,81⟩, ⟨114,471⟩]⟩, ⟨98, [⟨0,88⟩, ⟨119,469⟩]⟩,
    ⟨106, [⟨0,95⟩, ⟨124,468⟩]⟩, ⟨114, [⟨0,101⟩, ⟨129,467⟩]⟩,
    ⟨122, [⟨0,107⟩, ⟨134,465⟩]⟩, ⟨130, [⟨0,113⟩, ⟨138,463⟩]⟩,
    ⟨137, [⟨0,119⟩, ⟨141,462⟩]⟩, ⟨144, [⟨0,125⟩, ⟨143,460⟩]⟩,
    ⟨151, [⟨0,132⟩, ⟨143,144⟩, ⟨144,458⟩]⟩, ⟨158, [⟨0,138⟩, ⟨138,144⟩, ⟨144,156⟩, ⟨156,456⟩]⟩,
    ⟨165, [⟨0,144⟩, ⟨144,156⟩, ⟨156,454⟩]⟩, ⟨171, [⟨0,144⟩, ⟨144,168⟩, ⟨168,452⟩]⟩,
    ⟨178, [⟨0,144⟩, ⟨144,168⟩, ⟨168,450⟩]⟩, ⟨184, [⟨0,144⟩, ⟨144,168⟩, ⟨168,448⟩]⟩,
    ⟨190, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,446⟩]⟩, ⟨196, [⟨0,144⟩, ⟨144,192⟩, ⟨192,443⟩]⟩,
    ⟨201, [⟨0,144⟩, ⟨144,192⟩, ⟨192,441⟩]⟩, ⟨207, [⟨0,144⟩, ⟨144,192⟩, ⟨192,439⟩]⟩,
    ⟨212, [⟨0,144⟩, ⟨144,192⟩, ⟨192,436⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,384⟩, ⟨384,428⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,288⟩, ⟨288,417⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,288⟩, ⟨288,414⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,288⟩, ⟨288,411⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,288⟩, ⟨288,408⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,288⟩, ⟨288,405⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,288⟩, ⟨288,402⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,399⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row094 : Segment quarter 94 0 512 148814 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment094_000 segment094_032) (Segment.join segment094_064 segment094_096)) (Segment.join (Segment.join segment094_128 segment094_160) (Segment.join segment094_192 segment094_224))) (Segment.join (Segment.join (Segment.join segment094_256 segment094_288) (Segment.join segment094_320 segment094_352)) (Segment.join (Segment.join segment094_384 segment094_416) (Segment.join segment094_448 segment094_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_000 : Segment quarter 95 0 32 19708 :=
  Segment.checked 0 32 19708 [
    ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,393⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,390⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,288⟩, ⟨288,386⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,383⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,379⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,376⟩]⟩,
    ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,372⟩]⟩, ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,368⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,329⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,311⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,306⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,301⟩]⟩,
    ⟨284, [⟨0,294⟩, ⟨294,296⟩]⟩, ⟨282, [⟨0,290⟩]⟩,
    ⟨280, [⟨0,284⟩]⟩, ⟨278, [⟨0,279⟩]⟩,
    ⟨275, [⟨0,273⟩]⟩, ⟨272, [⟨0,269⟩]⟩,
    ⟨269, [⟨0,264⟩]⟩,
    ⟨266, [⟨0,260⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_032 : Segment quarter 95 32 64 15700 :=
  Segment.checked 32 64 15700 [
    ⟨263, [⟨0,255⟩]⟩, ⟨260, [⟨0,251⟩]⟩,
    ⟨256, [⟨0,247⟩]⟩, ⟨252, [⟨0,243⟩, ⟨282,310⟩]⟩,
    ⟨248, [⟨0,239⟩, ⟨274,318⟩]⟩, ⟨244, [⟨0,234⟩, ⟨268,324⟩]⟩,
    ⟨239, [⟨0,230⟩, ⟨262,330⟩]⟩, ⟨234, [⟨0,226⟩, ⟨257,335⟩]⟩,
    ⟨230, [⟨0,222⟩, ⟨252,339⟩]⟩, ⟨225, [⟨0,217⟩, ⟨247,344⟩]⟩,
    ⟨219, [⟨0,213⟩, ⟨242,348⟩]⟩, ⟨214, [⟨0,208⟩, ⟨237,352⟩]⟩,
    ⟨208, [⟨0,203⟩, ⟨232,355⟩]⟩, ⟨202, [⟨0,198⟩, ⟨227,359⟩]⟩,
    ⟨196, [⟨0,193⟩, ⟨222,363⟩]⟩, ⟨190, [⟨0,188⟩, ⟨217,366⟩]⟩,
    ⟨183, [⟨0,183⟩, ⟨212,369⟩]⟩, ⟨177, [⟨0,177⟩, ⟨207,372⟩]⟩,
    ⟨170, [⟨0,172⟩, ⟨202,375⟩]⟩, ⟨162, [⟨0,165⟩, ⟨197,378⟩]⟩,
    ⟨155, [⟨0,159⟩, ⟨192,381⟩]⟩, ⟨147, [⟨0,152⟩, ⟨187,384⟩]⟩,
    ⟨139, [⟨0,145⟩, ⟨182,386⟩]⟩, ⟨130, [⟨0,137⟩, ⟨177,389⟩]⟩,
    ⟨121, [⟨0,128⟩, ⟨172,391⟩]⟩, ⟨111, [⟨0,119⟩, ⟨167,393⟩]⟩,
    ⟨101, [⟨0,108⟩, ⟨163,396⟩]⟩, ⟨89, [⟨0,97⟩, ⟨158,398⟩]⟩,
    ⟨77, [⟨0,84⟩, ⟨153,400⟩]⟩, ⟨62, [⟨0,68⟩, ⟨149,402⟩]⟩,
    ⟨43, [⟨0,46⟩, ⟨144,404⟩]⟩,
    ⟨0, [⟨140,406⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_064 : Segment quarter 95 64 96 11074 :=
  Segment.checked 64 96 11074 [
    ⟨0, [⟨135,408⟩]⟩, ⟨0, [⟨131,409⟩]⟩,
    ⟨0, [⟨127,411⟩]⟩, ⟨0, [⟨122,412⟩]⟩,
    ⟨0, [⟨118,414⟩]⟩, ⟨0, [⟨114,415⟩]⟩,
    ⟨0, [⟨110,416⟩]⟩, ⟨0, [⟨106,418⟩]⟩,
    ⟨0, [⟨101,419⟩]⟩, ⟨0, [⟨97,420⟩]⟩,
    ⟨0, [⟨93,421⟩]⟩, ⟨0, [⟨89,422⟩]⟩,
    ⟨0, [⟨86,422⟩]⟩, ⟨0, [⟨82,423⟩]⟩,
    ⟨0, [⟨78,424⟩]⟩, ⟨0, [⟨74,424⟩]⟩,
    ⟨0, [⟨70,425⟩]⟩, ⟨0, [⟨67,425⟩]⟩,
    ⟨0, [⟨63,425⟩]⟩, ⟨0, [⟨60,425⟩]⟩,
    ⟨0, [⟨56,426⟩]⟩, ⟨0, [⟨53,426⟩]⟩,
    ⟨0, [⟨50,425⟩]⟩, ⟨0, [⟨46,425⟩]⟩,
    ⟨0, [⟨43,425⟩]⟩, ⟨0, [⟨40,425⟩]⟩,
    ⟨0, [⟨37,424⟩]⟩, ⟨0, [⟨34,424⟩]⟩,
    ⟨0, [⟨31,423⟩]⟩, ⟨0, [⟨29,422⟩]⟩,
    ⟨0, [⟨26,421⟩]⟩,
    ⟨0, [⟨23,421⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_096 : Segment quarter 95 96 128 14631 :=
  Segment.checked 96 128 14631 [
    ⟨0, [⟨21,420⟩]⟩, ⟨0, [⟨19,418⟩]⟩,
    ⟨0, [⟨17,417⟩]⟩, ⟨0, [⟨15,416⟩]⟩,
    ⟨0, [⟨13,415⟩]⟩, ⟨0, [⟨12,413⟩]⟩,
    ⟨0, [⟨10,412⟩]⟩, ⟨0, [⟨9,410⟩]⟩,
    ⟨0, [⟨9,409⟩]⟩, ⟨0, [⟨8,407⟩]⟩,
    ⟨0, [⟨8,405⟩]⟩, ⟨0, [⟨8,403⟩]⟩,
    ⟨31, [⟨8,401⟩]⟩, ⟨50, [⟨8,399⟩]⟩,
    ⟨64, [⟨8,396⟩]⟩, ⟨76, [⟨7,394⟩]⟩,
    ⟨86, [⟨6,392⟩]⟩, ⟨95, [⟨4,389⟩]⟩,
    ⟨103, [⟨0,387⟩]⟩, ⟨110, [⟨0,384⟩]⟩,
    ⟨117, [⟨0,381⟩]⟩, ⟨124, [⟨0,378⟩]⟩,
    ⟨130, [⟨0,375⟩]⟩, ⟨135, [⟨0,372⟩]⟩,
    ⟨141, [⟨0,369⟩]⟩, ⟨146, [⟨0,366⟩]⟩,
    ⟨151, [⟨0,362⟩]⟩, ⟨155, [⟨0,359⟩]⟩,
    ⟨159, [⟨0,355⟩]⟩, ⟨163, [⟨0,352⟩]⟩,
    ⟨167, [⟨0,348⟩]⟩,
    ⟨170, [⟨0,344⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_128 : Segment quarter 95 128 160 13716 :=
  Segment.checked 128 160 13716 [
    ⟨173, [⟨0,340⟩]⟩, ⟨176, [⟨0,336⟩]⟩,
    ⟨178, [⟨0,332⟩]⟩, ⟨181, [⟨0,328⟩]⟩,
    ⟨183, [⟨0,323⟩]⟩, ⟨184, [⟨0,319⟩]⟩,
    ⟨186, [⟨0,314⟩]⟩, ⟨187, [⟨0,309⟩]⟩,
    ⟨188, [⟨0,305⟩]⟩, ⟨189, [⟨0,300⟩]⟩,
    ⟨189, [⟨0,295⟩]⟩, ⟨190, [⟨0,289⟩]⟩,
    ⟨189, [⟨0,284⟩]⟩, ⟨189, [⟨0,279⟩]⟩,
    ⟨188, [⟨0,273⟩]⟩, ⟨187, [⟨0,267⟩]⟩,
    ⟨185, [⟨0,261⟩]⟩, ⟨184, [⟨0,255⟩]⟩,
    ⟨181, [⟨0,249⟩]⟩, ⟨179, [⟨0,242⟩]⟩,
    ⟨176, [⟨0,236⟩]⟩, ⟨173, [⟨0,229⟩]⟩,
    ⟨170, [⟨0,222⟩]⟩, ⟨166, [⟨0,214⟩]⟩,
    ⟨162, [⟨0,207⟩]⟩, ⟨157, [⟨0,199⟩]⟩,
    ⟨152, [⟨0,190⟩]⟩, ⟨146, [⟨0,182⟩]⟩,
    ⟨140, [⟨0,173⟩]⟩, ⟨134, [⟨0,163⟩]⟩,
    ⟨126, [⟨0,153⟩]⟩,
    ⟨118, [⟨0,142⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_160 : Segment quarter 95 160 192 990 :=
  Segment.checked 160 192 990 [
    ⟨109, [⟨0,130⟩]⟩, ⟨99, [⟨0,117⟩]⟩,
    ⟨88, [⟨0,103⟩]⟩, ⟨74, [⟨0,86⟩]⟩,
    ⟨57, [⟨0,65⟩]⟩, ⟨30, [⟨0,32⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment095_192 : Segment quarter 95 192 224 0 :=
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
theorem segment095_224 : Segment quarter 95 224 256 0 :=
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
theorem segment095_256 : Segment quarter 95 256 288 459 :=
  Segment.checked 256 288 459 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨16, []⟩, ⟨24, []⟩,
    ⟨28, []⟩, ⟨28, []⟩,
    ⟨25, []⟩, ⟨20, []⟩,
    ⟨9, [⟨40,47⟩]⟩, ⟨0, [⟨34,56⟩]⟩,
    ⟨0, [⟨31,61⟩]⟩, ⟨0, [⟨29,65⟩]⟩,
    ⟨0, [⟨28,68⟩]⟩, ⟨0, [⟨29,70⟩]⟩,
    ⟨0, [⟨31,71⟩]⟩, ⟨0, [⟨34,72⟩]⟩,
    ⟨0, [⟨38,71⟩]⟩, ⟨0, [⟨45,67⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_288 : Segment quarter 95 288 320 0 :=
  Segment.checked 288 320 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment095_320 : Segment quarter 95 320 352 0 :=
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
theorem segment095_352 : Segment quarter 95 352 384 2996 :=
  Segment.checked 352 384 2996 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨94, [⟨0,108⟩]⟩,
    ⟨106, [⟨0,124⟩]⟩, ⟨117, [⟨0,137⟩]⟩,
    ⟨128, [⟨0,149⟩]⟩, ⟨137, [⟨0,161⟩]⟩,
    ⟨145, [⟨0,172⟩]⟩, ⟨153, [⟨0,182⟩]⟩,
    ⟨160, [⟨0,191⟩]⟩,
    ⟨167, [⟨0,200⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_384 : Segment quarter 95 384 416 16776 :=
  Segment.checked 384 416 16776 [
    ⟨173, [⟨0,209⟩]⟩, ⟨179, [⟨0,217⟩]⟩,
    ⟨184, [⟨0,225⟩]⟩, ⟨189, [⟨0,233⟩]⟩,
    ⟨194, [⟨0,241⟩]⟩, ⟨198, [⟨0,248⟩]⟩,
    ⟨202, [⟨0,255⟩]⟩, ⟨206, [⟨0,262⟩]⟩,
    ⟨210, [⟨0,268⟩]⟩, ⟨213, [⟨0,275⟩]⟩,
    ⟨216, [⟨0,281⟩]⟩, ⟨218, [⟨0,288⟩]⟩,
    ⟨221, [⟨0,294⟩]⟩, ⟨223, [⟨0,300⟩]⟩,
    ⟨225, [⟨0,305⟩]⟩, ⟨227, [⟨0,311⟩]⟩,
    ⟨228, [⟨0,317⟩]⟩, ⟨229, [⟨0,322⟩]⟩,
    ⟨230, [⟨0,327⟩]⟩, ⟨230, [⟨0,332⟩]⟩,
    ⟨231, [⟨0,337⟩]⟩, ⟨231, [⟨0,342⟩]⟩,
    ⟨230, [⟨0,347⟩]⟩, ⟨230, [⟨0,352⟩]⟩,
    ⟨229, [⟨0,357⟩]⟩, ⟨228, [⟨0,361⟩]⟩,
    ⟨227, [⟨0,366⟩]⟩, ⟨225, [⟨0,370⟩]⟩,
    ⟨224, [⟨0,375⟩]⟩, ⟨222, [⟨0,379⟩]⟩,
    ⟨220, [⟨0,383⟩]⟩,
    ⟨218, [⟨0,387⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_416 : Segment quarter 95 416 448 18448 :=
  Segment.checked 416 448 18448 [
    ⟨215, [⟨0,391⟩]⟩, ⟨213, [⟨0,395⟩]⟩,
    ⟨210, [⟨0,398⟩]⟩, ⟨207, [⟨0,402⟩]⟩,
    ⟨203, [⟨0,406⟩]⟩, ⟨200, [⟨0,409⟩]⟩,
    ⟨196, [⟨0,413⟩]⟩, ⟨193, [⟨0,416⟩]⟩,
    ⟨189, [⟨0,419⟩]⟩, ⟨184, [⟨0,422⟩]⟩,
    ⟨180, [⟨0,425⟩]⟩, ⟨175, [⟨0,428⟩]⟩,
    ⟨171, [⟨0,431⟩]⟩, ⟨166, [⟨0,434⟩]⟩,
    ⟨161, [⟨0,437⟩]⟩, ⟨155, [⟨0,440⟩]⟩,
    ⟨150, [⟨0,442⟩]⟩, ⟨144, [⟨0,445⟩]⟩,
    ⟨138, [⟨0,447⟩]⟩, ⟨132, [⟨0,449⟩]⟩,
    ⟨125, [⟨0,452⟩]⟩, ⟨118, [⟨0,454⟩]⟩,
    ⟨111, [⟨0,456⟩]⟩, ⟨104, [⟨0,458⟩]⟩,
    ⟨97, [⟨0,460⟩]⟩, ⟨88, [⟨5,462⟩]⟩,
    ⟨80, [⟨8,464⟩]⟩, ⟨70, [⟨9,465⟩]⟩,
    ⟨60, [⟨10,467⟩]⟩, ⟨48, [⟨10,468⟩]⟩,
    ⟨33, [⟨11,470⟩]⟩,
    ⟨0, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_448 : Segment quarter 95 448 480 14342 :=
  Segment.checked 448 480 14342 [
    ⟨0, [⟨11,472⟩]⟩, ⟨0, [⟨11,474⟩]⟩,
    ⟨0, [⟨12,475⟩]⟩, ⟨0, [⟨12,476⟩]⟩,
    ⟨0, [⟨13,477⟩]⟩, ⟨0, [⟨15,477⟩]⟩,
    ⟨0, [⟨16,478⟩]⟩, ⟨0, [⟨18,479⟩]⟩,
    ⟨0, [⟨20,480⟩]⟩, ⟨0, [⟨22,480⟩]⟩,
    ⟨0, [⟨25,480⟩]⟩, ⟨0, [⟨27,481⟩]⟩,
    ⟨0, [⟨30,481⟩]⟩, ⟨0, [⟨33,481⟩]⟩,
    ⟨0, [⟨36,481⟩]⟩, ⟨0, [⟨40,481⟩]⟩,
    ⟨0, [⟨43,481⟩]⟩, ⟨0, [⟨46,481⟩]⟩,
    ⟨0, [⟨50,481⟩]⟩, ⟨0, [⟨54,481⟩]⟩,
    ⟨0, [⟨58,480⟩]⟩, ⟨0, [⟨62,480⟩]⟩,
    ⟨0, [⟨66,479⟩]⟩, ⟨0, [⟨70,479⟩]⟩,
    ⟨0, [⟨75,478⟩]⟩, ⟨0, [⟨79,477⟩]⟩,
    ⟨0, [⟨84,476⟩]⟩, ⟨34, [⟨0,27⟩, ⟨89,475⟩]⟩,
    ⟨50, [⟨0,46⟩, ⟨95,474⟩]⟩, ⟨62, [⟨0,59⟩, ⟨100,473⟩]⟩,
    ⟨73, [⟨0,69⟩, ⟨106,472⟩]⟩,
    ⟨83, [⟨0,77⟩, ⟨111,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment095_480 : Segment quarter 95 480 512 20002 :=
  Segment.checked 480 512 20002 [
    ⟨93, [⟨0,85⟩, ⟨117,469⟩]⟩, ⟨101, [⟨0,92⟩, ⟨122,468⟩]⟩,
    ⟨110, [⟨0,98⟩, ⟨127,467⟩]⟩, ⟨118, [⟨0,104⟩, ⟨132,465⟩]⟩,
    ⟨126, [⟨0,110⟩, ⟨136,464⟩]⟩, ⟨133, [⟨0,116⟩, ⟨140,462⟩]⟩,
    ⟨141, [⟨0,122⟩, ⟨143,460⟩]⟩, ⟨148, [⟨0,128⟩, ⟨144,458⟩]⟩,
    ⟨155, [⟨0,136⟩, ⟨144,156⟩, ⟨156,456⟩]⟩, ⟨161, [⟨0,144⟩, ⟨144,156⟩, ⟨156,455⟩]⟩,
    ⟨168, [⟨0,144⟩, ⟨144,156⟩, ⟨156,453⟩]⟩, ⟨174, [⟨0,144⟩, ⟨144,168⟩, ⟨168,450⟩]⟩,
    ⟨181, [⟨0,144⟩, ⟨144,168⟩, ⟨168,448⟩]⟩, ⟨187, [⟨0,144⟩, ⟨144,168⟩, ⟨168,446⟩]⟩,
    ⟨192, [⟨0,168⟩, ⟨168,192⟩, ⟨192,444⟩]⟩, ⟨198, [⟨0,144⟩, ⟨144,192⟩, ⟨192,442⟩]⟩,
    ⟨204, [⟨0,144⟩, ⟨144,192⟩, ⟨192,439⟩]⟩, ⟨209, [⟨0,144⟩, ⟨144,192⟩, ⟨192,437⟩]⟩,
    ⟨214, [⟨0,96⟩, ⟨96,192⟩, ⟨192,434⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,288⟩, ⟨288,421⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,288⟩, ⟨288,418⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,415⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,240⟩, ⟨240,412⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,240⟩, ⟨240,409⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,406⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,288⟩, ⟨288,403⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,288⟩, ⟨288,400⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,288⟩, ⟨288,396⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row095 : Segment quarter 95 0 512 148842 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment095_000 segment095_032) (Segment.join segment095_064 segment095_096)) (Segment.join (Segment.join segment095_128 segment095_160) (Segment.join segment095_192 segment095_224))) (Segment.join (Segment.join (Segment.join segment095_256 segment095_288) (Segment.join segment095_320 segment095_352)) (Segment.join (Segment.join segment095_384 segment095_416) (Segment.join segment095_448 segment095_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(88:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+88
  have hk0 : 88 ≤ k := by dsimp [k]; omega
  have hk1 : k < 96 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row088,by decide⟩
    · exact ⟨_,row089,by decide⟩
    · exact ⟨_,row090,by decide⟩
    · exact ⟨_,row091,by decide⟩
    · exact ⟨_,row092,by decide⟩
    · exact ⟨_,row093,by decide⟩
    · exact ⟨_,row094,by decide⟩
    · exact ⟨_,row095,by decide⟩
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

