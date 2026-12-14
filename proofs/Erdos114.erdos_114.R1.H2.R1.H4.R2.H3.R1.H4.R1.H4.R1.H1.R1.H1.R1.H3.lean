import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-!
## A centered interval certificate for the septic, upper left box

Adapted from the integer interval and quadtree lemmas of @bigdegenenergy
in lefttosolve2/open-math-agents PR #279877, under the Apache 2.0 license.
The centered divided-difference enclosure, the witness search and this
box certificate are new. The same midpoint construction is used for
the companion degree-six problem by @sashaMSU. All interval endpoints are integers, with
scale 2^18 for the inputs. The finite checks use kernel reduction.
-/

noncomputable section
open Polynomial Finset Metric
namespace EHP
/-- The coefficients multiplying the derivative and the value difference
at a pair of critical points z and tz. Both auxiliary parameters are free. -/
def criticalPairDerivativeWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  1+b*(t^j-t^(n-1))

def criticalPairValueWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  n*(1-t^(j+1))-(j+1:ℕ)*(1-t^n+b*(t^j-t^(n-1)))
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
    simp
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

open Finset
namespace EHP.Certificates.CriticalPair

def base : ℕ := 262144

structure Witness where
  radius : ℕ
  bRe : ℤ
  bIm : ℤ
  aRe : ℤ
  aIm : ℤ

def point (x y : ℤ) : IntRectangle := ⟨.point x,.point y⟩

def boxPow (I : IntRectangle) : ℕ → IntRectangle
  | 0 => .realPoint 1
  | k+1 => (boxPow I k).mul I

/-- All powers are enclosed at the same integer scale, including the constant. -/
def commonPower (I : IntRectangle) (n j : ℕ) : IntRectangle :=
  (boxPow I j).scale (base^(n-j))

def upperNorm (I : IntRectangle) : ℕ := I.normSq.hi.toNat.sqrt+1

def derivativeAt (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  (IntRectangle.realPoint (base^(n+1):ℕ)).add ((point w.bRe w.bIm).mul
    ((commonPower I n j).sub (commonPower I n (n-1))))

def valueAt (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  let P := commonPower I n
  ((P 0).sub (P (j+1)) |>.scale (n*base)).sub
    ((((P 0).sub (P n)).scale base |>.add ((point w.aRe w.aIm).mul
      ((P j).sub (P (n-1))))).scale (j+1))

/- Evaluate the polynomial at the midpoint and enclose only its divided
difference on the full box. In both tests the little factor (T - C)
is multiplied in last, after cancellation in the divided difference. -/
def mid (J : IntSpan) : ℤ := (J.lo + J.hi) / 2

def center (I : IntRectangle) : IntRectangle := point (mid I.re) (mid I.im)

def slopeBox (I : IntRectangle) : ℕ → IntRectangle
  | 0 => .realPoint 0
  | k+1 => (I.mul (slopeBox I k)).add (boxPow (center I) k)

def scaledSlope (I : IntRectangle) (n k : ℕ) : IntRectangle :=
  (slopeBox I k).scale (base^(n-k))

def derivativeBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  let Q := scaledSlope I n
  let L := (point w.bRe w.bIm).mul ((Q j).sub (Q (n-1)))
  (derivativeAt n j (center I) w).add ((I.sub (center I)).mul L)

def valueBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  let Q := scaledSlope I n
  let L := (((Q n).scale base).sub
    ((point w.aRe w.aIm).mul ((Q j).sub (Q (n-1))))).scale (j+1)
  (valueAt n j (center I) w).add
    ((I.sub (center I)).mul (L.sub ((Q (j+1)).scale (n*base))))

def normBound (n : ℕ) (I : IntRectangle) : ℚ := (upperNorm I:ℚ)/(base:ℚ)^(n+1)

def Valid (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) (w : Witness) : Prop :=
  let R := (w.radius:ℚ)/(base:ℚ)
  0<R ∧
  (∑ j ∈ range (n-1), ((j+1:ℕ):ℚ)*M (j+1)*normBound n (derivativeBox n j I w)*R^j)
    < n*R^(n-1) ∧
  (∑ j ∈ range (n-1), M (j+1)*normBound n (valueBox n j I w)*R^(j+1))  ≤  n*K

instance (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) (w : Witness) :
    Decidable (Valid n M K I w) := by unfold Valid; infer_instance

noncomputable section
private def decode (x y : ℤ) : ℂ := (⟨(x:ℝ),(y:ℝ)⟩ : ℂ)/(base:ℂ)

private theorem point_correct (x y : ℤ) : (point x y).Contains ((base:ℂ)*decode x y) := by
  have hb : (base:ℂ) ≠ 0 := by norm_num [base]
  rw [decode,mul_comm,div_mul_cancel₀ _ hb]
  exact ⟨IntSpan.point_mem _,IntSpan.point_mem _⟩

private theorem boxPow_correct (I : IntRectangle) (z : ℂ) (h : I.Contains z) (j : ℕ) :
    (boxPow I j).Contains (z^j) := by
  induction j with
  | zero => simpa only [boxPow,pow_zero,Int.cast_one] using IntRectangle.realPoint_mem 1
  | succ k ih => simpa only [boxPow,pow_succ] using IntRectangle.mul_mem ih h

private theorem commonPower_correct (I : IntRectangle) (n j : ℕ) (hj : j ≤ n)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    (commonPower I n j).Contains ((base:ℂ)^n*t^j) := by
  have e : ((base^(n-j):ℕ):ℂ)*((base:ℂ)*t)^j=(base:ℂ)^n*t^j := by
    rw [Nat.cast_pow,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
  rw [←e]
  exact IntRectangle.scale_mem _ (boxPow_correct I ((base:ℂ)*t) h j)

private theorem normBound_correct (n : ℕ) (I : IntRectangle) (z : ℂ)
    (h : I.Contains ((base:ℂ)^(n+1)*z)) : ‖z‖ ≤ (normBound n I:ℝ) := by
  have hsq := (IntRectangle.normSq_mem h).2
  have a : (I.normSq.hi:ℝ) ≤ (I.normSq.hi.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  have b : (I.normSq.hi.toNat:ℝ) ≤ (upperNorm I:ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' I.normSq.hi.toNat).le
  have hab := (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg (upperNorm I))).mp (hsq.trans (a.trans b))
  rw [norm_mul,norm_pow,Complex.norm_natCast] at hab
  simp only [normBound,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow]
  apply (le_div_iff₀ (by norm_num [base] : 0<(base:ℝ)^(n+1))).mpr
  simpa only [mul_comm ‖z‖] using hab

private theorem derivativeAt_correct (n j : ℕ) (hj : j ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    (derivativeAt n j I w).Contains ((base:ℂ)^(n+1)*criticalPairDerivativeWeight n j t (decode w.bRe w.bIm)) := by
  have u := IntRectangle.add_mem (IntRectangle.realPoint_mem ((base^(n+1):ℕ):ℤ))
    (IntRectangle.mul_mem (point_correct w.bRe w.bIm)
      (IntRectangle.sub_mem (commonPower_correct I n j hj t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))
  convert u using 1
  · rfl
  unfold criticalPairDerivativeWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

private theorem valueAt_correct (n j : ℕ) (hj : j+1 ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    (valueAt n j I w).Contains ((base:ℂ)^(n+1)*criticalPairValueWeight n j t (decode w.aRe w.aIm)) := by
  have u := IntRectangle.sub_mem
    (IntRectangle.scale_mem (n*base) (IntRectangle.sub_mem (commonPower_correct I n 0 (by omega) t h)
      (commonPower_correct I n (j+1) hj t h)))
    (IntRectangle.scale_mem (j+1) (IntRectangle.add_mem
      (IntRectangle.scale_mem base (IntRectangle.sub_mem (commonPower_correct I n 0 (by omega) t h)
        (commonPower_correct I n n le_rfl t h)))
      (IntRectangle.mul_mem (point_correct w.aRe w.aIm) (IntRectangle.sub_mem
        (commonPower_correct I n j (by omega) t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))))
  convert u using 1
  · rfl
  unfold criticalPairValueWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

private def anchor (I : IntRectangle) : ℂ := decode (mid I.re) (mid I.im)

private theorem anchor_mem (I : IntRectangle) :
    (center I).Contains ((base:ℂ)*anchor I) := point_correct _ _

/-- The factorization works also when the argument is the center.
There is no division by the displacement. -/
private theorem slope_mem (I : IntRectangle) (x y : ℂ)
    (hx : I.Contains x) (hy : (center I).Contains y) (k : ℕ) :
    ∃ q : ℂ, (slopeBox I k).Contains q ∧ x^k - y^k = (x-y)*q := by
  induction k with
  | zero =>
    exact ⟨0, by simpa only [slopeBox,Int.cast_zero] using IntRectangle.realPoint_mem 0, by ring⟩
  | succ k ih =>
    obtain ⟨q,hq,eq⟩ := ih
    refine ⟨x*q+y^k,IntRectangle.add_mem (IntRectangle.mul_mem hx hq)
      (boxPow_correct (center I) y hy k),?_⟩
    linear_combination x*eq

private theorem scaledSlope_mem (I : IntRectangle) (t : ℂ) (h : I.Contains ((base:ℂ)*t))
    (n k : ℕ) (hk : k ≤ n) :
    ∃ q : ℂ, (scaledSlope I n k).Contains q ∧
      (base:ℂ)^n*t^k - (base:ℂ)^n*(anchor I)^k =
      ((base:ℂ)*t - (base:ℂ)*anchor I)*q := by
  obtain ⟨q,hq,eq⟩ := slope_mem I _ _ h (anchor_mem I) k
  refine ⟨_,IntRectangle.scale_mem (base^(n-k)) hq,?_⟩
  rw [Nat.cast_pow, mul_left_comm, ← eq, mul_sub, mul_pow, mul_pow,
    ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

set_option maxHeartbeats 1300000 in
private theorem derivativeBox_correct (n j : ℕ) (hj : j ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairDerivativeWeight n j t (decode w.bRe w.bIm)‖ ≤ (normBound n (derivativeBox n j I w):ℝ) := by
  obtain ⟨q,hq,eq⟩ := scaledSlope_mem I t h n j hj
  obtain ⟨r,hr,er⟩ := scaledSlope_mem I t h n (n-1) (Nat.sub_le ..)
  have u := IntRectangle.add_mem (derivativeAt_correct n j hj (center I) w _ (anchor_mem I))
    (IntRectangle.mul_mem (IntRectangle.sub_mem h (anchor_mem I))
      (IntRectangle.mul_mem (point_correct w.bRe w.bIm) (IntRectangle.sub_mem hq hr)))
  apply normBound_correct
  convert u using 1
  · rfl
  unfold criticalPairDerivativeWeight
  rw [pow_succ (base:ℂ) n]
  linear_combination (base:ℂ) * decode w.bRe w.bIm * (eq - er)

set_option maxHeartbeats 2400000 in
private theorem valueBox_correct (n j : ℕ) (hj : j+1 ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairValueWeight n j t (decode w.aRe w.aIm)‖ ≤ (normBound n (valueBox n j I w):ℝ) := by
  obtain ⟨q,hq,eq⟩ := scaledSlope_mem I t h n j (by omega)
  obtain ⟨r,hr,er⟩ := scaledSlope_mem I t h n (n-1) (Nat.sub_le ..)
  obtain ⟨s,hs,es⟩ := scaledSlope_mem I t h n (j+1) hj
  obtain ⟨v,hv,ev⟩ := scaledSlope_mem I t h n n le_rfl
  have u := IntRectangle.add_mem (valueAt_correct n j hj (center I) w _ (anchor_mem I))
    (IntRectangle.mul_mem (IntRectangle.sub_mem h (anchor_mem I))
      (IntRectangle.sub_mem (IntRectangle.scale_mem (j+1)
        (IntRectangle.sub_mem (IntRectangle.scale_mem base hv)
          (IntRectangle.mul_mem (point_correct w.aRe w.aIm) (IntRectangle.sub_mem hq hr))))
        (IntRectangle.scale_mem (n*base) hs)))
  apply normBound_correct
  convert u using 1
  · rfl
  unfold criticalPairValueWeight
  rw [pow_succ (base:ℂ) n, Nat.cast_mul]
  linear_combination (base:ℂ) * (((j+1:ℕ):ℂ) * (ev - decode w.aRe w.aIm * (eq-er)) - (n:ℂ)*es)

def BoundsAt (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (t : ℂ) : Prop :=
  ∃ (R : ℝ) (b a : ℂ), 0<R ∧
    (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*(M (j+1):ℝ)*‖criticalPairDerivativeWeight n j t b‖*R^j)
      < n*R^(n-1) ∧
    (∑ j ∈ range (n-1), (M (j+1):ℝ)*‖criticalPairValueWeight n j t a‖*R^(j+1))  ≤  n*(K:ℝ)

theorem valid_sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle} {w : Witness}
    (positive : ∀ j, 0 ≤ M j) (ok : Valid n M K I w) (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    BoundsAt n M K t := by
  let R := (w.radius:ℚ)/(base:ℚ)
  obtain ⟨rp,rad,val⟩ := ok
  have hr : 0<(R:ℝ) := by exact_mod_cast rp
  refine ⟨(R:ℝ),decode w.bRe w.bIm,decode w.aRe w.aIm,hr,?_,?_⟩
  · refine lt_of_le_of_lt (sum_le_sum (g:=fun j => ((j+1:ℕ):ℝ)*(M (j+1):ℝ)*
        (normBound n (derivativeBox n j I w):ℝ)*(R:ℝ)^j) ?_) ?_
    · intro j hj
      have hM : 0 ≤ (M (j+1):ℝ) := by exact_mod_cast positive (j+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (derivativeBox_correct n j (by have := mem_range.mp hj; omega) I w t h)
        (mul_nonneg (Nat.cast_nonneg _) hM)) (pow_nonneg hr.le _)
    · exact_mod_cast rad
  · refine le_trans (sum_le_sum (g:=fun j => (M (j+1):ℝ)*(normBound n (valueBox n j I w):ℝ)*
        (R:ℝ)^(j+1)) ?_) ?_
    · intro j hj
      have hM : 0 ≤ (M (j+1):ℝ) := by exact_mod_cast positive (j+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (valueBox_correct n j (by have := mem_range.mp hj; omega) I w t h) hM) (pow_nonneg hr.le _)
    · exact_mod_cast val

end
end EHP.Certificates.CriticalPair

open Polynomial Metric Finset

namespace EHP.Certificates.CriticalPair

def half (I : IntSpan) (right : Bool) : IntSpan :=
  let m := (I.lo+I.hi)/2
  if right then ⟨m,I.hi⟩ else ⟨I.lo,m⟩

def quadrant (I : IntRectangle) (right upper : Bool) : IntRectangle :=
  ⟨half I.re right,half I.im upper⟩

inductive Tree where
  | outside
  | leaf (w : Witness)
  | branch (sw se nw ne : Tree)

def Tree.check (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Tree → Bool
  | .outside => decide ((base:ℤ)^2<I.normSq.lo)
  | .leaf w => decide (Valid n M K I w)
  | .branch sw se nw ne => sw.check n M K (quadrant I false false) &&
      se.check n M K (quadrant I true false) && nw.check n M K (quadrant I false true) &&
      ne.check n M K (quadrant I true true)

def Covered (n : ℕ) (M : ℕ→ℚ) (K : ℚ) (I : IntRectangle) : Prop :=
  ∃ tree : Tree, tree.check n M K I = true

theorem covered_branch {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {I : IntRectangle}
    (sw : Covered n M K (quadrant I false false)) (se : Covered n M K (quadrant I true false))
    (nw : Covered n M K (quadrant I false true)) (ne : Covered n M K (quadrant I true true)) :
    Covered n M K I := by
  obtain ⟨a,ha⟩ := sw
  obtain ⟨b,hb⟩ := se
  obtain ⟨c,hc⟩ := nw
  obtain ⟨d,hd⟩ := ne
  exact ⟨.branch a b c d,by simp only [Tree.check,ha,hb,hc,hd,Bool.and_self]⟩

noncomputable section

private theorem half_contains {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  rcases le_total x (((I.lo+I.hi)/2:ℤ):ℝ) with hl|hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩
theorem Tree.sound {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (positive : ∀ j, 0 ≤ M j)
    (tree : Tree) {I : IntRectangle} (ok : tree.check n M K I=true)
    (t : ℂ) (ht : ‖t‖ ≤ 1) (h : I.Contains ((base:ℂ)*t)) : BoundsAt n M K t := by
  induction tree generalizing I with
  | outside =>
    have out : (base:ℤ)^2<I.normSq.lo := of_decide_eq_true ok
    have out' : (base:ℝ)^2<(I.normSq.lo:ℝ) := by exact_mod_cast out
    have hm := (IntRectangle.normSq_mem h).1
    rw [norm_mul,Complex.norm_natCast] at hm
    have small : (base:ℝ)*‖t‖  ≤  base := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg base : 0 ≤ (base:ℝ))
    exact (out'.not_ge (hm.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) small 2))).elim
  | leaf w => exact valid_sound positive (of_decide_eq_true ok) t h
  | branch a b c d ia ib ic id =>
    obtain ⟨ha,hb,hc,hd⟩ := (by simpa only [Tree.check,Bool.and_eq_true,and_assoc] using ok :
      a.check n M K (quadrant I false false)=true ∧ b.check n M K (quadrant I true false)=true ∧
      c.check n M K (quadrant I false true)=true ∧ d.check n M K (quadrant I true true)=true)
    rcases half_contains h.1 with hl|hr <;> rcases half_contains h.2 with hbot|htop
    · exact ia ha ⟨hl,hbot⟩
    · exact ic hc ⟨hl,htop⟩
    · exact ib hb ⟨hr,hbot⟩
    · exact id hd ⟨hr,htop⟩

end
end EHP.Certificates.CriticalPair

namespace EHP.Certificates.SepticLeft
open CriticalPair





def caps : ℕ → ℚ
  | 1 => 470/1000
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 7 caps Limit box

end EHP.Certificates.SepticLeft

namespace EHP.Certificates.SepticLeft
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile000 : BoxCovered ⟨⟨-262144,-229376⟩,⟨131072,147456⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile001 : BoxCovered ⟨⟨-229376,-196608⟩,⟨131072,147456⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨261251,-119472,-29200,466528,-192496⟩)
      (.leaf ⟨263824,-119184,-66320,470624,-195680⟩)
      (.leaf ⟨260401,-112560,-53360,472592,-184784⟩)
      (.leaf ⟨262642,-111792,-94800,469136,-180288⟩))
    (.branch
      (.leaf ⟨265942,-116464,-98032,459216,-174000⟩)
      (.leaf ⟨268073,-115216,-104064,445552,-157424⟩)
      (.leaf ⟨264788,-110128,-107440,457248,-163488⟩)
      (.leaf ⟨267018,-104336,-127792,437024,-146368⟩))
    (.branch
      (.leaf ⟨259145,-105488,-81232,468928,-182160⟩)
      (.leaf ⟨261375,-105376,-97760,469168,-167808⟩) .outside
      (.leaf ⟨260108,-98224,-99648,457440,-166288⟩))
    (.branch
      (.leaf ⟨263557,-103232,-114976,453184,-154528⟩)
      (.leaf ⟨265849,-97024,-130048,426704,-137952⟩)
      (.leaf ⟨262369,-95104,-115840,448352,-145984⟩)
      (.leaf ⟨264672,-91024,-133888,412672,-132128⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile002 : BoxCovered ⟨⟨-262144,-229376⟩,⟨147456,163840⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile003 : BoxCovered ⟨⟨-229376,-196608⟩,⟨147456,163840⟩⟩ :=
  ⟨(.branch
    (.branch .outside
      (.leaf ⟨258847,-90992,-100976,444448,-167216⟩) .outside
      (.leaf ⟨257594,-83344,-101264,427328,-164672⟩))
    (.branch
      (.leaf ⟨261182,-88576,-118208,440064,-141552⟩)
      (.leaf ⟨263551,-82592,-133792,402656,-123296⟩)
      (.leaf ⟨260018,-80224,-117600,421792,-140192⟩)
      (.leaf ⟨262467,-74240,-133056,355520,-121296⟩)) .outside
    (.branch
      (.leaf ⟨258865,-72016,-116368,400768,-138624⟩)
      (.leaf ⟨261385,-64832,-132128,341536,-125920⟩)
      (.leaf ⟨257728,-63968,-114480,381296,-139264⟩)
      (.leaf ⟨260293,-52992,-130656,331120,-127760⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile00 : BoxCovered ⟨⟨-262144,-196608⟩,⟨131072,163840⟩⟩ :=
  covered_branch tile000 tile001 tile002 tile003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile010 : BoxCovered ⟨⟨-196608,-163840⟩,⟨131072,147456⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨270196,-105856,-126880,405008,-131856⟩)
      (.leaf ⟨272143,-90176,-147712,348400,-107728⟩)
      (.leaf ⟨269178,-96128,-142208,384816,-123776⟩)
      (.leaf ⟨271233,-84448,-152800,342016,-111360⟩))
    (.branch
      (.leaf ⟨273941,-76160,-154016,339184,-113280⟩)
      (.leaf ⟨275576,-53728,-157536,279072,-100480⟩)
      (.leaf ⟨273161,-67344,-160848,300512,-105328⟩)
      (.leaf ⟨274861,-34736,-168304,263680,-103744⟩))
    (.branch
      (.leaf ⟨268120,-88912,-144720,358720,-117504⟩)
      (.leaf ⟨270296,-77824,-156496,336688,-115216⟩)
      (.leaf ⟨267045,-81984,-147520,345392,-112048⟩)
      (.leaf ⟨269329,-66672,-159552,310864,-107952⟩))
    (.branch
      (.leaf ⟨272309,-52000,-167632,286160,-106768⟩)
      (.leaf ⟨274043,-15216,-173856,253440,-109008⟩)
      (.leaf ⟨271385,-35952,-170512,277008,-108112⟩)
      (.leaf ⟨273131,0,-175488,244144,-113696⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0110 : BoxCovered ⟨⟨-163840,-147456⟩,⟨131072,139264⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨276948,-17216,-157776,241664,-101824⟩)
    (.branch
      (.leaf ⟨276530,5552,-188272,223760,-93920⟩)
      (.leaf ⟨277167,28544,-179552,206848,-100688⟩)
      (.leaf ⟨276167,18128,-191344,218112,-97248⟩)
      (.leaf ⟨276813,42528,-182320,202720,-102240⟩))
      (.leaf ⟨276270,0,-166432,231424,-109584⟩)
    (.branch
      (.leaf ⟨275775,31136,-193040,213504,-100432⟩)
      (.leaf ⟨276426,56960,-183680,196592,-106080⟩)
      (.leaf ⟨275353,44784,-193504,205104,-103056⟩)
      (.leaf ⟨276003,72064,-183776,171216,-105776⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0111 : BoxCovered ⟨⟨-147456,-131072⟩,⟨131072,139264⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨277715,52368,-166816,191744,-109936⟩)
      (.leaf ⟨278169,76528,-149728,178032,-121456⟩)
      (.leaf ⟨277368,67664,-169136,187888,-111728⟩)
      (.leaf ⟨277826,92976,-151392,160288,-120800⟩))
    (.branch
      (.leaf ⟨278524,100480,-127984,162384,-131936⟩)
      (.leaf ⟨278794,112000,-109888,147024,-144464⟩)
      (.leaf ⟨278183,115904,-129968,140864,-127984⟩)
      (.leaf ⟨278470,127872,-111424,117664,-141856⟩))
    (.branch
      (.leaf ⟨276983,83424,-170032,164528,-111216⟩)
      (.leaf ⟨277442,109824,-151648,140224,-118336⟩)
      (.leaf ⟨276559,99824,-169632,141728,-110752⟩)
      (.leaf ⟨277014,127200,-150608,117440,-118016⟩))
    (.branch
      (.leaf ⟨277802,129280,-132144,117856,-126080⟩)
      (.leaf ⟨278104,141776,-113472,87808,-141024⟩)
      (.leaf ⟨277386,141504,-134080,88496,-126784⟩)
      (.leaf ⟨277693,160304,-110544,57168,-141664⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0112 : BoxCovered ⟨⟨-163840,-147456⟩,⟨139264,147456⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨273328,5728,-201744,235008,-101296⟩)
      (.leaf ⟨274158,31616,-199040,215664,-102720⟩)
      (.leaf ⟨272852,17888,-200912,228176,-104336⟩)
      (.leaf ⟨273676,45600,-197952,190544,-103808⟩))
    (.branch
      (.leaf ⟨274898,59328,-192912,179936,-103552⟩)
      (.leaf ⟨275543,88096,-182768,146208,-106528⟩)
      (.leaf ⟨274406,75040,-191440,152720,-104912⟩)
      (.leaf ⟨275041,105296,-180800,129824,-107648⟩))
    (.branch
      (.leaf ⟨272348,31280,-199472,203024,-105888⟩)
      (.leaf ⟨273160,61024,-196176,162544,-105600⟩)
      (.leaf ⟨271812,46336,-197552,174176,-108032⟩)
      (.leaf ⟨272602,78336,-193936,148656,-107952⟩))
    (.branch
      (.leaf ⟨273874,92288,-189248,138480,-106768⟩)
      (.leaf ⟨274491,123904,-178016,98384,-110160⟩)
      (.leaf ⟨273293,111392,-186480,105104,-109520⟩)
      (.leaf ⟨273886,144064,-174592,66384,-111776⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0113 : BoxCovered ⟨⟨-147456,-131072⟩,⟨139264,147456⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨276091,117056,-168064,122720,-111152⟩)
      (.leaf ⟨276540,143728,-149152,91424,-117760⟩)
      (.leaf ⟨275577,135296,-165488,92608,-113264⟩)
      (.leaf ⟨276026,154304,-150080,59904,-119808⟩))
    (.branch
      (.leaf ⟨276926,159840,-131008,57696,-128592⟩)
      (.leaf ⟨277232,179136,-106368,25408,-143408⟩)
      (.leaf ⟨276414,178720,-126800,25072,-131200⟩)
      (.leaf ⟨276715,198144,-101072,0,-146976⟩))
    (.branch
      (.leaf ⟨275011,154624,-162016,62992,-114432⟩)
      (.leaf ⟨275469,171216,-146992,25536,-122848⟩)
      (.leaf ⟨274396,165264,-161440,25952,-117552⟩)
      (.leaf ⟨274855,191664,-141696,0,-127632⟩))
    (.branch
      (.leaf ⟨275847,198080,-121600,0,-135552⟩)
      (.leaf ⟨276141,217184,-94864,-28288,-147728⟩)
      (.leaf ⟨275219,217744,-115584,-27008,-139232⟩)
      (.leaf ⟨275505,236064,-87888,-52592,-147456⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile011 : BoxCovered ⟨⟨-163840,-131072⟩,⟨131072,147456⟩⟩ :=
  covered_branch tile0110 tile0111 tile0112 tile0113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0120 : BoxCovered ⟨⟨-196608,-180224⟩,⟨147456,155648⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨265957,-73888,-147856,340992,-114432⟩)
      (.leaf ⟨268319,-53648,-160752,298896,-112752⟩)
      (.leaf ⟨264867,-63936,-147728,321056,-117920⟩)
      (.leaf ⟨267268,-39440,-159968,286720,-119792⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0121 : BoxCovered ⟨⟨-180224,-163840⟩,⟨147456,155648⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨270390,-18144,-170688,266240,-114176⟩)
    (.branch
      (.leaf ⟨269397,2096,-194320,235952,-112640⟩)
      (.leaf ⟨270369,31200,-196112,192656,-109968⟩)
      (.leaf ⟨268838,15808,-192320,209632,-114320⟩)
      (.leaf ⟨269780,48304,-194096,173248,-113200⟩))
    (.branch
      (.leaf ⟨266114,-21184,-181632,265792,-118592⟩)
      (.leaf ⟨267219,368,-186672,230320,-118784⟩)
      (.leaf ⟨265533,-9008,-179808,255392,-122560⟩)
      (.leaf ⟨266625,15872,-184880,192992,-123104⟩))
    (.branch
      (.leaf ⟨268243,32368,-190464,183120,-117776⟩)
      (.leaf ⟨269140,69104,-192432,136272,-116768⟩)
      (.leaf ⟨267597,53280,-189248,149824,-121744⟩)
      (.leaf ⟨268430,94784,-191568,75120,-119216⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0122 : BoxCovered ⟨⟨-196608,-180224⟩,⟨155648,163840⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨263780,-49696,-146032,308896,-123232⟩)
      (.leaf ⟨266165,-22736,-157872,276480,-125200⟩)
      (.leaf ⟨262663,-36352,-144032,296928,-130080⟩)
    (.branch
      (.leaf ⟨261316,-27040,-161056,274432,-132864⟩)
      (.leaf ⟨262529,0,-168400,207824,-137232⟩)
      (.leaf ⟨260704,-12208,-159840,217104,-142656⟩)
      (.leaf ⟨261862,23632,-169200,130896,-145664⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0123 : BoxCovered ⟨⟨-180224,-163840⟩,⟨155648,163840⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨264925,0,-177824,213440,-127952⟩)
      (.leaf ⟨265983,36240,-183936,168624,-127088⟩)
      (.leaf ⟨264297,17792,-176752,196256,-131872⟩)
      (.leaf ⟨265265,64704,-185072,101872,-132032⟩))
    (.branch
      (.leaf ⟨266877,80592,-189440,87136,-125184⟩)
      (.leaf ⟨267626,126256,-192096,72000,-126464⟩)
      (.leaf ⟨266051,116064,-192064,86768,-132352⟩)
      (.leaf ⟨266706,156512,-193088,71968,-133792⟩))
    (.branch
      (.leaf ⟨263596,45984,-178304,116832,-138896⟩)
      (.leaf ⟨264427,104896,-190144,101312,-139440⟩)
      (.leaf ⟨262762,91136,-185872,115904,-145808⟩)
      (.leaf ⟨263424,145600,-196560,101168,-146432⟩))
    (.branch
      (.leaf ⟨265088,150848,-195408,86880,-139664⟩)
      (.leaf ⟨265685,186144,-193984,72416,-141200⟩)
      (.leaf ⟨264003,186336,-198912,87248,-146864⟩)
      (.leaf ⟨264528,227008,-196896,73136,-148496⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile012 : BoxCovered ⟨⟨-196608,-163840⟩,⟨147456,163840⟩⟩ :=
  covered_branch tile0120 tile0121 tile0122 tile0123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0130 : BoxCovered ⟨⟨-163840,-147456⟩,⟨147456,155648⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨271235,63648,-195392,160592,-110720⟩)
      (.leaf ⟨271995,98032,-191392,117056,-110512⟩)
      (.leaf ⟨270608,83952,-193248,125648,-112624⟩)
      (.leaf ⟨271327,120560,-188784,72352,-112560⟩))
    (.branch
      (.leaf ⟨272655,132624,-183328,69632,-111296⟩)
      (.leaf ⟨273221,164992,-170880,25328,-114640⟩)
      (.leaf ⟨271950,156112,-179984,22928,-113600⟩)
      (.leaf ⟨272503,175840,-169376,6400,-120192⟩))
    (.branch
      (.leaf ⟨269916,107984,-191424,74224,-115264⟩)
      (.leaf ⟨270586,146160,-186352,39744,-116736⟩)
      (.leaf ⟨269141,136208,-190272,56288,-121184⟩)
      (.leaf ⟨269759,170032,-184256,40144,-124752⟩))
    (.branch
      (.leaf ⟨271173,173472,-177440,23536,-121920⟩)
      (.leaf ⟨271723,201152,-164432,6560,-128032⟩)
      (.leaf ⟨270338,195648,-174352,24528,-130128⟩)
      (.leaf ⟨270857,227296,-159312,6208,-135296⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0131 : BoxCovered ⟨⟨-147456,-131072⟩,⟨147456,155648⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨273736,184080,-157440,-224,-122560⟩)
      (.leaf ⟨274176,212784,-135712,-21760,-132064⟩)
      (.leaf ⟨273007,207056,-151792,-8544,-129024⟩)
      (.leaf ⟨273428,234240,-129200,-22848,-139264⟩))
      (.leaf ⟨276142,211536,-72800,-5536,-165184⟩)
      (.leaf ⟨274360,209152,-107488,8128,-155648⟩)
      (.leaf ⟨274750,249088,-65232,-12352,-176128⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0132 : BoxCovered ⟨⟨-163840,-147456⟩,⟨155648,163840⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨268268,162896,-189472,56576,-128960⟩)
      (.leaf ⟨268862,191056,-182176,39440,-131600⟩)
      (.leaf ⟨267308,187776,-188544,57424,-136832⟩)
      (.leaf ⟨267863,223776,-180176,42400,-140784⟩))
      (.leaf ⟨272126,195568,-135312,26704,-149648⟩)
      (.leaf ⟨269523,180240,-152224,56416,-153312⟩)
      (.leaf ⟨270284,245296,-123904,26208,-162208⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0133 : BoxCovered ⟨⟨-147456,-131072⟩,⟨155648,163840⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨272741,247952,-94464,-3952,-163888⟩)
      (.leaf ⟨273130,271744,-57344,-13344,-188416⟩)
      (.leaf ⟨270851,275088,-90112,3232,-179056⟩)
      (.leaf ⟨271280,302624,-49152,-36944,-196608⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile013 : BoxCovered ⟨⟨-163840,-131072⟩,⟨147456,163840⟩⟩ :=
  covered_branch tile0130 tile0131 tile0132 tile0133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile01 : BoxCovered ⟨⟨-196608,-131072⟩,⟨131072,163840⟩⟩ :=
  covered_branch tile010 tile011 tile012 tile013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile02 : BoxCovered ⟨⟨-262144,-196608⟩,⟨163840,196608⟩⟩ :=
  ⟨(.branch .outside
    (.branch .outside
    (.branch .outside
      (.leaf ⟨259170,-37888,-129264,318096,-134512⟩) .outside
    (.branch
      (.leaf ⟨253504,-43248,-122304,333056,-141744⟩)
      (.leaf ⟨254915,-35440,-131072,297920,-144960⟩) .outside
      (.leaf ⟨254306,-24880,-131072,292384,-148960⟩))) .outside
    (.branch .outside
    (.branch .outside
      (.leaf ⟨253618,-9552,-132096,234144,-163232⟩) .outside .outside) .outside .outside)) .outside .outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0300 : BoxCovered ⟨⟨-196608,-180224⟩,⟨163840,172032⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨257462,-36176,-143376,293648,-138736⟩)
      (.leaf ⟨258783,-26240,-150576,278720,-139664⟩)
      (.leaf ⟨256854,-23168,-143152,288368,-142176⟩)
      (.leaf ⟨258164,-14096,-149440,221680,-150960⟩))
    (.branch
      (.leaf ⟨260044,0,-158784,170064,-150272⟩)
      (.leaf ⟨261064,71504,-178128,129184,-152416⟩)
      (.leaf ⟨259320,40576,-165248,142608,-158320⟩)
      (.leaf ⟨260029,119296,-188048,127744,-158976⟩))
    (.branch
      (.leaf ⟨256217,-17152,-141744,264272,-149888⟩)
      (.leaf ⟨257482,736,-149376,155552,-164096⟩)
      (.leaf ⟨255557,-11296,-140144,174160,-168176⟩)
      (.leaf ⟨256650,75696,-167904,153584,-169728⟩))
    (.branch
      (.leaf ⟨258334,110368,-183968,141168,-164224⟩)
      (.leaf ⟨258837,146272,-191072,127568,-164576⟩)
      (.leaf ⟨257148,128480,-184000,139904,-170000⟩)
      (.leaf ⟨257624,146560,-182432,126816,-170560⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0301 : BoxCovered ⟨⟨-180224,-163840⟩,⟨163840,172032⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨261730,139904,-196352,115136,-152544⟩)
      (.leaf ⟨262276,186496,-202944,101216,-153152⟩)
      (.leaf ⟨260547,165088,-196832,114560,-159088⟩)
      (.leaf ⟨261039,187600,-194688,101408,-159664⟩))
      (.leaf ⟨266651,163536,-161008,81568,-158240⟩)
    (.branch
      (.leaf ⟨259320,166464,-189248,114176,-165424⟩)
      (.leaf ⟨259798,187648,-185824,101712,-165968⟩)
      (.leaf ⟨258092,166176,-180256,113968,-171552⟩)
      (.leaf ⟨258557,186944,-176704,102112,-172096⟩))
      (.leaf ⟨264434,197904,-154896,83136,-171184⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0302 : BoxCovered ⟨⟨-196608,-180224⟩,⟨172032,180224⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨254861,19904,-144000,166448,-174656⟩)
      (.leaf ⟨255483,111824,-175824,150672,-175984⟩)
      (.leaf ⟨253876,81840,-161360,163888,-180080⟩)
      (.leaf ⟨254306,112864,-168672,150384,-180592⟩))
    (.branch
      (.leaf ⟨255951,129312,-176288,138464,-175904⟩)
      (.leaf ⟨256413,147520,-175136,126144,-176448⟩)
      (.leaf ⟨254760,129872,-168720,137568,-181408⟩)
      (.leaf ⟨255208,146608,-166128,125760,-182064⟩))
    (.branch
      (.leaf ⟨252683,97840,-160560,161744,-185328⟩)
      (.leaf ⟨253136,113648,-161648,148800,-186048⟩) .outside
      (.leaf ⟨251971,113808,-154256,147952,-190992⟩))
      (.leaf ⟨258242,131888,-149248,132112,-188736⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0303 : BoxCovered ⟨⟨-180224,-163840⟩,⟨172032,180224⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨261337,163840,-154848,108592,-180416⟩)
      (.leaf ⟨262111,198672,-141328,85328,-183520⟩)
      (.leaf ⟨259024,164000,-141472,109552,-191408⟩)
      (.leaf ⟨259752,196544,-126912,87776,-195024⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile030 : BoxCovered ⟨⟨-196608,-163840⟩,⟨163840,180224⟩⟩ :=
  covered_branch tile0300 tile0301 tile0302 tile0303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile031 : BoxCovered ⟨⟨-163840,-131072⟩,⟨163840,180224⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨267463,226112,-144192,57088,-165888⟩)
      (.leaf ⟨268157,256192,-114688,29600,-175824⟩)
      (.leaf ⟨265189,231792,-133152,59008,-178304⟩)
      (.leaf ⟨265871,260240,-102464,32960,-188416⟩))
    (.branch
      (.leaf ⟨268737,295776,-81920,-2048,-189440⟩)
      (.leaf ⟨269179,300864,-34816,-22672,-210944⟩)
      (.leaf ⟨266444,286496,-65536,14032,-204720⟩)
      (.leaf ⟨266881,318816,-22528,-15040,-223104⟩))
    (.branch
      (.leaf ⟨262824,231920,-119584,61840,-190304⟩)
      (.leaf ⟨263550,286496,-98208,37616,-200576⟩)
      (.leaf ⟨260397,231232,-106496,65312,-201728⟩)
      (.leaf ⟨261024,274752,-80896,42736,-211968⟩))
    (.branch
      (.leaf ⟨263994,291600,-53248,13520,-215040⟩)
      (.leaf ⟨264433,317872,-8576,-10032,-234176⟩)
      (.leaf ⟨261470,296320,-40960,21152,-226176⟩)
      (.leaf ⟨261907,312080,4848,80,-244464⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile032 : BoxCovered ⟨⟨-196608,-163840⟩,⟨180224,196608⟩⟩ :=
  ⟨(.branch
    (.branch (.branch .outside
      (.leaf ⟨250816,113616,-146896,147008,-196000⟩) .outside .outside)
      (.leaf ⟨255967,132288,-136768,130464,-200032⟩) .outside
      (.leaf ⟨253707,132272,-125136,130736,-209408⟩))
    (.branch
      (.leaf ⟨256707,161872,-127504,110800,-201728⟩)
      (.leaf ⟨257376,192576,-112640,90384,-205744⟩)
      (.leaf ⟨254389,160336,-115280,112272,-211456⟩)
      (.leaf ⟨254988,189984,-100352,93120,-215760⟩))
    (.branch .outside
      (.leaf ⟨251472,129264,-112032,131376,-218192⟩) .outside .outside)
    (.branch
      (.leaf ⟨252098,154624,-101376,113904,-220608⟩)
      (.leaf ⟨252619,182688,-86784,95936,-225136⟩)
      (.leaf ⟨249816,150144,-89600,115680,-229232⟩)
      (.leaf ⟨250269,175488,-74560,98784,-233888⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile033 : BoxCovered ⟨⟨-163840,-131072⟩,⟨180224,196608⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨257953,225456,-92160,69488,-212608⟩)
      (.leaf ⟨258510,263952,-65536,48672,-222704⟩)
      (.leaf ⟨255511,216336,-77824,73680,-222704⟩)
      (.leaf ⟨255967,240864,-49152,54496,-232576⟩))
    (.branch
      (.leaf ⟨258902,279200,-26624,28560,-236320⟩)
      (.leaf ⟨259371,295952,16896,10016,-253680⟩)
      (.leaf ⟨256323,266512,-14336,36096,-245600⟩)
      (.leaf ⟨256811,282608,27648,19328,-261952⟩))
    (.branch
      (.leaf ⟨253063,209296,-65536,77824,-232048⟩)
      (.leaf ⟨253481,228256,-36864,60064,-241632⟩)
      (.leaf ⟨250653,198240,-53248,81888,-240752⟩)
      (.leaf ⟨250939,221152,-26624,65440,-250000⟩))
    (.branch
      (.leaf ⟨253740,254336,-3392,43232,-254064⟩)
      (.leaf ⟨254279,267296,36864,28016,-269392⟩)
      (.leaf ⟨251220,239616,6272,49968,-261776⟩)
      (.leaf ⟨251786,253872,45056,36112,-276128⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile03 : BoxCovered ⟨⟨-196608,-131072⟩,⟨163840,196608⟩⟩ :=
  covered_branch tile030 tile031 tile032 tile033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0 : BoxCovered ⟨⟨-262144,-131072⟩,⟨131072,196608⟩⟩ :=
  covered_branch tile00 tile01 tile02 tile03

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile100 : BoxCovered ⟨⟨-131072,-98304⟩,⟨131072,147456⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨279684,102176,-45280,139552,-192032⟩)
      (.leaf ⟨279684,125616,0,120400,-235104⟩)
      (.leaf ⟨279161,137888,-42496,84304,-180224⟩)
      (.leaf ⟨279155,158464,352,61936,-221360⟩))
    (.branch
      (.leaf ⟨279461,148480,69680,67104,-277488⟩)
      (.leaf ⟨278971,178640,138224,5968,-336048⟩)
      (.leaf ⟨278890,179952,83472,46432,-291104⟩)
      (.leaf ⟨278284,205408,164448,2416,-351760⟩))
    (.branch
      (.leaf ⟨278449,171472,-43008,35472,-176128⟩)
      (.leaf ⟨278448,189760,9168,480,-211296⟩)
      (.leaf ⟨277534,198720,-39040,-288,-179520⟩)
      (.leaf ⟨277547,218016,19888,-17744,-214880⟩))
    (.branch
      (.leaf ⟨278142,206672,98320,0,-282032⟩)
      (.leaf ⟨277424,223728,192496,0,-360944⟩)
      (.leaf ⟨277207,227904,112912,-33760,-278384⟩)
      (.leaf ⟨276390,234672,215952,-39984,-352800⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile101 : BoxCovered ⟨⟨-98304,-65536⟩,⟨131072,147456⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨279752,76288,109056,208,-398640⟩)
      (.leaf ⟨279173,47104,175888,0,-590144⟩)
      (.leaf ⟨278922,98416,163216,512,-433664⟩)
      (.leaf ⟨278347,39936,202416,24848,-594832⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile102 : BoxCovered ⟨⟨-131072,-98304⟩,⟨147456,163840⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨276398,228752,-33088,-20464,-188416⟩)
      (.leaf ⟨276440,242592,31008,-70480,-214496⟩)
      (.leaf ⟨275027,258592,-24576,-64192,-196608⟩)
      (.leaf ⟨275122,263616,41008,-82112,-229392⟩))
    (.branch
      (.leaf ⟨276083,243600,126064,-90944,-272592⟩)
      (.leaf ⟨275183,238992,232496,-98496,-344048⟩)
      (.leaf ⟨274769,254288,136992,-128496,-274816⟩)
      (.leaf ⟨273814,237408,241856,-152880,-337680⟩))
    (.branch
      (.leaf ⟨273410,282160,-13312,-57184,-210944⟩)
      (.leaf ⟨273588,280784,51968,-99808,-245760⟩)
      (.leaf ⟨271547,301312,-240,-57968,-224176⟩)
      (.leaf ⟨271838,294784,61984,-84848,-258048⟩))
      (.leaf ⟨276627,190784,139456,-11200,-306384⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile103 : BoxCovered ⟨⟨-98304,-65536⟩,⟨147456,163840⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨277483,172064,225312,0,-425040⟩)
      (.leaf ⟨277205,68096,238880,0,-587728⟩)
      (.leaf ⟨275341,191088,255600,-5152,-418800⟩)
      (.leaf ⟨275579,83440,264736,-15200,-565808⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile10 : BoxCovered ⟨⟨-131072,-65536⟩,⟨131072,163840⟩⟩ :=
  covered_branch tile100 tile101 tile102 tile103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile11 : BoxCovered ⟨⟨-65536,0⟩,⟨131072,163840⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨280266,-16320,51072,147456,-472832⟩)
      (.leaf ⟨279830,-93072,45456,285616,-346656⟩)
      (.leaf ⟨279865,-31728,74144,111920,-500736⟩)
      (.leaf ⟨279322,-116096,51200,220960,-327600⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile12 : BoxCovered ⟨⟨-131072,-65536⟩,⟨163840,196608⟩⟩ :=
  ⟨(.branch
    (.branch (.branch
      (.leaf ⟨269525,316976,14048,-48576,-236672⟩)
      (.leaf ⟨269876,306432,71008,-77600,-270336⟩)
      (.leaf ⟨267329,324352,28672,-38208,-247936⟩)
      (.leaf ⟨267704,314864,80896,-59776,-279040⟩))
      (.leaf ⟨273963,209120,159504,-59904,-318976⟩)
      (.leaf ⟨271002,242480,57344,-6912,-270336⟩)
      (.leaf ⟨270576,213632,169216,-45024,-335792⟩))
    (.branch
      (.leaf ⟨272668,182992,250064,-78400,-422464⟩)
      (.leaf ⟨273444,102272,281664,-23104,-520064⟩)
      (.leaf ⟨269597,170560,238496,-41504,-413424⟩)
      (.leaf ⟨270925,80896,277456,7296,-480624⟩))
    (.branch
      (.leaf ⟨267144,251920,81344,-3712,-288768⟩)
      (.leaf ⟨266737,207712,168240,-20240,-342288⟩)
      (.leaf ⟨262846,225344,92176,15056,-299952⟩)
      (.leaf ⟨262752,182768,161024,5200,-343024⟩))
    (.branch
      (.leaf ⟨266419,149552,225360,-9248,-399840⟩)
      (.leaf ⟨268010,62464,274528,31424,-449600⟩)
      (.leaf ⟨263463,124128,215920,15376,-388064⟩)
      (.leaf ⟨264956,44544,262832,48432,-424768⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile13 : BoxCovered ⟨⟨-65536,0⟩,⟨163840,196608⟩⟩ :=
  ⟨(.branch
      (.leaf ⟨278998,-49024,93216,122880,-457760⟩)
      (.leaf ⟨278168,-137120,55328,168464,-320016⟩)
    (.branch
      (.leaf ⟨269411,-43008,275632,99328,-474576⟩)
      (.leaf ⟨270078,-169808,194416,181024,-458768⟩)
      (.leaf ⟨266517,-57344,282000,101136,-440384⟩)
      (.leaf ⟨267360,-174208,199440,162368,-423712⟩))
      (.leaf ⟨276016,-155344,57920,155536,-297600⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile1 : BoxCovered ⟨⟨-131072,0⟩,⟨131072,196608⟩⟩ :=
  covered_branch tile10 tile11 tile12 tile13

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20 : BoxCovered ⟨⟨-262144,-196608⟩,⟨196608,229376⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile210 : BoxCovered ⟨⟨-196608,-163840⟩,⟨196608,212992⟩⟩ :=
  ⟨(.branch .outside
    (.branch
      (.leaf ⟨247592,144128,-78080,117536,-237376⟩)
      (.leaf ⟨247963,166880,-62976,101632,-242112⟩) .outside
      (.leaf ⟨245737,157504,-52320,104464,-249824⟩)) .outside .outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile211 : BoxCovered ⟨⟨-163840,-131072⟩,⟨196608,212992⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨248264,188112,-42496,85840,-248832⟩)
      (.leaf ⟨248473,208272,-16768,70560,-257712⟩)
      (.leaf ⟨245931,177216,-32752,89664,-256368⟩)
      (.leaf ⟨246060,194560,-8112,75440,-264880⟩))
      (.leaf ⟨258033,206464,32768,53024,-278384⟩)
    (.branch
      (.leaf ⟨243662,166384,-24144,93344,-263424⟩)
      (.leaf ⟨243709,181360,-704,80064,-271536⟩)
      (.leaf ⟨241460,156016,-16640,96880,-270048⟩)
      (.leaf ⟨241483,168896,5616,84432,-277744⟩))
      (.leaf ⟨253669,179024,41984,65040,-289632⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile212 : BoxCovered ⟨⟨-196608,-163840⟩,⟨212992,229376⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile213 : BoxCovered ⟨⟨-163840,-131072⟩,⟨212992,229376⟩⟩ :=
  ⟨(.branch
    (.branch .outside
      (.leaf ⟨239331,157136,10944,88544,-283552⟩) .outside .outside)
      (.leaf ⟨249201,159872,49472,75392,-299328⟩) .outside
      (.leaf ⟨244990,136624,52496,84224,-307904⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile21 : BoxCovered ⟨⟨-196608,-131072⟩,⟨196608,229376⟩⟩ :=
  covered_branch tile210 tile211 tile212 tile213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile22 : BoxCovered ⟨⟨-262144,-196608⟩,⟨229376,262144⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile23 : BoxCovered ⟨⟨-196608,-131072⟩,⟨229376,262144⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2 : BoxCovered ⟨⟨-262144,-131072⟩,⟨196608,262144⟩⟩ :=
  covered_branch tile20 tile21 tile22 tile23

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile30 : BoxCovered ⟨⟨-131072,-65536⟩,⟨196608,229376⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨258377,197744,98080,33184,-308032⟩)
      (.leaf ⟨258664,157616,155200,25552,-343152⟩)
      (.leaf ⟨253909,170176,99488,48240,-314672⟩)
      (.leaf ⟨254866,135008,150880,41792,-343200⟩))
    (.branch
      (.leaf ⟨260253,103264,207648,34144,-378320⟩)
      (.leaf ⟨261617,28672,246656,60304,-405264⟩)
      (.leaf ⟨256992,94720,221056,48400,-370576⟩)
      (.leaf ⟨257971,16384,244640,68464,-390240⟩))
    (.branch
      (.leaf ⟨249525,151200,102176,60704,-320368⟩)
      (.leaf ⟨251406,117216,147936,54704,-343472⟩)
      (.leaf ⟨245646,124928,96256,70960,-325520⟩)
      (.leaf ⟨247872,97296,138256,64944,-344176⟩))
    (.branch
      (.leaf ⟨253171,67712,184704,59168,-364736⟩)
      (.leaf ⟨254069,4672,222528,73952,-378976⟩)
      (.leaf ⟨249380,57312,184704,67296,-360640⟩)
      (.leaf ⟨250212,-4528,203888,77536,-370832⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile31 : BoxCovered ⟨⟨-65536,0⟩,⟨196608,229376⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨263182,-65536,264144,100624,-414432⟩)
      (.leaf ⟨264140,-164464,219376,146000,-398048⟩)
      (.leaf ⟨259521,-72704,250080,98736,-395040⟩)
      (.leaf ⟨260420,-160496,214256,131776,-379536⟩))
      (.leaf ⟨272773,-154080,53488,135488,-303040⟩)
    (.branch
      (.leaf ⟨255696,-74752,225504,96064,-380816⟩)
      (.leaf ⟨256462,-156704,197664,119456,-366512⟩)
      (.leaf ⟨251784,-75776,204432,93072,-370928⟩)
      (.leaf ⟨252434,-145552,174224,108816,-357728⟩))
      (.leaf ⟨268526,-151168,49152,119504,-311296⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile32 : BoxCovered ⟨⟨-131072,-65536⟩,⟨229376,262144⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨242393,107072,93120,79392,-330368⟩)
      (.leaf ⟨244302,82224,131376,73056,-345408⟩) .outside
      (.leaf ⟨240793,66816,120064,79456,-347200⟩))
    (.branch
      (.leaf ⟨245632,40960,158400,73392,-358128⟩)
      (.leaf ⟨246489,-11264,178752,79760,-365312⟩)
      (.leaf ⟨241890,30720,145776,77936,-356992⟩)
      (.leaf ⟨242818,-16384,160928,81008,-361952⟩)) .outside
    (.branch
      (.leaf ⟨238319,21376,128688,81280,-357168⟩)
      (.leaf ⟨239324,-19392,139664,81584,-360384⟩) .outside .outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile33 : BoxCovered ⟨⟨-65536,0⟩,⟨229376,262144⟩⟩ :=
  ⟨(.branch
    (.branch
      (.leaf ⟨247929,-73728,180512,89824,-363968⟩)
      (.leaf ⟨248444,-133424,152112,99664,-352272⟩)
      (.leaf ⟨244232,-68352,153600,86752,-360000⟩)
      (.leaf ⟨244557,-120880,131664,91776,-349408⟩))
    (.branch
      (.leaf ⟨247973,-177808,100112,104448,-330496⟩)
      (.leaf ⟨246680,-201216,34816,99760,-301392⟩)
      (.leaf ⟨243963,-158384,86320,92512,-331008⟩)
      (.leaf ⟨242621,-177568,29872,85552,-306944⟩))
    (.branch
      (.leaf ⟨240573,-64560,134352,83712,-357936⟩)
      (.leaf ⟨240808,-108960,113712,84976,-348576⟩)
      (.leaf ⟨237164,-58960,114480,80896,-357680⟩)
      (.leaf ⟨237282,-95280,95504,79104,-349344⟩))
    (.branch
      (.leaf ⟨240086,-140544,74240,82560,-332992⟩)
      (.leaf ⟨238713,-156336,25600,73840,-312992⟩)
      (.leaf ⟨236566,-121856,62464,74208,-336128⟩)
      (.leaf ⟨234985,-138016,22016,64112,-319408⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile3 : BoxCovered ⟨⟨-131072,0⟩,⟨196608,262144⟩⟩ :=
  covered_branch tile30 tile31 tile32 tile33

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile : BoxCovered ⟨⟨-262144,0⟩,⟨131072,262144⟩⟩ :=
  covered_branch tile0 tile1 tile2 tile3

end EHP.Certificates.SepticLeft
open EHP.Certificates EHP.Certificates.CriticalPair
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticLeft.caps j := by unfold EHP.Certificates.SepticLeft.caps; split <;> norm_num
  have inside : (⟨⟨-262144,0⟩,⟨131072,262144⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im]
    constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticLeft.tile
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticLeft.caps, Finset.sum_range_succ] at h ⊢
  exact h

