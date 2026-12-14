import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
## A centered interval certificate for the sextic, upper left half-height box

Adapted from the integer interval and quadtree lemmas of @bigdegenenergy
in lefttosolve2/open-math-agents PR #279877, under the Apache 2.0 license.
The centered divided-difference enclosure, the witness search and this
box certificate are new. All interval endpoints are integers, with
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

namespace EHP.Certificates.SexticLeft
open CriticalPair





def caps : ℕ → ℚ
  | 1 => 575/1000
  | 2 => 786/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 6 caps Limit box

end EHP.Certificates.SexticLeft

namespace EHP.Certificates.SexticLeft
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile00 : BoxCovered ⟨⟨-262144,-196608⟩,⟨0,32768⟩⟩ :=
  ⟨(.branch (.leaf ⟨264772,-151552,-17008,543024,11648⟩) (.leaf ⟨273292,-183168,-20480,604496,21808⟩) (.leaf ⟨268131,-146880,-51200,531968,32768⟩) (.branch (.leaf ⟨265732,-180912,-53824,580064,46560⟩) (.leaf ⟨270618,-196032,-53248,621616,63728⟩) (.leaf ⟨266838,-178192,-76320,571344,63664⟩) (.leaf ⟨271780,-175872,-71520,605568,85120⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile01 : BoxCovered ⟨⟨-196608,-131072⟩,⟨0,32768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨272509,-220048,-3936,695136,17936⟩) (.leaf ⟨275118,-223872,-4192,744000,22592⟩) (.leaf ⟨273378,-207360,-24784,689424,53344⟩) (.leaf ⟨275524,-40880,-7856,676608,50048⟩)) (.branch (.leaf ⟨275563,0,0,488704,1120⟩) (.leaf ⟨275563,0,0,377472,-4560⟩) (.leaf ⟨275563,0,0,474720,0⟩) (.leaf ⟨275563,0,0,351216,-18816⟩)) (.branch (.leaf ⟨274224,-167888,-46080,661232,81920⟩) (.leaf ⟨275552,-2784,-8912,578720,32768⟩) (.leaf ⟨274911,-113344,-51488,616688,98304⟩) (.leaf ⟨275538,0,-11472,392816,-26288⟩)) (.branch (.leaf ⟨275563,0,0,374112,-23664⟩) (.leaf ⟨275563,0,0,353632,-29648⟩) (.leaf ⟨275563,0,0,377200,-32560⟩) (.leaf ⟨275563,0,0,329392,-51760⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile020 : BoxCovered ⟨⟨-262144,-229376⟩,⟨32768,49152⟩⟩ :=
  ⟨(.branch (.leaf ⟨254598,-126992,-68976,516224,40912⟩) (.leaf ⟨261574,-152672,-85088,534592,57584⟩) (.leaf ⟨255862,-117904,-82064,508224,48096⟩) (.leaf ⟨262869,-145888,-104416,524080,67616⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile021 : BoxCovered ⟨⟨-229376,-196608⟩,⟨32768,49152⟩⟩ :=
  ⟨(.branch (.leaf ⟨268116,-172128,-98528,560080,79328⟩) (.leaf ⟨272846,-144560,-85168,568480,92752⟩) (.leaf ⟨269466,-153296,-112912,536096,85536⟩) (.branch (.leaf ⟨269538,-166304,-117888,570896,112144⟩) (.leaf ⟨271959,-147552,-108720,587824,130096⟩) (.leaf ⟨270076,-151472,-125760,563104,120992⟩) (.leaf ⟨272383,-120448,-114208,566256,130032⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile022 : BoxCovered ⟨⟨-262144,-229376⟩,⟨49152,65536⟩⟩ :=
  ⟨(.branch (.leaf ⟨257169,-107376,-93888,498976,54224⟩) (.leaf ⟨264360,-131696,-118768,504912,69712⟩) (.branch (.leaf ⟨249531,-93744,-95984,489104,52912⟩) (.leaf ⟨253386,-103792,-108080,493760,63504⟩) (.leaf ⟨250037,-87328,-101088,484016,54864⟩) (.leaf ⟨253943,-97056,-113312,488032,65904⟩)) (.branch (.leaf ⟨257298,-115008,-121808,499408,75440⟩) (.leaf ⟨261255,-127552,-137392,506032,88816⟩) (.leaf ⟨257903,-107536,-127504,492400,77680⟩) (.leaf ⟨261907,-119072,-143744,498560,92032⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0230 : BoxCovered ⟨⟨-229376,-212992⟩,⟨49152,57344⟩⟩ :=
  ⟨(.branch (.leaf ⟨263921,-156752,-136656,529632,94672⟩) (.leaf ⟨267593,-155632,-139280,540224,109888⟩) (.leaf ⟨264557,-148144,-144816,522016,99712⟩) (.leaf ⟨268177,-135984,-143968,529136,113280⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0231 : BoxCovered ⟨⟨-212992,-196608⟩,⟨49152,57344⟩⟩ :=
  ⟨(.branch (.leaf ⟨270569,-128816,-130976,550544,125600⟩) (.leaf ⟨272682,-79632,-113536,538672,121904⟩) (.leaf ⟨270965,-95728,-131168,528064,119296⟩) (.leaf ⟨272787,-24512,-103840,385360,4240⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0232 : BoxCovered ⟨⟨-229376,-212992⟩,⟨57344,65536⟩⟩ :=
  ⟨(.branch (.leaf ⟨265213,-137600,-150768,510784,100672⟩) (.leaf ⟨268691,-108368,-144560,515440,113008⟩) (.leaf ⟨265864,-117168,-152528,497664,98304⟩) (.branch (.leaf ⟨266112,-121392,-161968,512736,119008⟩) (.leaf ⟨267827,-99616,-156608,515056,125936⟩) (.leaf ⟨266360,-106432,-161088,508160,121088⟩) (.leaf ⟨267990,-77680,-153136,507424,124448⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0233 : BoxCovered ⟨⟨-212992,-196608⟩,⟨57344,65536⟩⟩ :=
  ⟨(.branch (.leaf ⟨271178,-54256,-125072,397328,16592⟩) (.branch (.leaf ⟨271393,-48608,-129872,524608,133440⟩) (.leaf ⟨272175,4416,-109856,373136,12176⟩) (.leaf ⟨271365,-4976,-119264,387328,23936⟩) (.leaf ⟨272049,25312,-105056,369760,12736⟩)) (.branch (.leaf ⟨269267,-67008,-146384,514224,129200⟩) (.leaf ⟨270419,-24272,-130784,460592,84160⟩) (.leaf ⟨269325,-40832,-140544,506144,127264⟩) (.leaf ⟨270316,9728,-121824,368000,13248⟩)) (.branch (.leaf ⟨271245,12352,-115552,368864,13216⟩) (.leaf ⟨271798,90864,-85312,312656,-26752⟩) (.leaf ⟨271042,80368,-94304,347696,0⟩) (.leaf ⟨271465,97088,-86240,96000,-174832⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile023 : BoxCovered ⟨⟨-229376,-196608⟩,⟨49152,65536⟩⟩ :=
  covered_branch tile0230 tile0231 tile0232 tile0233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile02 : BoxCovered ⟨⟨-262144,-196608⟩,⟨32768,65536⟩⟩ :=
  covered_branch tile020 tile021 tile022 tile023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile030 : BoxCovered ⟨⟨-196608,-163840⟩,⟨32768,49152⟩⟩ :=
  ⟨(.branch (.leaf ⟨275149,-41904,-47504,416320,0⟩) (.leaf ⟨275516,0,-15760,391872,-25280⟩) (.branch (.leaf ⟨273692,-96144,-96256,585680,135120⟩) (.leaf ⟨274691,-47824,-72240,409728,10176⟩) (.leaf ⟨273894,-65648,-93808,501024,83232⟩) (.leaf ⟨274643,5664,-64464,384896,-1920⟩)) (.branch (.leaf ⟨275097,16832,-46224,382480,-5648⟩) (.leaf ⟨275284,22448,-35504,364176,-24176⟩) (.leaf ⟨274974,32832,-46176,380208,-5808⟩) (.leaf ⟨275197,27744,-39008,146144,-153056⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile031 : BoxCovered ⟨⟨-163840,-131072⟩,⟨32768,49152⟩⟩ :=
  ⟨(.branch (.leaf ⟨275563,0,0,376064,-33936⟩) (.leaf ⟨275563,0,0,305568,-81488⟩) (.branch (.leaf ⟨275426,16672,-26400,128512,-162944⟩) (.leaf ⟨275510,20336,-14416,32704,-212304⟩) (.leaf ⟨275356,48112,-21696,29936,-215296⟩) (.leaf ⟨275408,84960,-656,0,-244496⟩)) (.leaf ⟨275563,0,0,122016,-206704⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0320 : BoxCovered ⟨⟨-196608,-180224⟩,⟨49152,57344⟩⟩ :=
  ⟨(.branch (.leaf ⟨273899,0,-82240,386416,656⟩) (.leaf ⟨274489,45568,-57344,381184,-960⟩) (.leaf ⟨273748,13632,-82000,381776,1856⟩) (.leaf ⟨274233,54080,-60864,213328,-109824⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0321 : BoxCovered ⟨⟨-180224,-163840⟩,⟨49152,57344⟩⟩ :=
  ⟨(.branch (.leaf ⟨274816,40144,-50384,177536,-134112⟩) (.leaf ⟨275074,69680,-29552,41584,-216688⟩) (.leaf ⟨274624,65664,-47200,54016,-211696⟩) (.leaf ⟨274789,109680,-23648,8080,-244208⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0322 : BoxCovered ⟨⟨-196608,-180224⟩,⟨57344,65536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨272721,53392,-89104,370656,11776⟩) (.leaf ⟨273045,75392,-78432,206192,-101280⟩) (.leaf ⟨272463,83168,-82160,244704,-75024⟩) (.leaf ⟨272805,88176,-76960,76640,-183792⟩)) (.branch (.leaf ⟨273332,106288,-63280,67200,-187392⟩) (.leaf ⟨273484,154912,-42080,20512,-216816⟩) (.leaf ⟨273032,151312,-49616,37648,-209392⟩) (.leaf ⟨273051,252368,-9040,-30208,-255536⟩)) (.branch (.leaf ⟨272179,88992,-83184,86272,-179648⟩) (.leaf ⟨272499,124512,-66400,45200,-208016⟩) (.leaf ⟨271859,106944,-79472,52672,-206336⟩) (.leaf ⟨272051,209808,-36944,0,-243024⟩)) (.branch (.leaf ⟨272594,232528,-22416,-10512,-246848⟩) (.leaf ⟨272464,321120,11008,-61984,-284208⟩) (.leaf ⟨271967,310528,1136,-48208,-279424⟩) (.leaf ⟨271803,331984,13600,-76672,-303856⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0323 : BoxCovered ⟨⟨-180224,-163840⟩,⟨57344,65536⟩⟩ :=
  ⟨(.branch (.leaf ⟨274248,119824,-33152,42704,-226528⟩) (.leaf ⟨274294,208640,12416,-30928,-289792⟩) (.leaf ⟨273625,210800,0,-10656,-280400⟩) (.leaf ⟨273525,289312,40960,-72864,-338272⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile032 : BoxCovered ⟨⟨-196608,-163840⟩,⟨49152,65536⟩⟩ :=
  covered_branch tile0320 tile0321 tile0322 tile0323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile033 : BoxCovered ⟨⟨-163840,-131072⟩,⟨49152,65536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨275161,103232,-11008,0,-246544⟩) (.leaf ⟨275181,157248,19008,-43008,-291248⟩) (.leaf ⟨274799,196064,21184,-44192,-294496⟩) (.leaf ⟨274770,237920,49712,-76080,-318208⟩)) (.leaf ⟨275563,0,0,60272,-275088⟩) (.branch (.leaf ⟨274213,275680,49152,-74736,-329728⟩) (.leaf ⟨274220,286768,65536,-91680,-348272⟩) (.leaf ⟨273492,333840,65536,-83520,-350208⟩) (.leaf ⟨273568,329120,81920,-99312,-379328⟩)) (.leaf ⟨275551,29760,7168,39664,-326080⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile03 : BoxCovered ⟨⟨-196608,-131072⟩,⟨32768,65536⟩⟩ :=
  covered_branch tile030 tile031 tile032 tile033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile0 : BoxCovered ⟨⟨-262144,-131072⟩,⟨0,65536⟩⟩ :=
  covered_branch tile00 tile01 tile02 tile03

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile1 : BoxCovered ⟨⟨-131072,0⟩,⟨0,65536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨275563,0,0,311296,-25568⟩) (.leaf ⟨275563,0,0,511072,-3376⟩) (.leaf ⟨275563,0,0,324944,-73264⟩) (.leaf ⟨275563,0,0,289504,-161328⟩)) (.leaf ⟨275563,0,0,196000,-99040⟩) (.branch (.branch (.leaf ⟨275563,0,0,267776,-129232⟩) (.leaf ⟨275563,0,0,257568,-181824⟩) (.leaf ⟨275563,0,0,128160,-221520⟩) (.leaf ⟨275563,-704,1280,266880,-217792⟩)) (.leaf ⟨275563,0,0,351456,-260992⟩) (.branch (.leaf ⟨275563,0,0,93392,-295728⟩) (.leaf ⟨275554,0,10240,159104,-311296⟩) (.leaf ⟨275559,2528,7616,60928,-374400⟩) (.leaf ⟨275514,4608,24320,99776,-375360⟩)) (.leaf ⟨275563,0,0,426720,-321120⟩)) (.leaf ⟨275563,0,0,196208,-289136⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2000 : BoxCovered ⟨⟨-262144,-245760⟩,⟨65536,73728⟩⟩ :=
  ⟨(.branch .outside (.leaf ⟨254506,-89440,-118560,481776,67568⟩) .outside (.leaf ⟨255067,-81488,-123312,475344,68816⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2001 : BoxCovered ⟨⟨-245760,-229376⟩,⟨65536,73728⟩⟩ :=
  ⟨(.branch (.leaf ⟨258523,-99344,-133040,485984,80480⟩) (.leaf ⟨262578,-110256,-149552,487408,90096⟩) (.leaf ⟨259149,-90432,-138304,477536,80224⟩) (.branch (.leaf ⟨259095,-100592,-149264,483728,92560⟩) (.leaf ⟨261218,-105696,-158432,485376,99328⟩) (.leaf ⟨259399,-96192,-151616,480144,93984⟩) (.leaf ⟨261534,-100736,-161088,481312,100384⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2002 : BoxCovered ⟨⟨-262144,-245760⟩,⟨73728,81920⟩⟩ :=
  ⟨(.branch .outside (.branch (.leaf ⟨251199,-74208,-122480,470576,67552⟩) (.leaf ⟨253303,-78352,-129536,471520,73424⟩) (.leaf ⟨251442,-70224,-124384,467456,68096⟩) (.leaf ⟨253562,-74480,-131344,468192,73952⟩)) .outside (.branch (.leaf ⟨251681,-66560,-125952,463968,67936⟩) (.leaf ⟨253822,-70384,-133136,464272,73360⟩) .outside (.leaf ⟨254081,-65744,-135040,461056,73968⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20030 : BoxCovered ⟨⟨-245760,-237568⟩,⟨73728,77824⟩⟩ :=
  ⟨(.branch (.leaf ⟨255424,-82416,-137232,472640,79680⟩) (.leaf ⟨257558,-86720,-145408,474560,87392⟩) (.leaf ⟨255700,-78096,-139264,469248,80480⟩) (.leaf ⟨257850,-82000,-147632,470512,87520⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20031 : BoxCovered ⟨⟨-237568,-229376⟩,⟨73728,77824⟩⟩ :=
  ⟨(.branch (.leaf ⟨259702,-90944,-154304,475328,93344⟩) (.leaf ⟨261838,-84512,-158992,475840,99008⟩) (.leaf ⟨260010,-86080,-156544,470736,92848⟩) (.branch (.leaf ⟨260136,-91088,-162736,474336,101072⟩) (.leaf ⟨261210,-78160,-161664,475008,104832⟩) (.leaf ⟨260284,-82032,-161360,472128,101184⟩) (.leaf ⟨261309,-57600,-156480,472640,104768⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20032 : BoxCovered ⟨⟨-245760,-237568⟩,⟨77824,81920⟩⟩ :=
  ⟨(.branch (.leaf ⟨255977,-73424,-141312,465280,80192⟩) (.leaf ⟨258143,-77216,-149696,465920,86480⟩) (.leaf ⟨256253,-68896,-143104,461248,79616⟩) (.branch (.leaf ⟨256312,-73664,-148480,463904,87008⟩) (.leaf ⟨257418,-75520,-152832,464320,90544⟩) (.leaf ⟨256451,-71376,-149344,461888,86912⟩) (.leaf ⟨257563,-69552,-152736,448432,78784⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20033 : BoxCovered ⟨⟨-237568,-229376⟩,⟨77824,81920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨258233,-82048,-155488,468992,94208⟩) (.leaf ⟨259337,-84016,-160128,469376,97568⟩) (.leaf ⟨258380,-79744,-156416,466768,94000⟩) (.leaf ⟨259471,-66480,-156016,467184,97520⟩)) (.branch (.leaf ⟨260400,-62288,-156464,469792,101024⟩) (.leaf ⟨261352,-33936,-150480,356864,7936⟩) (.leaf ⟨260455,-38832,-150688,356528,6864⟩) (.leaf ⟨261303,3808,-140688,354416,7696⟩)) (.branch (.leaf ⟨258524,-69552,-154960,464656,93968⟩) (.leaf ⟨259537,-38048,-149104,356000,5872⟩) (.leaf ⟨258602,-36800,-147200,355824,4624⟩) (.leaf ⟨259500,2384,-139360,353824,5376⟩)) (.branch (.leaf ⟨260413,3072,-140128,354192,6512⟩) (.leaf ⟨261197,58288,-126560,172640,-136368⟩) (.branch (.leaf ⟨259599,3936,-141344,352304,6400⟩) (.leaf ⟨259977,71264,-125728,176176,-133712⟩) (.leaf ⟨259512,70144,-125856,178560,-132864⟩) (.leaf ⟨259838,102320,-118416,117952,-179776⟩)) (.leaf ⟨260939,91216,-118240,116000,-182416⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2003 : BoxCovered ⟨⟨-245760,-229376⟩,⟨73728,81920⟩⟩ :=
  covered_branch tile20030 tile20031 tile20032 tile20033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile200 : BoxCovered ⟨⟨-262144,-229376⟩,⟨65536,81920⟩⟩ :=
  covered_branch tile2000 tile2001 tile2002 tile2003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20100 : BoxCovered ⟨⟨-229376,-221184⟩,⟨65536,69632⟩⟩ :=
  ⟨(.branch (.leaf ⟨262700,-121344,-162144,497440,106272⟩) (.leaf ⟨264753,-111968,-163872,500176,114128⟩) (.leaf ⟨263020,-116064,-164912,491776,105728⟩) (.leaf ⟨265010,-94416,-161504,493488,112560⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20101 : BoxCovered ⟨⟨-221184,-212992⟩,⟨65536,69632⟩⟩ :=
  ⟨(.branch (.leaf ⟨266568,-86816,-158192,502320,121392⟩) (.leaf ⟨268084,-55072,-148512,501136,124304⟩) (.leaf ⟨266707,-57840,-151728,493696,117408⟩) (.leaf ⟨268073,-4784,-134512,366160,12336⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20102 : BoxCovered ⟨⟨-229376,-221184⟩,⟨69632,73728⟩⟩ :=
  ⟨(.branch (.leaf ⟨263326,-100480,-163072,486736,105824⟩) (.leaf ⟨265203,-68544,-155936,487696,111888⟩) (.leaf ⟨263576,-77408,-158336,481152,104832⟩) (.leaf ⟨265292,-37808,-148192,364288,10240⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20103 : BoxCovered ⟨⟨-221184,-212992⟩,⟨69632,73728⟩⟩ :=
  ⟨(.branch (.leaf ⟨266751,-22768,-142416,364928,11648⟩) (.branch (.leaf ⟨266927,-17024,-145072,491408,126176⟩) (.leaf ⟨267528,9680,-136176,359584,14688⟩) (.leaf ⟨266864,8512,-137808,359216,14064⟩) (.leaf ⟨267427,44544,-125424,357520,14576⟩)) (.branch (.leaf ⟨265474,-34208,-151744,488208,122704⟩) (.leaf ⟨266168,7376,-139040,358832,13392⟩) (.leaf ⟨265441,0,-141936,358576,12560⟩) (.leaf ⟨266084,18704,-135904,356672,13248⟩)) (.branch (.leaf ⟨266774,31056,-131008,357024,14000⟩) (.leaf ⟨267225,89024,-112064,174224,-124768⟩) (.leaf ⟨266584,86832,-114112,197200,-109232⟩) (.leaf ⟨266961,136400,-97792,130992,-158592⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2010 : BoxCovered ⟨⟨-229376,-212992⟩,⟨65536,73728⟩⟩ :=
  covered_branch tile20100 tile20101 tile20102 tile20103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20110 : BoxCovered ⟨⟨-212992,-204800⟩,⟨65536,69632⟩⟩ :=
  ⟨(.branch (.leaf ⟨269260,1248,-129120,367040,12992⟩) (.leaf ⟨270152,48144,-110272,364000,13632⟩) (.leaf ⟨269115,20640,-123952,362880,13264⟩) (.branch (.leaf ⟨269164,92640,-104496,306608,-24816⟩) (.leaf ⟨269455,116960,-95184,112816,-162752⟩) (.leaf ⟨268950,114560,-98176,117888,-160400⟩) (.leaf ⟨269215,120112,-95024,68528,-195440⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20111 : BoxCovered ⟨⟨-204800,-196608⟩,⟨65536,69632⟩⟩ :=
  ⟨(.branch (.leaf ⟨270680,104656,-88400,105920,-170000⟩) (.leaf ⟨271112,103712,-86368,59920,-204240⟩) (.leaf ⟨270274,111088,-88688,67280,-202032⟩) (.leaf ⟨270677,184960,-57616,37904,-224224⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20112 : BoxCovered ⟨⟨-212992,-204800⟩,⟨69632,73728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨268044,59328,-119120,357904,15168⟩) (.leaf ⟨268410,95584,-106432,129104,-153920⟩) (.leaf ⟨267834,91120,-109728,150656,-140256⟩) (.leaf ⟨268144,128480,-96736,98384,-178432⟩)) (.leaf ⟨269341,119104,-90432,82224,-194784⟩) (.branch (.leaf ⟨267567,132304,-97200,117536,-166688⟩) (.leaf ⟨267863,136576,-94736,77632,-195120⟩) (.leaf ⟨267267,135792,-96912,81600,-194032⟩) (.leaf ⟨267476,241584,-63312,22208,-237328⟩)) (.leaf ⟨268851,129088,-88256,77008,-203200⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20113 : BoxCovered ⟨⟨-204800,-196608⟩,⟨69632,73728⟩⟩ :=
  ⟨(.branch (.leaf ⟨269828,157728,-72928,65360,-208416⟩) (.leaf ⟨269965,277696,-28256,-10288,-265456⟩) (.leaf ⟨269087,265216,-38064,0,-261952⟩) (.leaf ⟨269077,298336,-21504,-31152,-289552⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2011 : BoxCovered ⟨⟨-212992,-196608⟩,⟨65536,73728⟩⟩ :=
  covered_branch tile20110 tile20111 tile20112 tile20113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20120 : BoxCovered ⟨⟨-229376,-221184⟩,⟨73728,77824⟩⟩ :=
  ⟨(.branch (.leaf ⟨263709,-46656,-150816,363328,8832⟩) (.branch (.leaf ⟨263889,-46784,-155632,481824,115872⟩) (.leaf ⟨264682,-5376,-143888,358208,11760⟩) (.leaf ⟨263893,-13776,-146400,357872,10880⟩) (.leaf ⟨264604,7328,-140512,355904,11616⟩)) (.branch (.leaf ⟨262194,-52384,-156032,475520,108352⟩) (.leaf ⟨263073,-21344,-148336,357456,10000⟩) (.leaf ⟨262225,-28032,-149680,357184,8976⟩) (.leaf ⟨263007,5456,-141104,355200,9728⟩)) (.branch (.leaf ⟨263820,6368,-140944,355424,10784⟩) (.leaf ⟨264466,79712,-119520,229456,-88096⟩) (.leaf ⟨263695,70512,-122736,223312,-93808⟩) (.leaf ⟨264217,104192,-112672,150448,-150112⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20121 : BoxCovered ⟨⟨-221184,-212992⟩,⟨73728,77824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨265360,8352,-139824,356192,12528⟩) (.leaf ⟨265911,84704,-116064,211680,-99520⟩) (.leaf ⟨265205,82560,-117808,221904,-92816⟩) (.leaf ⟨265658,129776,-103008,143744,-152160⟩)) (.branch (.leaf ⟨266326,140576,-98368,138768,-154368⟩) (.leaf ⟨266642,139952,-97456,85552,-192928⟩) (.leaf ⟨265987,143776,-97696,89520,-191856⟩) (.leaf ⟨266258,233552,-70608,31328,-235056⟩)) (.branch (.leaf ⟨264955,116112,-108240,148672,-149936⟩) (.leaf ⟨265300,148000,-98144,93408,-190688⟩) (.leaf ⟨264580,152224,-98528,97440,-189728⟩) (.leaf ⟨264894,222384,-77792,36432,-235728⟩)) (.branch (.leaf ⟨265594,227408,-74432,34448,-234960⟩) (.leaf ⟨265710,276224,-60288,6160,-257696⟩) (.leaf ⟨265033,269584,-64000,9296,-257840⟩) (.leaf ⟨265142,273232,-58368,-2448,-268832⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20122 : BoxCovered ⟨⟨-229376,-221184⟩,⟨77824,81920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨262168,4608,-141008,354752,8768⟩) (.leaf ⟨262892,62896,-125200,180304,-127408⟩) (.leaf ⟨262059,59824,-126192,167808,-138288⟩) (.leaf ⟨262641,90192,-117920,108160,-184496⟩)) (.branch (.leaf ⟨263445,94576,-116144,137136,-161456⟩) (.leaf ⟨263828,156096,-98624,101312,-188576⟩) (.leaf ⟨263041,160320,-98880,105280,-187584⟩) (.leaf ⟨263386,208816,-84608,37088,-239904⟩)) (.branch (.leaf ⟨261806,92240,-117776,112080,-183440⟩) (.leaf ⟨262219,164096,-98816,109152,-186464⟩) (.leaf ⟨261361,168368,-98992,113072,-185456⟩) (.leaf ⟨261718,228272,-83808,35008,-246544⟩)) (.branch (.leaf ⟨262576,204720,-87056,36208,-243040⟩) (.leaf ⟨262779,250224,-74240,16704,-259984⟩) (.leaf ⟨261953,243856,-77312,18784,-261120⟩) (.leaf ⟨262174,249392,-72576,10320,-269824⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20123 : BoxCovered ⟨⟨-221184,-212992⟩,⟨77824,81920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨264158,217008,-81008,37296,-237376⟩) (.leaf ⟨264319,263120,-67584,12032,-258304⟩) (.leaf ⟨263568,257264,-71168,14496,-259024⟩) (.leaf ⟨263730,261104,-65728,3776,-269376⟩)) (.leaf ⟨265719,255920,-57136,14512,-263168⟩) (.branch (.leaf ⟨262970,255776,-69376,7088,-269552⟩) (.leaf ⟨263145,259616,-64000,256,-277056⟩) (.leaf ⟨262379,254304,-67584,4112,-276848⟩) (.leaf ⟨262567,258432,-62336,-800,-282912⟩)) (.leaf ⟨264629,258240,-53760,0,-283824⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2012 : BoxCovered ⟨⟨-229376,-212992⟩,⟨73728,81920⟩⟩ :=
  covered_branch tile20120 tile20121 tile20122 tile20123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2013 : BoxCovered ⟨⟨-212992,-196608⟩,⟨73728,81920⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨266885,235104,-67632,27200,-235888⟩) (.leaf ⟨266961,287792,-52096,0,-257456⟩) (.leaf ⟨266352,281712,-56192,2640,-257872⟩) (.leaf ⟨266414,286704,-50688,-10304,-269616⟩)) (.leaf ⟨268087,253760,-47136,1056,-264784⟩) (.leaf ⟨266968,262832,-50304,8640,-263312⟩) (.leaf ⟨267093,280992,-38656,-13200,-284880⟩)) (.branch (.leaf ⟨268145,290064,-30208,-21744,-286928⟩) (.leaf ⟨268175,300528,-19328,-38512,-305232⟩) (.leaf ⟨267189,288368,-27648,-28864,-302448⟩) (.leaf ⟨267271,296032,-16608,-40384,-317536⟩)) (.branch (.leaf ⟨265925,270432,-46592,-5488,-283456⟩) (.leaf ⟨266092,278416,-35840,-19760,-300016⟩) (.leaf ⟨264887,264272,-43008,-11168,-297968⟩) (.leaf ⟨265103,274208,-32768,-20784,-311456⟩)) (.branch (.leaf ⟨266243,282496,-24640,-30384,-314368⟩) (.leaf ⟨266371,292096,-13888,-39376,-328064⟩) (.leaf ⟨265299,281504,-22016,-29088,-324480⟩) (.leaf ⟨265480,289888,-11200,-36592,-337472⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile201 : BoxCovered ⟨⟨-229376,-196608⟩,⟨65536,81920⟩⟩ :=
  covered_branch tile2010 tile2011 tile2012 tile2013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20200 : BoxCovered ⟨⟨-262144,-253952⟩,⟨81920,86016⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20201 : BoxCovered ⟨⟨-253952,-245760⟩,⟨81920,86016⟩⟩ :=
  ⟨(.branch .outside (.branch (.leaf ⟨252165,-62864,-133760,458944,73680⟩) (.leaf ⟨253266,-64384,-137664,459184,76912⟩) (.leaf ⟨252291,-61344,-134224,457248,73760⟩) (.leaf ⟨253393,-62336,-138368,457360,76832⟩)) .outside (.branch (.leaf ⟨252411,-58704,-135184,455456,73632⟩) (.leaf ⟨253521,-60064,-139136,450480,72784⟩) (.leaf ⟨252534,-56544,-135872,360176,-336⟩) (.leaf ⟨253661,-42928,-137392,356448,-1024⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20202 : BoxCovered ⟨⟨-262144,-253952⟩,⟨86016,90112⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20203 : BoxCovered ⟨⟨-253952,-245760⟩,⟨86016,90112⟩⟩ :=
  ⟨(.branch .outside (.branch .outside (.branch (.leaf ⟨252705,-55728,-138768,355152,-1616⟩) (.leaf ⟨253260,-31024,-136800,354176,-1280⟩) (.leaf ⟨252751,-9136,-132576,311216,-35920⟩) (.leaf ⟨253239,-1456,-132496,208736,-118240⟩)) .outside (.branch (.leaf ⟨252715,-1632,-131552,210992,-117648⟩) (.leaf ⟨253150,54464,-124112,144512,-170992⟩) (.leaf ⟨252600,53472,-123632,146480,-170672⟩) (.leaf ⟨252965,114608,-114720,109904,-200144⟩))) .outside (.branch .outside (.branch (.leaf ⟨252315,171952,-106832,65616,-237024⟩) (.leaf ⟨252580,178096,-105072,55136,-245840⟩) .outside (.leaf ⟨252248,177360,-103712,56048,-246736⟩)) .outside (.leaf ⟨252640,174144,-101952,58272,-247088⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2020 : BoxCovered ⟨⟨-262144,-245760⟩,⟨81920,90112⟩⟩ :=
  covered_branch tile20200 tile20201 tile20202 tile20203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202100 : BoxCovered ⟨⟨-245760,-241664⟩,⟨81920,83968⟩⟩ :=
  ⟨(.branch (.leaf ⟨254371,-65920,-141696,459392,80128⟩) (.leaf ⟨255480,-67504,-145856,459728,83632⟩) (.leaf ⟨254504,-64000,-142336,457632,80288⟩) (.leaf ⟨255616,-65280,-146624,357056,1536⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202101 : BoxCovered ⟨⟨-241664,-237568⟩,⟨81920,83968⟩⟩ :=
  ⟨(.branch (.leaf ⟨256592,-69104,-150160,390576,29520⟩) (.leaf ⟨257651,-35552,-145168,355456,3456⟩) (.leaf ⟨256684,-34304,-142976,355168,2208⟩) (.branch (.leaf ⟨256776,-37968,-146096,353824,3136⟩) (.leaf ⟨257257,1328,-138784,352752,3536⟩) (.leaf ⟨256765,1056,-138112,339888,-7216⟩) (.leaf ⟨257215,35408,-131728,190304,-127072⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202102 : BoxCovered ⟨⟨-245760,-241664⟩,⟨83968,86016⟩⟩ :=
  ⟨(.branch (.leaf ⟨254635,-61504,-143200,356832,224⟩) (.leaf ⟨255704,-29104,-139904,354704,1024⟩) (.branch (.leaf ⟨253700,-60320,-142336,405424,40144⟩) (.leaf ⟨254268,-44976,-141456,354336,128⟩) (.leaf ⟨253768,-36272,-138800,354208,-544⟩) (.leaf ⟨254278,-1088,-134304,311216,-33872⟩)) (.branch (.leaf ⟨254792,-21584,-138736,353280,512⟩) (.leaf ⟨255263,304,-135840,199584,-122480⟩) (.leaf ⟨254756,10320,-133216,201872,-121824⟩) (.leaf ⟨255164,59408,-125216,136976,-173488⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202103 : BoxCovered ⟨⟨-241664,-237568⟩,⟨83968,86016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨255793,-26544,-141680,353408,1920⟩) (.leaf ⟨256269,784,-137392,286640,-51088⟩) (.leaf ⟨255768,544,-136624,219216,-105792⟩) (.leaf ⟨256205,57264,-126528,175024,-141344⟩)) (.branch (.leaf ⟨256716,47024,-128944,192640,-126336⟩) (.leaf ⟨257085,64624,-125776,129504,-176224⟩) (.leaf ⟨256579,80816,-122288,131456,-175760⟩) (.leaf ⟨256830,171952,-105248,78768,-217472⟩)) (.branch (.leaf ⟨255687,60480,-125552,159824,-154496⟩) (.leaf ⟨256058,98224,-118736,133392,-175264⟩) (.leaf ⟨255505,147376,-110208,135408,-174960⟩) (.leaf ⟨255748,171952,-105280,50064,-243472⟩)) (.branch (.leaf ⟨256294,171952,-105280,59664,-234096⟩) (.leaf ⟨256492,204464,-99296,42512,-248848⟩) (.leaf ⟨255943,200928,-99904,41312,-251536⟩) (.leaf ⟨256159,203632,-98032,37456,-255568⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20210 : BoxCovered ⟨⟨-245760,-237568⟩,⟨81920,86016⟩⟩ :=
  covered_branch tile202100 tile202101 tile202102 tile202103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202110 : BoxCovered ⟨⟨-237568,-233472⟩,⟨81920,83968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨257747,-35776,-147536,389200,33088⟩) (.leaf ⟨258226,0,-140448,353120,4752⟩) (.leaf ⟨257744,1616,-139424,352976,4128⟩) (.leaf ⟨258188,20560,-135920,225360,-97568⟩)) (.branch (.leaf ⟨258666,20560,-136432,278448,-54656⟩) (.leaf ⟨259040,69008,-125904,180944,-132016⟩) (.leaf ⟨258562,67936,-126016,183312,-131200⟩) (.leaf ⟨258884,126896,-113248,121968,-178928⟩)) (.branch (.leaf ⟨257704,18512,-135792,187968,-127856⟩) (.leaf ⟨258076,66816,-125968,140368,-165600⟩) (.leaf ⟨257584,65728,-125920,127488,-176576⟩) (.leaf ⟨257894,130992,-112432,125952,-178080⟩)) (.branch (.leaf ⟨258393,130992,-112448,123968,-178512⟩) (.leaf ⟨258596,180288,-102464,62544,-226704⟩) (.leaf ⟨258089,188336,-101312,53664,-235136⟩) (.leaf ⟨258278,212912,-95648,38448,-248112⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202111 : BoxCovered ⟨⟨-233472,-229376⟩,⟨81920,83968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨259368,106416,-117520,119968,-179360⟩) (.leaf ⟨259578,176304,-102576,99952,-195152⟩) (.leaf ⟨259092,178304,-102528,78928,-212624⟩) (.leaf ⟨259284,212912,-94864,41424,-242672⟩)) (.leaf ⟨260466,172448,-99008,116928,-184384⟩) (.leaf ⟨259531,176528,-98976,84656,-211552⟩) (.leaf ⟨259894,225184,-87040,33152,-253536⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202112 : BoxCovered ⟨⟨-237568,-233472⟩,⟨83968,86016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨257387,130992,-112384,121776,-182384⟩) (.leaf ⟨257569,196528,-100144,48112,-241072⟩) (.leaf ⟨257035,203696,-99232,44624,-245472⟩) (.leaf ⟨257233,210880,-96704,37248,-252336⟩)) (.leaf ⟨258557,180464,-98816,58768,-234304⟩) (.leaf ⟨257542,184352,-98592,47104,-246480⟩) (.leaf ⟨257929,211616,-91008,33616,-259248⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202113 : BoxCovered ⟨⟨-233472,-229376⟩,⟨83968,86016⟩⟩ :=
  ⟨(.branch (.leaf ⟨258929,218416,-89152,33040,-256608⟩) (.leaf ⟨259259,223904,-84992,25184,-264816⟩) (.leaf ⟨258290,217056,-87008,27632,-265936⟩) (.leaf ⟨258629,221856,-82656,23120,-271456⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20211 : BoxCovered ⟨⟨-237568,-229376⟩,⟨81920,86016⟩⟩ :=
  covered_branch tile202110 tile202111 tile202112 tile202113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202120 : BoxCovered ⟨⟨-245760,-241664⟩,⟨86016,88064⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨253761,-1280,-133424,206480,-118800⟩) (.leaf ⟨254237,24496,-130032,204144,-121216⟩) (.leaf ⟨253702,40880,-126704,164944,-153648⟩) (.leaf ⟨254100,71088,-122320,140928,-172752⟩)) (.branch (.leaf ⟨254635,58400,-124944,138976,-173168⟩) (.leaf ⟨254934,171952,-106480,137376,-174576⟩) (.leaf ⟨254364,171952,-106352,54736,-242112⟩) (.leaf ⟨254586,191168,-102656,45360,-250672⟩)) (.branch (.leaf ⟨253546,90032,-118816,142912,-172432⟩) (.leaf ⟨253784,171952,-106192,54352,-243856⟩) (.leaf ⟨253176,181472,-104864,52480,-246800⟩) (.leaf ⟨253431,184192,-103296,50752,-248672⟩)) (.branch (.leaf ⟨254012,187728,-103040,48064,-249664⟩) (.leaf ⟨254253,190352,-101328,46320,-251616⟩) (.leaf ⟨253680,186944,-101712,49024,-250592⟩) (.leaf ⟨253922,189664,-100064,47296,-252528⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202121 : BoxCovered ⟨⟨-241664,-237568⟩,⟨86016,88064⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨255155,194752,-102272,45936,-248576⟩) (.leaf ⟨255385,197424,-100464,40864,-253664⟩) (.leaf ⟨254820,193936,-100960,43600,-252640⟩) (.leaf ⟨255052,196624,-99184,41840,-254640⟩)) (.leaf ⟨256483,194480,-97152,42464,-253408⟩) (.leaf ⟨255384,192864,-97536,44240,-254832⟩) (.leaf ⟨255829,198080,-93952,40768,-258912⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202122 : BoxCovered ⟨⟨-245760,-241664⟩,⟨88064,90112⟩⟩ :=
  ⟨(.branch (.leaf ⟨253800,180800,-101568,53040,-248976⟩) (.leaf ⟨254280,186064,-98368,49632,-252800⟩) (.leaf ⟨253150,179408,-98992,54912,-250800⟩) (.leaf ⟨253636,185280,-96192,51552,-254624⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202123 : BoxCovered ⟨⟨-241664,-237568⟩,⟨88064,90112⟩⟩ :=
  ⟨(.branch (.leaf ⟨254735,191696,-95216,46208,-256784⟩) (.leaf ⟨255186,196704,-91616,42816,-260832⟩) (.leaf ⟨254097,190032,-92672,48208,-258576⟩) (.leaf ⟨254550,195008,-89152,44880,-262624⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20212 : BoxCovered ⟨⟨-245760,-237568⟩,⟨86016,90112⟩⟩ :=
  covered_branch tile202120 tile202121 tile202122 tile202123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20213 : BoxCovered ⟨⟨-237568,-229376⟩,⟨86016,90112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨256895,204912,-92640,35216,-261088⟩) (.leaf ⟨257289,210944,-89088,31696,-265392⟩) (.leaf ⟨256252,203264,-90240,37328,-263072⟩) (.leaf ⟨256652,208528,-86448,33888,-267392⟩)) (.branch (.leaf ⟨257658,214736,-84496,28208,-269824⟩) (.leaf ⟨258010,221104,-80816,24720,-274384⟩) (.leaf ⟨257031,213520,-82432,30464,-271824⟩) (.leaf ⟨257391,217856,-78080,27056,-276336⟩)) (.branch (.leaf ⟨255616,201920,-88000,39440,-265024⟩) (.leaf ⟨256025,206432,-83968,36080,-269328⟩) (.leaf ⟨254987,200368,-85680,41568,-266816⟩) (.leaf ⟨255404,205344,-81920,38272,-271120⟩)) (.leaf ⟨258108,209808,-75776,32224,-277024⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2021 : BoxCovered ⟨⟨-245760,-229376⟩,⟨81920,90112⟩⟩ :=
  covered_branch tile20210 tile20211 tile20212 tile20213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2022 : BoxCovered ⟨⟨-262144,-245760⟩,⟨90112,98304⟩⟩ :=
  ⟨(.branch .outside (.branch .outside (.branch .outside (.leaf ⟨251993,172992,-99456,60096,-248768⟩) .outside (.leaf ⟨251353,171904,-97024,61936,-250416⟩)) .outside .outside) .outside .outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20230 : BoxCovered ⟨⟨-245760,-237568⟩,⟨90112,94208⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨252508,178384,-96640,56784,-252480⟩) (.leaf ⟨252999,183712,-93632,53488,-256288⟩) (.leaf ⟨251873,177152,-94208,58672,-254112⟩) (.leaf ⟨252370,182192,-91136,55424,-257920⟩)) (.branch (.leaf ⟨253467,188800,-90368,50208,-260224⟩) (.leaf ⟨253921,194000,-87024,46928,-264272⟩) (.leaf ⟨252845,187520,-88064,52192,-261856⟩) (.leaf ⟨253299,192016,-84480,48992,-265888⟩)) (.branch (.leaf ⟨251247,175616,-91648,60544,-255728⟩) (.leaf ⟨251749,180976,-88816,57360,-259536⟩) (.leaf ⟨250628,174512,-89344,62416,-257312⟩) (.leaf ⟨251137,179232,-86272,59280,-261104⟩)) (.leaf ⟨254121,185552,-81920,53616,-266224⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20231 : BoxCovered ⟨⟨-237568,-229376⟩,⟨90112,94208⟩⟩ :=
  ⟨(.branch (.leaf ⟨256154,198240,-79520,43136,-271392⟩) (.leaf ⟨256923,206928,-71680,36784,-280240⟩) (.leaf ⟨254965,196448,-75632,47424,-274528⟩) (.leaf ⟨255762,203888,-67584,41328,-283312⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20232 : BoxCovered ⟨⟨-245760,-237568⟩,⟨94208,98304⟩⟩ :=
  ⟨(.branch (.leaf ⟨252042,174000,-83888,63696,-261520⟩) (.leaf ⟨252947,183520,-77792,57632,-269296⟩) (.leaf ⟨250871,171616,-79456,67456,-264512⟩) (.leaf ⟨251798,181104,-73584,61616,-272240⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20233 : BoxCovered ⟨⟨-237568,-229376⟩,⟨94208,98304⟩⟩ :=
  ⟨(.branch (.leaf ⟨253794,191936,-70784,51680,-277536⟩) (.leaf ⟨254624,200688,-63504,45840,-286256⟩) (.leaf ⟨252653,189536,-66816,55888,-280432⟩) (.leaf ⟨253511,197120,-59392,50304,-289072⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2023 : BoxCovered ⟨⟨-245760,-229376⟩,⟨90112,98304⟩⟩ :=
  covered_branch tile20230 tile20231 tile20232 tile20233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile202 : BoxCovered ⟨⟨-262144,-229376⟩,⟨81920,98304⟩⟩ :=
  covered_branch tile2020 tile2021 tile2022 tile2023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20300 : BoxCovered ⟨⟨-229376,-221184⟩,⟨81920,86016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨260825,229296,-85072,33872,-250128⟩) (.leaf ⟨261091,236736,-79936,20848,-262336⟩) (.leaf ⟨260193,230016,-82464,22944,-263600⟩) (.leaf ⟨260472,234928,-77840,16656,-270592⟩)) (.branch (.leaf ⟨261340,241952,-75264,13488,-270176⟩) (.leaf ⟨261574,247696,-70656,7888,-276720⟩) (.leaf ⟨260732,240048,-73216,11648,-276640⟩) (.leaf ⟨260979,245552,-68608,7248,-282272⟩)) (.branch (.leaf ⟨259568,229184,-80640,19856,-271024⟩) (.leaf ⟨259858,233184,-75776,15392,-276608⟩) (.leaf ⟨258949,226960,-78336,19168,-276576⟩) (.leaf ⟨259250,231472,-73728,15488,-281536⟩)) (.leaf ⟨261635,235168,-66560,12688,-283792⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20301 : BoxCovered ⟨⟨-221184,-212992⟩,⟨81920,86016⟩⟩ :=
  ⟨(.branch (.leaf ⟨263200,246464,-60416,5936,-284064⟩) (.leaf ⟨263547,256240,-50688,-2960,-296256⟩) (.leaf ⟨262085,245232,-57344,4096,-295696⟩) (.leaf ⟨262477,251744,-47104,-2640,-306448⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20302 : BoxCovered ⟨⟨-229376,-221184⟩,⟨86016,90112⟩⟩ :=
  ⟨(.branch (.leaf ⟨259936,222768,-71680,20736,-282240⟩) (.leaf ⟨260489,232640,-62976,13952,-292144⟩) (.leaf ⟨258767,219248,-67584,25696,-286432⟩) (.leaf ⟨259365,230128,-59392,19312,-296512⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20303 : BoxCovered ⟨⟨-221184,-212992⟩,⟨86016,90112⟩⟩ :=
  ⟨(.branch (.leaf ⟨260981,239600,-53248,7296,-302800⟩) (.leaf ⟨261425,250048,-44032,768,-314048⟩) (.leaf ⟨259896,236096,-49664,12800,-305952⟩) (.leaf ⟨260382,245472,-40448,6912,-318112⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2030 : BoxCovered ⟨⟨-229376,-212992⟩,⟨81920,90112⟩⟩ :=
  covered_branch tile20300 tile20301 tile20302 tile20303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2031 : BoxCovered ⟨⟨-212992,-196608⟩,⟨81920,90112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨263851,264656,-40448,-11568,-308832⟩) (.leaf ⟨264123,270176,-29696,-19152,-321120⟩) (.leaf ⟨262833,258560,-36864,-9520,-317984⟩) (.leaf ⟨263152,266272,-26624,-15952,-329728⟩)) (.leaf ⟨266857,265344,-11712,-16336,-339344⟩) (.leaf ⟨264623,247872,-26112,-1440,-332960⟩) (.leaf ⟨265173,260304,-6304,-12832,-359376⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2032 : BoxCovered ⟨⟨-229376,-212992⟩,⟨90112,98304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨257621,215552,-63488,30560,-289632⟩) (.leaf ⟨258251,225472,-55296,24448,-299472⟩) (.leaf ⟨256491,213456,-59904,35376,-292640⟩) (.leaf ⟨257164,220528,-51200,29568,-302432⟩)) (.branch (.leaf ⟨258828,232496,-46080,18560,-310160⟩) (.leaf ⟨259357,240656,-36864,12800,-321200⟩) (.leaf ⟨257778,230080,-42752,24000,-313008⟩) (.leaf ⟨258348,237280,-33536,18624,-324096⟩)) (.branch (.leaf ⟨255386,209360,-55808,40160,-295504⟩) (.leaf ⟨256091,217520,-47616,34656,-305296⟩) (.leaf ⟨254302,205936,-51968,44896,-298240⟩) (.leaf ⟨255040,214320,-44032,39664,-307920⟩)) (.leaf ⟨260006,222832,-32256,29568,-322336⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2033 : BoxCovered ⟨⟨-212992,-196608⟩,⟨90112,98304⟩⟩ :=
  ⟨(.branch (.leaf ⟨262787,242608,-20224,8000,-340928⟩) (.leaf ⟨263504,255184,-800,-1136,-367760⟩) (.leaf ⟨260983,236720,-14272,20448,-345504⟩) (.leaf ⟨261875,247792,4736,12880,-371488⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile203 : BoxCovered ⟨⟨-229376,-196608⟩,⟨81920,98304⟩⟩ :=
  covered_branch tile2030 tile2031 tile2032 tile2033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile20 : BoxCovered ⟨⟨-262144,-196608⟩,⟨65536,98304⟩⟩ :=
  covered_branch tile200 tile201 tile202 tile203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile210 : BoxCovered ⟨⟨-196608,-163840⟩,⟨65536,81920⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨271411,191648,-49408,14768,-236464⟩) (.leaf ⟨271394,302800,-7792,-34912,-274608⟩) (.leaf ⟨270731,290384,-18080,-22208,-269888⟩) (.leaf ⟨270618,317520,-3936,-52448,-296160⟩)) (.leaf ⟨272756,218992,-8160,0,-276256⟩) (.branch (.leaf ⟨269898,308608,-12800,-41408,-292672⟩) (.leaf ⟨269825,318896,-1664,-59680,-311824⟩) (.leaf ⟨269050,308368,-10496,-48784,-308384⟩) (.leaf ⟨269026,317040,752,-61920,-324672⟩)) (.leaf ⟨271598,284928,14336,-37904,-323568⟩)) (.branch (.leaf ⟨272675,290032,28672,-55616,-331344⟩) (.leaf ⟨272612,310128,49152,-78016,-356352⟩) (.leaf ⟨271572,302192,34816,-63760,-358608⟩) (.leaf ⟨271627,324944,57344,-74192,-372608⟩)) (.branch (.leaf ⟨270227,275072,-1024,-21344,-316256⟩) (.leaf ⟨270296,292048,19488,-49392,-354912⟩) (.leaf ⟨268720,281024,3776,-32256,-346688⟩) (.leaf ⟨268951,291824,24640,-44304,-371904⟩)) (.branch (.leaf ⟨270407,308528,40960,-57280,-372992⟩) (.leaf ⟨270631,334528,65408,-66160,-387984⟩) (.leaf ⟨269225,300816,45568,-51728,-386944⟩) (.leaf ⟨269570,313408,67584,-57200,-408608⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile211 : BoxCovered ⟨⟨-163840,-131072⟩,⟨65536,81920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨272675,323504,69632,-86560,-373200⟩) (.leaf ⟨272864,356368,96256,-97696,-406640⟩) (.leaf ⟨271824,348128,81856,-83120,-398064⟩) (.leaf ⟨272115,336496,98304,-89760,-431200⟩)) (.leaf ⟨275298,101392,36864,6048,-398496⟩) (.leaf ⟨274192,193120,57344,0,-395312⟩) (.leaf ⟨274756,157520,73216,10768,-452896⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile212 : BoxCovered ⟨⟨-196608,-163840⟩,⟨81920,98304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨267215,280176,8944,-29824,-368512⟩) (.leaf ⟨267608,294672,30464,-34512,-384128⟩) (.leaf ⟨265717,275008,14208,-19552,-379904⟩) (.leaf ⟨266272,281872,34816,-24080,-395648⟩)) (.branch (.leaf ⟨268032,298784,51200,-40160,-399360⟩) (.leaf ⟨268534,311312,73728,-44800,-427456⟩) (.leaf ⟨266856,298096,57344,-27680,-413664⟩) (.leaf ⟨267504,300352,77824,-29712,-444816⟩)) (.branch (.leaf ⟨264230,268016,19456,-7568,-390400⟩) (.leaf ⟨264945,279312,40448,-11344,-406208⟩) (.leaf ⟨262761,259632,24576,6880,-400000⟩) (.leaf ⟨263626,269424,45056,640,-416192⟩)) (.leaf ⟨270586,246752,64256,21568,-426112⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile213 : BoxCovered ⟨⟨-163840,-131072⟩,⟨81920,98304⟩⟩ :=
  ⟨(.branch (.leaf ⟨273110,237216,81744,5632,-437952⟩) (.leaf ⟨274037,187328,99264,37120,-495232⟩) (.leaf ⟨271878,242624,96192,33616,-473008⟩) (.leaf ⟨273211,198336,118560,76912,-528672⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile21 : BoxCovered ⟨⟨-196608,-131072⟩,⟨65536,98304⟩⟩ :=
  covered_branch tile210 tile211 tile212 tile213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile220 : BoxCovered ⟨⟨-262144,-229376⟩,⟨98304,114688⟩⟩ :=
  ⟨(.branch .outside (.branch (.branch (.leaf ⟨249727,168960,-75008,71216,-267408⟩) (.leaf ⟨250676,177792,-69120,65584,-275088⟩) (.leaf ⟨248608,166528,-70784,74928,-270208⟩) (.leaf ⟨249578,174976,-64960,69504,-277824⟩)) (.branch (.leaf ⟨251557,186208,-62608,60080,-283200⟩) (.leaf ⟨252412,194656,-55680,54736,-291776⟩) (.leaf ⟨250482,183264,-58624,64224,-285856⟩) (.leaf ⟨251343,191136,-51744,59120,-294336⟩)) (.branch .outside (.leaf ⟨248506,172064,-60880,73392,-280432⟩) .outside (.leaf ⟨247461,169040,-56864,77248,-282960⟩)) (.leaf ⟨253361,181216,-49152,67968,-293744⟩)) .outside (.branch (.branch .outside (.leaf ⟨246437,166192,-53008,81072,-285376⟩) .outside (.leaf ⟨245437,163376,-49280,84832,-287712⟩)) (.leaf ⟨251424,175408,-41984,76208,-298304⟩) (.leaf ⟨247843,155680,-46592,92560,-287392⟩) (.leaf ⟨249584,168384,-34912,84224,-302448⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile221 : BoxCovered ⟨⟨-229376,-196608⟩,⟨98304,114688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨256830,199744,-41472,49456,-306768⟩) (.leaf ⟨258096,214784,-25600,40352,-326896⟩) (.leaf ⟨254845,194384,-34816,58848,-311328⟩) (.leaf ⟨256231,209520,-19456,50816,-330880⟩)) (.branch (.leaf ⟨259215,228816,-8288,32512,-349376⟩) (.leaf ⟨260279,241296,10240,26368,-374432⟩) (.leaf ⟨257489,221984,-2496,44160,-352592⟩) (.leaf ⟨258718,232112,15488,39312,-376656⟩)) (.branch (.leaf ⟨252915,189312,-28416,67984,-315408⟩) (.leaf ⟨254423,202224,-13312,60928,-334336⟩) (.leaf ⟨251109,182464,-22016,76832,-319040⟩) (.leaf ⟨252678,194464,-7424,70672,-337280⟩)) (.branch (.leaf ⟨255822,213776,3120,55360,-355216⟩) (.leaf ⟨257191,224064,20608,51664,-378240⟩) (.leaf ⟨254218,205408,8464,66080,-357312⟩) (.leaf ⟨255707,215312,25440,63440,-379248⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile222 : BoxCovered ⟨⟨-262144,-229376⟩,⟨114688,131072⟩⟩ :=
  ⟨(.branch .outside (.branch .outside (.leaf ⟨247773,163440,-28640,91984,-306208⟩) .outside (.leaf ⟨246056,157584,-22528,99520,-309632⟩)) .outside (.branch .outside (.leaf ⟨244401,151888,-16816,106768,-312720⟩) .outside .outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile223 : BoxCovered ⟨⟨-229376,-196608⟩,⟨114688,131072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨249412,175632,-15952,85376,-322240⟩) (.leaf ⟨250991,186944,-1840,80048,-339776⟩) (.leaf ⟨247776,169024,-10240,93584,-325072⟩) (.leaf ⟨249412,179680,3424,89008,-341872⟩)) (.branch (.leaf ⟨252663,197312,13536,76320,-358928⟩) (.leaf ⟨254269,206704,30016,74592,-379760⟩) (.leaf ⟨251159,189456,18336,86064,-360128⟩) (.leaf ⟨252871,198320,34352,85136,-379840⟩)) (.branch (.leaf ⟨246196,162624,-4880,101472,-327552⟩) (.leaf ⟨247950,172640,8384,97552,-343616⟩) (.leaf ⟨244673,156416,144,109024,-329744⟩) (.leaf ⟨246537,165792,13040,105696,-345040⟩)) (.leaf ⟨257279,180480,32256,99488,-370112⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile22 : BoxCovered ⟨⟨-262144,-196608⟩,⟨98304,131072⟩⟩ :=
  covered_branch tile220 tile221 tile222 tile223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile23 : BoxCovered ⟨⟨-196608,-131072⟩,⟨98304,131072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨261316,252080,29696,22432,-402336⟩) (.leaf ⟨262332,257680,49152,16432,-427792⟩) (.leaf ⟨259896,241584,34304,36784,-403280⟩) (.leaf ⟨261067,247392,53280,36208,-431744⟩)) (.leaf ⟨268829,224976,69808,42176,-444928⟩) (.leaf ⟨264865,223744,48640,57664,-416560⟩) (.leaf ⟨267063,224512,81920,73376,-468576⟩)) (.branch (.leaf ⟨270591,232256,105216,70752,-501584⟩) (.leaf ⟨272322,196480,132992,126800,-554736⟩) (.leaf ⟨269290,222672,114640,108544,-521840⟩) (.leaf ⟨271399,185200,143744,168704,-567008⟩)) (.branch (.leaf ⟨262623,210464,57344,82800,-413280⟩) (.leaf ⟨265335,211616,89824,98736,-463056⟩) (.leaf ⟨260489,195872,65024,104624,-408448⟩) (.leaf ⟨263645,200640,98240,122544,-450384⟩)) (.branch (.leaf ⟨267992,211776,123392,134224,-516800⟩) (.leaf ⟨270458,166672,151536,196608,-563952⟩) (.leaf ⟨266716,196224,129024,158160,-493216⟩) (.leaf ⟨269494,142080,156960,217184,-531264⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile2 : BoxCovered ⟨⟨-262144,-131072⟩,⟨65536,131072⟩⟩ :=
  covered_branch tile20 tile21 tile22 tile23

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile30 : BoxCovered ⟨⟨-131072,-65536⟩,⟨65536,98304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨275447,33552,41232,71744,-434960⟩) (.leaf ⟨275417,7936,45824,126080,-445808⟩) (.leaf ⟨275176,76112,74912,78416,-492576⟩) (.leaf ⟨275248,9216,61984,158720,-505520⟩)) (.leaf ⟨275563,0,0,300496,-399616⟩) (.branch (.leaf ⟨274747,98048,104032,109040,-543920⟩) (.leaf ⟨274992,9616,82928,193328,-548832⟩) (.leaf ⟨274214,109760,125824,158720,-574672⟩) (.leaf ⟨274637,26304,107328,244512,-586304⟩)) (.leaf ⟨275548,-448,13648,381664,-448160⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile31 : BoxCovered ⟨⟨-65536,0⟩,⟨65536,98304⟩⟩ :=
  ⟨(.branch (.leaf ⟨275408,-46496,29088,297952,-414784⟩) (.leaf ⟨274710,-150896,40960,555008,-442368⟩) (.leaf ⟨275475,-36800,20416,323472,-490944⟩) (.leaf ⟨275303,-70336,33696,199280,-554272⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile32 : BoxCovered ⟨⟨-131072,-65536⟩,⟨98304,131072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨273603,107456,141648,220672,-595872⟩) (.leaf ⟨274194,9952,119424,314880,-600976⟩) (.leaf ⟨272928,94208,152432,258048,-601024⟩) (.leaf ⟨273670,0,130496,380928,-605696⟩)) (.leaf ⟨275496,-3520,27440,394704,-409264⟩) (.branch (.leaf ⟨272188,71968,158992,286720,-584128⟩) (.leaf ⟨273074,0,142000,411088,-583120⟩) (.leaf ⟨271360,41760,162064,303616,-551424⟩) (.leaf ⟨272432,-8240,147392,422256,-544368⟩)) (.branch (.leaf ⟨273759,-22592,121136,475136,-512448⟩) (.leaf ⟨273992,-117856,63088,464640,-502912⟩) (.leaf ⟨273314,-50400,116288,480768,-470544⟩) (.leaf ⟨273553,-126560,65968,480032,-473968⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile33 : BoxCovered ⟨⟨-65536,0⟩,⟨98304,131072⟩⟩ :=
  ⟨(.branch (.leaf ⟨275518,-23424,13056,320672,-477888⟩) (.leaf ⟨275562,-1536,640,143360,-486464⟩) (.branch (.leaf ⟨274170,-153616,34784,395952,-577536⟩) (.leaf ⟨274616,-135424,26928,378272,-577632⟩) (.leaf ⟨273844,-193360,15456,376000,-521616⟩) (.leaf ⟨274596,-144464,11728,333072,-518928⟩)) (.leaf ⟨275563,0,0,53792,-412416⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile3 : BoxCovered ⟨⟨-131072,0⟩,⟨65536,131072⟩⟩ :=
  covered_branch tile30 tile31 tile32 tile33

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem tile : BoxCovered ⟨⟨-262144,0⟩,⟨0,131072⟩⟩ :=
  covered_branch tile0 tile1 tile2 tile3

end EHP.Certificates.SexticLeft
open EHP.Certificates EHP.Certificates.CriticalPair
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SexticLeft.caps j := by unfold EHP.Certificates.SexticLeft.caps; split <;> norm_num
  have inside : (⟨⟨-262144,0⟩,⟨0,131072⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SexticLeft.tile
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SexticLeft.caps, Finset.sum_range_succ] at h ⊢
  exact h

