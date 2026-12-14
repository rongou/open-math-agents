import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Kernel checked interval tree for a closed shape subdomain. -/
noncomputable section
open Metric Set
namespace EHP
def quinticShapeF (u v : ℂ) : ℂ := -(2+2*(v-u)^2+(u+v-1)^2)/16

def quinticShapeG (u v : ℂ) : ℂ := (u+v-1)*(1-(v-u)^2)/32

def quinticShapeOne (u v : ℂ) : ℂ := (-3+5*(u+v)-10*u*v)/12

def quinticShapeAt (u v : ℂ) : ℂ := u^3*(-3*u^2+5*(u+u*v)-10*v)/12

def quinticShapeValues (u v : ℂ) : Set ℂ :=
  {0,quinticShapeOne u v,quinticShapeAt u v,quinticShapeAt v u}

structure QuinticShapeData (u v : ℂ) : Prop where
  u₀ : ‖u‖ ≤ 1
  u₁ : ‖u-1‖ ≤ 1
  v₀ : ‖v‖ ≤ 1
  v₁ : ‖v-1‖ ≤ 1
  uv : ‖u-v‖ ≤ 1
  collinear : ∃ b a : ℂ, quinticShapeValues u v ⊆ range (fun t : ℝ => b+a*(t:ℂ))
  diameter : diam (quinticShapeValues u v) ≤ 5/6

def QuinticShapeBoundAt (u v : ℂ) : Prop :=
  17/16*(diam (quinticShapeValues u v)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖quinticShapeF u v‖) (5/2*‖quinticShapeG u v‖^(1/3:ℝ))

theorem compact_diameter_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    simpa only [Set.mem_setOf_eq, dist_eq_norm] using! hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)


def quinticCriticalChord (a b c d : ℂ) : ℂ :=
  -(5/6) * (b-a)^3 * (((a+b)/2-c)*((a+b)/2-d)+(b-a)^2/20)


end EHP

noncomputable section
open Metric Set

namespace EHP

inductive QuinticPair where
  | ab | ac | ad | bc | bd | cd
  deriving Inhabited, DecidableEq, Repr

/-- Put the designated pair first, followed by the other two points. -/
def QuinticPair.apply {α β : Type*} (i : QuinticPair) (a b c d : α) (f : α → α → α → α → β) : β :=
  match i with
  | .ab => f a b c d
  | .ac => f a c b d
  | .ad => f a d b c
  | .bc => f b c a d
  | .bd => f b d a c
  | .cd => f c d a b

def quinticValueChord (u v : ℂ) (i : QuinticPair) : ℂ :=
  i.apply 0 (quinticShapeOne u v) (quinticShapeAt u v) (quinticShapeAt v u) fun a b _ _ => b-a

/-- The chord polynomial with its denominator 24 cleared. -/
def quinticRawChord (a b c d : ℂ) : ℂ :=
  -(b-a)^3*(5*(a+b-2*c)*(a+b-2*d)+(b-a)^2)

theorem quintic_scaled_chord (s u v : ℂ) (i : QuinticPair) :
    i.apply 0 s (s*u) (s*v) quinticRawChord=24*s^5*quinticValueChord u v i := by
  cases i <;> unfold quinticValueChord <;>
    simp only [QuinticPair.apply,quinticRawChord,quinticShapeOne,quinticShapeAt] <;> ring

/-- The determinant vanishes for any two chords, including a zero chord. -/
theorem quintic_shape_parallel_chords {u v : ℂ} (h : QuinticShapeData u v) (k : ℂ)
    (i j : QuinticPair) :
    (k*quinticValueChord u v i).re*(k*quinticValueChord u v j).im-
      (k*quinticValueChord u v i).im*(k*quinticValueChord u v j).re=0 := by
  obtain ⟨b,a,hcol⟩ := h.collinear
  have diff (z w : ℂ) (hz : z∈quinticShapeValues u v) (hw : w∈quinticShapeValues u v) :
      ∃ t : ℝ, w-z=a*(t:ℂ) := by
    obtain ⟨t,rfl⟩ := hcol hz
    obtain ⟨s,rfl⟩ := hcol hw
    exact ⟨s-t,by push_cast; ring⟩
  have repr (i : QuinticPair) : ∃ t : ℝ, quinticValueChord u v i=a*(t:ℂ) := by
    cases i <;> apply diff <;> simp [quinticShapeValues]
  obtain ⟨s,hs⟩ := repr i
  obtain ⟨t,ht⟩ := repr j
  rw [hs,ht,←mul_assoc,←mul_assoc]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,zero_add]
  ring

/-- A common bound on the six squared chord lengths bounds the squared
diameter. Points of the four-element set can coincide. -/
theorem quintic_shape_diameter_sq_of_chords (u v : ℂ) (k B : ℝ)
    (h : ∀ i, (k*‖quinticValueChord u v i‖)^2 ≤ B) :
    (k*diam (quinticShapeValues u v))^2 ≤ B := by
  have hB : 0 ≤ B := (sq_nonneg _).trans (h .ab)
  obtain ⟨z,hz,w,hw,hd⟩ := compact_diameter_pair (quinticShapeValues u v)
    (by simp [quinticShapeValues]) ⟨0,by simp [quinticShapeValues]⟩
  rw [←hd]
  simp only [quinticShapeValues,mem_insert_iff,mem_singleton_iff] at hz hw
  rcases hz with rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl <;>
    first
    | simpa only [sub_self,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)] using hB
    | simpa only [quinticValueChord,QuinticPair.apply,sub_zero,zero_sub,norm_neg,norm_sub_rev] using h .ab
    | simpa only [quinticValueChord,QuinticPair.apply,sub_zero,zero_sub,norm_neg,norm_sub_rev] using h .ac
    | simpa only [quinticValueChord,QuinticPair.apply,sub_zero,zero_sub,norm_neg,norm_sub_rev] using h .ad
    | simpa only [quinticValueChord,QuinticPair.apply,sub_zero,zero_sub,norm_neg,norm_sub_rev] using h .bc
    | simpa only [quinticValueChord,QuinticPair.apply,sub_zero,zero_sub,norm_neg,norm_sub_rev] using h .bd
    | simpa only [quinticValueChord,QuinticPair.apply,sub_zero,zero_sub,norm_neg,norm_sub_rev] using h .cd

/-- The factors 16, 32 and 24 clear the coordinate formulas for the two
coefficients and the chords. The arbitrary common spatial scale cancels. -/
theorem quintic_shape_bound_of_power_test (f g d s : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (ht : 17^20*((24*s^5*d)^2)^2 < 7^20*48^4*((16*s^2*f)^2)^5 ∨
      17^30*((24*s^5*d)^2)^3 < 2^40*5^30*48^6*((32*s^3*g)^2)^5) :
    17/16*(d/2)^(1/5:ℝ) < max (7/4*Real.sqrt f) (5/2*g^(1/3:ℝ)) := by
  by_contra! H
  replace H := max_le_iff.mp H
  have hr : ((d/2)^(1/5:ℝ))^5=d/2 := by
    rw [←Real.rpow_natCast _ 5,←Real.rpow_mul (by positivity : 0 ≤ d/2)]
    norm_num
  have ht₃ : (g^(1/3:ℝ))^3=g := by
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul hg]
    norm_num
  rcases ht with h|h
  · have hcmp := pow_le_pow_left₀ (by positivity : 0 ≤ 7/4*Real.sqrt f) H.1 20
    rw [mul_pow,mul_pow,show (Real.sqrt f)^20=((Real.sqrt f)^2)^10 by ring,
      Real.sq_sqrt hf,show ((d/2)^(1/5:ℝ))^20=(((d/2)^(1/5:ℝ))^5)^4 by ring,hr] at hcmp
    linarith only [mul_le_mul_of_nonneg_right hcmp (pow_nonneg hs 20),h]
  · have hcmp := pow_le_pow_left₀ (by positivity : 0 ≤ 5/2*g^(1/3:ℝ)) H.2 30
    rw [mul_pow,mul_pow,show (g^(1/3:ℝ))^30=((g^(1/3:ℝ))^3)^10 by ring,ht₃,
      show ((d/2)^(1/5:ℝ))^30=(((d/2)^(1/5:ℝ))^5)^6 by ring,hr] at hcmp
    linarith only [mul_le_mul_of_nonneg_right hcmp (pow_nonneg hs 30),h]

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


open Metric

namespace EHP.Certificates

/-- Integer coordinates enclose s times the two unmarked critical points. -/
structure QuinticShapeBox where
  u : IntRectangle
  v : IntRectangle
  deriving Inhabited

namespace QuinticShapeBox

def Contains (B : QuinticShapeBox) (s : ℕ) (u v : ℂ) : Prop :=
  B.u.Contains ((s:ℂ)*u) ∧ B.v.Contains ((s:ℂ)*v)

def fRect (B : QuinticShapeBox) (s : ℕ) : IntRectangle :=
  let T := B.v.sub B.u
  let S := (B.u.add B.v).sub (.realPoint s)
  (((IntRectangle.realPoint (2*(s:ℤ)^2)).add (.scale 2 T.square)).add S.square).neg

def gRect (B : QuinticShapeBox) (s : ℕ) : IntRectangle :=
  let T := B.v.sub B.u
  let S := (B.u.add B.v).sub (.realPoint s)
  S.mul ((IntRectangle.realPoint ((s:ℤ)^2)).sub T.square)

def rootDiff (B : QuinticShapeBox) (s : ℕ) (i : QuinticPair) : IntRectangle :=
  i.apply (.realPoint 0) (.realPoint s) B.u B.v fun a b _ _ => b.sub a

def chordEval (a b c d : IntRectangle) : IntRectangle :=
  let δ := b.sub a
  let δ₂ := δ.square
  let m := a.add b
  let term := (m.sub (.scale 2 c)).mul (m.sub (.scale 2 d))
  (δ₂.mul δ).neg.mul ((IntRectangle.scale 5 term).add δ₂)

def chordRect (B : QuinticShapeBox) (s : ℕ) (i : QuinticPair) : IntRectangle :=
  i.apply (.realPoint 0) (.realPoint s) B.u B.v chordEval

def cap (s : ℕ) : ℤ := 400*(s:ℤ)^10

def chordUpper (B : QuinticShapeBox) (s : ℕ) : ℤ :=
  let e (i : QuinticPair) := (B.chordRect s i).normSq.hi
  max (max (max (e .ab) (e .ac)) (e .ad)) (max (max (e .bc) (e .bd)) (e .cd))

def upper (B : QuinticShapeBox) (s : ℕ) : ℤ := min (cap s) (B.chordUpper s)

private theorem nat_point (s : ℕ) : (IntRectangle.realPoint s).Contains (s:ℂ) := by
  simpa only [Int.cast_natCast] using IntRectangle.realPoint_mem (s:ℤ)

theorem fRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) :
    (B.fRect s).Contains (16*(s:ℂ)^2*quinticShapeF u v) := by
  have h2 := IntRectangle.realPoint_mem (2*(s:ℤ)^2)
  have hT := IntRectangle.sub_mem h.2 h.1
  have hS := IntRectangle.sub_mem (IntRectangle.add_mem h.1 h.2) (nat_point s)
  have hh := IntRectangle.neg_mem (IntRectangle.add_mem (IntRectangle.add_mem h2
    (IntRectangle.scale_mem 2 (IntRectangle.square_mem hT))) (IntRectangle.square_mem hS))
  change (B.fRect s).Contains _ at hh
  convert hh using 1
  push_cast
  unfold quinticShapeF
  ring

theorem gRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) :
    (B.gRect s).Contains (32*(s:ℂ)^3*quinticShapeG u v) := by
  have hT := IntRectangle.sub_mem h.2 h.1
  have hS := IntRectangle.sub_mem (IntRectangle.add_mem h.1 h.2) (nat_point s)
  have hh := IntRectangle.mul_mem hS (IntRectangle.sub_mem
    (IntRectangle.realPoint_mem ((s:ℤ)^2)) (IntRectangle.square_mem hT))
  change (B.gRect s).Contains _ at hh
  convert hh using 1
  push_cast
  unfold quinticShapeG
  ring

private theorem chordEval_mem {A B C D : IntRectangle} {a b c d : ℂ}
    (ha : A.Contains a) (hb : B.Contains b) (hc : C.Contains c) (hd : D.Contains d) :
    (chordEval A B C D).Contains (quinticRawChord a b c d) := by
  have hδ := IntRectangle.sub_mem hb ha
  have h2 := IntRectangle.square_mem hδ
  have hm := IntRectangle.add_mem ha hb
  have ht := IntRectangle.mul_mem (IntRectangle.sub_mem hm (IntRectangle.scale_mem 2 hc))
    (IntRectangle.sub_mem hm (IntRectangle.scale_mem 2 hd))
  have hh := IntRectangle.mul_mem (IntRectangle.neg_mem (IntRectangle.mul_mem h2 hδ))
    (IntRectangle.add_mem (IntRectangle.scale_mem 5 ht) h2)
  change (chordEval A B C D).Contains _ at hh
  convert hh using 1
  unfold quinticRawChord
  ring

theorem chordRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) (i : QuinticPair) :
    (B.chordRect s i).Contains (24*(s:ℂ)^5*quinticValueChord u v i) := by
  rw [←quintic_scaled_chord]
  have hzero : (IntRectangle.realPoint 0).Contains (0:ℂ) := by simpa using nat_point 0
  cases i <;> apply chordEval_mem <;> first | exact h.1 | exact h.2 | exact nat_point s | exact hzero

theorem rootDiff_lower {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v)
    (H : QuinticShapeData u v) (i : QuinticPair) : (B.rootDiff s i).normSq.lo  ≤  (s:ℤ)^2 := by
  have hzero : (IntRectangle.realPoint 0).Contains (0:ℂ) := by simpa using nat_point 0
  have aux {I J : IntRectangle} {a b : ℂ} (ha : I.Contains ((s:ℂ)*a))
      (hb : J.Contains ((s:ℂ)*b)) (hab : ‖b-a‖ ≤ 1) : (J.sub I).normSq.lo ≤ (s:ℤ)^2 := by
    have hh := (IntRectangle.normSq_mem (IntRectangle.sub_mem hb ha)).1
    rw [←mul_sub,norm_mul,Complex.norm_natCast] at hh
    have hn : (s:ℝ)*‖b-a‖ ≤ s := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg s)
    exact_mod_cast hh.trans (pow_le_pow_left₀ (by positivity) hn 2)
  have hz : (IntRectangle.realPoint 0).Contains ((s:ℂ)*0) := by simpa using hzero
  have hs : (IntRectangle.realPoint s).Contains ((s:ℂ)*1) := by simpa using nat_point s
  have hsym : ‖v-u‖ ≤ 1 := by simpa only [norm_sub_rev v u] using H.uv
  cases i with
  | ab => exact aux hz hs (by norm_num)
  | ac => exact aux hz h.1 (by simpa only [sub_zero] using H.u₀)
  | ad => exact aux hz h.2 (by simpa only [sub_zero] using H.v₀)
  | bc => exact aux hs h.1 H.u₁
  | bd => exact aux hs h.2 H.v₁
  | cd => exact aux h.1 h.2 hsym

theorem diameter_le_cap {s : ℕ} {u v : ℂ} (H : QuinticShapeData u v) :
    (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2  ≤  (cap s:ℝ) := by
  have hg := mul_le_mul_of_nonneg_left H.diameter (by positivity : 0 ≤ 24*(s:ℝ)^5)
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 24*(s:ℝ)^5*diam (quinticShapeValues u v)) hg 2
  have he : (24*(s:ℝ)^5*(5/6))^2 = (cap s:ℝ) := by
    norm_num [cap] <;> ring
  rw [←he]
  exact hh

theorem diameter_le_upper {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (H : QuinticShapeData u v) :
    (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2  ≤  (B.upper s:ℝ) := by
  rw [upper,Int.cast_min]
  refine le_min (diameter_le_cap H) (quintic_shape_diameter_sq_of_chords u v _ _ ?_)
  intro i
  have hb := (IntRectangle.normSq_mem (chordRect_mem h i)).2
  have hmax : (B.chordRect s i).normSq.hi ≤ B.chordUpper s := by
    cases i <;> simp [chordUpper,le_max_iff]
  have hm : ‖(24:ℂ)*(s:ℂ)^5*quinticValueChord u v i‖ =
      24*(s:ℝ)^5*‖quinticValueChord u v i‖ := by
    norm_num [norm_mul,norm_pow]
  rw [hm] at hb
  exact hb.trans (by exact_mod_cast hmax)

end QuinticShapeBox
end EHP.Certificates


open Metric

namespace EHP.Certificates

inductive QuinticShapeReason where
  | order | lens (i : QuinticPair) | det (i j : QuinticPair)
  | fCap | gCap | fAll | gAll
  deriving Inhabited

namespace QuinticShapeReason

def fTest (lower upper : ℤ) : Bool :=
  decide (17^20*upper^2 < 7^20*48^4*lower^5)
def gTest (lower upper : ℤ) : Bool :=
  decide (17^30*upper^3 < 2^40*5^30*48^6*lower^5)

def check (s : ℕ) (B : QuinticShapeBox) : QuinticShapeReason → Bool
  | .order => decide (B.v.re.hi<B.u.re.lo ∨ (s:ℤ)<B.u.re.lo+B.v.re.lo)
  | .lens i => decide ((s:ℤ)^2 < (B.rootDiff s i).normSq.lo)
  | .det i j =>
    let I := (B.chordRect s i).det (B.chordRect s j)
    decide (0<I.lo ∨ I.hi<0)
  | .fCap => fTest (B.fRect s).normSq.lo (QuinticShapeBox.cap s)
  | .gCap => gTest (B.gRect s).normSq.lo (QuinticShapeBox.cap s)
  | .fAll => fTest (B.fRect s).normSq.lo (B.upper s)
  | .gAll => gTest (B.gRect s).normSq.lo (B.upper s)

private theorem lower_nonneg (I : IntRectangle) : 0 ≤ I.normSq.lo := by
  change 0 ≤ I.re.absLo^2+I.im.absLo^2
  positivity

private theorem fTest_sound {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (M : ℤ)
    (hM : (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2  ≤  (M:ℝ))
    (hc : fTest (B.fRect s).normSq.lo M=true) : QuinticShapeBoundAt u v := by
  have hl := (IntRectangle.normSq_mem (QuinticShapeBox.fRect_mem h)).1
  have he : ‖(16:ℂ)*(s:ℂ)^2*quinticShapeF u v‖=16*(s:ℝ)^2*‖quinticShapeF u v‖ := by
    norm_num [norm_mul,norm_pow]
  rw [he] at hl
  have hF : (0:ℝ) ≤ ((B.fRect s).normSq.lo:ℝ) := by exact_mod_cast lower_nonneg _
  have hi : (17:ℤ)^20*M^2<7^20*48^4*(B.fRect s).normSq.lo^5 := of_decide_eq_true hc
  have hr : (17:ℝ)^20*(M:ℝ)^2<7^20*48^4*((B.fRect s).normSq.lo:ℝ)^5 := by exact_mod_cast hi
  apply quintic_shape_bound_of_power_test _ _ _ (s:ℝ) (norm_nonneg _) (norm_nonneg _)
    diam_nonneg (Nat.cast_nonneg _) (Or.inl ?_)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hM 2) (by positivity)).trans_lt
    (hr.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hl 5) (by positivity)))

private theorem gTest_sound {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (M : ℤ)
    (hM : (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2  ≤  (M:ℝ))
    (hc : gTest (B.gRect s).normSq.lo M=true) : QuinticShapeBoundAt u v := by
  have hl := (IntRectangle.normSq_mem (QuinticShapeBox.gRect_mem h)).1
  have he : ‖(32:ℂ)*(s:ℂ)^3*quinticShapeG u v‖=32*(s:ℝ)^3*‖quinticShapeG u v‖ := by
    norm_num [norm_mul,norm_pow]
  rw [he] at hl
  have hG : (0:ℝ) ≤ ((B.gRect s).normSq.lo:ℝ) := by exact_mod_cast lower_nonneg _
  have hi : (17:ℤ)^30*M^3<2^40*5^30*48^6*(B.gRect s).normSq.lo^5 := of_decide_eq_true hc
  have hr : (17:ℝ)^30*(M:ℝ)^3<2^40*5^30*48^6*((B.gRect s).normSq.lo:ℝ)^5 := by exact_mod_cast hi
  apply quintic_shape_bound_of_power_test _ _ _ (s:ℝ) (norm_nonneg _) (norm_nonneg _)
    diam_nonneg (Nat.cast_nonneg _) (Or.inr ?_)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hM 3) (by positivity)).trans_lt
    (hr.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG hl 5) (by positivity)))

theorem sound (s : ℕ) (B : QuinticShapeBox) (r : QuinticShapeReason) (hr : check s B r=true)
    (u v : ℂ) (h : B.Contains s u v) (H : QuinticShapeData u v)
    (ho : u.re ≤ v.re) (hs : u.re+v.re ≤ 1) : QuinticShapeBoundAt u v := by
  cases r with
  | order =>
    have hu := h.1.1
    have hv := h.2.1
    simp only [IntSpan.Contains,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
      sub_zero] at hu hv
    have h₁ := mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg s : (0:ℝ) ≤ s)
    have h₂ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg s : (0:ℝ) ≤ s)
    rcases (of_decide_eq_true hr : B.v.re.hi<B.u.re.lo ∨ (s:ℤ)<B.u.re.lo+B.v.re.lo) with o|o
    · have : (B.v.re.hi:ℝ)<B.u.re.lo := by exact_mod_cast o
      linarith only [this,hu.1,hv.2,h₁]
    · have : (s:ℝ)<(B.u.re.lo:ℝ)+B.v.re.lo := by exact_mod_cast o
      linarith only [this,hu.1,hv.1,h₂]
  | lens i =>
    exact ((not_lt_of_ge (QuinticShapeBox.rootDiff_lower h H i)) (of_decide_eq_true hr)).elim
  | det i j =>
    let I := (B.chordRect s i).det (B.chordRect s j)
    have hh := IntRectangle.det_mem (QuinticShapeBox.chordRect_mem h i)
      (QuinticShapeBox.chordRect_mem h j)
    rw [quintic_shape_parallel_chords H (24*(s:ℂ)^5) i j] at hh
    change (I.lo:ℝ) ≤ 0 ∧ 0 ≤ (I.hi:ℝ) at hh
    rcases (of_decide_eq_true hr : 0<I.lo ∨ I.hi<0) with o|o
    · exact ((not_lt_of_ge hh.1) (by exact_mod_cast o)).elim
    · exact ((not_lt_of_ge hh.2) (by exact_mod_cast o)).elim
  | fCap => exact fTest_sound h _ (QuinticShapeBox.diameter_le_cap H) hr
  | gCap => exact gTest_sound h _ (QuinticShapeBox.diameter_le_cap H) hr
  | fAll => exact fTest_sound h _ (QuinticShapeBox.diameter_le_upper h H) hr
  | gAll => exact gTest_sound h _ (QuinticShapeBox.diameter_le_upper h H) hr

end QuinticShapeReason

inductive QuinticShapeAxis where
  | ur | ui | vr | vi
  deriving Inhabited

namespace QuinticShapeBox

def half (I : IntSpan) (right : Bool) : IntSpan :=
  let mid := (I.lo+I.hi)/2
  if right then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩

def child (B : QuinticShapeBox) (axis : QuinticShapeAxis) (right : Bool) : QuinticShapeBox :=
  match axis with
  | .ur => { B with u.re := half B.u.re right }
  | .ui => { B with u.im := half B.u.im right }
  | .vr => { B with v.re := half B.v.re right }
  | .vi => { B with v.im := half B.v.im right }

private theorem mem_half {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  by_cases hx : x  ≤  (((I.lo+I.hi)/2:ℤ):ℝ)
  · exact Or.inl ⟨h.1,hx⟩
  · exact Or.inr ⟨le_of_not_ge hx,h.2⟩

theorem mem_child {B : QuinticShapeBox} (axis : QuinticShapeAxis) {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) : (B.child axis false).Contains s u v ∨ (B.child axis true).Contains s u v := by
  cases axis with
  | ur =>
    rcases mem_half h.1.1 with a|a
    · exact Or.inl ⟨⟨a,h.1.2⟩,h.2⟩
    · exact Or.inr ⟨⟨a,h.1.2⟩,h.2⟩
  | ui =>
    rcases mem_half h.1.2 with a|a
    · exact Or.inl ⟨⟨h.1.1,a⟩,h.2⟩
    · exact Or.inr ⟨⟨h.1.1,a⟩,h.2⟩
  | vr =>
    rcases mem_half h.2.1 with a|a
    · exact Or.inl ⟨h.1,⟨a,h.2.2⟩⟩
    · exact Or.inr ⟨h.1,⟨a,h.2.2⟩⟩
  | vi =>
    rcases mem_half h.2.2 with a|a
    · exact Or.inl ⟨h.1,⟨h.2.1,a⟩⟩
    · exact Or.inr ⟨h.1,⟨h.2.1,a⟩⟩

def Valid (s : ℕ) (B : QuinticShapeBox) : Prop :=
  ∀ u v : ℂ, B.Contains s u v → QuinticShapeData u v → u.re ≤ v.re → u.re+v.re ≤ 1 →
    QuinticShapeBoundAt u v

theorem split_valid (s : ℕ) (B : QuinticShapeBox) (i : QuinticShapeAxis)
    (hl : (B.child i false).Valid s) (hr : (B.child i true).Valid s) : B.Valid s := by
  intro u v h H ho hs
  exact (B.mem_child i h).elim (fun hh => hl u v hh H ho hs) (fun hh => hr u v hh H ho hs)

end QuinticShapeBox

inductive QuinticShapeTree where
  | leaf (reason : QuinticShapeReason)
  | cut (axis : QuinticShapeAxis) (left right : QuinticShapeTree)
  deriving Inhabited

namespace QuinticShapeTree

def check (s : ℕ) (B : QuinticShapeBox) : QuinticShapeTree → Bool
  | .leaf r => r.check s B
  | .cut i l r => check s (B.child i false) l && check s (B.child i true) r

theorem sound (s : ℕ) (B : QuinticShapeBox) (t : QuinticShapeTree)
    (h : t.check s B = true) : B.Valid s := by
  induction t generalizing B with
  | leaf r => exact QuinticShapeReason.sound s B r h
  | cut i l r il ir =>
    rcases Bool.and_eq_true_iff.mp h with ⟨hl,hr⟩
    exact B.split_valid s i (il _ hl) (ir _ hr)

end QuinticShapeTree

end EHP.Certificates

namespace EHP.Certificates.QuinticShape
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0196 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-1024,-768⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.leaf (.lens .ad)) (.cut .ur (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.lens .cd))) (.leaf (.lens .cd)))) (.cut .ui (.cut .vr (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.leaf (.det .ab .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0197 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-768,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))))) (.cut .vi (.cut .vr (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .ur (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.leaf (.det .ad .bd))) (.cut .ui (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.leaf (.det .ad .bd))) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))))) (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))))) (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0198 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-768,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ur (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .ur (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))))) (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd)))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0199 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-768,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))))))) (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0200 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-1024,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.leaf (.lens .ad)) (.cut .vr (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.lens .ad))) (.cut .ur (.cut .vr (.cut .ui (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.lens .ad))) (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .vr (.cut .ui (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))))) (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.lens .ad))) (.cut .vr (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))))) (.leaf (.lens .ad)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0201 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨512,1024⟩,⟨-1024,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.leaf (.lens .cd)) (.cut .vr (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.leaf (.lens .cd))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .vi (.leaf (.lens .cd)) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))))) (.cut .vr (.cut .vi (.leaf (.lens .cd)) (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.lens .cd))))) (.leaf (.lens .cd)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd)))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))))) (.cut .vi (.leaf (.lens .cd)) (.cut .vr (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.lens .cd))))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.lens .cd)) (.cut .ur (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.lens .cd))) (.cut .vr (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (.leaf (.lens .ad))) (.leaf (.lens .cd))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0202 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-1024,-768⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.leaf (.lens .ad)) (.cut .ur (.cut .ui (.cut .vr (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.leaf (.det .ab .bd)))) (.cut .ui (.cut .vr (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.leaf (.det .ab .bd))) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0203 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-768,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd)))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))))))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))))) (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.leaf (.det .ab .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0204 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-768,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .ui (.leaf (.det .ab .ac)) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.order))) (.leaf (.order)))) (.leaf (.order)))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.leaf (.order))) (.leaf (.order))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0205 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-1024,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.leaf (.lens .ad)) (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0206 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨512,1024⟩,⟨-1024,-512⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.leaf (.lens .cd)) (.cut .ui (.cut .vr (.cut .vi (.leaf (.lens .ad)) (.leaf (.det .ab .ad))) (.leaf (.lens .cd))) (.leaf (.lens .cd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .ad)))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .cd))) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .cd)))))) (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))))) (.cut .vi (.leaf (.lens .cd)) (.cut .vr (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ab .ac)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))))) (.cut .ur (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.cut .ui (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.order)))) (.leaf (.order)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.lens .cd)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))) (.cut .vi (.leaf (.lens .cd)) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.order)))))))) (.cut .vi (.leaf (.lens .ad)) (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0207 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,64⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0208 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vr (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.det .ad .bd))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0209 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,64⟩,⟨0,64⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.leaf (.fAll))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .vr (.cut .vr (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.leaf (.fAll)))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.leaf (.fAll)))) (.leaf (.fAll)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0210 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,64⟩,⟨64,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.leaf (.fAll))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll))) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .ui (.cut .vi (.cut .vr (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.leaf (.det .ad .bd))) (.leaf (.fAll))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0211 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨0,64⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.fAll))) (.leaf (.det .ab .ac))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.leaf (.fAll))))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll))))) (.cut .vi (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.cut .vr (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vi (.cut .vr (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.det .ad .bd))) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0212 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨64,128⟩⟩,⟨⟨512,576⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .ad))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.fAll)))))) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .vr (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ac .ad))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .vi (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ad)))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.cut .vr (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .vr (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0213 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨64,128⟩⟩,⟨⟨576,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.fAll))) (.leaf (.det .ab .ac))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0214 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨640,768⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0215 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .vr (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd))) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0216 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd))) (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ac .bd)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.det .ab .ac)))))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0217 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,64⟩,⟨128,192⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .vi (.leaf (.det .ac .bd)) (.leaf (.fAll)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0218 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,64⟩,⟨192,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))))) (.cut .vi (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0219 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.det .ab .ac)))))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0220 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0221 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ac .bd)) (.leaf (.fAll))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .vi (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0222 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.leaf (.det .ab .ac)))))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vr (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ab .ad))))) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0223 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨0,64⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.cut .ur (.cut .ur (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.cut .ur (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ac .bd))) (.leaf (.fAll))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0224 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨64,128⟩⟩,⟨⟨512,576⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))))) (.cut .ur (.cut .ui (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0225 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨64,128⟩⟩,⟨⟨576,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0226 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨0,64⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.cut .ur (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0227 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨64,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ab .ad))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ab .ad)))))) (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))))) (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .vr (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll))))))) (.cut .vi (.cut .ur (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.cut .ur (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ad .bd)))))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0228 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨640,768⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0229 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .ui (.leaf (.det .ab .ac)) (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll)))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ac .bd)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ad .bd))) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0230 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))) (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0231 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨128,192⟩⟩,⟨⟨512,576⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ac .cd))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .cd))) (.leaf (.det .ac .cd)))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ac .ad))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll)))) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0232 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨128,192⟩⟩,⟨⟨576,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .ad))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vi (.cut .vr (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.cut .ui (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0233 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨192,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0234 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨128,192⟩⟩,⟨⟨512,576⟩,⟨-384,-320⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ab .ad))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0235 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨128,192⟩⟩,⟨⟨512,576⟩,⟨-320,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vr (.leaf (.det .ad .bd)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ad .bd))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))))) (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .ur (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ac .ad))))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0236 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨128,192⟩⟩,⟨⟨576,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .bd .cd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .bd .cd)) (.leaf (.det .ad .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))) (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.leaf (.det .ac .ad)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd)))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .vr (.cut .vr (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0237 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨192,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.leaf (.det .ac .cd)))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.cut .ui (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.det .ac .cd)))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ac .cd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .ad))))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .ad)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))))) (.cut .ur (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.det .ac .cd)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .ac)))))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0238 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0239 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))))) (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))) (.leaf (.det .ad .bd))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))) (.leaf (.det .ab .bd))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0240 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨128,192⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll)))))) (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0241 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨192,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))) (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ac .cd)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd))) (.leaf (.det .ac .cd))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd))) (.leaf (.fAll)))) (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac)))))))) (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .bd .cd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0242 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0243 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0244 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))))) (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0245 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0246 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll)))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0247 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.fAll)))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0248 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-128,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0249 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0250 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨768,896⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0251 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨896,1024⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.lens .ad))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0252 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.leaf (.fAll))) (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.fAll)))) (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))))) (.cut .vi (.cut .vr (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.lens .ad))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0253 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.order))))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.order))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .bd))) (.leaf (.fAll))))))) (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0254 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.order))))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.order)))))))) (.cut .ur (.cut .vr (.cut .ur (.cut .vi (.leaf (.det .ab .bd)) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0255 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0256 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .ur (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.order)))) (.leaf (.fAll))) (.leaf (.order)))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .ur (.cut .vr (.cut .ur (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0257 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vr (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0258 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vr (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0259 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨384,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.cut .vi (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.lens .bc)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .vi (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .ur (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.lens .bc)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0260 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0261 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0262 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨384,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0263 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,64⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ac .ad)))) (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .vi (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.cut .vi (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ac .ad))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.lens .bc)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.fAll))) (.leaf (.det .ac .ad))) (.cut .vr (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.fAll))) (.leaf (.det .ac .ad))))) (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.fAll))))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0264 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.fAll))) (.leaf (.det .ac .ad)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ab .ad))) (.leaf (.det .ac .ad))) (.cut .vr (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ab .ad))) (.leaf (.det .ac .ad)))) (.cut .ui (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0265 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-128,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .ur (.leaf (.lens .bc)) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.leaf (.det .ac .ad)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.det .ab .ad))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ac .ad))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0266 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll)))) (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ab .ac))))) (.cut .ui (.cut .vi (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac))) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0267 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨384,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.cut .vi (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.lens .bc)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))) (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad)))) (.cut .ui (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac))) (.leaf (.det .ac .ad))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .ad))) (.cut .vi (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))) (.leaf (.det .ac .ad)))) (.cut .ur (.leaf (.lens .bc)) (.cut .vi (.cut .vr (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))) (.leaf (.det .ac .ad)))))) (.cut .vi (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0268 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ad .bd))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0269 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .bd))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .bd))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .bd))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0270 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨384,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))) (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ab .bd))) (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad))))) (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .bd)))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0271 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.cut .ui (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.leaf (.lens .cd)) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.lens .ad))) (.leaf (.lens .cd)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))))) (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.lens .cd))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.lens .cd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0272 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.order)))))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.order))))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ur (.cut .vr (.cut .ui (.cut .ur (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.order))) (.leaf (.det .ab .ac))) (.leaf (.order))) (.leaf (.order)))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.order))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0273 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ur (.leaf (.lens .bc)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (.cut .ur (.leaf (.lens .bc)) (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0274 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨768,1024⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.fAll))) (.leaf (.order)))) (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.order)))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.order))))))) (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .ui (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ab .ac))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0275 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨384,512⟩⟩,⟨⟨768,1024⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.order)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))))) (.cut .ur (.cut .vr (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0276 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0277 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .ui (.leaf (.det .ab .ac)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ab .ad))) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll))))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ad .bd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ac .bd)))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))))))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ad))) (.leaf (.fAll))))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ac .bd)))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0278 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨0,128⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.leaf (.det .ac .bd)))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ac .bd)) (.leaf (.det .ac .bd))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .vr (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.det .ab .bd))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.leaf (.det .ac .bc)) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.cut .vi (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ac .bd))) (.leaf (.fAll))) (.leaf (.order))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0279 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))) (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .bd .cd)) (.leaf (.det .ab .cd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0280 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨128,192⟩⟩,⟨⟨512,576⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .bd .cd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ac .ad))) (.leaf (.det .ab .cd)))) (.cut .vi (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .vi (.leaf (.det .bd .cd)) (.leaf (.fAll))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .bd .cd))))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .ad)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .bd .cd)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0281 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨128,192⟩⟩,⟨⟨576,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .ui (.cut .vr (.leaf (.det .ad .bd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vr (.leaf (.det .bd .cd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))))) (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.leaf (.det .bd .cd)) (.leaf (.fAll))))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .bd .cd)) (.cut .vi (.leaf (.det .bd .cd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vi (.cut .ur (.leaf (.det .bd .cd)) (.leaf (.det .ad .bd))) (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0282 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨192,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd))) (.leaf (.det .ac .cd))) (.cut .ui (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.leaf (.det .ab .cd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))) (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))))) (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .bd .cd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .ui (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .bd .cd))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ab .cd))) (.cut .ui (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.det .ac .cd)))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ac .cd)))))) (.cut .vr (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.det .ac .cd)) (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ac .cd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .bd .cd)) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd)))) (.cut .vi (.leaf (.det .bd .cd)) (.cut .vi (.leaf (.det .bd .cd)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .bd .cd)))))) (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))) (.cut .vi (.leaf (.det .ac .cd)) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0283 : QuinticShapeBox.Valid 1024 ⟨⟨⟨320,384⟩,⟨128,192⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .bd .cd)) (.leaf (.det .ad .bd))))) (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .bd .cd))))) (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))))) (.cut .vi (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .bd .cd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .bd .cd)) (.leaf (.det .ad .bd))))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0284 : QuinticShapeBox.Valid 1024 ⟨⟨⟨320,384⟩,⟨192,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .bd .cd)) (.leaf (.det .ab .cd))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd)))) (.leaf (.det .ac .cd))) (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))))) (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .bd .cd)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd)))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .bd .cd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .bd .cd)))) (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0285 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0286 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨128,192⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .bd))) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.cut .vr (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))))))) (.cut .vi (.cut .vr (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.leaf (.det .ab .bd))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0287 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨192,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .bd .cd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .bd .cd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd))))) (.cut .vi (.cut .ur (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.det .ac .cd)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .bd .cd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd))))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .vr (.cut .vi (.leaf (.det .bd .cd)) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .vi (.leaf (.det .bd .cd)) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd)))))))) (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.order))))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0288 : QuinticShapeBox.Valid 1024 ⟨⟨⟨320,384⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll))))))) (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))) (.leaf (.order))) (.leaf (.order)))) (.cut .vr (.cut .vi (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .ad .bd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.det .ad .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.det .bd .cd)) (.leaf (.det .bd .cd))))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .bd .cd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .bd .cd))))))) (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .ui (.leaf (.det .bd .cd)) (.leaf (.det .ac .cd)))) (.leaf (.order))))) (.leaf (.order))) (.leaf (.order))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0289 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ac .bc)) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bc)))))) (.cut .ui (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad)))))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.fAll)))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .ur (.leaf (.det .ac .bd)) (.leaf (.det .ac .bd))) (.leaf (.fAll))))))) (.cut .ui (.leaf (.det .ac .bc)) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .cd)))) (.cut .ur (.cut .vi (.leaf (.det .ac .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.order)))) (.leaf (.order))))))) (.cut .ur (.cut .vr (.cut .ui (.leaf (.det .ac .bc)) (.cut .ur (.cut .ui (.leaf (.det .ac .bc)) (.cut .vi (.leaf (.det .ac .bc)) (.cut .vi (.leaf (.det .ac .bd)) (.leaf (.fAll))))) (.leaf (.order)))) (.leaf (.order))) (.leaf (.order)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0290 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))))) (.cut .vr (.leaf (.det .ab .ad)) (.cut .vi (.leaf (.det .ab .ad)) (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd)))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd))) (.leaf (.det .ab .cd))) (.leaf (.det .ab .cd)))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.fAll)))) (.cut .vr (.leaf (.det .bd .cd)) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd))))) (.cut .ui (.cut .vr (.leaf (.det .bd .cd)) (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.fAll)))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .bd .cd))))))) (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))) (.cut .vi (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd)))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))) (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.leaf (.det .ab .cd))))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .cd))) (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.order)))) (.leaf (.order)))) (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.order)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0291 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .vi (.cut .ui (.leaf (.det .ab .ad)) (.leaf (.det .ab .ad))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0292 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .vr (.cut .ur (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (.leaf (.fAll))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0293 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨128,192⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0294 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨192,256⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ac .cd))) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd)))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .vr (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd)))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.fAll)))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0295 : QuinticShapeBox.Valid 1024 ⟨⟨⟨320,384⟩,⟨128,192⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .vr (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .vr (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .vr (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))) (.leaf (.fAll))))) (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))))) (.leaf (.fAll))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0296 : QuinticShapeBox.Valid 1024 ⟨⟨⟨320,384⟩,⟨192,256⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .cd)))) (.cut .vi (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.leaf (.fAll)))) (.cut .vr (.leaf (.det .ac .cd)) (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))))) (.cut .ui (.cut .vi (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.fAll)))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.leaf (.fAll)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .ui (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .cd))) (.leaf (.det .ac .cd))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ac .cd))))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ac .cd)) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .cd)))) (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd)))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.leaf (.fAll))) (.cut .vi (.cut .vr (.leaf (.det .bd .cd)) (.cut .ur (.leaf (.fAll)) (.leaf (.det .ab .cd)))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))) (.cut .vi (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))))))) (.cut .ur (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0297 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-128,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0298 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll)))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))))) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll)))) (.leaf (.fAll))))) (.cut .ui (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ui (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.det .ac .cd))) (.leaf (.fAll))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .cd)))) (.leaf (.fAll))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .bc))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .cd))) (.leaf (.order))) (.leaf (.fAll)))))) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.cut .ur (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.order))) (.leaf (.order)))) (.leaf (.fAll))) (.leaf (.order)))))) (.cut .ur (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0299 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.order))) (.leaf (.order))) (.leaf (.fAll)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0300 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .ui (.leaf (.fAll)) (.cut .ur (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.fAll))) (.leaf (.det .ab .cd)))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .ur (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.fAll))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.fAll)))) (.leaf (.fAll))))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.leaf (.det .ab .cd))) (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.fAll))) (.leaf (.det .ac .cd))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.fAll)))) (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .ur (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd)))) (.leaf (.fAll))))))) (.cut .ui (.cut .vi (.cut .vr (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .cd))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.order)))) (.leaf (.order)))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .cd)))) (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .cd)))) (.leaf (.order))) (.leaf (.order)))))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.cut .vr (.leaf (.fAll)) (.leaf (.fAll)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0301 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .vr (.cut .vi (.cut .ur (.cut .vr (.cut .ui (.leaf (.fAll)) (.cut .vi (.cut .ur (.cut .vr (.cut .ur (.cut .ui (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ac .cd))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.fAll)))) (.leaf (.order))) (.leaf (.order))) (.leaf (.fAll))) (.leaf (.order))) (.leaf (.order))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0302 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-512,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.cut .ui (.leaf (.fAll)) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))))) (.cut .ui (.leaf (.fAll)) (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0303 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.cut .ur (.leaf (.det .ac .ad)) (.leaf (.det .ac .ad)))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .ad)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ad)) (.leaf (.det .ad .bd))) (.cut .vi (.leaf (.det .ad .bd)) (.cut .ur (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd))))) (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ac .ad)) (.leaf (.det .ab .cd)))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .bd .cd)) (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ac .ad)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.det .ab .ac)))))) (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .cd)))) (.cut .vi (.cut .ui (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ab .cd))) (.leaf (.det .ac .cd))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))) (.leaf (.det .ac .cd))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))))) (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))) (.cut .vi (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ac .bc))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ac .bc)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0304 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-512,-384⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ad .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.leaf (.det .ad .bd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))) (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ad .bd)))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0305 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ac .cd)) (.leaf (.det .bd .cd))) (.leaf (.det .ac .cd)))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))))) (.cut .vi (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .bd))) (.leaf (.det .ab .bd))) (.cut .ur (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .cd)))) (.cut .vi (.leaf (.det .ab .bd)) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.order))))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))))))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0306 : QuinticShapeBox.Valid 1024 ⟨⟨⟨320,384⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .vi (.leaf (.det .bd .cd)) (.cut .vr (.leaf (.det .ad .bd)) (.leaf (.det .ab .bd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .vr (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ad .bd)) (.leaf (.det .ab .cd))) (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ac .cd)))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd)))))) (.cut .ur (.cut .vr (.cut .vi (.leaf (.det .bd .cd)) (.cut .vi (.leaf (.det .ad .bd)) (.cut .vr (.leaf (.det .bd .cd)) (.leaf (.order))))) (.leaf (.order))) (.leaf (.order)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .cd)))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc))) (.leaf (.order))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0307 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨384,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ac .bc)) (.cut .vr (.leaf (.det .ac .bc)) (.leaf (.order)))) (.leaf (.det .ac .bc)))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ac .bc)) (.cut .vr (.leaf (.det .ac .bc)) (.leaf (.order)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0308 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))) (.cut .ui (.cut .vr (.leaf (.det .ab .ad)) (.leaf (.det .ab .cd))) (.leaf (.det .ab .cd)))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .vi (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .ur (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.leaf (.det .ab .cd))))) (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ab .cd)) (.cut .ur (.leaf (.det .ab .cd)) (.leaf (.det .ac .bc)))))) (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd)))))) (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vi (.leaf (.det .ad .bd)) (.cut .ui (.cut .vi (.leaf (.det .ab .bd)) (.leaf (.det .ab .cd))) (.leaf (.det .ac .bc)))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order)))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ac .bc)) (.leaf (.det .ab .cd))) (.leaf (.det .ac .bc))) (.cut .ui (.leaf (.det .ab .cd)) (.leaf (.det .ab .bc)))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))) (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .bc))))) (.cut .ur (.cut .vr (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0309 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.fAll))) (.leaf (.det .ab .ac)))))) (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ac .bc))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd))) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ac .bc)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))) (.leaf (.det .ac .bc))) (.cut .ui (.cut .vr (.leaf (.det .ac .cd)) (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd)))) (.leaf (.det .ac .bc)))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc))) (.cut .ui (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc)))))) (.cut .vr (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.cut .vi (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0310 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-128,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac)))) (.leaf (.det .ad .bd))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ad .bd))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ac .bc))) (.leaf (.det .ad .bd))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .bc)))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .bd))) (.cut .vi (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .bd)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0311 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,320⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.cut .ur (.leaf (.det .ac .bc)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.fAll))))) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))))) (.cut .ur (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ac .bc))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ab .ac))) (.leaf (.fAll))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .cd))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.order))) (.leaf (.fAll)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))))) (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ac .bc)) (.leaf (.fAll))))))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0312 : QuinticShapeBox.Valid 1024 ⟨⟨⟨320,384⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-256,-128⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ac .cd)) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .vi (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .cd))) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))))) (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .bc)))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ac .cd)) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc)))) (.cut .ur (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .cd))) (.leaf (.order)))) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc)))) (.cut .ui (.cut .vi (.cut .ui (.cut .vr (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ac .bc))) (.leaf (.fAll))) (.cut .vi (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc)))))) (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ui (.cut .vi (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.det .ac .bc))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order)))) (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac)))) (.cut .ur (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.cut .vi (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc))) (.leaf (.order))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0313 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-128,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .ui (.cut .vi (.cut .vr (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .bd))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.cut .ui (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.fAll))) (.cut .vi (.cut .ur (.leaf (.fAll)) (.leaf (.order))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc))) (.leaf (.det .ab .bd))) (.cut .ur (.cut .vi (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .bd))) (.leaf (.order)))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0314 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨384,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .bd)))) (.cut .vi (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ad .bd)))))) (.cut .vi (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .ui (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.leaf (.det .ab .ac)) (.leaf (.order)))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc)))) (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .bd))) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.order)))) (.cut .ur (.leaf (.det .ab .ac)) (.cut .vr (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.order)))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0315 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ac .cd)) (.leaf (.det .ab .cd))) (.cut .ur (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.det .ac .bc)) (.leaf (.det .ab .ac))))) (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.det .ac .cd))) (.leaf (.det .ac .bc))) (.cut .ui (.leaf (.det .ac .cd)) (.leaf (.det .ac .bc)))) (.cut .ur (.cut .ui (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc))) (.cut .ui (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc)))))) (.cut .vr (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.cut .ui (.cut .vi (.leaf (.det .ac .cd)) (.leaf (.det .ac .bc))) (.leaf (.det .ac .bc))))) (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ab .cd))) (.cut .ur (.cut .vi (.leaf (.det .ab .cd)) (.cut .vr (.leaf (.det .ab .cd)) (.leaf (.order)))) (.leaf (.order)))) (.cut .vr (.leaf (.det .ac .bc)) (.cut .vi (.leaf (.det .ab .cd)) (.leaf (.det .ac .bc)))))) (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .bc))) (.leaf (.det .ad .bd))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc)))) (.leaf (.fAll)))) (.cut .vr (.cut .vi (.cut .ur (.leaf (.det .ab .ac)) (.leaf (.det .ab .bc))) (.leaf (.det .ad .bc))) (.cut .vi (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .bd))))) (.cut .ui (.cut .vr (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ab .bc))) (.cut .vi (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .bd)))) (.cut .vr (.leaf (.det .ab .bc)) (.cut .ur (.leaf (.det .ab .bc)) (.leaf (.order))))))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0316 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .vi (.cut .ui (.cut .vi (.leaf (.det .ac .bc)) (.leaf (.det .ac .bc))) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.det .ac .bc)))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0317 : QuinticShapeBox.Valid 1024 ⟨⟨⟨384,512⟩,⟨384,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .vr (.cut .vi (.cut .ur (.cut .ui (.cut .vr (.cut .vi (.leaf (.det .ac .bc)) (.leaf (.det .ab .bc))) (.cut .ur (.leaf (.det .ac .bc)) (.leaf (.det .ab .bc)))) (.cut .vr (.leaf (.det .ab .bc)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .bc))))) (.cut .ui (.cut .vr (.leaf (.det .ab .bc)) (.leaf (.det .ab .bc))) (.leaf (.det .ab .bc)))) (.cut .ur (.cut .ui (.cut .vr (.leaf (.det .ab .bc)) (.cut .vi (.cut .ur (.leaf (.det .ab .bc)) (.leaf (.det .ab .bc))) (.leaf (.det .ab .bc)))) (.cut .vr (.leaf (.det .ab .bc)) (.cut .vi (.leaf (.det .ab .bc)) (.leaf (.det .ab .bc))))) (.cut .ui (.cut .vr (.leaf (.det .ab .bc)) (.leaf (.det .ab .bc))) (.cut .vr (.leaf (.det .ab .bc)) (.leaf (.det .ab .bc)))))) (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ui (.leaf (.det .ac .bc)) (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac)))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order)))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box0318 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨-512,0⟩⟩⟩ :=
  QuinticShapeTree.sound 1024 _ (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .ur (.cut .vr (.cut .vi (.cut .ui (.cut .vi (.leaf (.det .ab .bd)) (.cut .ui (.cut .vi (.leaf (.det .ab .ac)) (.leaf (.det .ab .ac))) (.leaf (.det .ab .ac)))) (.leaf (.det .ab .ac))) (.cut .ui (.cut .vi (.cut .ui (.cut .vi (.leaf (.fAll)) (.leaf (.fAll))) (.leaf (.det .ab .ac))) (.cut .ui (.leaf (.fAll)) (.leaf (.fAll)))) (.leaf (.det .ab .ac)))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (.leaf (.order))) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem region_valid : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-1024,0⟩⟩⟩ :=
  (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-1024,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-1024,-512⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-1024,-512⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,1024⟩,⟨-1024,-512⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-1024,-512⟩⟩⟩ .vi box0196 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-768,-512⟩⟩⟩ .ur box0197 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-768,-512⟩⟩⟩ .ui box0198 box0199))) box0200) box0201) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-1024,-512⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,1024⟩,⟨-1024,-512⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-1024,-512⟩⟩⟩ .vi box0202 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-768,-512⟩⟩⟩ .ur box0203 box0204)) box0205) box0206)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-512,-384⟩⟩⟩ .ur box0207 box0208) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,64⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui box0209 box0210) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨64,128⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui box0211 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨64,128⟩,⟨64,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .vr box0212 box0213)))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ .vi box0214 box0215)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ .vi box0216 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,64⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui box0217 box0218) box0219)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ .vi box0220 box0221))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ .vi box0222 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,192⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui box0223 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,192⟩,⟨64,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .vr box0224 box0225)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨192,256⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui box0226 box0227))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ .vi box0228 box0229)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ .vi box0230 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,192⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,192⟩,⟨128,192⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .vr box0231 box0232) box0233) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨192,256⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨192,256⟩,⟨128,192⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨192,256⟩,⟨128,192⟩⟩,⟨⟨512,576⟩,⟨-384,-256⟩⟩⟩ .vi box0234 box0235) box0236) box0237))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ .vi box0238 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ .ur box0239 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨192,256⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ .ui box0240 box0241)))))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ui box0242 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .vr box0243 box0244)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ui box0245 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ .ur box0246 box0247) box0248) box0249)))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-512,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ .vr box0250 box0251) box0252) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ .ui box0253 box0254)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨-256,0⟩⟩⟩ .ur box0255 box0256))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr box0257 box0258) box0259) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr box0260 box0261) box0262)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-256,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ .ur box0263 box0264) box0265) box0266) box0267) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .vr box0268 box0269) box0270))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨-512,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨-512,-256⟩⟩⟩ .ur box0271 box0272) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨-256,0⟩⟩⟩ .ur box0273 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨128,256⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨-256,0⟩⟩⟩ .ui box0274 box0275))))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨0,128⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ .vi box0276 box0277) box0278) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-512,-256⟩⟩⟩ .vi box0279 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,320⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,320⟩,⟨128,192⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .vr box0280 box0281) box0282) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨320,384⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-384,-256⟩⟩⟩ .ui box0283 box0284))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ .vi box0285 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,320⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ .ui box0286 box0287) box0288)))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨384,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ui box0289 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨384,512⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr box0290 box0291))) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ui box0292 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,320⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ .ui box0293 box0294) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨320,384⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨-256,-128⟩⟩⟩ .ui box0295 box0296)) box0297) box0298)) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨384,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ui box0299 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨384,512⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .vr box0300 box0301)))) box0302) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ .vr box0303 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-512,-256⟩⟩⟩ .vi box0304 (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-384,-256⟩⟩⟩ .ur box0305 box0306))) box0307) box0308) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ur (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .vr (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨-256,0⟩⟩⟩ .vi box0309 box0310) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-256,0⟩⟩⟩ .vi (QuinticShapeBox.split_valid 1024 ⟨⟨⟨256,384⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨-256,-128⟩⟩⟩ .ur box0311 box0312) box0313)) box0314) (QuinticShapeBox.split_valid 1024 ⟨⟨⟨384,512⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .ui (QuinticShapeBox.split_valid 1024 ⟨⟨⟨384,512⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ .vr box0315 box0316) box0317))) box0318))))
end EHP.Certificates.QuinticShape

open EHP EHP.Certificates in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro u v H ho hs hi hbox
  rcases hbox with ⟨a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂⟩
  have data : QuinticShapeData u v := ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2.1,H.2.2.2.2.2.2⟩
  apply EHP.Certificates.QuinticShape.region_valid u v _ data ho hs
  norm_num [QuinticShapeBox.Contains, IntRectangle.Contains,IntSpan.Contains,Complex.mul_re,Complex.mul_im]
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
