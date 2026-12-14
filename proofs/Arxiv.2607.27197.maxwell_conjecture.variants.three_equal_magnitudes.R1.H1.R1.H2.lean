import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1_H1_R1
import Mathlib
-- Derived from the merged proof of Arxiv.2607.27197.maxwell_conjecture.variants.three_equal_magnitudes.R1.H1.

/-!
# Three equal planar charges

At an equilibrium, let `a` and `b` be the distance to the third charge divided by the
respective distances to the first two. Force balance gives the squared side lengths as
ratios of homogeneous expressions in `a`, `b` and `1`. The sum `u = a + b` exceeds one.
For fixed triangle shape and fixed `u`, a strict inequality determines `(a-b)^2` uniquely.

Eliminating `(a-b)^2` gives a degree-34 polynomial. On choosing the longest side as base,
two shape parameters lie in the unit square. Integer Bernstein coefficients on a dyadic
subdivision of this square bound the sign variations of the polynomial shifted by one.
Descartes' rule bounds the positive roots with multiplicity. For a symmetric triangle the
eliminant factors as one diagonal factor times a square, accounting for reflected pairs.
-/

namespace OMA.MaxwellH1Astra

abbrev Plane := ℝ × ℝ

def ds (p q : Plane) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

noncomputable def rad (p q : Plane) : ℝ := Real.sqrt (ds p q)

lemma rad_sq (p q : Plane) : rad p q ^ 2 = ds p q :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

structure Balance (p A B C : Plane) (a b : ℝ) : Prop where
  posa : 0 < a
  posb : 0 < b
  posc : 0 < ds p C
  ra : a^2 * ds p A = ds p C
  rb : b^2 * ds p B = ds p C
  ex : a^3*(p.1 - A.1) + b^3*(p.1 - B.1) + (p.1 - C.1) = 0
  ey : a^3*(p.2 - A.2) + b^3*(p.2 - B.2) + (p.2 - C.2) = 0

def sideWeight (a b c : ℝ) : ℝ := c^3 * ((a+b)*(a^3+b^3)-c^4)

private lemma pair_identity (p A B : Plane) (i j k l : ℝ)
    (hx : i*(p.1-A.1)+j*(p.1-B.1) = k) (hy : i*(p.2-A.2)+j*(p.2-B.2) = l) :
    i*j*ds A B = (i+j)*(i*ds p A+j*ds p B) - (k^2+l^2) := by
  rw [← hx, ← hy]; unfold ds; ring

lemma Balance.sides {p A B C : Plane} {a b : ℝ} (e : Balance p A B C a b) :
    (a*b)^3*ds A B = ds p C * sideWeight a b 1 ∧
    (a*b)^3*ds B C = ds p C * sideWeight b 1 a ∧
    (a*b)^3*ds A C = ds p C * sideWeight a 1 b := by
  have hAB := pair_identity p A B (a^3) (b^3) (-(p.1-C.1)) (-(p.2-C.2))
    (by linarith [e.ex]) (by linarith [e.ey])
  have hBC := pair_identity p B C (b^3) 1 (-(a^3*(p.1-A.1))) (-(a^3*(p.2-A.2)))
    (by linarith [e.ex]) (by linarith [e.ey])
  have hAC := pair_identity p A C (a^3) 1 (-(b^3*(p.1-B.1))) (-(b^3*(p.2-B.2)))
    (by linarith [e.ex]) (by linarith [e.ey])
  have hneg (r x y : ℝ) : (-(r*x))^2+(-(r*y))^2 = r^2*(x^2+y^2) := by ring
  simp only [neg_sq] at hAB
  rw [hneg] at hBC hAC
  change _ = _ - ds p C at hAB
  change _ = _ - (a^3)^2 * ds p A at hBC
  change _ = _ - (b^3)^2 * ds p B at hAC
  unfold sideWeight
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hAB + (a^3+b^3)*(a*e.ra + b*e.rb)
  · linear_combination a^3*hBC + a^3 * (b*(b^3+1)*e.rb - a^4*e.ra)
  · linear_combination b^3*hAC + b^3 * (a*(a^3+1)*e.ra - b^4*e.rb)

lemma Balance.sum_gt_one {p A B C : Plane} {a b : ℝ} (e : Balance p A B C a b)
    (hAB : 0 < ds A B) : 1 < a+b := by
  have ha := e.posa
  have hb := e.posb
  have hprod : 0 < (a*b)^3 * ds A B := by positivity
  rw [e.sides.1] at hprod
  have h := (mul_pos_iff_of_pos_left e.posc).mp hprod
  simp only [sideWeight, one_pow, one_mul] at h
  by_contra! hle
  have hlt : a^3+b^3 < (a+b)^3 := by nlinarith [mul_pos (mul_pos ha hb) (add_pos ha hb)]
  have hc : (a+b)^3 ≤ 1^3 := pow_le_pow_left₀ (by positivity) hle 3
  nlinarith [mul_le_mul hle (hlt.le.trans hc) (by positivity : 0 ≤ a^3+b^3) (by norm_num : (0:ℝ) ≤ 1)]

lemma Balance.unique_point {p p' A B C : Plane} {a b : ℝ}
    (e : Balance p A B C a b) (e' : Balance p' A B C a b) : p = p' := by
  have ha := e.posa
  have hb := e.posb
  have h : a^3+b^3+1 ≠ 0 := by positivity
  apply Prod.ext
  · exact mul_left_cancel₀ h (by linear_combination e.ex-e'.ex)
  · exact mul_left_cancel₀ h (by linear_combination e.ey-e'.ey)

lemma Balance.diff_sq_bound {p A B C : Plane} {a b : ℝ} (e : Balance p A B C a b) :
    (a+b)^2 * (a-b)^2 ≤ 1 := by
  let X := a^3 * (p.1-A.1)
  let Y := a^3 * (p.2-A.2)
  let U := b^3 * (p.1-B.1)
  let V := b^3 * (p.2-B.2)
  let d := ds p C
  have ha : X^2+Y^2 = a^4*d := by
    have h := e.ra
    dsimp [X,Y,d]; unfold ds at h ⊢; linear_combination a^4*h
  have hb : U^2+V^2 = b^4*d := by
    have h := e.rb
    dsimp [U,V,d]; unfold ds at h ⊢; linear_combination b^4*h
  have hc : (X+U)^2 + (Y+V)^2 = d := by
    have h1 : X+U = -(p.1-C.1) := by dsimp [X,U]; linarith [e.ex]
    have h2 : Y+V = -(p.2-C.2) := by dsimp [Y,V]; linarith [e.ey]
    rw [h1,h2]; simp only [neg_sq]; rfl
  have hh : 0 ≤ ((a^2+b^2)^2-1)*(1-(a^2-b^2)^2) := by
    apply nonneg_of_mul_nonneg_left (b := d^2) _ (sq_pos_of_pos e.posc)
    have h : ((a^2+b^2)^2-1)*(1-(a^2-b^2)^2)*d^2 = 4*(X*V-Y*U)^2 := by
      calc _ = 4 * (a^4*d) * (b^4*d) - (d-(a^4*d)-(b^4*d))^2 := by ring
           _ = _ := by rw [← ha, ← hb, ← hc]; ring
    rw [h]; positivity
  have hd : (a+b)^2 * (a-b)^2 = (a^2-b^2)^2 := by ring
  rw [hd]
  by_contra! h
  have h' : 0 < (a^2+b^2)^2-1 := by nlinarith [sq_nonneg (a*b)]
  exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg h' (by linarith))

def num {R : Type*} [CommRing R] (u q : R) : R := q^3*(-4*u-1) + q^2*(-16*u^3+3*u^2-4) +
  q*(-12*u^5-3*u^4+24*u) + u^6+4*u^4+8*u^3

def den {R : Type*} [CommRing R] (u q : R) : R := 24*q*u^2+8*u^4-32

def dif {R : Type*} [CommRing R] (u q : R) : R := -12*q^2*u^2 + q*(-16*u^4-8*u+8) - 4*u^6+8*u^3+24*u^2

lemma weight_num (a b : ℝ) : num (a+b) ((a-b)^2) =
    32*(sideWeight b 1 a + sideWeight a 1 b) := by unfold num sideWeight; ring

lemma weight_den (a b : ℝ) : den (a+b) ((a-b)^2) = 32*sideWeight a b 1 := by
  unfold den sideWeight; ring

lemma weight_dif (a b : ℝ) : (a-b)*dif (a+b) ((a-b)^2) =
    32*(sideWeight b 1 a - sideWeight a 1 b) := by unfold dif sideWeight; ring

set_option maxHeartbeats 4000000 in
lemma num_den_separate (u q r : ℝ) (hu : 1 < u) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hq' : u^2*q ≤ 1) (hr' : u^2*r ≤ 1) (hqr : q < r) :
    num u r * den u q < num u q * den u r := by
  let t := u-1
  let x := u^2*q
  let y := u^2*r
  have ht : 0 < t := sub_pos.mpr hu
  have hx : 0 ≤ x := mul_nonneg (sq_nonneg _) hq
  have hy : 0 ≤ y := mul_nonneg (sq_nonneg _) hr
  have hx' : 0 ≤ 1-x := sub_nonneg.mpr hq'
  have hy' : 0 ≤ 1-y := sub_nonneg.mpr hr'
  let c00 : ℝ := (((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256320) * t + 685056) * t + 1401600) * t + 2231328) * t + 2780160) * t + 2704992) * t + 2038272) * t + 1177632) * t + 522432) * t + 186624) * t + 60672) * t + 18912) * t + 4511) * t + 528)
  have hc00 : 0 ≤ c00 := by dsimp [c00]; positivity
  let c01 : ℝ := (((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256384) * t + 685876) * t + 1406448) * t + 2248856) * t + 2823184) * t + 2779884) * t + 2131680) * t + 1259504) * t + 569376) * t + 199948) * t + 58160) * t + 15000) * t + 3055) * t + 324)
  have hc01 : 0 ≤ c01 := by dsimp [c01]; positivity
  let c02 : ℝ := ((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256448) * t + 686696) * t + 1411296) * t + 2266384) * t + 2866240) * t + 2855072) * t + 2226304) * t + 1344288) * t + 620672) * t + 217192) * t + 57376) * t + 10992) * t + 1183) * t^1
  have hc02 : 0 ≤ c02 := by dsimp [c02]; positivity
  let c10 : ℝ := (((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256384) * t + 685876) * t + 1406448) * t + 2248856) * t + 2823184) * t + 2779884) * t + 2131680) * t + 1259504) * t + 569376) * t + 199948) * t + 58160) * t + 15000) * t + 3055) * t + 324)
  have hc10 : 0 ≤ c10 := by dsimp [c10]; positivity
  let c11 : ℝ := (((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256448) * t + 686696) * t + 1411296) * t + 2266384) * t + 2866312) * t + 2855696) * t + 2228704) * t + 1349688) * t + 628640) * t + 225448) * t + 63616) * t + 14376) * t + 2359) * t + 192)
  have hc11 : 0 ≤ c11 := by dsimp [c11]; positivity
  let c12 : ℝ := ((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256512) * t + 687516) * t + 1416144) * t + 2283912) * t + 2909472) * t + 2931804) * t + 2326944) * t + 1442784) * t + 692304) * t + 255120) * t + 71328) * t + 14208) * t + 1535) * t^1
  have hc12 : 0 ≤ c12 := by dsimp [c12]; positivity
  let c20 : ℝ := ((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256448) * t + 686696) * t + 1411296) * t + 2266384) * t + 2866240) * t + 2855072) * t + 2226304) * t + 1344288) * t + 620672) * t + 217192) * t + 57376) * t + 10992) * t + 1183) * t^1
  have hc20 : 0 ≤ c20 := by dsimp [c20]; positivity
  let c21 : ℝ := ((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256512) * t + 687516) * t + 1416144) * t + 2283912) * t + 2909472) * t + 2931804) * t + 2326944) * t + 1442784) * t + 692304) * t + 255120) * t + 71328) * t + 14208) * t + 1535) * t^1
  have hc21 : 0 ≤ c21 := by dsimp [c21]; positivity
  let c22 : ℝ := ((((((((((((((((96 * t + 1680) * t + 13824) * t + 71136) * t + 256576) * t + 688336) * t + 1420992) * t + 2301440) * t + 2952736) * t + 3008832) * t + 2428800) * t + 1544192) * t + 768384) * t + 297472) * t + 88064) * t + 18432) * t + 2047) * t^1
  have hc22 : 0 ≤ c22 := by dsimp [c22]; positivity
  let s0 := 1*c00*x^0*(1-x)^2*y^0*(1-y)^2 +
    2*c01*x^0*(1-x)^2*y^1*(1-y)^1 +
    1*c02*x^0*(1-x)^2*y^2*(1-y)^0 +
    2*c10*x^1*(1-x)^1*y^0*(1-y)^2 +
    4*c11*x^1*(1-x)^1*y^1*(1-y)^1 +
    2*c12*x^1*(1-x)^1*y^2*(1-y)^0 +
    1*c20*x^2*(1-x)^0*y^0*(1-y)^2 +
    2*c21*x^2*(1-x)^0*y^1*(1-y)^1 +
    1*c22*x^2*(1-x)^0*y^2*(1-y)^0
  have hs0 : 0 ≤ s0 := by dsimp only [s0]; positivity
  have hi : (num u q*den u r-num u r*den u q)*u^8 = (r-q)*(t+s0) := by
    dsimp only [num,den,t,s0,x,y,c00,c01,c02,c10,c11,c12,c20,c21,c22]; ring
  have hp : 0 < (num u q * den u r - num u r * den u q)*u^8 := by
    rw [hi]; exact mul_pos (sub_pos.mpr hqr) (add_pos_of_pos_of_nonneg ht hs0)
  exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))

def b50 {R : Type*} [CommRing R] (u : R) : R := -23328*u^16 + 93312*u^12
def b40 {R : Type*} [CommRing R] (u : R) : R := 3456*u^22 + 10368*u^19 - 34236*u^18 + 27216*u^16 - 7776*u^15 + 98496*u^14 + 1728*u^13 - 64800*u^12 - 41472*u^11 - 19872*u^10 - 6912*u^9 + 10368*u^8 - 3456*u^6
def b31 {R : Type*} [CommRing R] (u : R) : R := -3456*u^22 - 10368*u^19 + 13824*u^18 + 10368*u^16 - 4536*u^15 - 23004*u^14 + 864*u^13 - 101736*u^12 + 50544*u^11 + 23112*u^10 - 3456*u^9 - 38880*u^8 - 25920*u^7 - 4320*u^6
def b30 {R : Type*} [CommRing R] (u : R) : R := -128*u^28 - 768*u^25 + 3536*u^24 - 7488*u^22 + 1008*u^21 - 20580*u^20 - 8768*u^19 + 34968*u^18 + 18768*u^17 + 31544*u^16 - 8632*u^15 - 70572*u^14 - 39648*u^13 - 5036*u^12 + 11040*u^11 + 30064*u^10 + 13632*u^9 - 2664*u^8 - 1568*u^7 + 176*u^6 + 384*u^5 + 664*u^4 + 128*u^3 - 192*u^2 + 32
def b22 {R : Type*} [CommRing R] (u : R) : R := -1728*u^13 - 1296*u^12 - 324*u^11 - 27*u^10 + 6912*u^9 + 5184*u^8 + 1296*u^7 + 108*u^6
def b21 {R : Type*} [CommRing R] (u : R) : R := -3024*u^24 - 1728*u^22 - 6480*u^21 + 13392*u^20 - 10176*u^19 + 22608*u^18 - 11628*u^17 - 40686*u^16 + 38184*u^15 - 90864*u^14 + 58248*u^13 + 72780*u^12 + 20448*u^11 - 35994*u^10 - 26532*u^9 - 1674*u^8 + 24264*u^7 + 21432*u^6 + 6552*u^5 + 1092*u^4 - 288*u^3 - 576*u^2 - 288*u - 48
def b20 {R : Type*} [CommRing R] (u : R) : R := -112*u^30 + 320*u^28 - 32*u^27 + 1200*u^26 + 1152*u^25 - 3696*u^24 - 3504*u^23 - 1287*u^22 + 1536*u^21 + 15264*u^20 + 16032*u^19 - 496*u^18 - 16932*u^17 - 30598*u^16 - 11912*u^15 + 11898*u^14 + 18432*u^13 + 18412*u^12 + 6876*u^11 - 5627*u^10 - 5900*u^9 - 2706*u^8 - 808*u^7 + 649*u^6 + 336*u^5 - 252*u^4 - 120*u^3
def b12 {R : Type*} [CommRing R] (u : R) : R := 2688*u^22 - 672*u^21 - 336*u^20 + 8448*u^19 - 12288*u^18 + 1920*u^17 + 8580*u^16 - 1608*u^15 + 14172*u^14 - 3060*u^13 + 22296*u^12 - 29136*u^11 - 5616*u^10 + 5064*u^9 + 25644*u^8 + 9216*u^7 - 6480*u^6 - 948*u^5 + 4056*u^4 + 3360*u^3 + 1368*u^2 + 288*u + 24
def b11 {R : Type*} [CommRing R] (u : R) : R := -128*u^28 - 480*u^27 - 672*u^26 + 1152*u^25 - 2032*u^24 + 1440*u^23 + 10728*u^22 - 6288*u^21 + 7812*u^20 + 5880*u^19 - 26040*u^18 + 8256*u^17 - 1940*u^16 + 9744*u^15 + 40488*u^14 - 3900*u^13 - 22084*u^12 - 8148*u^11 - 6088*u^10 + 11736*u^9 + 13212*u^8 - 320*u^7 - 5756*u^6 - 4476*u^5 - 2208*u^4 - 316*u^3 + 384*u^2 + 144*u
def b10 {R : Type*} [CommRing R] (u : R) : R := -16*u^32 + 160*u^30 + 224*u^29 - 140*u^28 - 352*u^27 - 1056*u^26 - 1924*u^25 + 880*u^24 + 3856*u^23 + 3636*u^22 + 2112*u^21 - 3992*u^20 - 8820*u^19 - 5792*u^18 + 600*u^17 + 6560*u^16 + 7912*u^15 + 4196*u^14 - 960*u^13 - 3868*u^12 - 3028*u^11 - 1240*u^10 - 52*u^9 + 576*u^8 + 432*u^7 + 96*u^6
def b03 {R : Type*} [CommRing R] (u : R) : R := -256*u^19 - 192*u^18 - 48*u^17 - 772*u^16 + 448*u^15 + 624*u^14 - 396*u^13 - 416*u^12 - 1644*u^11 - 1161*u^10 - 2592*u^9 + 552*u^8 + 2320*u^7 + 1164*u^6 - 2076*u^5 - 3248*u^4 - 1840*u^3 - 516*u^2 - 72*u - 4
def b02 {R : Type*} [CommRing R] (u : R) : R := -768*u^25 + 2160*u^24 - 736*u^23 - 2868*u^22 + 8560*u^21 - 11152*u^20 - 800*u^19 + 3308*u^18 - 3684*u^17 + 12074*u^16 - 14120*u^15 + 24952*u^14 - 27372*u^13 - 8628*u^12 - 8348*u^11 + 19062*u^10 + 9268*u^9 - 7914*u^8 - 8272*u^7 - 3140*u^6 - 556*u^5 - 1140*u^4 - 1276*u^3 - 580*u^2 - 136*u - 16
def b01 {R : Type*} [CommRing R] (u : R) : R := 16*u^30 - 240*u^29 + 52*u^28 + 704*u^27 - 480*u^26 + 276*u^25 + 2016*u^24 - 1728*u^23 - 3141*u^22 + 1440*u^21 - 1656*u^20 - 2124*u^19 + 4720*u^18 + 1692*u^17 + 2458*u^16 - 4792*u^15 - 9642*u^14 - 816*u^13 + 2336*u^12 + 2472*u^11 + 3131*u^10 - 1216*u^9 - 2634*u^8 - 1280*u^7 - 829*u^6 + 240*u^5 + 684*u^4 + 216*u^3
def b00 {R : Type*} [CommRing R] (u : R) : R := 4*u^34 + 24*u^31 - 64*u^30 - 144*u^29 + 4*u^28 + 96*u^27 + 360*u^26 + 608*u^25 - 16*u^24 - 624*u^23 - 880*u^22 - 992*u^21 + 24*u^20 + 1056*u^19 + 1060*u^18 + 768*u^17 - 16*u^16 - 744*u^15 - 624*u^14 - 272*u^13 + 4*u^12 + 192*u^11 + 144*u^10 + 32*u^9

def elim (u L M : ℝ) : ℝ :=
  b50 u * L^5 * M^0 +
  b40 u * L^4 * M^0 +
  b31 u * L^3 * M^1 +
  b30 u * L^3 * M^0 +
  b22 u * L^2 * M^2 +
  b21 u * L^2 * M^1 +
  b20 u * L^2 * M^0 +
  b12 u * L^1 * M^2 +
  b11 u * L^1 * M^1 +
  b10 u * L^1 * M^0 +
  b03 u * L^0 * M^3 +
  b02 u * L^0 * M^2 +
  b01 u * L^0 * M^1 +
  b00 u * L^0 * M^0

def clearElim {R : Type*} [CommRing R] (u n m d : R) : R :=
  b50 u * n^5 * m^0 * d^1 +
  b40 u * n^4 * m^0 * d^2 +
  b31 u * n^3 * m^1 * d^1 +
  b30 u * n^3 * m^0 * d^3 +
  b22 u * n^2 * m^2 * d^0 +
  b21 u * n^2 * m^1 * d^2 +
  b20 u * n^2 * m^0 * d^4 +
  b12 u * n^1 * m^2 * d^1 +
  b11 u * n^1 * m^1 * d^3 +
  b10 u * n^1 * m^0 * d^5 +
  b03 u * n^0 * m^3 * d^0 +
  b02 u * n^0 * m^2 * d^2 +
  b01 u * n^0 * m^1 * d^4 +
  b00 u * n^0 * m^0 * d^6

lemma clear_elim (u L M n m d : ℝ) (hn : L*d=n) (hm : M*d^2=m) :
    elim u L M * d^6 = clearElim u n m d := by
  rw [← hn, ← hm]; unfold elim clearElim; ring

/- The identity has degree at most 58 in the sum and 16 in the squared difference.
Integer evaluations on a 59 by 17 grid certify it by univariate interpolation in each variable. -/
namespace Grid

def expanded {R : Type*} [CommRing R] (u q : R) : R :=
  clearElim u (num u q) (q*dif u q^2) (den u q)

set_option maxHeartbeats 1500000 in
lemma map_expanded {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (u q : R) : h (expanded u q) = expanded (h u) (h q) := by
  simp [map_ofNat, expanded, num, den, dif, b50, b40, b31, b30, b22, b21, b20, b12, b11, b10, b03, b02, b01, b00, clearElim]

open Polynomial

set_option maxHeartbeats 4000000 in
lemma deg_u (q : ℝ) : (expanded X (C q)).natDegree ≤ 58 := by
  unfold expanded clearElim b00 b01 b02 b03 b10 b11 b12 b20 b21 b22 b30 b31 b40 b50 dif den num
  compute_degree

set_option maxHeartbeats 4000000 in
lemma deg_q (u : ℝ) : (expanded (C u) X).natDegree ≤ 16 := by
  unfold expanded clearElim b00 b01 b02 b03 b10 b11 b12 b20 b21 b22 b30 b31 b40 b50 dif den num
  compute_degree

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem g0 : ∀ j : Fin 6, ∀ i : Fin 59, expanded (i:ℤ) (j:ℤ) = 0 := by
  intro j; fin_cases j <;> decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem g1 : ∀ j : Fin 6, ∀ i : Fin 59, expanded (i:ℤ) ((j:ℕ)+6:ℤ) = 0 := by
  intro j; fin_cases j <;> decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem g2 : ∀ j : Fin 5, ∀ i : Fin 59, expanded (i:ℤ) ((j:ℕ)+12:ℤ) = 0 := by
  intro j; fin_cases j <;> decide +kernel

lemma grid (i : Fin 59) (j : Fin 17) : expanded (i:ℤ) (j:ℤ) = 0 := by
  by_cases h1 : j.1 < 6
  · exact g0 ⟨j.1, h1⟩ i
  · by_cases h2 : j.1 < 12
    · have h := g1 ⟨j.1 - 6, by omega⟩ i; rwa [show ((j.1 - 6 : ℕ) + 6 : ℤ) = (j : ℤ) by omega] at h
    · have h := g2 ⟨j.1 - 12, by omega⟩ i; rwa [show ((j.1 - 12 : ℕ) + 12 : ℤ) = (j : ℤ) by omega] at h

private lemma fin_real_inj {n : ℕ} : Function.Injective (fun i : Fin n => (i:ℝ)) := by
  intro i j h; apply Fin.ext; change ((i:ℕ):ℝ) = ((j:ℕ):ℝ) at h; exact_mod_cast h

lemma expanded_zero (u q : ℝ) : expanded u q = 0 := by
  have he (i : Fin 59) (j : Fin 17) : expanded (i:ℝ) (j:ℝ) = 0 := by
    have h := congrArg (Int.castRingHom ℝ) (grid i j)
    rw [map_expanded] at h; simpa using h
  have h1 (j : Fin 17) : expanded X (C (j:ℝ)) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (@fin_real_inj 59) (fun i => ?_) ?_
    · change (evalRingHom (i:ℝ)) _ = _
      rw [map_expanded]; simpa using he i j
    · simpa using (Nat.lt_succ_of_le (deg_u j))
  have h2 : expanded (C u) X = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (@fin_real_inj 17) (fun j => ?_) ?_
    · have H := congrArg (evalRingHom u) (h1 j)
      rw [map_expanded] at H
      change (evalRingHom (j:ℝ)) _ = _
      rw [map_expanded]; simpa using H
    · simpa using (Nat.lt_succ_of_le (deg_q u))
  have H := congrArg (evalRingHom q) h2
  rw [map_expanded] at H; simpa using H

end Grid

lemma clearElim_eq_zero (u q : ℝ) :
    clearElim u (num u q) (q * dif u q ^ 2) (den u q) = 0 := Grid.expanded_zero u q

lemma elim_eq_zero (u q L M : ℝ) (hd : den u q ≠ 0)
    (hl : L*den u q=num u q) (hm : M*den u q^2=q*dif u q^2) : elim u L M = 0 := by
  apply (mul_eq_zero.mp _).resolve_right (pow_ne_zero 6 hd)
  rw [clear_elim _ _ _ _ _ _ hl hm,clearElim_eq_zero]

noncomputable def ratioA (p A C : Plane) : ℝ := rad p C / rad p A

def Equil (p A B C : Plane) : Prop :=
  ds p A ≠ 0 ∧ ds p B ≠ 0 ∧ ds p C ≠ 0 ∧
  (p.1-A.1)/rad p A^3 + (p.1-B.1)/rad p B^3 + (p.1-C.1)/rad p C^3 = 0 ∧
  (p.2-A.2)/rad p A^3 + (p.2-B.2)/rad p B^3 + (p.2-C.2)/rad p C^3 = 0

lemma equil_balance {p A B C : Plane} (e : Equil p A B C) :
    Balance p A B C (ratioA p A C) (ratioA p B C) := by
  obtain ⟨eA,eB,eC,ex,ey⟩ := e
  have rp (X : Plane) (hX : ds p X ≠ 0) : 0 < rad p X := by
    apply Real.sqrt_pos.mpr
    exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne hX.symm
  have ha := rp A eA
  have hb := rp B eB
  have hc := rp C eC
  unfold ratioA
  refine ⟨div_pos hc ha,div_pos hc hb,by rw [← rad_sq]; positivity,?_,?_,?_,?_⟩
  · rw [← rad_sq, ← rad_sq]; field_simp
  · rw [← rad_sq, ← rad_sq]; field_simp
  · calc _ = rad p C^3 * ((p.1-A.1)/rad p A^3 + (p.1-B.1)/rad p B^3 + (p.1-C.1)/rad p C^3) := by field_simp
         _ = 0 := by rw [ex,mul_zero]
  · calc _ = rad p C^3 * ((p.2-A.2)/rad p A^3 + (p.2-B.2)/rad p B^3 + (p.2-C.2)/rad p C^3) := by field_simp
         _ = 0 := by rw [ey,mul_zero]

noncomputable def shapeL (A B C : Plane) := (ds B C + ds A C) / ds A B
noncomputable def shapeJ (A B C : Plane) := (ds B C - ds A C) / ds A B

lemma Balance.shape {p A B C : Plane} {a b : ℝ} (e : Balance p A B C a b)
    (hAB : 0 < ds A B) :
    0 < den (a+b) ((a-b)^2) ∧
    shapeL A B C * den (a+b) ((a-b)^2) = num (a+b) ((a-b)^2) ∧
    shapeJ A B C * den (a+b) ((a-b)^2) = (a-b)*dif (a+b) ((a-b)^2) := by
  obtain ⟨h0,h1,h2⟩ := e.sides
  have hp := e.posc
  have ha := e.posa
  have hb := e.posb
  rw [weight_num,weight_den,weight_dif]
  have hw : 0 < sideWeight a b 1 := (mul_pos_iff_of_pos_left hp).mp (h0 ▸ (by positivity))
  refine ⟨by positivity,?_,?_⟩
  · unfold shapeL; field_simp
    apply mul_left_cancel₀ hp.ne'
    linear_combination (ds B C + ds A C)*(-h0)+ds A B*(h1+h2)
  · unfold shapeJ; field_simp
    apply mul_left_cancel₀ hp.ne'
    linear_combination (ds B C - ds A C)*(-h0)+ds A B*(h1-h2)

lemma Balance.eliminant {p A B C : Plane} {a b : ℝ} (e : Balance p A B C a b)
    (hAB : 0 < ds A B) : elim (a+b) (shapeL A B C) ((shapeJ A B C)^2) = 0 := by
  obtain ⟨hd, hL, hJ⟩ := e.shape hAB
  apply elim_eq_zero _ _ _ _ hd.ne' hL
  rw [← mul_pow, hJ, mul_pow]

lemma same_diff_sq {u q r L : ℝ} (hu : 1 < u) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hq' : u^2*q ≤ 1) (hr' : u^2*r ≤ 1)
    (h : L * den u q = num u q) (h' : L * den u r = num u r) : q = r := by
  rcases lt_trichotomy q r with hqr | hqr | hrq
  · have hlt := num_den_separate _ _ _ hu hq hr hq' hr' hqr
    rw [← h, ← h'] at hlt; linarith only [show L*den u r*den u q = L*den u q*den u r by ring,hlt]
  · exact hqr
  · have hlt := num_den_separate _ _ _ hu hr hq hr' hq' hrq
    rw [← h, ← h'] at hlt; linarith only [show L*den u r*den u q = L*den u q*den u r by ring,hlt]

lemma unique_sum {p p' A B C : Plane} {a b a' b' : ℝ}
    (hAB : 0 < ds A B) (e : Balance p A B C a b) (e' : Balance p' A B C a' b')
    (hs : a+b = a'+b') (hJ : shapeJ A B C ≠ 0) : p=p' := by
  obtain ⟨hd,hL,h⟩ := e.shape hAB
  obtain ⟨_,hL',h'⟩ := e'.shape hAB
  have he' := e'.diff_sq_bound
  rw [← hs] at hL' h' he'
  have hq := same_diff_sq (e.sum_gt_one hAB) (sq_nonneg _) (sq_nonneg _) e.diff_sq_bound he' hL hL'
  rw [← hq] at h'
  have hn : dif (a+b) ((a-b)^2) ≠ 0 := by
    intro hz; rw [hz,mul_zero] at h; exact mul_ne_zero hJ hd.ne' h
  have hh := mul_right_cancel₀ hn (h.symm.trans h')
  have aa : a = a' := by linarith
  have bb : b = b' := by linarith
  subst a'; subst b'; exact e.unique_point e'

lemma choose_chart {A B C : Plane} (hc : 0 < ds A B) (ha : 0 < ds B C) (hb : 0 < ds A C)
    (h₁ : ds B C ≤ ds A B) (h₂ : ds A C ≤ ds A B) :
    ∃ x v : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      shapeL A B C = (1+x^2+v*(3-2*x-x^2))/2 ∧ (shapeJ A B C)^2=x^2 := by
  let aa := ds B C / ds A B
  let bb := ds A C / ds A B
  let x := |aa-bb|
  have hap : 0 < aa := div_pos ha hc
  have hbp : 0 < bb := div_pos hb hc
  have ha1 : aa ≤ 1 := (div_le_one hc).mpr h₁
  have hb1 : bb ≤ 1 := (div_le_one hc).mpr h₂
  have hx : 0 ≤ x := abs_nonneg _
  have hx1 : x < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hh : aa+bb+x ≤ 2 := by
    dsimp only [x]; rcases le_total aa bb with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have hs : x^2=(aa-bb)^2 := sq_abs _
  have hl : shapeL A B C = aa + bb := by unfold shapeL aa bb; ring
  have hj : shapeJ A B C = aa - bb := by unfold shapeJ aa bb; ring
  have harea : 0 ≤ 2*(aa+bb)-1-x^2 := by
    rw [hs]; dsimp only [aa,bb]
    have he : (2*(ds B C / ds A B + ds A C / ds A B) - 1 - (ds B C/ds A B-ds A C/ds A B)^2)*ds A B^2 =
        4*((A.1-C.1)*(B.2-C.2)-(A.2-C.2)*(B.1-C.1))^2 := by
      field_simp; unfold ds; ring
    apply nonneg_of_mul_nonneg_left (b := ds A B^2) _ (by positivity)
    rw [he]; positivity
  have hd : 0 < 3-2*x-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 3+x by linarith)]
  let v := (2*(aa+bb)-1-x^2)/(3-2*x-x^2)
  refine ⟨x,v,hx,hx1.le,div_nonneg harea hd.le,(div_le_one hd).mpr (by linarith),?_,?_⟩
  · rw [hl]; dsimp only [v]; rw [div_mul_cancel₀ _ hd.ne']; ring
  · rw [hj,hs]

/- Homogeneous Bernstein representations and the sign-variation bound. -/

abbrev Table := Array (Array ℤ)

def entry (p : Table) (i j : ℕ) : ℤ := (p[i]?.getD #[])[j]?.getD 0

def mon (d i : ℕ) (x y : ℝ) : ℝ := x^i*y^(d-i)

def value (p : Table) (x y v w : ℝ) : ℝ :=
  ∑ i : Fin 11, ∑ j : Fin 6, (entry p i j : ℝ) * mon 10 i x y * mon 5 j v w

def tx (m p : Table) : Table := Array.ofFn fun i : Fin 11 => Array.ofFn fun j : Fin 6 =>
  (List.ofFn (fun k : Fin 11 => entry m i k * entry p k j)).sum

def ty (m p : Table) : Table := Array.ofFn fun i : Fin 11 => Array.ofFn fun j : Fin 6 =>
  (List.ofFn (fun k : Fin 6 => entry m j k * entry p i k)).sum

private lemma entry_tx (m p : Table) (i : Fin 11) (j : Fin 6) :
    entry (tx m p) i j = ∑ k : Fin 11, entry m i k * entry p k j := by
  simp [tx,entry, i.isLt,j.isLt,Fin.sum_univ_succ]

private lemma entry_ty (m p : Table) (i : Fin 11) (j : Fin 6) :
    entry (ty m p) i j = ∑ k : Fin 6, entry m j k * entry p i k := by
  simp [ty,entry, i.isLt,j.isLt,Fin.sum_univ_succ]

lemma tx_spec (m p : Table) (x y v w X Y : ℝ)
    (h : ∀ k : Fin 11, mon 10 k X Y = ∑ i : Fin 11,(entry m i k : ℝ)*mon 10 i x y) :
    value p X Y v w = value (tx m p) x y v w := by
  unfold value
  simp_rw [h,entry_tx,Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]; enter [2,j]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _; ring

lemma ty_spec (m p : Table) (x y v w V W : ℝ)
    (h : ∀ k : Fin 6, mon 5 k V W = ∑ i : Fin 6,(entry m i k : ℝ)*mon 5 i v w) :
    value p x y V W = value (ty m p) x y v w := by
  unfold value
  simp_rw [h,entry_ty,Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _; ring

inductive Mark where
  | up | down | both
  deriving DecidableEq

def Mark.fits : Mark → ℝ → Prop
  | .up, c => 0 ≤ c
  | .down, c => c ≤ 0
  | .both, _ => True

def bounds : List Mark → ℕ × ℕ
  | [] => (0,0)
  | m::ms =>
    let (p,n) := bounds ms
    match m with
    | .up => (p,max n (p+1))
    | .down => (max p (n+1), n)
    | .both => (max p (n+1),max n (p+1))

private noncomputable def signs (cs : List ℝ) := (cs.map SignType.sign).filter (· ≠ 0)

private lemma signs_bound {ms : List Mark} {cs : List ℝ}
    (h : List.Forall₂ Mark.fits ms cs) :
    ((signs cs).destutter' (· ≠ ·) 1).length ≤ (bounds ms).1 + 1 ∧
    ((signs cs).destutter' (· ≠ ·) (-1)).length ≤ (bounds ms).2 + 1 := by
  induction h with
  | nil => simp [signs,bounds]
  | @cons m c ms cs hm h ih =>
    obtain ⟨hp,hn⟩ := ih
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hs := sign_eq_neg_one_iff.mpr hc
      cases m <;> simp_all [signs, bounds, Mark.fits] <;> first | (exfalso; linarith) | omega
    · cases m <;> simp_all [signs, bounds] <;> omega
    · have hs := sign_eq_one_iff.mpr hc
      cases m <;> simp_all [signs, bounds, Mark.fits] <;> first | (exfalso; linarith) | omega

private lemma destutter_le (p : SignType) (cs : List SignType) :
    (cs.destutter (· ≠ ·)).length ≤ (cs.destutter' (· ≠ ·) p).length := by
  cases cs with
  | nil => simp [List.destutter,List.destutter']
  | cons h t =>
    by_cases e : p=h
    · subst h; simp [List.destutter,List.destutter']
    · simp [List.destutter,List.destutter',e]

lemma changes_bound (P : Polynomial ℝ) (ms : List Mark)
    (h : List.Forall₂ Mark.fits ms P.coeffList) : P.signVariations ≤ (bounds ms).1 := by
  have H := (signs_bound h).1
  have D := destutter_le 1 (signs P.coeffList)
  change ((signs P.coeffList).destutter (· ≠ ·)).length - 1 ≤ _
  omega
def tableMark (p : Table) : Mark :=
  if ∀ i : Fin 11, ∀ j : Fin 6, 0 ≤ entry p i j then .up
  else if ∀ i : Fin 11, ∀ j : Fin 6, entry p i j ≤ 0 then .down else .both

lemma mark_fits (p : Table) (x y v w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : 0 ≤ v) (hw : 0 ≤ w) : (tableMark p).fits (value p x y v w) := by
  unfold tableMark
  split_ifs with h k
  · apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    have hc : (0:ℝ) ≤ entry p i j := by exact_mod_cast h i j
    unfold mon; positivity
  · apply Finset.sum_nonpos; intro i _; apply Finset.sum_nonpos; intro j _
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity)
    exact_mod_cast k i j
  · trivial

def Good (ts : List Table) : Prop := ∀ x y v w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ v → 0 ≤ w →
  ∃ ms : List Mark, (bounds ms).1 ≤ 4 ∧ List.Forall₂ Mark.fits ms (ts.map (fun p => value p x y v w))

lemma good_leaf (ts : List Table) (h : (bounds (ts.map tableMark)).1 ≤ 4) : Good ts := by
  intro x y v w hx hy hv hw
  refine ⟨ts.map tableMark,h,?_⟩
  clear h; induction ts with
  | nil => constructor
  | cons p ts ih => exact .cons (mark_fits p x y v w hx hy hv hw) ih


def all6 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

lemma all6_at (f : ℕ → Bool) (h : all6 f = true) (i : Fin 6) : f i = true := by
  simp only [all6,Bool.and_eq_true] at h; fin_cases i <;> tauto

def all11 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9 && f 10

lemma all11_at (f : ℕ → Bool) (h : all11 f = true) (i : Fin 11) : f i = true := by
  simp only [all11,Bool.and_eq_true] at h; fin_cases i <;> tauto


private def t0 : Table := #[#[800,74752,2099432,16773992,51531712,53789312],#[8000,700352,18394416,138390800,400264544,392949888],#[45440,3275328,73736136,519737768,1395194784,1248294144],#[171520,9751936,177175200,1155241024,2835358240,2250819840],#[460288,20032768,284858400,1673631424,3659385376,2519778432],#[898048,29210112,323580672,1641517696,3072436224,1797850752],#[1230848,29788160,265763328,1088307200,1657713152,806611968],#[1114112,20062208,153182208,466847744,548827136,216213504],#[524288,8650752,54263808,116129792,101449728,31457280],#[0,2097152,8388608,12582912,8388608,2097152],#[0,0,0,0,0,0]]
private def t1 : Table := #[#[24960,1746144,34945296,242945328,681252480,652929792],#[249600,16380544,307515616,2013453216,5319778624,4807033600],#[1331584,75190240,1247617616,7618877872,18642550720,15422294528],#[4662272,217466048,3053443392,17127597888,38157472960,28170331648],#[11389952,426235776,4994725312,25133999616,49775266496,32087691008],#[19841024,577091840,5694700288,24911659520,42450388736,23440590592],#[23926784,536970240,4559414272,16580573184,23393758208,10859555840],#[18513920,332619776,2476511232,7062994944,7934365696,3033776128],#[7340032,132775936,812908544,1715470336,1486618624,458620928],#[0,29360128,117440512,176160768,117440512,29360128],#[0,0,0,0,0,0]]
private def t2 : Table := #[#[341248,17697920,264351112,1585859656,4037980352,3515408512],#[3412480,166318080,2338237424,13215579472,31726335456,26128043648],#[17226496,740055808,9423479784,49907342344,111293937952,84599128320],#[55912448,2033027072,22687131936,111281725376,227094373280,155871841536],#[123982848,3715487360,36018870944,160721170752,294283449248,178889095808],#[190441472,4570406912,39067979520,155029639808,248213755904,131311983744],#[192569344,3689787904,28812011520,98691268096,134068532224,60692057088],#[107569152,1796454400,13652021248,38905350144,43502608384,16560394240],#[6651904,408420352,3446857728,7956570112,7172988928,2261508096],#[-28311552,-36700160,136314880,346030080,277872640,76546048],#[-8388608,-41943040,-83886080,-83886080,-41943040,-8388608]]
private def t3 : Table := #[#[2669376,101502624,1166685120,6008905056,13866265344,10739197440],#[26693760,956255744,10381944704,50404610688,109697819264,80838826496],#[127706944,4074642336,40753494848,187683651424,382470744192,263842279424],#[381005312,10333967552,92658576384,404218554816,765161228416,486646457344],#[747627520,16629009792,133238420864,549003583616,955821267584,552840168960],#[945511424,16359787776,121884497152,477169706240,756377580288,393322213888],#[632818688,7673198592,64237622272,250869642240,361773191168,168100791296],#[-76836864,-1914191872,9658880000,61521301504,86793379840,36768313344],#[-551518208,-4848599040,-9991241728,-6397313024,542294016,1245446144],#[-441974784,-2693267456,-6353321984,-7320109056,-4143448064,-925368320],#[-117440512,-587202560,-1174405120,-1174405120,-587202560,-117440512]]
private def t4 : Table := #[#[12921952,350051120,3093174496,13575408016,28708684928,18796314880],#[129219520,3310216960,27740981952,114789613120,228630900160,144447889152],#[578163296,13064707376,101407854880,408471225104,775805367488,472379766784],#[1524037888,27931432864,193275644160,784846630688,1445506417344,849027120640],#[2367027712,29973316032,180030640448,831082834496,1557821305280,893495546112],#[1549187584,-1769270912,-7868656768,349101731200,871470998656,521641128704],#[-1764261376,-53908644352,-231932881920,-235788518400,52216285696,108216305152],#[-5476354048,-79839492096,-291458766848,-419686803456,-256973504512,-54382329856],#[-6122168320,-59565801472,-183205216256,-253442523136,-164921761792,-41240821760],#[-3492806656,-23892590592,-60642295808,-73499410432,-43178262528,-9921363968],#[-834666496,-4173332480,-8346664960,-8346664960,-4173332480,-834666496]]
private def t5 : Table := #[#[37306592,626601952,3657459488,12930977312,28126955008,11461697024],#[373065920,5972640192,33368920768,110762737472,223505639808,95162616832],#[1454033504,17892958496,79855449504,290019959648,637262085248,289726298112],#[2678685952,7582995328,-69638817408,31758651520,623553682816,356008768512],#[98530176,-97161231296,-755564154752,-1418263570368,-721918300544,-69454547456],#[-11840392448,-325338009344,-1842175580160,-3559913413376,-2770422065408,-767852061696],#[-31331894272,-543912080128,-2487553022208,-4502134514944,-3561925916416,-1034764237824],#[-44141927424,-552545244160,-2084348710912,-3391147057152,-2518719321088,-703517658112],#[-37552144384,-346693070848,-1079510667264,-1533895020544,-1028269600768,-264744321024],#[-18316001280,-124821176320,-316124692480,-382607032320,-224544686080,-51557171200],#[-3980394496,-19901972480,-39803944960,-39803944960,-19901972480,-3980394496]]
private def t6 : Table := #[#[39602144,-327535856,-6941302432,-27633453136,-28433121920,-31817284864],#[396021440,-2924994176,-61031383360,-234950229952,-245354164928,-231070647040],#[295575008,-45471057296,-448057042720,-1347608097904,-1407243561152,-896476125184],#[-7139914496,-280021105376,-2029440915456,-5125064741216,-5191703805248,-2402599123968],#[-39070176512,-928524061408,-5544449940992,-12425618708576,-11924666037568,-4540310275328],#[-107849615360,-1921266965632,-9675301752320,-19534617203072,-17456612369152,-5886884072192],#[-187755094016,-2620793588352,-11163803424640,-20212538209664,-16583059967616,-5101286688256],#[-215992088576,-2372286863872,-8529460665344,-13668374134784,-10157553286144,-2862345041408],#[-160993392640,-1379081529344,-4154801391616,-5799848925184,-3846652829696,-983517159424],#[-71028047872,-468851589120,-1165125877760,-1392548577280,-809985638400,-184739397632],#[-14230749184,-71153745920,-142307491840,-142307491840,-71153745920,-14230749184]]
private def t7 : Table := #[#[-169209056,-5806986880,-45824140832,-145965505664,-164750195200,-105862572032],#[-1692090560,-54762574400,-412627852224,-1259372326976,-1402788772352,-815583943680],#[-13658745184,-339741426880,-2242358591776,-6025257812416,-6422247755776,-3146892866560],#[-68659788032,-1390234078400,-8083139591808,-19118526067904,-19185042434048,-7939584351744],#[-222424896640,-3769590841792,-19360693241856,-41062074797248,-38445493471744,-13937947760640],#[-487020833024,-6939147574784,-31263748948736,-59935133597696,-51950451745280,-17024540831744],#[-737005067776,-8765134706176,-34336978644480,-59307599142400,-47188565128192,-14189814991872],#[-766276502528,-7508745004544,-25367681839104,-39082047128576,-28264646245376,-7807812453888],#[-526112806912,-4183942721536,-12071367995392,-16371575726080,-10634254317568,-2676216672256],#[-215976312832,-1373566304256,-3334502088704,-3921871568896,-2254620524544,-509661052928],#[-40447770624,-202238853120,-404477706240,-404477706240,-202238853120,-40447770624]]
private def t8 : Table := #[#[-995183064,-19429212456,-120829324248,-335215601928,-329827597632,-158739477120],#[-9951830640,-184656593136,-1098998710032,-2923383463920,-2865689851872,-1278148245888],#[-62821735512,-1059484274136,-5777023000920,-13842672279288,-13245194267424,-5280343544832],#[-263729948736,-4035399152256,-20107329747360,-43277811576768,-39766940570208,-14288070996480],#[-757639829952,-10381261309872,-46988956947840,-91987719553392,-80175282304608,-26528419191936],#[-1522382716416,-18363194457600,-74651672848704,-133628620979712,-109314949288512,-33757328342400],#[-2152567154688,-22463352596928,-81081308569920,-132249781886016,-100510654464960,-29031395706624],#[-2110175230464,-18733197400320,-59440429115904,-87543688427520,-61148002956288,-16421721474816],#[-1371704916480,-10197207058944,-28155109459968,-36999135191040,-23463245655552,-5793717782016],#[-533927755776,-3277750370304,-7771723923456,-8987947106304,-5102085144576,-1142039347200],#[-94692704256,-473463521280,-946927042560,-946927042560,-473463521280,-94692704256]]
private def t9 : Table := #[#[-2697212752,-37745129072,-197608143376,-490906848688,-388693131968,-120208024576],#[-26972127520,-361278580512,-1813257586784,-4322471076256,-3504958766016,-1060515585152],#[-163750718640,-2115577194704,-9907262430000,-21362479335504,-17669172629312,-5326333945344],#[-662674688640,-8208799874880,-35876331515712,-70224838107072,-57893735490624,-17418043309824],#[-1842645593696,-21320732824416,-86328083465248,-155681369527712,-124994226301056,-37108812739072],#[-3590954890560,-37772274309952,-139913671118784,-233644278957888,-179450395566592,-51790724236416],#[-4923833508224,-46026175422208,-154050985149440,-237331120854272,-171874654016128,-47492176397312],#[-4673129961216,-38109149676544,-114052497634816,-160692622983168,-108298701961984,-28222556898304],#[-2933229883392,-20556101153792,-54469346746368,-69403732150272,-42957679259648,-10400422585344],#[-1099008933888,-6538979426304,-15165828366336,-17253697880064,-9670783696896,-2142943690752],#[-186830028800,-934150144000,-1868300288000,-1868300288000,-934150144000,-186830028800]]
private def t10 : Table := #[#[-4230843576,-39425251224,-178634227416,-427963638840,-208422220224,32203155072],#[-42308435760,-382071823344,-1653297307536,-3780977565552,-2099047800096,75739553664],#[-271984921848,-2651909663064,-10848929885880,-21658387896504,-14548866295008,-2139900321408],#[-1160476916544,-11801385079104,-45991311207456,-82898011586176,-60645320993888,-14138268156928],#[-3330718347456,-33240546257088,-122155378038048,-204626636797312,-151739307884768,-40051925018752],#[-6580760136192,-61597160394240,-210331321150464,-329877358763136,-239017929296640,-64640479106688],#[-9027902155264,-76873794522752,-240720697725184,-352175235905024,-243991006654720,-64690576107392],#[-8486630377984,-64393317136640,-182960964487168,-247577289219584,-161411801634304,-40888790143232],#[-5233587343872,-34876697465856,-89086338247680,-110334703386624,-66749245174272,-15857769913344],#[-1913475051520,-11085478516736,-25207163551744,-28243370070016,-15639788294144,-3431578310656],#[-315407958016,-1577039790080,-3154079580160,-3154079580160,-1577039790080,-315407958016]]
private def t11 : Table := #[#[-1755851200,17888838496,66250314368,3625041440,216652382656,235144164608],#[-17558512000,161109655296,621872960512,161500960256,1593617528064,1712062685824],#[-211495111744,-857770224352,-3091830439680,-8023690415392,-1865026717888,3277751903232],#[-1270556605952,-9961141441856,-35596585659648,-62520631984064,-40110931452800,-5076775582080],#[-4317859172096,-37423807910400,-127696606867264,-203855383341440,-142413024885312,-33535283199232],#[-9299294555648,-78806576542976,-252288921505920,-377524281835136,-262118272244096,-67478825534592],#[-13316169242752,-104985107007040,-311344766066112,-437061917572288,-292542044503744,-75155955233280],#[-12738947041792,-91098876392064,-247859454961664,-324274012388608,-205670430251520,-50895943474304],#[-7864764640768,-50285572595200,-124515807553536,-150481633497088,-89234311510528,-20847677612544],#[-2845643937792,-16129171234816,-36060245561344,-39862148653056,-21832025872384,-4746595483648],#[-460057411584,-2300287057920,-4600574115840,-4600574115840,-2300287057920,-460057411584]]
private def t12 : Table := #[#[11509865952,180843787680,614467195776,781972925568,721820402880,374686384896],#[115098659520,1726241571520,5807632463872,7484717796096,6335980188544,2979122834560],#[332539566896,5380618741920,17338653364560,20736392227040,16791167987328,8162338990464],#[-102051293312,3301151081440,7586970561984,-1722878957088,-457406492032,5205226039808],#[-3093196613424,-22361401424896,-77546267426992,-132200252766880,-94924879500096,-21165365757056],#[-9395831654432,-73715517740832,-229382387892576,-340430157728096,-235457797579392,-60133722033024],#[-15429557178432,-114992752214336,-329476076289728,-452382267162688,-298153565231104,-75684179322240],#[-15716936911232,-107546002336512,-283598937406720,-362510307391488,-225823127352704,-55082691942656],#[-9968215014400,-61758458200704,-149314028557824,-177073486613248,-103397645283840,-23847944042112],#[-3629983105024,-20231158359552,-44624802387968,-48787288056832,-26474886862848,-5711225939456],#[-582827294720,-2914136473600,-5828272947200,-5828272947200,-2914136473600,-582827294720]]
private def t13 : Table := #[#[42381559296,466422862464,1408032736128,1683076474368,1069650793728,367391278080],#[423815592960,4494551913984,13446744679680,16280677267200,10088207786496,3162375716352],#[1679475382080,17042420186496,49261690522880,57942140947968,33981366972480,9881536645376],#[3264228825600,31303706712192,83488063988736,87660151178752,43619386763264,11332574889856],#[2150941649792,19510726558720,34781218784000,1387070147328,-25359410769024,-9375211572480],#[-4313145812736,-34345536822528,-124322668146176,-213852070553088,-166275807425280,-46727391216896],#[-12723083133888,-93599822129664,-271232225586816,-380175323555072,-256589182309312,-66769345345280],#[-15454151604992,-103537207574656,-270003422778368,-343346205722368,-213560215383296,-52134376469632],#[-10549980423936,-64135871805696,-152926563900928,-179464265107968,-103942423616256,-23818831027456],#[-3962783072256,-21840559398912,-47734406873088,-51787694948352,-27920491511808,-5989427109888],#[-641784168448,-3208920842240,-6417841684480,-6417841684480,-3208920842240,-641784168448]]
private def t14 : Table := #[#[92328005296,834116165792,2248733456464,2401762540960,1113131122496,217633633024],#[923280052960,8092844231712,21713333064800,23711567240608,11365311619584,2192978301824],#[3905748426544,32688908411200,85428996537744,92135414070208,43251522568384,7749851816064],#[9087266141312,71090977804064,176011305145920,179443325397152,76316425201280,10864568973696],#[12029471735840,85002322766208,187875535385824,160153451232320,42464550146880,-2796966272384],#[6999523995584,38486704485440,46681382276928,-29351912418496,-76949564359936,-32406316699008],#[-3913104341216,-38294584051424,-140912314262496,-234856419522848,-180020302161344,-51694717190784],#[-10866789476480,-75298754650752,-203357000559616,-267302276063744,-171394621669248,-43017380990848],#[-9016118347136,-54875558514560,-131208675215616,-154533858030848,-89863332737408,-20678709754752],#[-3656191193088,-20072760885248,-43729131610112,-47312741449728,-25448175644672,-5447996112896],#[-611238758400,-3056193792000,-6112387584000,-6112387584000,-3056193792000,-611238758400]]
private def t15 : Table := #[#[153296194720,1190705879360,2888965119712,2729434154944,885700889984,7731470848],#[1532961947200,11624242189760,28212913382464,27613403478976,10134385399808,642010398976],#[6653043205088,48491814349888,115552113475616,113383172022080,42986834323072,3315392200448],#[16433258907904,113131011289792,259362215093376,247146570767808,90083742359552,5599484394752],#[24969015493312,158806612580480,340037440311616,298791004545792,91042727718528,-1549866875136],#[22763511101056,128262794252672,238332649508224,161228173501312,8229516416000,-20165672934656],#[9646540393600,38847199051776,28146250509824,-56376440468736,-89728230044288,-34406197723904],#[-2635542060032,-28697107513600,-99940672781312,-154618677917184,-111026057244672,-30286486655232],#[-5585731560448,-35778121950464,-89128327478272,-108573566336512,-64945980237824,-15308350989568],#[-2754300204032,-15244102344704,-33433407338496,-36378609987584,-19661906318336,-4226901528576],#[-496274407424,-2481372037120,-4962744074240,-4962744074240,-2481372037120,-496274407424]]
private def t16 : Table := #[#[208907710224,1430971618320,3155607596856,2648476229784,552025256256,-162912953472],#[2089077102240,14052094138400,31164523488272,27499025031984,7579486852256,-718069518976],#[9181509932768,59837839154960,131304073320136,117938075222840,36357959180576,-932472721280],#[23314229008384,145218444527200,310367797935264,276475571758368,87688351690592,-323772020608],#[37440070406552,219599571485624,448789469204424,384766085672008,115756740054816,-2379467071360],#[38627197592464,209125816099408,396914405035856,310016914653424,73330159219552,-10270992792832],#[24148891149896,115609471909304,188295747496440,108237265875304,-6584837077920,-17986936216192],#[6877986386272,22787453723968,10844998694400,-36105743094720,-47986599308128,-16945324856704],#[-1266545989984,-12421978023424,-38808333275072,-54558591584512,-36047365487584,-9141675144704],#[-1527192476672,-8785610444672,-19870517011968,-22169813134592,-12234554628608,-2676840537984],#[-331535620096,-1657678100480,-3315356200960,-3315356200960,-1657678100480,-331535620096]]
private def t17 : Table := #[#[241605213792,1488286962048,3020738576496,2290787314512,279411730176,-237318756096],#[2416052137920,14696029025088,30148499561760,24367775669088,5103402440640,-1395850553856],#[10693468931616,63521054141568,129876312496368,108401809639248,28125013845696,-3228068507136],#[27562500142848,158227853707968,318476006824128,268418302153536,77047227810624,-3560421083904],#[45522872885424,250005785271888,489318543595728,408217638386544,121378013665344,-2003993511936],#[49620938980896,257872774448544,483730308785952,390136788914400,112705001839680,-1953313756416],#[35073243168048,169891546058448,298509919284048,223194142510320,55105685057856,-4396841058816],#[14732041812288,64287040827264,99538355114496,59625755415936,4124399736000,-5517999580416],#[2623792411584,8431799111424,5952255114624,-6496105208832,-10240741373760,-3600387750144],#[-341192183808,-2568435065088,-6861818422272,-8586766714368,-5155857503232,-1203666329856],#[-164641720320,-823208601600,-1646417203200,-1646417203200,-823208601600,-164641720320]]
private def t18 : Table := #[#[241456905056,1361929738192,2584127427272,1824776822936,141727621696,-219394607104],#[2414569050560,13516200573312,26027583671536,19766469438032,3472371656352,-1368145632896],#[10732723215696,59102736426496,114161743440632,90535830074280,21425813660896,-3318286183552],#[27912128512128,150030569056608,287909994824928,233863880161824,64708406041632,-3363919839744],#[46852849798408,244126644630072,461558069826104,378505482951016,114714241271520,493033314944],#[52606339818288,264088337363312,488138693062192,399248208748752,127467123766496,4875610534912],#[39392845576312,189433536336008,339642106655560,273753868582744,89364361680032,5211908993152],#[18824010604704,86137911676736,148329784357376,116004121448640,37450483508576,2462245345280],#[5082932402400,21857781040000,35440847447744,26005180127232,7704280059232,365098742144],#[510948731136,1935553595520,2632727070720,1394346950400,77983415040,-108241329024],#[-34811181056,-174055905280,-348111810560,-348111810560,-174055905280,-34811181056]]
private def t19 : Table := #[#[210736514208,1107881381472,2000917262496,1368773941152,113502932160,-151498613760],#[2107365142080,11042681274432,20295633292224,14952026054208,2657386757376,-934322136960],#[9393405879648,48732871325088,90298079346720,69860816352480,16811143942656,-2091058508544],#[24570483627264,125492107437696,232726706514816,186072790401664,53112700625792,-1155007071488],#[41666342085408,208548133509792,384899917868640,314582170106464,100353737032832,3789693370624],#[47626219278528,232828869113280,425867227563456,353180086900032,121956522646656,9441013475328],#[36833278533152,175557718826848,317456990603360,265969843101216,97635927329280,10398634537728],#[18731275131776,87082469641216,155688805145600,131662769581824,50932626632832,6607467687168],#[5807998553280,26463475255296,47014094901888,40341418706688,16454460962496,2471660455680],#[917182473344,4167773268352,7499268339968,6662990143232,2913355973248,499043374976],#[40764087296,203820436480,407640872960,407640872960,203820436480,40764087296]]
private def t20 : Table := #[#[161607185576,805782861640,1411931659352,973840041080,127109953216,-78974104576],#[1616071855760,8059330660560,14385495345424,10614583647344,2230593045024,-441754061696],#[7217502699368,35823867625592,64678816538904,50084014051304,13342423871072,-669138567552],#[18954297056704,93266665494688,169429537625760,135991805814112,41994850501792,1120213875456],#[32364750106648,157421639810232,286657757898632,236558191186120,81010158144864,6052835153792],#[37428370553104,179658761082832,327196777872336,276209014283632,102322930256224,11080303315200],#[29531488133240,139889036245256,254698547763912,219435255402968,86673980577056,11579724825984],#[15559829700128,72914799372864,133011695235328,117042083589824,48909130464480,7523772437248],#[5159438700512,24080546410112,44299540989120,40009731511808,17645832194144,3014533961856],#[943356059904,4457008343168,8394472773632,7874928860928,3677692474112,683584103552],#[67138400256,335692001280,671384002560,671384002560,335692001280,67138400256]]
private def t21 : Table := #[#[109227603312,525101119248,908828186448,651508148016,130810514304,-27742963200],#[1092276033120,5265035790688,9276780600544,7029721557024,1827954635584,-97746078464],#[4885167657488,23530226743152,41997290801008,33207213472208,10117898310336,262916553472],#[12866716465024,61767449689024,111271430410560,91016161178432,30954692799552,2309228807680],#[22079171588688,105456421455344,191285085584816,160935094716880,59445164439232,6417905440512],#[25741948447456,122249653414752,223017100473824,192314574249760,75866913141696,10061734398464],#[20583826330224,97268706036880,178518598166032,157535300909872,65670538746432,9968956295936],#[11089690778944,52287806107776,96763134470144,87420037474688,38253442075328,6398423741952],#[3821071246784,18083226723072,33915264499072,31457145626624,14396048414400,2592011810560],#[749780512256,3603476126976,6916099385344,6625246516736,3167196824064,604354077952],#[61947810304,309739051520,619478103040,619478103040,309739051520,61947810304]]
private def t22 : Table := #[#[65110937352,306259589784,531334335768,402261356040,110003937024,-2071735680],#[651109373520,3075459295824,5421589816080,4280759519856,1343044012896,59524386816],#[2915298189336,13797422589672,24635196421416,20129347373304,6966317398176,590042045952],#[7695760550208,36435991024416,65740642828512,55289897244768,20623047588960,2333562698496],#[13255562691224,62725852033000,114202536514472,98498558699384,39015120889504,5248809362816],#[15547278344976,73525714232016,135011088178704,119142382170096,49617973854624,7508243976192],#[12549978835560,59373840485400,110016032830296,99226425678216,43150222398816,7115967901056],#[6863590169056,32563809401024,60999056276992,56237667477568,25415452882976,4476622450432],#[2422808087136,11580579206400,22008993773760,20771586954240,9724468977120,1804104677376],#[494932106880,2402538971136,4660834815744,4516591689216,2186174281344,422810543616],#[43911804032,219559020160,439118040320,439118040320,219559020160,43911804032]]
private def t23 : Table := #[#[34184079232,159247987328,279826945408,224459363968,75509444864,5813118208],#[341840792320,1600261479168,2849828159744,2355328802560,853015080960,89093751296],#[1531950224512,7197120623488,12965307080832,10995134436736,4223079002368,528081247488],#[4051422780416,19084841788928,34733031292416,30133212448256,12149584272896,1715984108544],#[6999254259584,33047361998976,60715659969664,53774977036160,22596150861312,3488726055424],#[8247307875584,39039103504640,72396159104256,65372572234496,28476541796864,4708333037568],#[6704238794368,31846871998336,59645132501376,54876192856192,24683282229760,4309588670976],#[3705839824384,17700779458560,33526907678720,31431186832384,14555569340928,2656350553088],#[1329608629504,6407265377536,12303279610368,11762332860928,5595845253376,1059135254784],#[278555137536,1361533869568,2660584102912,2598100466688,1267808415232,247313319424],#[25730423040,128652115200,257304230400,257304230400,128652115200,25730423040]]
private def t24 : Table := #[#[15753310144,73362670208,131339531968,111090937984,42847410176,5486644096],#[157533101440,737229289088,1333909730944,1151406567808,462335591936,65142567424],#[706517408384,3320382429952,6066012459008,5333134039424,2217173379712,336186777728],#[1871344832512,8828495167744,16275117288960,14553107170560,6238118982656,1002978765824],#[3240935055040,15347963830016,28542334412224,25931918900352,11424014608896,1927401345792],#[3833007091840,18227366374016,34198303907200,31549521421696,14248561158656,2502984361984],#[3132825265792,14972643711360,28356050102912,26556322356096,12270942919936,2230852221184],#[1745453673472,8396533053440,16067768611840,15277969314816,7211496640512,1350216557568],#[633501261824,3074567913856,5954613698048,5751446229248,2769816710656,531917527424],#[134978065408,663218988544,1303095300096,1279752623104,628204973056,123306726912],#[12784463488,63922317440,127844634880,127844634880,63922317440,12784463488]]
private def t25 : Table := #[#[6337428672,29692724736,54279073152,48009787392,20266110912,3180100608],#[63374286720,298256859776,549599233280,492636445440,212631196544,34711411328],#[284413341440,1344175162880,2495891419392,2265516571904,997992829952,168605856000],#[754323850240,3579797335552,6696675609600,6152135501824,2761814265856,480880888320],#[1309139593088,6239354391296,11759018591232,10929672030464,4994007886976,893139649536],#[1553055722752,7436403806464,14122686437376,13278399050752,6169075401472,1130014704384],#[1274884000256,6137237282048,11750296647936,11175634100480,5274907384064,987216649728],#[714634353664,3462452013568,6688120375296,6435885036544,3084045233152,588462912000],#[261579717056,1277568368384,2492408908416,2427613685504,1180375534016,229182105600],#[56396804992,278272603264,549122363136,541699519744,267138338176,52685383296],#[5430937856,27154689280,54309378560,54309378560,27154689280,5430937856]]
private def t26 : Table := #[#[2208139392,10448203776,19493935104,17868751104,8007815040,1392934656],#[22081393920,104877033216,196809314304,181937879040,82548978432,14624774400],#[99154973184,472717161984,892184980224,831658871040,381856583424,68820503808],#[263286331392,1260047198208,2391921626112,2248074826752,1044141911040,191227843584],#[457767730176,2199719642880,4200443711232,3980384984832,1869478756608,347585570304],#[544467412992,2627930093568,5049167377920,4824389005824,2290659187200,431974878720],#[448540756224,2175689428224,4207736556288,4054403247360,1945650757632,371835394560],#[252640035840,1232472431616,2400538460160,2333168762880,1131411692544,218948994048],#[93071366016,457101670656,897297090816,879994908672,431148397440,84420274944],#[20239279872,100206796032,198434385408,196455178752,97237986048,19249676544],#[1971489024,9857445120,19714890240,19714890240,9857445120,1971489024]]
private def t27 : Table := #[#[659224320,3155278848,5996388096,5649347328,2634524160,485510400],#[6592243200,31646683648,60382773760,57187554816,26852306944,4993085440],#[29617111552,142617786880,273234888448,260158479616,122997883648,23073617152],#[78723055616,380309712896,731710172160,700482782208,333458621440,63099354112],#[137089913088,664571608832,1284294176000,1236329369344,592613080576,113096191488],#[163415442944,795169963520,1543865672192,1494716354048,721438330880,138833128448],#[135023177984,659744107776,1287317534464,1253714002176,609335942144,118218544640],#[76346334208,374777121792,735208239104,720424411136,352600921088,68953961472],#[28266373120,139491222784,275242722304,271444561408,133793981440,26367292672],#[6186276864,30714287104,60994379776,60560185344,30062995456,5969179648],#[607552768,3037763840,6075527680,6075527680,3037763840,607552768]]
private def t28 : Table := #[#[166197312,804687360,1553277696,1493668224,715266240,136385664],#[1661973120,8064406400,15607572992,15055901184,7236843392,1386081920],#[7470112256,36331320320,70509467776,68241226112,32928768896,6335802496],#[19873543168,96895974400,188601137664,183162283520,88737335808,17153758720],#[34655574784,169419464832,330789487232,322406612096,156844747904,30463732992],#[41388438016,202921275904,397515016448,388901227264,190000318720,37081270016],#[34281898368,168611948416,331475728000,325574272384,159759662592,31331068160],#[19444919808,95971510784,189390061568,186790285312,92071830016,18145015296],#[7227544256,35809821056,70957597312,70289308160,34807387328,6893399680],#[1589492096,7909270656,15742161664,15665782016,7794701184,1551302272],#[157039232,785196160,1570392320,1570392320,785196160,157039232]]
private def t29 : Table := #[#[34691584,169728512,331756288,323813632,157814528,30720256],#[346915840,1699771392,3327830528,3254021632,1589058048,310011392],#[1559885824,7655064064,15013468416,14708879104,7198180096,1407591168],#[4153106432,20416271360,40116925440,39384212480,19317201920,3786749952],#[7250612992,35709834496,70310225664,69177799936,34011195904,6684400128],#[8672932352,42801285632,84456089088,83289876992,41051967488,8089826304],#[7198347520,35602131712,70414487808,69614148352,34401622528,6798177792],#[4093266944,20293074944,40236404736,39883433984,19763618816,3916781568],#[1526125312,7585665280,15080977920,14990195200,7449491200,1480733952],#[336870912,1679166976,3347958784,3337583616,1663604224,331683328],#[33429248,167146240,334292480,334292480,167146240,33429248]]
private def t30 : Table := #[#[5832576,28784256,56803200,56029824,27624192,5445888],#[58325760,288094976,569052416,561844992,277283840,54722048],#[262340224,1297055616,2564555904,2534736256,1252326144,247430400],#[698903552,3459140096,6846955008,6775059968,3351297536,662956032],#[1221320576,6051704960,11992848000,11881520000,5884712960,1165656576],#[1462764800,7257067776,14399965440,14285137664,7084826112,1405350912],#[1216028800,6041047936,12003551616,11924655232,5922703360,1176580608],#[692852224,3446957056,6859198464,6824375296,3394722304,675440640],#[258932992,1290199296,2571452928,2562492928,1276759296,254452992],#[57314816,286062080,571100160,570076160,284526080,56802816],#[5705984,28529920,57059840,57059840,28529920,5705984]]
private def t31 : Table := #[#[758528,3768064,7486976,7437824,3694336,733952],#[7585280,37697024,74935296,74476544,37008896,7355904],#[34125568,169677568,337454592,335554048,166826752,33175296],#[90957824,452495360,900403200,895815680,445614080,88664064],#[159061504,791752192,1576393728,1569283072,781086208,155506176],#[190690304,949781504,1892222976,1884882944,938771456,187020288],#[158717440,791064064,1577081856,1572035584,783494656,156194304],#[90564608,451708928,901189632,898961408,448366592,89450496],#[33904384,169235200,337896960,337323520,168375040,33617664],#[7519744,37565952,75066368,75000832,37467648,7486976],#[750336,3751680,7503360,7503360,3751680,750336]]
private def t32 : Table := #[#[71552,356992,712448,710912,354688,70784],#[715520,3570432,7126528,7112192,3548928,708352],#[3219584,16068224,32077056,32017664,15979136,3189888],#[8584192,42849280,85555200,85411840,42634240,8512512],#[15018752,74982656,149743104,149520896,74649344,14907648],#[18016768,89969152,179708928,179479552,89625088,17902080],#[15008000,74961152,149764608,149606912,74724608,14929152],#[8571904,42824704,85579776,85510144,42720256,8537088],#[3212672,16054400,32090880,32072960,16027520,3203712],#[713472,3566336,7130624,7128576,3563264,712448],#[71296,356480,712960,712960,356480,71296]]
private def t33 : Table := #[#[4352,21760,43520,43520,21760,4352],#[43520,217600,435200,435200,217600,43520],#[195840,979200,1958400,1958400,979200,195840],#[522240,2611200,5222400,5222400,2611200,522240],#[913920,4569600,9139200,9139200,4569600,913920],#[1096704,5483520,10967040,10967040,5483520,1096704],#[913920,4569600,9139200,9139200,4569600,913920],#[522240,2611200,5222400,5222400,2611200,522240],#[195840,979200,1958400,1958400,979200,195840],#[43520,217600,435200,435200,217600,43520],#[4352,21760,43520,43520,21760,4352]]
private def t34 : Table := #[#[128,640,1280,1280,640,128],#[1280,6400,12800,12800,6400,1280],#[5760,28800,57600,57600,28800,5760],#[15360,76800,153600,153600,76800,15360],#[26880,134400,268800,268800,134400,26880],#[32256,161280,322560,322560,161280,32256],#[26880,134400,268800,268800,134400,26880],#[15360,76800,153600,153600,76800,15360],#[5760,28800,57600,57600,28800,5760],#[1280,6400,12800,12800,6400,1280],#[128,640,1280,1280,640,128]]
def tablesArr : Array Table := #[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34]
def tables : List Table := (List.range 35).reverse.map (fun i => tablesArr.getD i #[])

private def s0 : List ℤ := [69984,-53784,-467856,-80400,81000,392112,65000,751680,321600,0,-324000,-707904,-260000,0]
private def s1 : List ℤ := [746496,-111024,-4881600,-1526912,572400,2107488,916400,7582464,6107648,0,-2289600,-6653568,-3665600,0]
private def s2 : List ℤ := [3359232,2836296,-25724304,-11767824,1467720,-2422800,6579144,44682816,50106432,-665600,-10478880,-36172864,-25419552,0]
private def s3 : List ℤ := [7464960,23858496,-92810016,-55595744,659232,-73499136,36472032,194756736,259597184,-9530368,-37504128,-142392320,-115088256,0]
private def s4 : List ℤ := [3732480,98643744,-263408112,-199789712,-5670864,-439068672,172647376,672715200,975705664,-64015872,-106919104,-430348800,-371700544,1703936]
private def s5 : List ℤ := [-27993600,274752000,-643935744,-621103680,-17742240,-1676901888,664081440,1901209344,2815848192,-277202176,-250548096,-1025537024,-866463360,24772608]
private def s6 : List ℤ := [-100590336,595766880,-1428705648,-1716822768,-28665360,-4875005856,2000088432,4496968128,6323559872,-905006592,-493514176,-1938077568,-1331187648,166166528]
private def s7 : List ℤ := [-192969216,1114108992,-2886070176,-4069073952,-30481920,-11588617344,4753561856,9042582912,10691299712,-2445138944,-816886272,-2818797568,-607302656,670302208]
private def s8 : List ℤ := [-254041920,1898068464,-5154481008,-7990783296,-22821912,-23272355520,9228324408,15563347008,11628630528,-5624128896,-1125060768,-2838420480,3577474080,1747378176]
private def s9 : List ℤ := [-246343680,2932836768,-7894556352,-12882023808,-12254544,-39921149952,15334737104,22916713152,279333504,-10609386560,-1279045184,-1178934016,13246583104,2772967424]
private def s10 : List ℤ := [-180652032,3966830064,-10188732528,-17257245424,-4666680,-58535513808,22750425288,28759499712,-33477438912,-14783518848,-1195391136,1860391488,26695068768,1273317376]
private def s11 : List ℤ := [-100776960,4551028416,-11008211040,-19797616608,-1205280,-73203132096,30554054304,30630523392,-92641975488,-10526122816,-915974784,4344146048,35482146048,-6436417536]
private def s12 : List ℤ := [-42363648,4353180192,-9943922448,-20376661888,-190080,-77932552416,36122397056,27583008768,-165500439552,12782441664,-573139840,3981400064,26874360832,-21329127424]
private def s13 : List ℤ := [-13063680,3445718400,-7507741824,-19811501696,-13824,-70547214336,35130484736,20921622720,-227596966336,60294335744,-290624896,321570688,-6881219072,-36664414208]
private def s14 : List ℤ := [-2799360,2248339680,-4728918672,-18706879440,0,-54234197568,24386243424,13301368896,-254881628544,122527502656,-117831168,-4570885376,-59325780096,-38124401664]
private def s15 : List ℤ := [-373248,1204155072,-2472578784,-16893920224,0,-35326252224,5583179328,7037788032,-238429891840,176108949888,-37355520,-7850065152,-110465136384,-12705796096]
private def s16 : List ℤ := [-23328,525396456,-1063134720,-14012239696,0,-19412901840,-14360067944,3065673024,-188758544768,197466408192,-8928896,-8159254592,-138913468384,39288236544]
private def s17 : List ℤ := [0,184333968,-370137600,-10283957376,0,-8935874784,-27627146544,1081698816,-127286824320,178789127040,-1512960,-6222415488,-135593150016,100542856704]
private def s18 : List ℤ := [0,50886792,-101855232,-6521920512,0,-3407226240,-30630945320,301653504,-73262060032,132172509312,-161792,-3678121472,-107614774624,146386374784]
private def s19 : List ℤ := [0,10665216,-21330432,-3526168256,0,-1058370816,-25401388896,64002048,-35935932288,79404891840,-8192,-1714060800,-70787896320,160248514304]
private def s20 : List ℤ := [0,1596672,-3193344,-1611187536,0,-261239040,-16856898696,9703680,-14948616000,37789951232,0,-628769152,-38856581088,142283723904]
private def s21 : List ℤ := [0,152064,-304128,-617116736,0,-49320576,-9182924112,935424,-5228672000,13204291072,0,-178691328,-17783895744,105823201024]
private def s22 : List ℤ := [0,6912,-13824,-196082688,0,-6690816,-4144532280,43008,-1518190464,2445585984,0,-38081152,-6737397408,67005959424]
private def s23 : List ℤ := [0,0,0,-50901504,0,-580608,-1549985664,0,-359244288,-638127104,0,-5737472,-2082713088,36423093504]
private def s24 : List ℤ := [0,0,0,-10545856,0,-24192,-477034368,0,-67462912,-815587200,0,-545280,-512767488,17056477568]
private def s25 : List ℤ := [0,0,0,-1680384,0,0,-119129856,0,-9666048,-421505344,0,-24576,-96476544,6879744256]
private def s26 : List ℤ := [0,0,0,-193536,0,0,-23584512,0,-992256,-149748096,0,0,-12809472,2381665536]
private def s27 : List ℤ := [0,0,0,-14336,0,0,-3566336,0,-65024,-39771904,0,0,-970240,702576896]
private def s28 : List ℤ := [0,0,0,-512,0,0,-387200,0,-2048,-7990464,0,0,1664,174575488]
private def s29 : List ℤ := [0,0,0,0,0,0,-26880,0,0,-1189376,0,0,7680,35907840]
private def s30 : List ℤ := [0,0,0,0,0,0,-896,0,0,-124416,0,0,512,5957888]
private def s31 : List ℤ := [0,0,0,0,0,0,0,0,0,-8192,0,0,0,766720]
private def s32 : List ℤ := [0,0,0,0,0,0,0,0,0,-256,0,0,0,71808]
private def s33 : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,4352]
private def s34 : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,128]
def cfSpecs : Array (List ℤ) := #[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34]

def polyAM {R : Type*} [CommRing R] : List ℤ → R → R → R
  | [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13], A, M =>
    (c0:R)*A^5 + (c1:R)*A^4 + (c2:R)*A^3*M + (c3:R)*A^3 +
    (c4:R)*A^2*M^2 + (c5:R)*A^2*M + (c6:R)*A^2 +
    (c7:R)*A*M^2 + (c8:R)*A*M + (c9:R)*A +
    (c10:R)*M^3 + (c11:R)*M^2 + (c12:R)*M + (c13:R)
  | _, _, _ => 0

def valPoly {R : Type*} [CommRing R] (p : Table) (x v : R) : R :=
  ∑ i : Fin 11, ∑ j : Fin 6, (entry p i j : R) * (x^(i:ℕ) * (1 - x)^(10 - (i:ℕ))) *
    (v^(j:ℕ) * (1 - v)^(5 - (j:ℕ)))

private lemma map_valPoly {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (p : Table) (x v : R) : h (valPoly p x v) = valPoly p (h x) (h v) := by
  simp [valPoly]

private lemma map_polyAM {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (c : List ℤ) (A M : R) : h (polyAM c A M) = polyAM c (h A) (h M) := by
  rcases c with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | ⟨c9, _ | ⟨c10, _ | ⟨c11, _ | ⟨c12, _ | ⟨c13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [polyAM]

def ctrlDiff {R : Type*} [CommRing R] (p : Table) (c : List ℤ) (x v : R) : R :=
  valPoly p x v - polyAM c (1 + x^2 + v * (3 - 2*x - x^2)) (x^2)

private lemma map_ctrlDiff {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (p : Table) (c : List ℤ) (x v : R) : h (ctrlDiff p c x v) = ctrlDiff p c (h x) (h v) := by
  simp [ctrlDiff, map_valPoly, map_polyAM, map_ofNat]

private lemma nd_add {p q : Polynomial ℝ} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n :=
  le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)

private lemma nd_int (z : ℤ) : ((z : Polynomial ℝ)).natDegree ≤ 0 := by
  have h : (z : Polynomial ℝ) = Polynomial.C (z : ℝ) := by simp
  rw [h, Polynomial.natDegree_C]

private lemma natDegree_bern_le (d : ℕ) (i : Fin (d + 1)) :
    ((Polynomial.X : Polynomial ℝ) ^ (i : ℕ) * (1 - (Polynomial.X : Polynomial ℝ)) ^ (d - (i : ℕ))).natDegree ≤ d := by
  have h1 : ((Polynomial.X : Polynomial ℝ) ^ (i : ℕ)).natDegree ≤ (i : ℕ) := by simp
  have h1x : (1 - (Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 := by compute_degree
  have h2 : ((1 - (Polynomial.X : Polynomial ℝ)) ^ (d - (i : ℕ))).natDegree ≤ d - (i : ℕ) :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d - (i : ℕ)) h1x)
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma deg_x_valPoly (p : Table) (v : ℝ) :
    (valPoly p Polynomial.X (Polynomial.C v)).natDegree ≤ 10 := by
  unfold valPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have hc1 : ((entry p i j : Polynomial ℝ)).natDegree ≤ 0 := nd_int _
  have hc2 : (Polynomial.C v ^ (j : ℕ) * (1 - Polynomial.C v) ^ (5 - (j : ℕ))).natDegree ≤ 0 := by
    have h : Polynomial.C v ^ (j : ℕ) * (1 - Polynomial.C v) ^ (5 - (j : ℕ)) =
        Polynomial.C (v ^ (j : ℕ) * (1 - v) ^ (5 - (j : ℕ))) := by simp
    rw [h, Polynomial.natDegree_C]
  have hb := natDegree_bern_le 10 i
  have hm1 : ((entry p i j : Polynomial ℝ) *
      ((Polynomial.X : Polynomial ℝ) ^ (i : ℕ) * (1 - (Polynomial.X : Polynomial ℝ)) ^ (10 - (i : ℕ)))).natDegree ≤ 10 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma deg_v_valPoly (p : Table) (x : ℝ) :
    (valPoly p (Polynomial.C x) Polynomial.X).natDegree ≤ 5 := by
  unfold valPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have hc1 : ((entry p i j : Polynomial ℝ) * (Polynomial.C x ^ (i : ℕ) * (1 - Polynomial.C x) ^ (10 - (i : ℕ)))).natDegree ≤ 0 := by
    have h : (entry p i j : Polynomial ℝ) * (Polynomial.C x ^ (i : ℕ) * (1 - Polynomial.C x) ^ (10 - (i : ℕ))) =
        Polynomial.C ((entry p i j : ℝ) * (x ^ (i : ℕ) * (1 - x) ^ (10 - (i : ℕ)))) := by simp
    rw [h, Polynomial.natDegree_C]
  have hb := natDegree_bern_le 5 j
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma natDegree_term_le {A M : Polynomial ℝ} {dA dM : ℕ}
    (hA : A.natDegree ≤ dA) (hM : M.natDegree ≤ dM) (c : Polynomial ℝ) (hc : c.natDegree ≤ 0)
    (k l : ℕ) : (c * A ^ k * M ^ l).natDegree ≤ k * dA + l * dM := by
  have hpA : (A ^ k).natDegree ≤ k * dA := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hA)
  have hpM : (M ^ l).natDegree ≤ l * dM := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left l hM)
  have h1 : (c * A ^ k).natDegree ≤ k * dA := Polynomial.natDegree_mul_le.trans (by omega)
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma natDegree_polyAM_le {A M : Polynomial ℝ} {dA dM : ℕ}
    (hA : A.natDegree ≤ dA) (hM : M.natDegree ≤ dM) (c : List ℤ) (D : ℕ)
    (hD1 : 5 * dA ≤ D) (hD2 : 3 * dA + dM ≤ D) (hD3 : 2 * dA + 2 * dM ≤ D) (hD4 : 3 * dM ≤ D) :
    (polyAM c A M).natDegree ≤ D := by
  rcases c with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | ⟨c9, _ | ⟨c10, _ | ⟨c11, _ | ⟨c12, _ | ⟨c13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  · simp [polyAM]
  swap; · simp [polyAM]
  dsimp only [polyAM]
  have hA' (z : ℤ) (k : ℕ) (hk : k * dA ≤ D) : ((z : Polynomial ℝ) * A ^ k).natDegree ≤ D := by
    have := natDegree_term_le hA hM (z : Polynomial ℝ) (nd_int z) k 0
    simp only [pow_zero, mul_one, zero_mul, add_zero] at this; omega
  have hM' (z : ℤ) (l : ℕ) (hl : l * dM ≤ D) : ((z : Polynomial ℝ) * M ^ l).natDegree ≤ D := by
    have := natDegree_term_le hA hM (z : Polynomial ℝ) (nd_int z) 0 l
    simp only [pow_zero, mul_one, zero_mul, zero_add] at this; omega
  have hAM' (z : ℤ) (k l : ℕ) (hkl : k * dA + l * dM ≤ D) :
      ((z : Polynomial ℝ) * A ^ k * M ^ l).natDegree ≤ D :=
    (natDegree_term_le hA hM (z : Polynomial ℝ) (nd_int z) k l).trans hkl
  refine nd_add ?_ ((nd_int _).trans (Nat.zero_le D))
  refine nd_add ?_ (by simpa only [pow_one] using hM' _ 1 (by omega))
  refine nd_add ?_ (hM' _ 2 (by omega))
  refine nd_add ?_ (hM' _ 3 (by omega))
  refine nd_add ?_ (by simpa only [pow_one] using hA' _ 1 (by omega))
  refine nd_add ?_ (by simpa only [pow_one] using hAM' _ 1 1 (by omega))
  refine nd_add ?_ (by simpa only [pow_one] using hAM' _ 1 2 (by omega))
  refine nd_add ?_ (hA' _ 2 (by omega))
  refine nd_add ?_ (by simpa only [pow_one] using hAM' _ 2 1 (by omega))
  refine nd_add ?_ (hAM' _ 2 2 (by omega))
  refine nd_add ?_ (hA' _ 3 (by omega))
  refine nd_add ?_ (by simpa only [pow_one] using hAM' _ 3 1 (by omega))
  refine nd_add (hA' _ 5 (by omega)) (hA' _ 4 (by omega))

private lemma deg_x_ctrlDiff (p : Table) (c : List ℤ) (v : ℝ) :
    (ctrlDiff p c Polynomial.X (Polynomial.C v)).natDegree ≤ 10 := by
  unfold ctrlDiff
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (deg_x_valPoly p v) ?_)
  have hA : (1 + Polynomial.X ^ 2 + Polynomial.C v * (3 - 2 * Polynomial.X - Polynomial.X ^ 2)).natDegree ≤ 2 := by
    compute_degree!
  have hM : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by simp
  exact natDegree_polyAM_le hA hM c 10 (by omega) (by omega) (by omega) (by omega)

private lemma deg_v_ctrlDiff (p : Table) (c : List ℤ) (x : ℝ) :
    (ctrlDiff p c (Polynomial.C x) Polynomial.X).natDegree ≤ 5 := by
  unfold ctrlDiff
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (deg_v_valPoly p x) ?_)
  have hA : (1 + Polynomial.C x ^ 2 + Polynomial.X * (3 - 2 * Polynomial.C x - Polynomial.C x ^ 2)).natDegree ≤ 1 := by
    compute_degree!
  have hM : (Polynomial.C x ^ 2 : Polynomial ℝ).natDegree ≤ 0 := by rw [← map_pow, Polynomial.natDegree_C]
  exact natDegree_polyAM_le hA hM c 5 (by omega) (by omega) (by omega) (by omega)

private lemma fin_real_inj' {n : ℕ} : Function.Injective (fun i : Fin n => (i : ℝ)) := by
  intro i j h; apply Fin.ext; change ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) at h; exact_mod_cast h

private lemma array_getD_eq {α : Type*} (a : Array α) (i : ℕ) (d : α) :
    a.getD i d = a[i]?.getD d := by
  by_cases h : i < a.size
  · simp [Array.getD, h]
  · simp [Array.getD, h]

private lemma getD_eq_entry (p : Table) (i j : ℕ) : (p.getD i #[]).getD j 0 = entry p i j := by
  rw [array_getD_eq, array_getD_eq]; rfl

private def evalRow6 (r : Array ℤ) (mv0 mv1 mv2 mv3 mv4 mv5 : ℤ) : ℤ :=
  r.getD 0 0 * mv0 + r.getD 1 0 * mv1 + r.getD 2 0 * mv2 +
  r.getD 3 0 * mv3 + r.getD 4 0 * mv4 + r.getD 5 0 * mv5

private def evalValZ (p : Table) (x v : ℤ) : ℤ :=
  let y := 1 - x
  let w := 1 - v
  let x1 := x; let x2 := x1*x; let x3 := x2*x; let x4 := x3*x; let x5 := x4*x
  let x6 := x5*x; let x7 := x6*x; let x8 := x7*x; let x9 := x8*x; let x10 := x9*x
  let y1 := y; let y2 := y1*y; let y3 := y2*y; let y4 := y3*y; let y5 := y4*y
  let y6 := y5*y; let y7 := y6*y; let y8 := y7*y; let y9 := y8*y; let y10 := y9*y
  let w1 := w; let w2 := w1*w; let w3 := w2*w; let w4 := w3*w; let w5 := w4*w
  let v1 := v; let v2 := v1*v; let v3 := v2*v; let v4 := v3*v; let v5 := v4*v
  let mv0 := w5; let mv1 := v1*w4; let mv2 := v2*w3; let mv3 := v3*w2; let mv4 := v4*w1; let mv5 := v5
  evalRow6 (p.getD 0 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * y10 +
  evalRow6 (p.getD 1 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x1*y9) +
  evalRow6 (p.getD 2 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x2*y8) +
  evalRow6 (p.getD 3 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x3*y7) +
  evalRow6 (p.getD 4 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x4*y6) +
  evalRow6 (p.getD 5 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x5*y5) +
  evalRow6 (p.getD 6 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x6*y4) +
  evalRow6 (p.getD 7 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x7*y3) +
  evalRow6 (p.getD 8 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x8*y2) +
  evalRow6 (p.getD 9 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x9*y1) +
  evalRow6 (p.getD 10 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * x10

private lemma evalRow6_eq (p : Table) (i : Fin 11) (v : ℤ) :
    evalRow6 (p.getD i #[]) ((1-v)^5) (v*(1-v)^4) (v^2*(1-v)^3) (v^3*(1-v)^2) (v^4*(1-v)) (v^5) =
    ∑ j : Fin 6, entry p i j * (v^(j:ℕ) * (1 - v)^(5 - (j:ℕ))) := by
  simp only [evalRow6, getD_eq_entry, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  ring

private lemma evalValZ_eq (p : Table) (x v : ℤ) : evalValZ p x v = valPoly p x v := by
  have hx : ∀ i : Fin 11,
      (∑ j : Fin 6, entry p i j * (x^(i:ℕ) * (1 - x)^(10 - (i:ℕ))) * (v^(j:ℕ) * (1 - v)^(5 - (j:ℕ)))) =
      (∑ j : Fin 6, entry p i j * (v^(j:ℕ) * (1 - v)^(5 - (j:ℕ)))) * (x^(i:ℕ) * (1 - x)^(10 - (i:ℕ))) := by
    intro i; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  unfold valPoly
  simp only [Int.cast_id]
  simp_rw [hx, ← evalRow6_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  unfold evalValZ
  dsimp only
  have hm0 : (1 - v) * (1 - v) * (1 - v) * (1 - v) * (1 - v) = (1 - v)^5 := by ring
  have hm1 : v * ((1 - v) * (1 - v) * (1 - v) * (1 - v)) = v * (1 - v)^4 := by ring
  have hm2 : v * v * ((1 - v) * (1 - v) * (1 - v)) = v^2 * (1 - v)^3 := by ring
  have hm3 : v * v * v * ((1 - v) * (1 - v)) = v^3 * (1 - v)^2 := by ring
  have hm4 : v * v * v * v * (1 - v) = v^4 * (1 - v) := by ring
  have hm5 : v * v * v * v * v = v^5 := by ring
  rw [hm0, hm1, hm2, hm3, hm4, hm5]
  ring

private def checkCtrlOne (p : Table) (c : List ℤ) : Bool :=
  all11 fun i => all6 fun j =>
    let x : ℤ := i
    let v : ℤ := j
    decide (evalValZ p x v = polyAM c (1 + x^2 + v * (3 - 2*x - x^2)) (x^2))

private lemma ctrl_of_check (p : Table) (c : List ℤ) (h : checkCtrlOne p c = true) (x v : ℝ) :
    value p x (1 - x) v (1 - v) = polyAM c (1 + x^2 + v * (3 - 2*x - x^2)) (x^2) := by
  have hgrid (i : Fin 11) (j : Fin 6) : ctrlDiff p c (i : ℤ) (j : ℤ) = 0 := by
    have hij := of_decide_eq_true (all6_at _ (all11_at _ h i) j)
    rw [evalValZ_eq] at hij
    exact sub_eq_zero.mpr hij
  have he (i : Fin 11) (j : Fin 6) : ctrlDiff p c (i : ℝ) (j : ℝ) = 0 := by
    have hc := congrArg (Int.castRingHom ℝ) (hgrid i j)
    rw [map_ctrlDiff] at hc; simpa using hc
  have h1 (j : Fin 6) : ctrlDiff p c Polynomial.X (Polynomial.C (j : ℝ)) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (@fin_real_inj' 11) (fun i => ?_) ?_
    · change (Polynomial.evalRingHom (i : ℝ)) _ = _
      rw [map_ctrlDiff]; simpa using he i j
    · simpa using Nat.lt_succ_of_le (deg_x_ctrlDiff p c j)
  have h2 : ctrlDiff p c (Polynomial.C x) Polynomial.X = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (@fin_real_inj' 6) (fun j => ?_) ?_
    · have H := congrArg (Polynomial.evalRingHom x) (h1 j)
      rw [map_ctrlDiff] at H
      change (Polynomial.evalRingHom (j : ℝ)) _ = _
      rw [map_ctrlDiff]; simpa using H
    · simpa using Nat.lt_succ_of_le (deg_v_ctrlDiff p c x)
  have H := congrArg (Polynomial.evalRingHom v) h2
  rw [map_ctrlDiff] at H
  have hz : ctrlDiff p c x v = 0 := by simpa using H
  have hv : valPoly p x v = value p x (1 - x) v (1 - v) := rfl
  rw [← hv]; exact sub_eq_zero.mp hz

def coeffs (L M : ℝ) (i : Fin 35) : ℝ := polyAM (cfSpecs.getD i.1 []) (2*L) M

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem allCtrl_ok : (List.range 35).all (fun i => checkCtrlOne (tablesArr.getD i #[]) (cfSpecs.getD i [])) = true := by
  decide +kernel

lemma table_values (x v : ℝ) : tables.map (fun p => value p x (1-x) v (1-v)) =
    (List.ofFn (coeffs ((1+x^2 + v*(3-2*x-x^2))/2) (x^2))).reverse := by
  have hc (i : ℕ) (hi : i < 35) :
      value (tablesArr.getD i #[]) x (1-x) v (1-v) =
      polyAM (cfSpecs.getD i []) (2 * ((1+x^2 + v*(3-2*x-x^2))/2)) (x^2) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact ctrl_of_check _ _ (List.all_eq_true.mp allCtrl_ok i (List.mem_range.mpr hi)) x v
  apply List.ext_getElem
  · simp [tables]
  · intro k hk₁ hk₂
    have hk : k < 35 := by simpa [tables] using hk₁
    simp only [tables, List.getElem_map, List.getElem_reverse, List.getElem_ofFn,
      List.length_ofFn, List.getElem_range, List.length_range, coeffs]
    exact hc (34 - k) (by omega)

def transform5 (a b c d : ℤ) : Table := #[
  #[d^5,b*d^4,b^2*d^3,b^3*d^2,b^4*d,b^5],
  #[5*c*d^4,4*b*c*d^3+a*d^4,3*b^2*c*d^2+2*a*b*d^3,2*b^3*c*d+3*a*b^2*d^2,b^4*c+4*a*b^3*d,5*a*b^4],
  #[10*c^2*d^3,6*b*c^2*d^2+4*a*c*d^3,3*b^2*c^2*d+6*a*b*c*d^2+a^2*d^3,b^3*c^2+6*a*b^2*c*d+3*a^2*b*d^2,4*a*b^3*c+6*a^2*b^2*d,10*a^2*b^3],
  #[10*c^3*d^2,4*b*c^3*d+6*a*c^2*d^2,b^2*c^3+6*a*b*c^2*d+3*a^2*c*d^2,3*a*b^2*c^2+6*a^2*b*c*d+a^3*d^2,6*a^2*b^2*c+4*a^3*b*d,10*a^3*b^2],
  #[5*c^4*d,b*c^4+4*a*c^3*d,2*a*b*c^3+3*a^2*c^2*d,3*a^2*b*c^2+2*a^3*c*d,4*a^3*b*c+a^4*d,5*a^4*b],
  #[c^5,a*c^4,a^2*c^3,a^3*c^2,a^4*c,a^5]]

set_option maxHeartbeats 5000000 in
lemma basisMatrix5 (a b c d : ℤ) (j : Fin 6) (x y : ℝ) :
    mon 5 j ((a:ℝ)*x+b*y) ((c:ℝ)*x+d*y) = ∑ i : Fin 6, (entry (transform5 a b c d) i j : ℝ)*mon 5 i x y := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,transform5,entry,mon] <;> ring

def row10_0 (_a b _c d : ℤ) : Array ℤ := #[d^10,b*d^9,b^2*d^8,b^3*d^7,b^4*d^6,b^5*d^5,b^6*d^4,b^7*d^3,b^8*d^2,b^9*d,b^10]

def row10_1 (a b c d : ℤ) : Array ℤ := #[10*c*d^9,9*b*c*d^8+a*d^9,8*b^2*c*d^7+2*a*b*d^8,7*b^3*c*d^6+3*a*b^2*d^7,6*b^4*c*d^5+4*a*b^3*d^6,5*b^5*c*d^4+5*a*b^4*d^5,4*b^6*c*d^3+6*a*b^5*d^4,3*b^7*c*d^2+7*a*b^6*d^3,2*b^8*c*d+8*a*b^7*d^2,b^9*c+9*a*b^8*d,10*a*b^9]

def row10_2 (a b c d : ℤ) : Array ℤ := #[45*c^2*d^8,36*b*c^2*d^7+9*a*c*d^8,28*b^2*c^2*d^6+16*a*b*c*d^7+a^2*d^8,21*b^3*c^2*d^5+21*a*b^2*c*d^6+3*a^2*b*d^7,15*b^4*c^2*d^4+24*a*b^3*c*d^5+6*a^2*b^2*d^6,10*b^5*c^2*d^3+25*a*b^4*c*d^4+10*a^2*b^3*d^5,6*b^6*c^2*d^2+24*a*b^5*c*d^3+15*a^2*b^4*d^4,3*b^7*c^2*d+21*a*b^6*c*d^2+21*a^2*b^5*d^3,b^8*c^2+16*a*b^7*c*d+28*a^2*b^6*d^2,9*a*b^8*c+36*a^2*b^7*d,45*a^2*b^8]

def row10_3 (a b c d : ℤ) : Array ℤ := #[120*c^3*d^7,84*b*c^3*d^6+36*a*c^2*d^7,56*b^2*c^3*d^5+56*a*b*c^2*d^6+8*a^2*c*d^7,35*b^3*c^3*d^4+63*a*b^2*c^2*d^5+21*a^2*b*c*d^6+a^3*d^7,20*b^4*c^3*d^3+60*a*b^3*c^2*d^4+36*a^2*b^2*c*d^5+4*a^3*b*d^6,10*b^5*c^3*d^2+50*a*b^4*c^2*d^3+50*a^2*b^3*c*d^4+10*a^3*b^2*d^5,4*b^6*c^3*d+36*a*b^5*c^2*d^2+60*a^2*b^4*c*d^3+20*a^3*b^3*d^4,b^7*c^3+21*a*b^6*c^2*d+63*a^2*b^5*c*d^2+35*a^3*b^4*d^3,8*a*b^7*c^2+56*a^2*b^6*c*d+56*a^3*b^5*d^2,36*a^2*b^7*c+84*a^3*b^6*d,120*a^3*b^7]

def row10_4 (a b c d : ℤ) : Array ℤ := #[210*c^4*d^6,126*b*c^4*d^5+84*a*c^3*d^6,70*b^2*c^4*d^4+112*a*b*c^3*d^5+28*a^2*c^2*d^6,35*b^3*c^4*d^3+105*a*b^2*c^3*d^4+63*a^2*b*c^2*d^5+7*a^3*c*d^6,15*b^4*c^4*d^2+80*a*b^3*c^3*d^3+90*a^2*b^2*c^2*d^4+24*a^3*b*c*d^5+a^4*d^6,5*b^5*c^4*d+50*a*b^4*c^3*d^2+100*a^2*b^3*c^2*d^3+50*a^3*b^2*c*d^4+5*a^4*b*d^5,b^6*c^4+24*a*b^5*c^3*d+90*a^2*b^4*c^2*d^2+80*a^3*b^3*c*d^3+15*a^4*b^2*d^4,7*a*b^6*c^3+63*a^2*b^5*c^2*d+105*a^3*b^4*c*d^2+35*a^4*b^3*d^3,28*a^2*b^6*c^2+112*a^3*b^5*c*d+70*a^4*b^4*d^2,84*a^3*b^6*c+126*a^4*b^5*d,210*a^4*b^6]

def row10_5 (a b c d : ℤ) : Array ℤ := #[252*c^5*d^5,126*b*c^5*d^4+126*a*c^4*d^5,56*b^2*c^5*d^3+140*a*b*c^4*d^4+56*a^2*c^3*d^5,21*b^3*c^5*d^2+105*a*b^2*c^4*d^3+105*a^2*b*c^3*d^4+21*a^3*c^2*d^5,6*b^4*c^5*d+60*a*b^3*c^4*d^2+120*a^2*b^2*c^3*d^3+60*a^3*b*c^2*d^4+6*a^4*c*d^5,b^5*c^5+25*a*b^4*c^4*d+100*a^2*b^3*c^3*d^2+100*a^3*b^2*c^2*d^3+25*a^4*b*c*d^4+a^5*d^5,6*a*b^5*c^4+60*a^2*b^4*c^3*d+120*a^3*b^3*c^2*d^2+60*a^4*b^2*c*d^3+6*a^5*b*d^4,21*a^2*b^5*c^3+105*a^3*b^4*c^2*d+105*a^4*b^3*c*d^2+21*a^5*b^2*d^3,56*a^3*b^5*c^2+140*a^4*b^4*c*d+56*a^5*b^3*d^2,126*a^4*b^5*c+126*a^5*b^4*d,252*a^5*b^5]

def row10_6 (a b c d : ℤ) : Array ℤ := #[210*c^6*d^4,84*b*c^6*d^3+126*a*c^5*d^4,28*b^2*c^6*d^2+112*a*b*c^5*d^3+70*a^2*c^4*d^4,7*b^3*c^6*d+63*a*b^2*c^5*d^2+105*a^2*b*c^4*d^3+35*a^3*c^3*d^4,b^4*c^6+24*a*b^3*c^5*d+90*a^2*b^2*c^4*d^2+80*a^3*b*c^3*d^3+15*a^4*c^2*d^4,5*a*b^4*c^5+50*a^2*b^3*c^4*d+100*a^3*b^2*c^3*d^2+50*a^4*b*c^2*d^3+5*a^5*c*d^4,15*a^2*b^4*c^4+80*a^3*b^3*c^3*d+90*a^4*b^2*c^2*d^2+24*a^5*b*c*d^3+a^6*d^4,35*a^3*b^4*c^3+105*a^4*b^3*c^2*d+63*a^5*b^2*c*d^2+7*a^6*b*d^3,70*a^4*b^4*c^2+112*a^5*b^3*c*d+28*a^6*b^2*d^2,126*a^5*b^4*c+84*a^6*b^3*d,210*a^6*b^4]

def row10_7 (a b c d : ℤ) : Array ℤ := #[120*c^7*d^3,36*b*c^7*d^2+84*a*c^6*d^3,8*b^2*c^7*d+56*a*b*c^6*d^2+56*a^2*c^5*d^3,b^3*c^7+21*a*b^2*c^6*d+63*a^2*b*c^5*d^2+35*a^3*c^4*d^3,4*a*b^3*c^6+36*a^2*b^2*c^5*d+60*a^3*b*c^4*d^2+20*a^4*c^3*d^3,10*a^2*b^3*c^5+50*a^3*b^2*c^4*d+50*a^4*b*c^3*d^2+10*a^5*c^2*d^3,20*a^3*b^3*c^4+60*a^4*b^2*c^3*d+36*a^5*b*c^2*d^2+4*a^6*c*d^3,35*a^4*b^3*c^3+63*a^5*b^2*c^2*d+21*a^6*b*c*d^2+a^7*d^3,56*a^5*b^3*c^2+56*a^6*b^2*c*d+8*a^7*b*d^2,84*a^6*b^3*c+36*a^7*b^2*d,120*a^7*b^3]

def row10_8 (a b c d : ℤ) : Array ℤ := #[45*c^8*d^2,9*b*c^8*d+36*a*c^7*d^2,b^2*c^8+16*a*b*c^7*d+28*a^2*c^6*d^2,3*a*b^2*c^7+21*a^2*b*c^6*d+21*a^3*c^5*d^2,6*a^2*b^2*c^6+24*a^3*b*c^5*d+15*a^4*c^4*d^2,10*a^3*b^2*c^5+25*a^4*b*c^4*d+10*a^5*c^3*d^2,15*a^4*b^2*c^4+24*a^5*b*c^3*d+6*a^6*c^2*d^2,21*a^5*b^2*c^3+21*a^6*b*c^2*d+3*a^7*c*d^2,28*a^6*b^2*c^2+16*a^7*b*c*d+a^8*d^2,36*a^7*b^2*c+9*a^8*b*d,45*a^8*b^2]

def row10_9 (a b c d : ℤ) : Array ℤ := #[10*c^9*d,b*c^9+9*a*c^8*d,2*a*b*c^8+8*a^2*c^7*d,3*a^2*b*c^7+7*a^3*c^6*d,4*a^3*b*c^6+6*a^4*c^5*d,5*a^4*b*c^5+5*a^5*c^4*d,6*a^5*b*c^4+4*a^6*c^3*d,7*a^6*b*c^3+3*a^7*c^2*d,8*a^7*b*c^2+2*a^8*c*d,9*a^8*b*c+a^9*d,10*a^9*b]

def row10_10 (a _b c _d : ℤ) : Array ℤ := #[c^10,a*c^9,a^2*c^8,a^3*c^7,a^4*c^6,a^5*c^5,a^6*c^4,a^7*c^3,a^8*c^2,a^9*c,a^10]

def transform10 (a b c d : ℤ) : Table := #[row10_0 a b c d,row10_1 a b c d,row10_2 a b c d,row10_3 a b c d,row10_4 a b c d,row10_5 a b c d,row10_6 a b c d,row10_7 a b c d,row10_8 a b c d,row10_9 a b c d,row10_10 a b c d]

set_option maxHeartbeats 5000000 in
lemma basisMatrix10 (a b c d : ℤ) (j : Fin 11) (x y : ℝ) :
    mon 10 j ((a:ℝ)*x+b*y) ((c:ℝ)*x+d*y) = ∑ i : Fin 11, (entry (transform10 a b c d) i j : ℝ)*mon 10 i x y := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,transform10,row10_0,row10_1,row10_2,row10_3,row10_4,row10_5,row10_6,row10_7,row10_8,row10_9,row10_10,entry,mon] <;> ring

def rectX (k : ℤ) (x y : ℝ) : ℝ := ((k+1 : ℤ) : ℝ)*x + k*y

def rectY (n k : ℤ) (x y : ℝ) : ℝ := ((n-k-1 : ℤ) : ℝ)*x + ((n-k : ℤ) : ℝ)*y

def BoxGood (n k m l : ℤ) : Prop := ∀ x y v w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ v → 0 ≤ w →
  ∃ ms : List Mark, (bounds ms).1 ≤ 4 ∧ List.Forall₂ Mark.fits ms
    (tables.map (fun p => value p (rectX k x y) (rectY n k x y) (rectX l v w) (rectY m l v w)))

private lemma subboxL (n k : ℤ) (x y : ℝ) :
    rectX (2*k) x ((y-x)/2) = rectX k x y ∧ rectY (2*n) (2*k) x ((y-x)/2) = rectY n k x y := by
  unfold rectX rectY; push_cast; constructor <;> ring

private lemma subboxR (n k : ℤ) (x y : ℝ) :
    rectX (2*k+1) ((x-y)/2) y = rectX k x y ∧ rectY (2*n) (2*k+1) ((x-y)/2) y = rectY n k x y := by
  unfold rectX rectY; push_cast; constructor <;> ring

lemma box_x (n k m l : ℤ) (hL : BoxGood (2*n) (2*k) m l) (hR : BoxGood (2*n) (2*k+1) m l) : BoxGood n k m l := by
  intro x y v w hx hy hv hw; rcases le_total x y with h|h
  · obtain ⟨ms,hm,hs⟩ := hL x ((y-x)/2) v w hx (by linarith) hv hw
    exact ⟨ms,hm,by simpa only [(subboxL n k x y).1,(subboxL n k x y).2] using hs⟩
  · obtain ⟨ms,hm,hs⟩ := hR ((x-y)/2) y v w (by linarith) hy hv hw
    exact ⟨ms,hm,by simpa only [(subboxR n k x y).1,(subboxR n k x y).2] using hs⟩

lemma box_y (n k m l : ℤ) (hL : BoxGood n k (2*m) (2*l)) (hR : BoxGood n k (2*m) (2*l+1)) : BoxGood n k m l := by
  intro x y v w hx hy hv hw; rcases le_total v w with h|h
  · obtain ⟨ms,hm,hs⟩ := hL x y v ((w-v)/2) hx hy hv (by linarith)
    exact ⟨ms,hm,by simpa only [(subboxL m l v w).1,(subboxL m l v w).2] using hs⟩
  · obtain ⟨ms,hm,hs⟩ := hR x y ((v-w)/2) w hx hy (by linarith) hw
    exact ⟨ms,hm,by simpa only [(subboxR m l v w).1,(subboxR m l v w).2] using hs⟩

lemma box_root (h : BoxGood 1 0 1 0) : Good tables := by
  intro x y v w hx hy hv hw
  simpa [rectX,rectY] using h x y v w hx hy hv hw

def Pol (n k m l : ℤ) (p : Table) (s : Mark) : Prop :=
  ∀ x y v w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ v → 0 ≤ w →
  s.fits (value p (rectX k x y) (rectY n k x y) (rectX l v w) (rectY m l v w))

lemma unmarked {n k m l : ℤ} {p : Table} : Pol n k m l p .both := fun _ _ _ _ _ _ _ _ => trivial

private lemma composeRect (n k r a : ℤ) (x y : ℝ) :
    rectX k (rectX a x y) (rectY r a x y) = rectX (k*r+a) x y ∧
    rectY n k (rectX a x y) (rectY r a x y) = rectY (n*r) (k*r+a) x y := by
  unfold rectX rectY; push_cast; constructor <;> ring

private lemma rect_pos {r a : ℤ} (ha : 0 ≤ a) (hr : a < r) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ rectX a x y ∧ 0 ≤ rectY r a x y := by
  have h₁ : 0 ≤ a+1 := by omega
  have h₂ : 0 ≤ r-a-1 := by omega
  have h₃ : 0 ≤ r-a := by omega
  unfold rectX rectY; constructor <;> positivity

lemma carry {n k m l : ℤ} {p : Table} {s : Mark} (h : Pol n k m l p s) (r a t b : ℤ)
    (h₀ : 0 ≤ a ∧ a < r ∧ 0 ≤ b ∧ b < t := by decide) : Pol (n*r) (k*r+a) (m*t) (l*t+b) p s := by
  intro x y v w hx hy hv hw
  have hp := rect_pos h₀.1 h₀.2.1 hx hy
  have hq := rect_pos h₀.2.2.1 h₀.2.2.2 hv hw
  have hh := h _ _ _ _ hp.1 hp.2 hq.1 hq.2
  simpa only [(composeRect n k r a x y).1,(composeRect n k r a x y).2,
    (composeRect m l t b v w).1,(composeRect m l t b v w).2] using hh

lemma from_marks {n k m l : ℤ} {ms : List Mark}
    (hs : List.Forall₂ (fun s p => Pol n k m l p s) ms tables) (h : (bounds ms).1 ≤ 4) : BoxGood n k m l := by
  intro x y v w hx hy hv hw
  refine ⟨ms,h,?_⟩
  generalize ht : tables = ts at hs ⊢
  clear ht h
  induction hs with
  | nil => constructor
  | cons z _ ih => exact .cons (z _ _ _ _ hx hy hv hw) ih

def dot11 (U p : Table) (i j : ℕ) : ℤ :=
  entry U i 0 * entry p 0 j +
  entry U i 1 * entry p 1 j +
  entry U i 2 * entry p 2 j +
  entry U i 3 * entry p 3 j +
  entry U i 4 * entry p 4 j +
  entry U i 5 * entry p 5 j +
  entry U i 6 * entry p 6 j +
  entry U i 7 * entry p 7 j +
  entry U i 8 * entry p 8 j +
  entry U i 9 * entry p 9 j +
  entry U i 10 * entry p 10 j

def projected (U V p : Table) (i j : ℕ) : ℤ :=
  entry V j 0 * dot11 U p i 0 +
  entry V j 1 * dot11 U p i 1 +
  entry V j 2 * dot11 U p i 2 +
  entry V j 3 * dot11 U p i 3 +
  entry V j 4 * dot11 U p i 4 +
  entry V j 5 * dot11 U p i 5

lemma projected_eq (U V p : Table) (i : Fin 11) (j : Fin 6) :
    entry (ty V (tx U p)) i j = projected U V p i j := by
  rw [entry_ty]; simp_rw [entry_tx]
  simp [Fin.sum_univ_succ,projected,dot11,add_assoc]

def rowDot11F (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : ℤ)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Array ℤ) (j : ℕ) : ℤ :=
  u0 * p0.getD j 0 + u1 * p1.getD j 0 + u2 * p2.getD j 0 +
  u3 * p3.getD j 0 + u4 * p4.getD j 0 + u5 * p5.getD j 0 +
  u6 * p6.getD j 0 + u7 * p7.getD j 0 + u8 * p8.getD j 0 +
  u9 * p9.getD j 0 + u10 * p10.getD j 0

private lemma rowDot11F_eq (U p : Table) (i j : ℕ) :
    rowDot11F ((U.getD i #[]).getD 0 0) ((U.getD i #[]).getD 1 0)
      ((U.getD i #[]).getD 2 0) ((U.getD i #[]).getD 3 0)
      ((U.getD i #[]).getD 4 0) ((U.getD i #[]).getD 5 0)
      ((U.getD i #[]).getD 6 0) ((U.getD i #[]).getD 7 0)
      ((U.getD i #[]).getD 8 0) ((U.getD i #[]).getD 9 0)
      ((U.getD i #[]).getD 10 0)
      (p.getD 0 #[]) (p.getD 1 #[]) (p.getD 2 #[]) (p.getD 3 #[])
      (p.getD 4 #[]) (p.getD 5 #[]) (p.getD 6 #[]) (p.getD 7 #[])
      (p.getD 8 #[]) (p.getD 9 #[]) (p.getD 10 #[]) j = dot11 U p i j := by
  simp only [rowDot11F, dot11, getD_eq_entry]

def checkRow6Val (vj : Array ℤ) (d0 d1 d2 d3 d4 d5 : ℤ) (sg : Mark) : Bool :=
  let val := vj.getD 0 0 * d0 + vj.getD 1 0 * d1 + vj.getD 2 0 * d2 +
             vj.getD 3 0 * d3 + vj.getD 4 0 * d4 + vj.getD 5 0 * d5
  match sg with
  | .up => decide (0 ≤ val)
  | .down => decide (val ≤ 0)
  | .both => true

def checkRow6 (v0 v1 v2 v3 v4 v5 : Array ℤ) (d0 d1 d2 d3 d4 d5 : ℤ) (sg : Mark) : Bool :=
  checkRow6Val v0 d0 d1 d2 d3 d4 d5 sg &&
  checkRow6Val v1 d0 d1 d2 d3 d4 d5 sg &&
  checkRow6Val v2 d0 d1 d2 d3 d4 d5 sg &&
  checkRow6Val v3 d0 d1 d2 d3 d4 d5 sg &&
  checkRow6Val v4 d0 d1 d2 d3 d4 d5 sg &&
  checkRow6Val v5 d0 d1 d2 d3 d4 d5 sg

def hasMarkRow (v0 v1 v2 v3 v4 v5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 ui : Array ℤ) (sg : Mark) : Bool :=
  let u0 := ui.getD 0 0; let u1 := ui.getD 1 0; let u2 := ui.getD 2 0
  let u3 := ui.getD 3 0; let u4 := ui.getD 4 0; let u5 := ui.getD 5 0
  let u6 := ui.getD 6 0; let u7 := ui.getD 7 0; let u8 := ui.getD 8 0
  let u9 := ui.getD 9 0; let u10 := ui.getD 10 0
  let d0 := rowDot11F u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 0
  let d1 := rowDot11F u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 1
  let d2 := rowDot11F u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 2
  let d3 := rowDot11F u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 3
  let d4 := rowDot11F u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 4
  let d5 := rowDot11F u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 5
  checkRow6 v0 v1 v2 v3 v4 v5 d0 d1 d2 d3 d4 d5 sg

def hasMark (U V p : Table) (sg : Mark) : Bool :=
  let v0 := V.getD 0 #[]; let v1 := V.getD 1 #[]; let v2 := V.getD 2 #[]
  let v3 := V.getD 3 #[]; let v4 := V.getD 4 #[]; let v5 := V.getD 5 #[]
  let p0 := p.getD 0 #[]; let p1 := p.getD 1 #[]; let p2 := p.getD 2 #[]
  let p3 := p.getD 3 #[]; let p4 := p.getD 4 #[]; let p5 := p.getD 5 #[]
  let p6 := p.getD 6 #[]; let p7 := p.getD 7 #[]; let p8 := p.getD 8 #[]
  let p9 := p.getD 9 #[]; let p10 := p.getD 10 #[]
  all11 fun i => hasMarkRow v0 v1 v2 v3 v4 v5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 (U.getD i #[]) sg

private lemma checkRow6_spec (V : Table) (d0 d1 d2 d3 d4 d5 : ℤ) (sg : Mark)
    (h : checkRow6 (V.getD 0 #[]) (V.getD 1 #[]) (V.getD 2 #[]) (V.getD 3 #[]) (V.getD 4 #[]) (V.getD 5 #[])
           d0 d1 d2 d3 d4 d5 sg = true) (j : Fin 6) :
    checkRow6Val (V.getD j #[]) d0 d1 d2 d3 d4 d5 sg = true := by
  unfold checkRow6 at h
  simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private def markCond (U V p : Table) (i j : ℕ) : Mark → Bool
  | .up => decide (0 ≤ projected U V p i j)
  | .down => decide (projected U V p i j ≤ 0)
  | .both => true

private lemma hasMarkRow_spec (U V p : Table) (i : Fin 11) (j : Fin 6) (sg : Mark)
    (h : hasMarkRow (V.getD 0 #[]) (V.getD 1 #[]) (V.getD 2 #[]) (V.getD 3 #[]) (V.getD 4 #[]) (V.getD 5 #[])
           (p.getD 0 #[]) (p.getD 1 #[]) (p.getD 2 #[]) (p.getD 3 #[]) (p.getD 4 #[]) (p.getD 5 #[])
           (p.getD 6 #[]) (p.getD 7 #[]) (p.getD 8 #[]) (p.getD 9 #[]) (p.getD 10 #[])
           (U.getD i #[]) sg = true) :
    markCond U V p i j sg = true := by
  unfold hasMarkRow at h
  dsimp only at h
  have H := checkRow6_spec V _ _ _ _ _ _ sg h j
  rw [rowDot11F_eq, rowDot11F_eq, rowDot11F_eq, rowDot11F_eq, rowDot11F_eq, rowDot11F_eq] at H
  unfold checkRow6Val at H
  dsimp only at H
  cases sg
  · simp only [getD_eq_entry, decide_eq_true_eq] at H
    simp only [markCond, projected]
    exact decide_eq_true H
  · simp only [getD_eq_entry, decide_eq_true_eq] at H
    simp only [markCond, projected]
    exact decide_eq_true H
  · rfl

private lemma hasMark_spec (U V p : Table) (sg : Mark) (h : hasMark U V p sg = true)
    (i : Fin 11) (j : Fin 6) :
    markCond U V p i j sg = true := by
  unfold hasMark at h
  dsimp only at h
  exact hasMarkRow_spec U V p i j sg (all11_at _ h i)

lemma signedValue (U V p : Table) (sg : Mark) (h : hasMark U V p sg = true)
    (x y v w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    sg.fits (value (ty V (tx U p)) x y v w) := by
  cases sg with
  | up =>
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    have H := hasMark_spec U V p .up h i j
    have Hp : 0 ≤ projected U V p i j := of_decide_eq_true H
    rw [projected_eq]; have T : (0:ℝ) ≤ projected U V p i j := by exact_mod_cast Hp
    unfold mon; positivity
  | down =>
    apply Finset.sum_nonpos; intro i _; apply Finset.sum_nonpos; intro j _
    have H := hasMark_spec U V p .down h i j
    have Hp : projected U V p i j ≤ 0 := of_decide_eq_true H
    rw [projected_eq]; apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity); exact_mod_cast Hp
  | both => trivial

lemma signFast (n k m l : ℤ) (U V p : Table) (s : Mark)
    (hU : U = transform10 (k+1) k (n-k-1) (n-k))
    (hV : V = transform5 (l+1) l (m-l-1) (m-l))
    (h : hasMark U V p s = true) : Pol n k m l p s := by
  intro x y v w hx hy hv hw
  have e1 : value p (rectX k x y) (rectY n k x y) (rectX l v w) (rectY m l v w) =
      value (tx U p) x y (rectX l v w) (rectY m l v w) :=
    tx_spec _ _ _ _ _ _ _ _ (fun j => hU ▸ basisMatrix10 _ _ _ _ j x y)
  have e2 : value (tx U p) x y (rectX l v w) (rectY m l v w) = value (ty V (tx U p)) x y v w :=
    ty_spec _ _ _ _ _ _ _ _ (fun j => hV ▸ basisMatrix5 _ _ _ _ j v w)
  rw [e1,e2]; exact signedValue U V p s h x y v w hx hy hv hw

/- Integer matrices for the parameter rectangles in the subdivision. -/
/- Signs certified in bounded chunks and inherited by descendants. -/

inductive BoxTree where
  | leaf (cs : List ℕ)
  | sx (cs : List ℕ) (l r : BoxTree)
  | sy (cs : List ℕ) (l r : BoxTree)

private def setMark : List Mark → ℕ → Mark → List Mark
  | [], _, _ => []
  | _ :: ms, 0, s => s :: ms
  | m :: ms, i + 1, s => m :: setMark ms i s

private lemma forall₂_setMark {α : Type*} {P : Mark → α → Prop} {ms : List Mark} {ts : List α}
    (h : List.Forall₂ P ms ts) (i : ℕ) (s : Mark) (hs : ∀ p, ts[i]? = some p → P s p) :
    List.Forall₂ P (setMark ms i s) ts := by
  induction h generalizing i with
  | nil => exact .nil
  | cons hm hrest ih =>
    cases i with
    | zero => exact .cons (hs _ rfl) hrest
    | succ i => exact .cons hm (ih i (fun p hp => hs p hp))

private lemma tables_getElem?_eq (i : ℕ) (hi : i < 35) :
    tables[i]? = some (tablesArr.getD (34 - i) #[]) := by
  have hlen : i < tables.length := by simp [tables]; omega
  rw [List.getElem?_eq_getElem hlen]
  simp [tables]

private def applyChecks (U V : Table) (ms : List Mark) : List ℕ → Option (List Mark)
  | [] => some ms
  | c :: cs =>
    let i := c / 2
    let s := if c % 2 == 1 then .up else .down
    if i < 35 then
      if hasMark U V (tablesArr.getD (34 - i) #[]) s then applyChecks U V (setMark ms i s) cs else none
    else none

private def stepMarks (n k m l : ℤ) (ms : List Mark) (cs : List ℕ) : Option (List Mark) :=
  if cs.isEmpty then some ms
  else applyChecks (transform10 (k+1) k (n-k-1) (n-k)) (transform5 (l+1) l (m-l-1) (m-l)) ms cs

private def checkTree (n k m l : ℤ) (ms : List Mark) : BoxTree → Bool
  | .leaf cs =>
    match stepMarks n k m l ms cs with
    | some ms' => decide ((bounds ms').1 ≤ 4)
    | none => false
  | .sx cs a b =>
    match stepMarks n k m l ms cs with
    | some ms' => checkTree (2*n) (2*k) m l ms' a && checkTree (2*n) (2*k+1) m l ms' b
    | none => false
  | .sy cs a b =>
    match stepMarks n k m l ms cs with
    | some ms' => checkTree n k (2*m) (2*l) ms' a && checkTree n k (2*m) (2*l+1) ms' b
    | none => false

private lemma applyChecks_sound (n k m l : ℤ) (ms ms' : List Mark) (cs : List ℕ)
    (hms : List.Forall₂ (fun s p => Pol n k m l p s) ms tables)
    (h : applyChecks (transform10 (k+1) k (n-k-1) (n-k)) (transform5 (l+1) l (m-l-1) (m-l)) ms cs = some ms') :
    List.Forall₂ (fun s p => Pol n k m l p s) ms' tables := by
  induction cs generalizing ms with
  | nil => simp only [applyChecks, Option.some.injEq] at h; exact h ▸ hms
  | cons c cs ih =>
    simp only [applyChecks] at h
    by_cases hi : c / 2 < 35
    · simp only [hi, ↓reduceIte] at h
      by_cases hm : hasMark (transform10 (k+1) k (n-k-1) (n-k)) (transform5 (l+1) l (m-l-1) (m-l)) (tablesArr.getD (34 - c / 2) #[]) (if c % 2 == 1 then .up else .down) = true
      · simp only [hm, ↓reduceIte] at h
        refine ih _ (forall₂_setMark hms (c / 2) _ fun p' hp' => ?_) h
        rw [tables_getElem?_eq (c / 2) hi] at hp'; injection hp' with hp'; subst hp'
        exact signFast n k m l _ _ _ _ rfl rfl hm
      · simp only [hm] at h; cases h
    · simp only [hi] at h; cases h

private lemma stepMarks_sound (n k m l : ℤ) (ms ms' : List Mark) (cs : List ℕ)
    (hms : List.Forall₂ (fun s p => Pol n k m l p s) ms tables)
    (h : stepMarks n k m l ms cs = some ms') :
    List.Forall₂ (fun s p => Pol n k m l p s) ms' tables := by
  unfold stepMarks at h
  split at h
  · injection h with h; exact h ▸ hms
  · exact applyChecks_sound n k m l ms ms' cs hms h

private lemma lift_xL {n k m l : ℤ} {ms : List Mark}
    (h : List.Forall₂ (fun s p => Pol n k m l p s) ms tables) :
    List.Forall₂ (fun s p => Pol (2*n) (2*k) m l p s) ms tables :=
  h.imp fun _ _ hp => by simpa [mul_comm, add_zero, mul_one] using carry hp 2 0 1 0

private lemma lift_xR {n k m l : ℤ} {ms : List Mark}
    (h : List.Forall₂ (fun s p => Pol n k m l p s) ms tables) :
    List.Forall₂ (fun s p => Pol (2*n) (2*k+1) m l p s) ms tables :=
  h.imp fun _ _ hp => by simpa [mul_comm, add_zero, mul_one] using carry hp 2 1 1 0

private lemma lift_yL {n k m l : ℤ} {ms : List Mark}
    (h : List.Forall₂ (fun s p => Pol n k m l p s) ms tables) :
    List.Forall₂ (fun s p => Pol n k (2*m) (2*l) p s) ms tables :=
  h.imp fun _ _ hp => by simpa [mul_comm, add_zero, mul_one] using carry hp 1 0 2 0

private lemma lift_yR {n k m l : ℤ} {ms : List Mark}
    (h : List.Forall₂ (fun s p => Pol n k m l p s) ms tables) :
    List.Forall₂ (fun s p => Pol n k (2*m) (2*l+1) p s) ms tables :=
  h.imp fun _ _ hp => by simpa [mul_comm, add_zero, mul_one] using carry hp 1 0 2 1

private lemma checkTree_sound (t : BoxTree) (n k m l : ℤ) (ms : List Mark)
    (hms : List.Forall₂ (fun s p => Pol n k m l p s) ms tables)
    (h : checkTree n k m l ms t = true) : BoxGood n k m l := by
  induction t generalizing n k m l ms with
  | leaf cs =>
    simp only [checkTree] at h
    split at h
    · rename_i ms' hms'
      exact from_marks (stepMarks_sound n k m l ms ms' cs hms hms') (of_decide_eq_true h)
    · cases h
  | sx cs a b iha ihb =>
    simp only [checkTree] at h
    split at h
    · rename_i ms' hms'
      have hms'' := stepMarks_sound n k m l ms ms' cs hms hms'
      simp only [Bool.and_eq_true] at h
      exact box_x n k m l (iha _ _ _ _ _ (lift_xL hms'') h.1) (ihb _ _ _ _ _ (lift_xR hms'') h.2)
    · cases h
  | sy cs a b iha ihb =>
    simp only [checkTree] at h
    split at h
    · rename_i ms' hms'
      have hms'' := stepMarks_sound n k m l ms ms' cs hms hms'
      simp only [Bool.and_eq_true] at h
      exact box_y n k m l (iha _ _ _ _ _ (lift_yL hms'') h.1) (ihb _ _ _ _ _ (lift_yR hms'') h.2)
    · cases h

private def msRoot : List Mark := [.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.down,.down,.down,.both,.both,.both,.both,.both,.up,.up]
private def ms98 : List Mark := [.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.down,.down,.down,.both,.both,.both,.up,.up,.up,.up]
private def ms97 : List Mark := [.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.down,.down,.down,.down,.both,.up,.up,.up,.up,.up]
private def ms60 : List Mark := [.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.both,.both,.both,.both,.both,.both,.both,.up,.up,.up,.up,.both,.both,.down,.down,.down,.down,.up,.up,.up,.up,.up,.up]
private def ms95 : List Mark := [.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.up,.both,.both,.both,.both,.both,.both,.both,.both,.both,.both,.down,.down,.down,.down,.down,.both,.up,.up,.up,.up,.up]

private theorem ok_top :
    stepMarks 1 0 1 0 (List.replicate 35 .both) [69,67,54,52,50,23,21,19,17,15,13,11,9,7,5,3,1] = some msRoot ∧
    stepMarks 2 0 1 0 msRoot [65,63] = some ms98 ∧
    stepMarks 2 0 2 1 ms98 [61,56] = some ms97 ∧
    stepMarks 4 0 4 3 ms97 [59,45,43,41,39] = some ms60 ∧
    stepMarks 4 1 4 3 ms97 [48,27,25] = some ms95 := by decide +kernel

private theorem ok_106 : checkTree 2 1 1 0 msRoot (.sx [58,56,48,46,44,42,31,29,27,25] (.sy [33] (.sx [35] (.sx [65,37] (.sx [] (.leaf [63,39]) (.leaf [40])) (.leaf [40])) (.sx [60,40] (.leaf [65]) (.leaf [38]))) (.leaf [65,63,40])) (.sx [60,40,38,36] (.sy [] (.leaf [33]) (.leaf [65])) (.leaf [62,34]))) = true := by decide +kernel
private theorem ok_1 : checkTree 2 0 2 0 ms98 (.sx [48,39,37,35,33,31,29,27,25] (.leaf [61,59,43,41]) (.sx [56,46] (.leaf [61,43,41]) (.leaf [58,44]))) = true := by decide +kernel
private theorem ok_3 : checkTree 2 0 4 2 ms97 (.sx [48,37,35,33,31,29,27,25] (.leaf [59,45,43,41,39]) (.sx [46] (.leaf [41,39]) (.leaf [44]))) = true := by decide +kernel
private theorem ok_32 : checkTree 8 0 4 3 ms60 (.sy [47] (.sy [48,27,25] (.sy [37,29] (.leaf [35,33,31]) (.sx [] (.sy [] (.leaf [35,31]) (.sx [] (.sy [] (.leaf [35]) (.sx [] (.leaf [32]) (.leaf [35]))) (.leaf [35,31]))) (.leaf [35,33,31]))) (.sy [] (.sx [37] (.sy [] (.sx [29] (.leaf [32]) (.sy [] (.leaf [35]) (.sx [] (.leaf [32]) (.leaf [35])))) (.sx [32] (.leaf [34,30]) (.leaf [29]))) (.sy [29] (.leaf [35,31]) (.sx [] (.sy [] (.leaf [35]) (.sx [] (.leaf [32]) (.leaf [35]))) (.leaf [35,31])))) (.sx [] (.leaf [34,32,30]) (.sy [37] (.sx [29] (.leaf [32]) (.sy [] (.leaf [35]) (.sx [] (.leaf [32]) (.leaf [35])))) (.sx [32] (.leaf [34,30]) (.leaf [29])))))) (.sy [34,32,30] (.sx [25] (.leaf [28]) (.sy [48] (.leaf [27]) (.leaf [28]))) (.sy [36,28] (.leaf [25]) (.leaf [26])))) = true := by decide +kernel
private theorem ok_59 : checkTree 8 1 4 3 ms60 (.sy [48,25] (.sx [37,29,27] (.sy [47] (.leaf [35,33,31]) (.sy [] (.leaf [35,33,31]) (.sy [] (.leaf [35,31]) (.sx [] (.sy [] (.leaf [35]) (.sx [] (.leaf [32]) (.leaf [35]))) (.leaf [35,31]))))) (.leaf [35,33,31])) (.sy [] (.sx [27] (.sy [47] (.sy [37] (.sx [29] (.leaf [32]) (.sy [] (.leaf [35]) (.sx [] (.leaf [32]) (.sy [] (.leaf [35,31]) (.leaf [32]))))) (.sx [32] (.leaf [34,30]) (.leaf [29]))) (.leaf [34,32,30])) (.sx [37,29] (.sy [47] (.sy [] (.leaf [35,31]) (.sy [] (.leaf [31]) (.leaf [32]))) (.leaf [32])) (.sy [] (.leaf [35,31]) (.sx [] (.leaf [47,32]) (.sy [] (.leaf [31]) (.leaf [34,32])))))) (.sx [34,32,30] (.sx [47] (.leaf [36,28]) (.sy [] (.leaf [27]) (.leaf [36,28]))) (.leaf [27])))) = true := by decide +kernel
private theorem ok_83 : checkTree 8 2 4 3 ms95 (.sy [59] (.leaf [46,41,39,37,35,33,31,29]) (.sx [] (.sy [43,41,39] (.sy [46,37,29] (.leaf [35,33,31]) (.sy [45] (.leaf [31]) (.sx [] (.sy [] (.leaf [31]) (.leaf [34,32])) (.leaf [31])))) (.sy [45,34] (.sy [29] (.sx [46,37] (.leaf [32]) (.sy [] (.leaf [31]) (.leaf [32]))) (.leaf [32])) (.leaf [36,32,30]))) (.sx [46,29] (.sy [43,41,39] (.leaf [37,33,31]) (.sy [] (.sy [] (.leaf [37,31]) (.leaf [34,32])) (.leaf [36,34,32]))) (.sy [44] (.leaf [41,39,37,35,33,31]) (.sy [] (.sx [41,31] (.sy [43,39] (.sy [] (.leaf [37,33]) (.leaf [34])) (.leaf [34])) (.sy [] (.leaf [39,33]) (.leaf [36,34]))) (.sx [36,34,32] (.leaf [43,41]) (.sx [] (.leaf [41]) (.leaf [42,31])))))))) = true := by decide +kernel
private theorem ok_94 : checkTree 8 3 4 3 ms95 (.sy [46,44,42,31,29] (.leaf [35,33]) (.sx [] (.sy [] (.leaf [35,33]) (.sy [] (.sy [] (.sx [33] (.sx [] (.sx [59] (.leaf [41,39]) (.sy [] (.leaf [39,35]) (.sx [] (.sy [] (.leaf [39]) (.leaf [36,34])) (.leaf [40,36])))) (.leaf [40])) (.leaf [58,40,38])) (.leaf [36,34])) (.leaf [38,36,34]))) (.leaf [58,40,38]))) = true := by decide +kernel

lemma good_tables : Good tables := by
  have h0 : List.Forall₂ (fun s p => Pol 1 0 1 0 p s) (List.replicate 35 .both) tables := by
    have hall : ∀ ts : List Table, List.Forall₂ (fun s p => Pol 1 0 1 0 p s) (List.replicate ts.length .both) ts := by
      intro ts; induction ts with
      | nil => exact .nil
      | cons _ _ ih => exact .cons unmarked ih
    simpa [tables] using hall tables
  have hR := stepMarks_sound _ _ _ _ _ _ _ h0 ok_top.1
  have h98 := stepMarks_sound _ _ _ _ _ _ _ (lift_xL hR) ok_top.2.1
  have h97 := stepMarks_sound _ _ _ _ _ _ _ (lift_yR h98) ok_top.2.2.1
  have h60 := stepMarks_sound _ _ _ _ _ _ _ (lift_xL (lift_yR h97)) ok_top.2.2.2.1
  have h95 := stepMarks_sound _ _ _ _ _ _ _ (lift_xR (lift_yR h97)) ok_top.2.2.2.2
  exact box_root <| box_x _ _ _ _
    (box_y _ _ _ _ (checkTree_sound _ _ _ _ _ _ (lift_yL h98) ok_1)
      (box_y _ _ _ _ (checkTree_sound _ _ _ _ _ _ (lift_yL h97) ok_3)
        (box_x _ _ _ _
          (box_x _ _ _ _ (checkTree_sound _ _ _ _ _ _ (lift_xL h60) ok_32)
                         (checkTree_sound _ _ _ _ _ _ (lift_xR h60) ok_59))
          (box_x _ _ _ _ (checkTree_sound _ _ _ _ _ _ (lift_xL h95) ok_83)
                         (checkTree_sound _ _ _ _ _ _ (lift_xR h95) ok_94)))))
    (checkTree_sound _ _ _ _ _ _ (lift_xR hR) ok_106)

open Polynomial

noncomputable def pack (f : Fin 35 → ℝ) : Polynomial ℝ :=
  ∑ i : Fin 35, Polynomial.monomial (i:ℕ) (f i)

lemma pack_coeff (f : Fin 35 → ℝ) (i : Fin 35) : (pack f).coeff i = f i := by
  classical
  simp only [pack, finsetSum_coeff, coeff_monomial]
  simp [← Fin.ext_iff]

lemma pack_degree (f : Fin 35 → ℝ) (hf : f 34 ≠ 0) : (pack f).degree = 34 := by
  apply le_antisymm
  · apply (degree_le_iff_coeff_zero _ _).mpr; intro n hn
    have hn' : 34 < n := by exact_mod_cast hn
    simp only [pack,finsetSum_coeff,coeff_monomial]
    apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
  · apply le_degree_of_ne_zero
    change (pack f).coeff ((34:Fin 35):ℕ) ≠ 0
    simpa only [pack_coeff] using hf

lemma pack_eval (f : Fin 35 → ℝ) (x : ℝ) : (pack f).eval x = ∑ i, f i*x^(i:ℕ) := by
  simp [pack,eval_finsetSum,eval_monomial]

lemma pack_coeffList (f : Fin 35 → ℝ) (hf : f 34 ≠ 0) :
    (pack f).coeffList = (List.ofFn f).reverse := by
  rw [coeffList, pack_degree f hf,List.map_reverse]; congr 1
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂; simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    apply pack_coeff f ⟨n,by simpa using hn₂⟩

lemma count_root_image {α : Type*} (s : Set α) (P : Polynomial ℝ) (f : α → ℝ)
    (hP : P ≠ 0) (hm : ∀ x ∈ s, 0 < f x ∧ P.eval (f x) = 0) (hi : Set.InjOn f s) :
    s.encard ≤ (P.roots.countP (0 < ·) : ℕ) := by
  classical
  let m := P.roots.filter (0 < ·)
  have maps : Set.MapsTo f s (m.toFinset : Set ℝ) := by
    intro x hx; obtain ⟨hp,he⟩ := hm x hx
    simp [m,Polynomial.mem_roots hP, Polynomial.IsRoot,he,hp]
  calc s.encard ≤ (m.toFinset : Set ℝ).encard := Set.encard_le_encard_of_injOn maps hi
    _ = ↑m.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (m.card:ℕ) := by exact_mod_cast m.toFinset_card_le
    _ = _ := by rw [Multiset.countP_eq_card_filter]

noncomputable def eliminant (L M : ℝ) : Polynomial ℝ := pack (coeffs L M)

lemma leading_cf (L M : ℝ) : coeffs L M 34 ≠ 0 := by norm_num [coeffs, cfSpecs, s34, polyAM, Array.getD]

lemma elim_ne_zero (L M : ℝ) : eliminant L M ≠ 0 := by
  have hd := pack_degree _ (leading_cf L M)
  intro hz; change pack _ = 0 at hz; rw [hz] at hd; simp at hd

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma eliminant_eval (L M t : ℝ) : (eliminant L M).eval t = 32*elim (t+1) L M := by
  rw [eliminant,pack_eval]
  norm_num [Fin.sum_univ_succ,coeffs,cfSpecs,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,polyAM,Array.getD,elim,b50,b40,b31,b30,b22,b21,b20,b12,b11,b10,b03,b02,b01,b00]; grobner

def diagonal {R : Type*} [CommRing R] (L u : R) : R := -8*L*u^4 + 32*L + u^6 + 4*u^4 + 8*u^3

def reflected {R : Type*} [CommRing R] (L u : R) : R := -54*L^2*u^6 + 4*L*u^12 + 12*L*u^9 - 27*L*u^8 + 18*L*u^6 + 12*L*u^5 + 6*L*u^4 + 2*L*u^3 - 3*L*u^2 + L + 2*u^14 - 4*u^12 - 2*u^11 - 4*u^10 + 8*u^8 + 4*u^7 + 2*u^6 - 4*u^4 - 2*u^3

lemma diagonal_zero (u L : ℝ) (h : L * den u 0 = num u 0) : diagonal L u = 0 := by
  unfold den num at h; unfold diagonal; linear_combination -h

set_option maxHeartbeats 1000000 in
lemma reflected_zero (u q L : ℝ) (hd : den u q ≠ 0) (h : L * den u q = num u q)
    (hz : dif u q = 0) : reflected L u = 0 := by
  let d := den u q
  have hd' : d ≠ 0 := hd
  suffices H : 2*(reflected L u*d^2) = 0 by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by norm_num))).resolve_right (pow_ne_zero 2 hd')
  calc 2*(reflected L u*d^2) = 2*((-54*u^6)*(L*d)^2+(4*u^12 + 12*u^9 - 27*u^8 + 18*u^6 + 12*u^5 + 6*u^4 + 2*u^3 - 3*u^2 + 1)*(L*d)*d+(2*u^14 - 4*u^12 - 2*u^11 - 4*u^10 + 8*u^8 + 4*u^7 + 2*u^6 - 4*u^4 - 2*u^3)*d^2) := by unfold reflected; ring
       _ = dif u q*(144*q^4*u^6 + 72*q^4*u^5 + 9*q^4*u^4 + 960*q^3*u^8 - 24*q^3*u^7 - 66*q^3*u^6 + 192*q^3*u^5 + 120*q^3*u^4 + 42*q^3*u^3 + 6*q^3*u^2 + 64*q^2*u^13 + 16*q^2*u^12 + 2032*q^2*u^10 - 808*q^2*u^9 + 112*q^2*u^8 + 640*q^2*u^7 - 848*q^2*u^6 - 166*q^2*u^5 + 38*q^2*u^4 + 8*q^2*u^3 + 40*q^2*u^2 + 40*q^2*u + 8*q^2 + 192*q*u^15 - 64*q*u^14 + 1280*q*u^12 - 824*q*u^11 - 30*q*u^10 + 384*q*u^9 - 2504*q*u^8 + 1454*q*u^7 + 98*q*u^6 - 704*q*u^5 - 464*q*u^4 - 192*q*u^3 - 112*q*u^2 + 32*q*u + 32*q - 80*u^16 + 64*u^14 - 272*u^13 + 359*u^12 - 64*u^11 - 992*u^10 + 398*u^9 - 398*u^8 - 648*u^7 + 424*u^6 + 216*u^5 + 104*u^4 + 160*u^3 - 288*u^2 - 192*u) := by change L*d=num u q at h; rw [h]; dsimp [d, den, num, dif]; grobner
       _ = 0 := by rw [hz,zero_mul]

noncomputable def diagPoly (L : ℝ) : Polynomial ℝ := diagonal (Polynomial.C L) (Polynomial.X+1)
noncomputable def reflPoly (L : ℝ) : Polynomial ℝ := reflected (Polynomial.C L) (Polynomial.X+1)

lemma diagPoly_eval (L t : ℝ) : (diagPoly L).eval t = diagonal L (t+1) := by simp [diagPoly,diagonal]
lemma reflPoly_eval (L t : ℝ) : (reflPoly L).eval t = reflected L (t+1) := by simp [reflPoly,reflected]

set_option maxHeartbeats 1000000 in
lemma symmetric_factor (L : ℝ) : eliminant L 0 = Polynomial.C 32 * diagPoly L * (reflPoly L)^2 := by
  apply Polynomial.funext
  intro t
  rw [eliminant_eval]; simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,diagPoly_eval,reflPoly_eval]
  unfold elim diagonal reflected b50 b40 b31 b30 b22 b21 b20 b12 b11 b10 b03 b02 b01 b00; grobner

lemma class_count {α : Type*} (s : Set α) (f z : α → ℝ) (D R : Polynomial ℝ)
    (hD : D ≠ 0) (hR : R ≠ 0)
    (hp : ∀ x ∈ s, 0 < f x)
    (h0 : ∀ x ∈ s, z x = 0 → D.eval (f x) = 0)
    (h1 : ∀ x ∈ s, z x ≠ 0 → R.eval (f x) = 0)
    (hi : ∀ x ∈ s, ∀ y ∈ s, f x=f y → z x=z y → x=y)
    (hs : ∀ x ∈ s, ∀ y ∈ s, f x=f y → (z x)^2=(z y)^2) :
    s.encard ≤ ((D.roots.countP (0 < ·) + R.roots.countP (0 < ·) + R.roots.countP (0 < ·) : ℕ) : ℕ∞) := by
  let s₀ := {x ∈ s | z x=0}
  let spos := {x ∈ s | 0 < z x}
  let sneg := {x ∈ s | z x < 0}
  have e0 : s₀.encard ≤ (D.roots.countP (0 < ·) : ℕ) := by
    refine count_root_image _ _ _ hD (fun x hx => ⟨hp x hx.1,h0 x hx.1 hx.2⟩) ?_
    intro x hx y hy h; exact hi x hx.1 y hy.1 h (hx.2.trans hy.2.symm)
  have ep : spos.encard ≤ (R.roots.countP (0 < ·) : ℕ) := by
    refine count_root_image _ _ _ hR (fun x hx => ⟨hp x hx.1,h1 x hx.1 hx.2.ne'⟩) ?_
    intro x hx y hy h; apply hi x hx.1 y hy.1 h
    have hz := hs x hx.1 y hy.1 h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hz).resolve_right (by linarith [hx.2,hy.2])
  have em : sneg.encard ≤ (R.roots.countP (0 < ·) : ℕ) := by
    refine count_root_image _ _ _ hR (fun x hx => ⟨hp x hx.1,h1 x hx.1 hx.2.ne⟩) ?_
    intro x hx y hy h; apply hi x hx.1 y hy.1 h
    have hz := hs x hx.1 y hy.1 h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hz).resolve_right (by linarith [hx.2,hy.2])
  have sub : s ⊆ s₀ ∪ spos ∪ sneg := by
    intro x hx; rcases lt_trichotomy (z x) 0 with h|h|h
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    · exact Or.inl (Or.inr ⟨hx,h⟩)
  calc s.encard ≤ (s₀ ∪ spos ∪ sneg).encard := Set.encard_le_encard sub
    _ ≤ (s₀ ∪ spos).encard + sneg.encard := Set.encard_union_le _ _
    _ ≤ s₀.encard + spos.encard + sneg.encard := add_le_add_left (Set.encard_union_le _ _) _
    _ ≤ _ := by push_cast; exact add_le_add (add_le_add e0 ep) em

lemma count_for_shape (A B C : Plane) (hc : 0 < ds A B) (ha : 0 < ds B C) (hb : 0 < ds A C)
    (h₁ : ds B C ≤ ds A B) (h₂ : ds A C ≤ ds A B) :
    (eliminant (shapeL A B C) ((shapeJ A B C)^2)).roots.countP (0 < ·) ≤ 4 := by
  obtain ⟨x,v,hx0,hx1,hv0,hv1,hL,hM⟩ := choose_chart hc ha hb h₁ h₂
  obtain ⟨ms,hm,hs⟩ := good_tables x (1-x) v (1-v) hx0 (by linarith) hv0 (by linarith)
  apply (Polynomial.roots_countP_pos_le_signVariations _).trans
  refine (changes_bound _ ms ?_).trans hm
  rw [eliminant,pack_coeffList _ (leading_cf _ _),hL,hM,← table_values]
  exact hs

lemma longest_bound (A B C : Plane) (hc : 0 < ds A B) (ha : 0 < ds B C) (hb : 0 < ds A C)
    (h₁ : ds B C ≤ ds A B) (h₂ : ds A C ≤ ds A B) : {p | Equil p A B C}.encard ≤ 4 := by
  classical
  let s := {p | Equil p A B C}
  let a (p : Plane) := ratioA p A C
  let b (p : Plane) := ratioA p B C
  let f (p : Plane) := a p + b p - 1
  let z (p : Plane) := a p - b p
  let L := shapeL A B C
  let J := shapeJ A B C
  let P := eliminant L (J^2)
  have he (p : Plane) (hp : p ∈ s) : Balance p A B C (a p) (b p) := equil_balance hp
  have hf (p : Plane) (hp : p ∈ s) : 0 < f p := sub_pos.mpr ((he p hp).sum_gt_one hc)
  have hsum (p : Plane) : f p + 1 = a p + b p := by simp [f]
  have hbound : P.roots.countP (0 < ·) ≤ 4 := count_for_shape A B C hc ha hb h₁ h₂
  change s.encard ≤ 4
  suffices HS : s.encard ≤ (P.roots.countP (0 < ·) : ℕ) by exact HS.trans (by exact_mod_cast hbound)
  by_cases hJ : J=0
  · have hsP : P = Polynomial.C 32 * diagPoly L * reflPoly L ^ 2 := by
      dsimp only [P]; rw [hJ,zero_pow (by decide),symmetric_factor]
    have hPn : P ≠ 0 := elim_ne_zero _ _
    have hd : diagPoly L ≠ 0 := by intro e; simp [hsP,e] at hPn
    have hr : reflPoly L ≠ 0 := by intro e; simp [hsP,e] at hPn
    have hconst : (Polynomial.C 32 : Polynomial ℝ) ≠ 0 := by simp
    have hnr : P.roots.countP (0 < ·) = (diagPoly L).roots.countP (0 < ·) +
        (reflPoly L).roots.countP (0 < ·) + (reflPoly L).roots.countP (0 < ·) := by
      rw [hsP,pow_two,Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hconst hd) (mul_ne_zero hr hr)),
        Polynomial.roots_mul (mul_ne_zero hconst hd),Polynomial.roots_mul (mul_ne_zero hr hr)]
      simp [Multiset.countP_add,add_assoc]
    rw [hnr]
    apply class_count s f z (diagPoly L) (reflPoly L) hd hr hf
    · intro p hp hz
      obtain ⟨_,hx,_⟩ := (he p hp).shape hc
      change L * den (a p+b p) (z p ^ 2) = _ at hx
      change L * den (a p+b p) (z p ^ 2) = num (a p+b p) (z p ^ 2) at hx
      rw [hz] at hx; norm_num only [zero_pow] at hx
      rw [diagPoly_eval,hsum]; exact diagonal_zero _ _ hx
    · intro p hp hz
      obtain ⟨hd',hl,hz'⟩ := (he p hp).shape hc
      change J * den (a p+b p) (z p^2) = z p * dif (a p+b p) (z p^2) at hz'
      rw [hJ,zero_mul] at hz'
      rw [reflPoly_eval,hsum]
      exact reflected_zero _ _ _ hd'.ne' hl ((mul_eq_zero.mp hz'.symm).resolve_left hz)
    · intro p hp p' hp' H K
      have Hs : a p+b p = a p'+b p' := sub_left_inj.mp H
      change a p-b p=a p'-b p' at K
      have aa : a p = a p' := by linarith
      have bb : b p = b p' := by linarith
      exact (he p hp).unique_point (aa ▸ bb ▸ he p' hp')
    · intro p hp p' hp' H
      obtain ⟨_,hL,_⟩ := (he p hp).shape hc
      obtain ⟨_,hL',_⟩ := (he p' hp').shape hc
      have Hs : a p+b p = a p'+b p' := sub_left_inj.mp H
      have hp'b := (he p' hp').diff_sq_bound
      rw [← Hs] at hL' hp'b
      exact same_diff_sq ((he p hp).sum_gt_one hc) (sq_nonneg _) (sq_nonneg _) (he p hp).diff_sq_bound hp'b hL hL'
  · apply count_root_image s P f (elim_ne_zero _ _)
    · intro p hp; refine ⟨hf p hp,?_⟩
      change (eliminant L (J^2)).eval (f p) = 0
      rw [eliminant_eval,hsum,(he p hp).eliminant hc,mul_zero]
    · intro p hp p' hp' h
      exact unique_sum hc (he p hp) (he p' hp') (sub_left_inj.mp h) hJ

lemma ds_comm (A B : Plane) : ds A B = ds B A := by unfold ds; ring

lemma cycle_equil {p A B C : Plane} (h : Equil p A B C) : Equil p B C A := by
  obtain ⟨ha,hb,hc,hx,hy⟩ := h; exact ⟨hb,hc,ha,by linarith,by linarith⟩

lemma triangle_bound (A B C : Plane) (hab : 0 < ds A B) (hbc : 0 < ds B C)
    (hac : 0 < ds A C) : {p | Equil p A B C}.encard ≤ 4 := by
  have hca : 0 < ds C A := ds_comm A C ▸ hac
  have hba : 0 < ds B A := ds_comm A B ▸ hab
  have hcb : 0 < ds C B := ds_comm B C ▸ hbc
  by_cases h : ds B C ≤ ds A B
  · by_cases k : ds A C ≤ ds A B
    · exact longest_bound A B C hab hbc hac h k
    · refine (Set.encard_le_encard (t := {p | Equil p C A B}) (fun p hp => cycle_equil (cycle_equil hp))).trans ?_
      exact longest_bound C A B hca hab hcb (by rw [ds_comm C A]; linarith) (by rw [ds_comm C B, ds_comm C A]; linarith)
  · by_cases k : ds A C ≤ ds B C
    · refine (Set.encard_le_encard (t := {p | Equil p B C A}) (fun p hp => cycle_equil hp)).trans ?_
      exact longest_bound B C A hbc hca hba (by rwa [ds_comm C A]) (by rw [ds_comm B A]; linarith)
    · refine (Set.encard_le_encard (t := {p | Equil p C A B}) (fun p hp => cycle_equil (cycle_equil hp))).trans ?_
      exact longest_bound C A B hca hab hcb (by rw [ds_comm C A]; linarith) (by rw [ds_comm C B,ds_comm C A]; linarith)

end OMA.MaxwellH1Astra

theorem maxwell_anc_main :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1.H1 := by
  intro q u w hw hq heq _
  let A : OMA.MaxwellH1Astra.Plane := (0,0)
  let B : OMA.MaxwellH1Astra.Plane := (1,0)
  let C : OMA.MaxwellH1Astra.Plane := (u,w)
  have hab : 0 < OMA.MaxwellH1Astra.ds A B := by norm_num [OMA.MaxwellH1Astra.ds,A,B]
  have hbc : 0 < OMA.MaxwellH1Astra.ds B C := by
    dsimp [OMA.MaxwellH1Astra.ds,B,C]; nlinarith [sq_pos_of_ne_zero hw, sq_nonneg (1-u)]
  have hac : 0 < OMA.MaxwellH1Astra.ds A C := by
    dsimp [OMA.MaxwellH1Astra.ds,A,C]; nlinarith [sq_pos_of_ne_zero hw, sq_nonneg u]
  refine (Set.encard_le_encard (t := {p | OMA.MaxwellH1Astra.Equil p A B C}) ?_).trans
    (OMA.MaxwellH1Astra.triangle_bound A B C hab hbc hac)
  rintro p ⟨hn,hx,hy⟩
  have ef (i : Fin 3) := heq i 0
  have key {x y z r s t : ℝ} (h : q 0*x/r+q 0*y/s+q 0*z/t=0) : x/r+y/s+z/t=0 := by
    apply (mul_eq_zero.mp _).resolve_left (hq 0)
    linear_combination h
  refine ⟨hn 0,hn 1,hn 2,?_,?_⟩
  · apply key; simpa [Fin.sum_univ_three,ef 1,ef 2,OMA.MaxwellH1Astra.rad,OMA.MaxwellH1Astra.ds,A,B,C] using hx
  · apply key; simpa [Fin.sum_univ_three,ef 1,ef 2,OMA.MaxwellH1Astra.rad,OMA.MaxwellH1Astra.ds,A,B,C] using hy

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1_H1_R1.H2 := by
  unfold OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1_H1_R1.H2
  intro q u w hw hq heq hnd _
  exact maxwell_anc_main q u w hw hq heq hnd
