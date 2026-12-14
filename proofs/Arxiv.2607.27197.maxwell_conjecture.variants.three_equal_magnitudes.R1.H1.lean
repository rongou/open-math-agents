import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1
import Mathlib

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
lemma line0 : ∀ i : Fin 59, expanded (i:ℤ) 0 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line1 : ∀ i : Fin 59, expanded (i:ℤ) 1 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line2 : ∀ i : Fin 59, expanded (i:ℤ) 2 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line3 : ∀ i : Fin 59, expanded (i:ℤ) 3 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line4 : ∀ i : Fin 59, expanded (i:ℤ) 4 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line5 : ∀ i : Fin 59, expanded (i:ℤ) 5 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line6 : ∀ i : Fin 59, expanded (i:ℤ) 6 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line7 : ∀ i : Fin 59, expanded (i:ℤ) 7 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line8 : ∀ i : Fin 59, expanded (i:ℤ) 8 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line9 : ∀ i : Fin 59, expanded (i:ℤ) 9 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line10 : ∀ i : Fin 59, expanded (i:ℤ) 10 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line11 : ∀ i : Fin 59, expanded (i:ℤ) 11 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line12 : ∀ i : Fin 59, expanded (i:ℤ) 12 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line13 : ∀ i : Fin 59, expanded (i:ℤ) 13 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line14 : ∀ i : Fin 59, expanded (i:ℤ) 14 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line15 : ∀ i : Fin 59, expanded (i:ℤ) 15 = 0 := by decide +kernel

set_option maxRecDepth 10000 in
lemma line16 : ∀ i : Fin 59, expanded (i:ℤ) 16 = 0 := by decide +kernel

lemma grid (i : Fin 59) (j : Fin 17) : expanded (i:ℤ) (j:ℤ) = 0 := by
  fin_cases j
  · exact line0 i
  · exact line1 i
  · exact line2 i
  · exact line3 i
  · exact line4 i
  · exact line5 i
  · exact line6 i
  · exact line7 i
  · exact line8 i
  · exact line9 i
  · exact line10 i
  · exact line11 i
  · exact line12 i
  · exact line13 i
  · exact line14 i
  · exact line15 i
  · exact line16 i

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



private def cfSpecs0 : Array (Array ℤ) := #[
  #[69984,-53784,-467856,-80400,81000,392112,65000,751680,321600,0,-324000,-707904,-260000,0],
  #[746496,-111024,-4881600,-1526912,572400,2107488,916400,7582464,6107648,0,-2289600,-6653568,-3665600,0],
  #[3359232,2836296,-25724304,-11767824,1467720,-2422800,6579144,44682816,50106432,-665600,-10478880,-36172864,-25419552,0],
  #[7464960,23858496,-92810016,-55595744,659232,-73499136,36472032,194756736,259597184,-9530368,-37504128,-142392320,-115088256,0],
  #[3732480,98643744,-263408112,-199789712,-5670864,-439068672,172647376,672715200,975705664,-64015872,-106919104,-430348800,-371700544,1703936],
  #[-27993600,274752000,-643935744,-621103680,-17742240,-1676901888,664081440,1901209344,2815848192,-277202176,-250548096,-1025537024,-866463360,24772608],
  #[-100590336,595766880,-1428705648,-1716822768,-28665360,-4875005856,2000088432,4496968128,6323559872,-905006592,-493514176,-1938077568,-1331187648,166166528],
  #[-192969216,1114108992,-2886070176,-4069073952,-30481920,-11588617344,4753561856,9042582912,10691299712,-2445138944,-816886272,-2818797568,-607302656,670302208],
  #[-254041920,1898068464,-5154481008,-7990783296,-22821912,-23272355520,9228324408,15563347008,11628630528,-5624128896,-1125060768,-2838420480,3577474080,1747378176],
  #[-246343680,2932836768,-7894556352,-12882023808,-12254544,-39921149952,15334737104,22916713152,279333504,-10609386560,-1279045184,-1178934016,13246583104,2772967424],
  #[-180652032,3966830064,-10188732528,-17257245424,-4666680,-58535513808,22750425288,28759499712,-33477438912,-14783518848,-1195391136,1860391488,26695068768,1273317376],
  #[-100776960,4551028416,-11008211040,-19797616608,-1205280,-73203132096,30554054304,30630523392,-92641975488,-10526122816,-915974784,4344146048,35482146048,-6436417536],
  #[-42363648,4353180192,-9943922448,-20376661888,-190080,-77932552416,36122397056,27583008768,-165500439552,12782441664,-573139840,3981400064,26874360832,-21329127424],
  #[-13063680,3445718400,-7507741824,-19811501696,-13824,-70547214336,35130484736,20921622720,-227596966336,60294335744,-290624896,321570688,-6881219072,-36664414208],
  #[-2799360,2248339680,-4728918672,-18706879440,0,-54234197568,24386243424,13301368896,-254881628544,122527502656,-117831168,-4570885376,-59325780096,-38124401664],
  #[-373248,1204155072,-2472578784,-16893920224,0,-35326252224,5583179328,7037788032,-238429891840,176108949888,-37355520,-7850065152,-110465136384,-12705796096],
  #[-23328,525396456,-1063134720,-14012239696,0,-19412901840,-14360067944,3065673024,-188758544768,197466408192,-8928896,-8159254592,-138913468384,39288236544],
  #[0,184333968,-370137600,-10283957376,0,-8935874784,-27627146544,1081698816,-127286824320,178789127040,-1512960,-6222415488,-135593150016,100542856704]]
private def cfSpecs1 : Array (Array ℤ) := #[
  #[0,50886792,-101855232,-6521920512,0,-3407226240,-30630945320,301653504,-73262060032,132172509312,-161792,-3678121472,-107614774624,146386374784],
  #[0,10665216,-21330432,-3526168256,0,-1058370816,-25401388896,64002048,-35935932288,79404891840,-8192,-1714060800,-70787896320,160248514304],
  #[0,1596672,-3193344,-1611187536,0,-261239040,-16856898696,9703680,-14948616000,37789951232,0,-628769152,-38856581088,142283723904],
  #[0,152064,-304128,-617116736,0,-49320576,-9182924112,935424,-5228672000,13204291072,0,-178691328,-17783895744,105823201024],
  #[0,6912,-13824,-196082688,0,-6690816,-4144532280,43008,-1518190464,2445585984,0,-38081152,-6737397408,67005959424],
  #[0,0,0,-50901504,0,-580608,-1549985664,0,-359244288,-638127104,0,-5737472,-2082713088,36423093504],
  #[0,0,0,-10545856,0,-24192,-477034368,0,-67462912,-815587200,0,-545280,-512767488,17056477568],
  #[0,0,0,-1680384,0,0,-119129856,0,-9666048,-421505344,0,-24576,-96476544,6879744256],
  #[0,0,0,-193536,0,0,-23584512,0,-992256,-149748096,0,0,-12809472,2381665536],
  #[0,0,0,-14336,0,0,-3566336,0,-65024,-39771904,0,0,-970240,702576896],
  #[0,0,0,-512,0,0,-387200,0,-2048,-7990464,0,0,1664,174575488],
  #[0,0,0,0,0,0,-26880,0,0,-1189376,0,0,7680,35907840],
  #[0,0,0,0,0,0,-896,0,0,-124416,0,0,512,5957888],
  #[0,0,0,0,0,0,0,0,0,-8192,0,0,0,766720],
  #[0,0,0,0,0,0,0,0,0,-256,0,0,0,71808],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,4352],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,128]]
def cfSpecs : Array (Array ℤ) := cfSpecs0 ++ cfSpecs1

def cfAt (c : Array ℤ) (i : ℕ) : ℤ := c.getD i 0

def polyAM {R : Type*} [CommRing R] (c : Array ℤ) (A M : R) : R :=
  (cfAt c 0 : R) * A^5 + (cfAt c 1 : R) * A^4 +
  (cfAt c 2 : R) * A^3 * M + (cfAt c 3 : R) * A^3 +
  (cfAt c 4 : R) * A^2 * M^2 + (cfAt c 5 : R) * A^2 * M + (cfAt c 6 : R) * A^2 +
  (cfAt c 7 : R) * A * M^2 + (cfAt c 8 : R) * A * M + (cfAt c 9 : R) * A +
  (cfAt c 10 : R) * M^3 + (cfAt c 11 : R) * M^2 + (cfAt c 12 : R) * M +
  (cfAt c 13 : R)

def coeffs (L M : ℝ) (k : Fin 35) : ℝ := polyAM (cfSpecs.getD k.1 #[]) (2*L) M

private def polyVal (dx dv : ℕ) (p : Table) (x y v w : ℝ) : ℝ :=
  ∑ i : Fin (dx+1), ∑ j : Fin (dv+1), (entry p i j : ℝ) * mon dx i x y * mon dv j v w

private def listOf (n : ℕ) (f : ℕ → α) : List α :=
  let rec go (i : ℕ) : ℕ → List α
    | 0 => []
    | k + 1 => f i :: go (i + 1) k
  go 0 n

private lemma listOf_length (n : ℕ) (f : ℕ → α) : (listOf n f).length = n := by
  unfold listOf
  suffices ∀ i k, (listOf.go f i k).length = k from this 0 n
  intro i k; induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [listOf.go, ih]

private lemma listOf_getElem (n : ℕ) (f : ℕ → α) (m : ℕ) (hm : m < n) :
    (listOf n f)[m]'(by rw [listOf_length]; exact hm) = f m := by
  unfold listOf
  suffices ∀ i k m (hm : m < k), (listOf.go f i k)[m]'(by
      have : (listOf.go f i k).length = k := by
        clear hm m; induction k generalizing i with
        | zero => rfl
        | succ k ih => simp [listOf.go, ih]
      omega) = f (i + m) by
    simpa using this 0 n m hm
  intro i k; induction k generalizing i with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    cases m with
    | zero => simp [listOf.go]
    | succ m =>
      simp only [listOf.go, List.getElem_cons_succ]
      rw [ih (i + 1) m (by omega)]; congr 1; omega

private lemma getElem?_mk_listOf {α : Type*} (n : ℕ) (f : ℕ → α) (m : ℕ) (hm : m < n) :
    (Array.mk (listOf n f))[m]? = some (f m) := by
  rw [Array.getElem?_eq_getElem (by simp [listOf_length, hm])]
  exact congrArg some (listOf_getElem n f m hm)

private def sumOf (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  let rec go (i : ℕ) (acc : ℤ) : ℕ → ℤ
    | 0 => acc
    | k + 1 => go (i + 1) (acc + f i) k
  go 0 0 n

private lemma sumOf_eq (n : ℕ) (f : ℕ → ℤ) : sumOf n f = ∑ i : Fin n, f i.1 := by
  unfold sumOf
  suffices ∀ i acc k, sumOf.go f i acc k = acc + ∑ j : Fin k, f (i + j.1) by
    simpa using this 0 0 n
  intro i acc k; induction k generalizing i acc with
  | zero => simp [sumOf.go]
  | succ k ih =>
    simp only [sumOf.go, ih, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, add_zero]
    have : ∀ j : Fin k, i + 1 + j.1 = i + (j.1 + 1) := fun j => by omega
    simp_rw [this]; ring

private def mulTable (dx1 dv1 dx2 dv2 : ℕ) (p q : Table) : Table :=
  Array.mk <| listOf (dx1 + dx2 + 1) fun i => Array.mk <| listOf (dv1 + dv2 + 1) fun j =>
    sumOf (dx1 + 1) fun i1 =>
      if i1 ≤ i ∧ i - i1 ≤ dx2 then
        sumOf (dv1 + 1) fun j1 =>
          if j1 ≤ j ∧ j - j1 ≤ dv2 then entry p i1 j1 * entry q (i - i1) (j - j1) else 0
      else 0

private lemma entry_mulTable (dx1 dv1 dx2 dv2 : ℕ) (p q : Table)
    (i : Fin (dx1 + dx2 + 1)) (j : Fin (dv1 + dv2 + 1)) :
    entry (mulTable dx1 dv1 dx2 dv2 p q) i j =
    ∑ i1 : Fin (dx1 + 1), if i1.1 ≤ i.1 ∧ i.1 - i1.1 ≤ dx2 then
      ∑ j1 : Fin (dv1 + 1), if j1.1 ≤ j.1 ∧ j.1 - j1.1 ≤ dv2 then
        entry p i1.1 j1.1 * entry q (i.1 - i1.1) (j.1 - j1.1)
      else 0
    else 0 := by
  unfold mulTable entry
  rw [getElem?_mk_listOf _ _ i.1 i.isLt, Option.getD_some,
    getElem?_mk_listOf _ _ j.1 j.isLt, Option.getD_some, sumOf_eq]
  apply Finset.sum_congr rfl; intro i1 _
  split_ifs with h
  · exact sumOf_eq _ _
  · rfl

private lemma mon_mul (d1 d2 i1 i2 : ℕ) (h1 : i1 ≤ d1) (h2 : i2 ≤ d2) (x y : ℝ) :
    mon d1 i1 x y * mon d2 i2 x y = mon (d1 + d2) (i1 + i2) x y := by
  unfold mon
  have hd : d1 + d2 - (i1 + i2) = (d1 - i1) + (d2 - i2) := by omega
  rw [hd, pow_add, pow_add]; ring

private lemma sum_conv' {α : Type*} [AddCommMonoid α] (d1 d2 : ℕ) (f : ℕ → ℕ → α) :
    ∑ i : Fin (d1 + d2 + 1), ∑ i1 : Fin (d1 + 1),
      (if i1.1 ≤ i.1 ∧ i.1 - i1.1 ≤ d2 then f i1.1 (i.1 - i1.1) else 0) =
    ∑ i1 : Fin (d1 + 1), ∑ i2 : Fin (d2 + 1), f i1.1 i2.1 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i1 _
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (i2 : Fin (d2 + 1)) _ => (⟨i1.1 + i2.1, by omega⟩ : Fin (d1 + d2 + 1))) ?_ ?_ ?_ ?_
  · intro i2 _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel_left]; omega
  · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1 - i1.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro i2 _; simp only [Nat.add_sub_cancel_left]

private lemma polyVal_mulTable (dx dv dx1 dv1 dx2 dv2 : ℕ) (p q : Table) (x y v w : ℝ)
    (hdx : dx1 + dx2 = dx := by rfl) (hdv : dv1 + dv2 = dv := by rfl) :
    polyVal dx dv (mulTable dx1 dv1 dx2 dv2 p q) x y v w =
    polyVal dx1 dv1 p x y v w * polyVal dx2 dv2 q x y v w := by
  subst hdx hdv
  unfold polyVal
  simp_rw [entry_mulTable, Int.cast_sum]
  have h1 : ∀ (i : Fin (dx1 + dx2 + 1)) (j : Fin (dv1 + dv2 + 1)),
      (∑ i1 : Fin (dx1 + 1),
        ((if i1.1 ≤ i.1 ∧ i.1 - i1.1 ≤ dx2 then
          ∑ j1 : Fin (dv1 + 1),
            if j1.1 ≤ j.1 ∧ j.1 - j1.1 ≤ dv2 then entry p i1.1 j1.1 * entry q (i.1 - i1.1) (j.1 - j1.1) else 0
        else 0 : ℤ) : ℝ)) * mon (dx1 + dx2) i x y * mon (dv1 + dv2) j v w =
      ∑ i1 : Fin (dx1 + 1),
        if i1.1 ≤ i.1 ∧ i.1 - i1.1 ≤ dx2 then
          ∑ j1 : Fin (dv1 + 1),
            if j1.1 ≤ j.1 ∧ j.1 - j1.1 ≤ dv2 then
              ((entry p i1.1 j1.1 : ℝ) * mon dx1 i1.1 x y * mon dv1 j1.1 v w) *
              ((entry q (i.1 - i1.1) (j.1 - j1.1) : ℝ) * mon dx2 (i.1 - i1.1) x y * mon dv2 (j.1 - j1.1) v w)
            else 0
        else 0 := by
    intro i j
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i1 _
    split_ifs with hi
    · simp_rw [Int.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j1 _
      split_ifs with hj
      · have hmx := mon_mul dx1 dx2 i1.1 (i.1 - i1.1) (by omega) (by omega) x y
        have hmv := mon_mul dv1 dv2 j1.1 (j.1 - j1.1) (by omega) (by omega) v w
        have hx' : i1.1 + (i.1 - i1.1) = i.1 := by omega
        have hv' : j1.1 + (j.1 - j1.1) = j.1 := by omega
        rw [hx'] at hmx; rw [hv'] at hmv
        rw [Int.cast_mul, ← hmx, ← hmv]; ring
      · simp
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 := fun j : Fin (dv1 + dv2 + 1) =>
    sum_conv' dx1 dx2 (fun i1 i2 => ∑ j1 : Fin (dv1 + 1),
      if j1.1 ≤ j.1 ∧ j.1 - j1.1 ≤ dv2 then
        ((entry p i1 j1.1 : ℝ) * mon dx1 i1 x y * mon dv1 j1.1 v w) *
        ((entry q i2 (j.1 - j1.1) : ℝ) * mon dx2 i2 x y * mon dv2 (j.1 - j1.1) v w)
      else 0)
  simp_rw [h2]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i1 _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i2 _
  exact sum_conv' dv1 dv2 (fun j1 j2 =>
    ((entry p i1.1 j1 : ℝ) * mon dx1 i1.1 x y * mon dv1 j1 v w) *
    ((entry q i2.1 j2 : ℝ) * mon dx2 i2.1 x y * mon dv2 j2 v w))

private def tA : Table := #[#[1, 4], #[2, 6], #[2, 2]]
private def tM : Table := #[#[0], #[0], #[1]]
private def tX : Table := #[#[1], #[1]]
private def tV : Table := #[#[1, 1]]
private def tX2 : Table := mulTable 1 0 1 0 tX tX
private def tX4 : Table := mulTable 2 0 2 0 tX2 tX2
private def tV2 : Table := mulTable 0 1 0 1 tV tV
private def tA2 : Table := mulTable 2 1 2 1 tA tA
private def tA3 : Table := mulTable 4 2 2 1 tA2 tA
private def tA4 : Table := mulTable 4 2 4 2 tA2 tA2
private def tM2 : Table := mulTable 2 0 2 0 tM tM
private def tM3 : Table := mulTable 4 0 2 0 tM2 tM
private def tXV : Table := mulTable 2 0 0 1 tX2 tV
private def tXV2 : Table := mulTable 2 1 2 1 tXV tXV
private def tXV3 : Table := mulTable 4 2 2 1 tXV2 tXV
private def tXV4 : Table := mulTable 4 2 4 2 tXV2 tXV2

private def basisTables : List Table := [
  mulTable 8 4 2 1 tA4 tA,
  mulTable 8 4 2 1 tA4 tXV,
  mulTable 6 3 4 2 tA3 (mulTable 2 0 2 2 tM (mulTable 2 0 0 2 tX2 tV2)),
  mulTable 6 3 4 2 tA3 tXV2,
  mulTable 4 2 6 3 tA2 (mulTable 4 0 2 3 tM2 (mulTable 2 0 0 3 tX2 (mulTable 0 2 0 1 tV2 tV))),
  mulTable 4 2 6 3 tA2 (mulTable 2 0 4 3 tM (mulTable 4 0 0 3 tX4 (mulTable 0 2 0 1 tV2 tV))),
  mulTable 4 2 6 3 tA2 tXV3,
  mulTable 2 1 8 4 tA (mulTable 4 0 4 4 tM2 (mulTable 4 0 0 4 tX4 (mulTable 0 2 0 2 tV2 tV2))),
  mulTable 2 1 8 4 tA (mulTable 2 0 6 4 tM (mulTable 6 0 0 4 (mulTable 4 0 2 0 tX4 tX2) (mulTable 0 2 0 2 tV2 tV2))),
  mulTable 2 1 8 4 tA tXV4,
  mulTable 6 0 4 5 tM3 (mulTable 4 0 0 5 tX4 (mulTable 0 4 0 1 (mulTable 0 2 0 2 tV2 tV2) tV)),
  mulTable 4 0 6 5 tM2 (mulTable 6 0 0 5 (mulTable 4 0 2 0 tX4 tX2) (mulTable 0 4 0 1 (mulTable 0 2 0 2 tV2 tV2) tV)),
  mulTable 2 0 8 5 tM (mulTable 8 0 0 5 (mulTable 4 0 4 0 tX4 tX4) (mulTable 0 4 0 1 (mulTable 0 2 0 2 tV2 tV2) tV)),
  mulTable 8 4 2 1 tXV4 tXV
]

private lemma val_tA (x v : ℝ) : polyVal 2 1 tA x (1-x) v (1-v) = 1 + x^2 + v * (3 - 2*x - x^2) := by
  unfold polyVal mon; simp [Fin.sum_univ_succ, tA, entry]; ring
private lemma val_tM (x v : ℝ) : polyVal 2 0 tM x (1-x) v (1-v) = x^2 := by
  unfold polyVal mon; simp [Fin.sum_univ_succ, tM, entry]
private lemma val_tX (x v : ℝ) : polyVal 1 0 tX x (1-x) v (1-v) = 1 := by
  unfold polyVal mon; simp [Fin.sum_univ_succ, tX, entry]
private lemma val_tV (x v : ℝ) : polyVal 0 1 tV x (1-x) v (1-v) = 1 := by
  unfold polyVal mon; simp [Fin.sum_univ_succ, tV, entry]

private lemma val_basis (r : Fin 14) (x v : ℝ) :
    polyVal 10 5 (basisTables.getD r.1 #[]) x (1-x) v (1-v) =
    match r.1 with
    | 0 => (1 + x^2 + v*(3 - 2*x - x^2))^5
    | 1 => (1 + x^2 + v*(3 - 2*x - x^2))^4
    | 2 => (1 + x^2 + v*(3 - 2*x - x^2))^3 * x^2
    | 3 => (1 + x^2 + v*(3 - 2*x - x^2))^3
    | 4 => (1 + x^2 + v*(3 - 2*x - x^2))^2 * (x^2)^2
    | 5 => (1 + x^2 + v*(3 - 2*x - x^2))^2 * x^2
    | 6 => (1 + x^2 + v*(3 - 2*x - x^2))^2
    | 7 => (1 + x^2 + v*(3 - 2*x - x^2)) * (x^2)^2
    | 8 => (1 + x^2 + v*(3 - 2*x - x^2)) * x^2
    | 9 => (1 + x^2 + v*(3 - 2*x - x^2))
    | 10 => (x^2)^3
    | 11 => (x^2)^2
    | 12 => x^2
    | _ => 1 := by
  fin_cases r <;>
    simp only [basisTables, List.getD_cons_zero, List.getD_cons_succ,
      tA4, tA3, tA2, tM3, tM2, tXV4, tXV3, tXV2, tXV, tX4, tX2, tV2,
      polyVal_mulTable, val_tA, val_tM, val_tX, val_tV] <;> ring

private def tableOf (c : Array ℤ) : Table :=
  Array.mk <| listOf 11 fun i => Array.mk <| listOf 6 fun j =>
    sumOf 14 fun r =>
      let cr := cfAt c r
      if cr == 0 then 0 else cr * entry (basisTables.getD r #[]) i j

private lemma value_tableOf (c : Array ℤ) (x v : ℝ) :
    value (tableOf c) x (1-x) v (1-v) = polyAM c (1 + x^2 + v*(3 - 2*x - x^2)) (x^2) := by
  have hent : ∀ (i : Fin 11) (j : Fin 6),
      entry (tableOf c) i j = ∑ r : Fin 14, cfAt c r.1 * entry (basisTables.getD r.1 #[]) i.1 j.1 := by
    intro i j
    unfold tableOf entry
    rw [getElem?_mk_listOf _ _ i.1 i.isLt, Option.getD_some,
      getElem?_mk_listOf _ _ j.1 j.isLt, Option.getD_some, sumOf_eq]
    apply Finset.sum_congr rfl; intro r _
    by_cases h0 : cfAt c r.1 = 0 <;> simp [h0]
  have hsum : value (tableOf c) x (1-x) v (1-v) =
      ∑ r : Fin 14, (cfAt c r.1 : ℝ) * polyVal 10 5 (basisTables.getD r.1 #[]) x (1-x) v (1-v) := by
    unfold value polyVal
    simp_rw [hent, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 6))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hsum]
  simp_rw [val_basis]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, polyAM]
  ring

def tables : List Table := (cfSpecs.toList.reverse).map tableOf

lemma table_values (x v : ℝ) : tables.map (fun p => value p x (1-x) v (1-v)) =
    (List.ofFn (coeffs ((1+x^2 + v*(3-2*x-x^2))/2) (x^2))).reverse := by
  have h2 : 2 * ((1 + x^2 + v * (3 - 2*x - x^2)) / 2) = 1 + x^2 + v * (3 - 2*x - x^2) := by ring
  rw [tables, List.map_map, List.map_reverse]
  congr 1
  apply List.ext_getElem
  · simp [cfSpecs, cfSpecs0, cfSpecs1]
  · intro n hn1 hn2
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, coeffs, h2]
    have hlt : n < cfSpecs.size := by simpa using hn1
    have hget : cfSpecs.getD n #[] = cfSpecs.toList[n]'hn1 := by
      simp [Array.getD, hlt]; rfl
    rw [hget]
    exact value_tableOf _ x v

/- Integer matrices for the parameter rectangles in the subdivision. -/

def mulLin (p : List ℤ) (u v : ℤ) : List ℤ :=
  let rec go (prev : ℤ) : List ℤ → List ℤ
    | [] => [u * prev]
    | h :: t => (u * prev + v * h) :: go h t
  go 0 p

private lemma mulLin_length (p : List ℤ) (u v : ℤ) : (mulLin p u v).length = p.length + 1 := by
  unfold mulLin
  suffices ∀ prev (l : List ℤ), (mulLin.go u v prev l).length = l.length + 1 from this 0 p
  intro prev l; induction l generalizing prev with
  | nil => rfl
  | cons h t ih => simp [mulLin.go, ih]

private def evalLin (d : ℕ) (p : List ℤ) (x y : ℝ) : ℝ :=
  ∑ i : Fin (d + 1), ((p.getD i.1 0 : ℤ) : ℝ) * mon d i.1 x y

private lemma evalLin_go (u v : ℤ) (x y : ℝ) : ∀ (d : ℕ) (prev : ℤ) (l : List ℤ),
    l.length = d + 1 →
    ∑ i : Fin (d + 2), (((mulLin.go u v prev l).getD i.1 0 : ℤ) : ℝ) * mon (d + 1) i.1 x y =
    (u : ℝ) * (prev : ℝ) * y^(d+1) +
    ((u : ℝ) * x + (v : ℝ) * y) * ∑ i : Fin (d + 1), ((l.getD i.1 0 : ℤ) : ℝ) * mon d i.1 x y := by
  intro d; induction d with
  | zero =>
    intro prev l hl
    rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hl
    simp [mulLin.go, Fin.sum_univ_succ, mon]; ring
  | succ d ih =>
    intro prev l hl
    rcases l with _ | ⟨a, t⟩
    · simp at hl
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [Fin.sum_univ_succ]
      simp only [mulLin.go, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ,
        Int.cast_add, Int.cast_mul]
      have htail := ih a t hl
      have hmon : ∀ (i : Fin (d + 2)),
          mon (d + 2) (i.1 + 1) x y = x * mon (d + 1) i.1 x y := by
        intro i; unfold mon; rw [pow_succ]; have : d + 2 - (i.1 + 1) = d + 1 - i.1 := by omega
        rw [this]; ring
      have hmon2 : ∀ (i : Fin (d + 1)),
          mon (d + 1) (i.1 + 1) x y = x * mon d i.1 x y := by
        intro i; unfold mon; rw [pow_succ]; have : d + 1 - (i.1 + 1) = d - i.1 := by omega
        rw [this]; ring
      simp_rw [hmon, ← mul_assoc, mul_comm _ x, mul_assoc, ← Finset.mul_sum]
      rw [htail]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
      simp_rw [hmon2, ← mul_assoc, mul_comm _ x, mul_assoc, ← Finset.mul_sum]
      unfold mon; simp only [pow_zero, one_mul, Nat.sub_zero]
      ring

private lemma evalLin_mulLin (d : ℕ) (p : List ℤ) (hl : p.length = d + 1) (u v : ℤ) (x y : ℝ) :
    evalLin (d + 1) (mulLin p u v) x y = ((u : ℝ) * x + (v : ℝ) * y) * evalLin d p x y := by
  unfold evalLin mulLin
  rw [evalLin_go u v x y d 0 p hl]; simp

def iterMulLin : ℕ → List ℤ → ℤ → ℤ → List ℤ
  | 0, p, _, _ => p
  | n + 1, p, u, v => iterMulLin n (mulLin p u v) u v

private lemma iterMulLin_length (n : ℕ) (p : List ℤ) (u v : ℤ) :
    (iterMulLin n p u v).length = p.length + n := by
  induction n generalizing p with
  | zero => simp [iterMulLin]
  | succ n ih => simp [iterMulLin, ih, mulLin_length]; omega

private lemma evalLin_iterMulLin (n d : ℕ) (p : List ℤ) (hl : p.length = d + 1) (u v : ℤ) (x y : ℝ) :
    evalLin (d + n) (iterMulLin n p u v) x y = ((u : ℝ) * x + (v : ℝ) * y)^n * evalLin d p x y := by
  induction n generalizing d p with
  | zero => simp [iterMulLin]
  | succ n ih =>
    have h1 : d + (n + 1) = (d + 1) + n := by omega
    rw [h1, iterMulLin, ih (d + 1) (mulLin p u v) (by rw [mulLin_length, hl]),
      evalLin_mulLin d p hl u v x y, pow_succ]; ring

def colVec (d j : ℕ) (a b c e : ℤ) : List ℤ :=
  iterMulLin (d - j) (iterMulLin j [1] a b) c e

def transform (d : ℕ) (a b c e : ℤ) : Table :=
  let cols := listOf (d + 1) fun j => colVec d j a b c e
  Array.mk <| listOf (d + 1) fun i => Array.mk <| cols.map fun col => col.getD i 0

private lemma basisMatrix (d : ℕ) (a b c e : ℤ) (j : Fin (d + 1)) (x y : ℝ) :
    mon d j ((a : ℝ)*x + b*y) ((c : ℝ)*x + e*y) =
    ∑ i : Fin (d + 1), (entry (transform d a b c e) i j : ℝ) * mon d i x y := by
  have he : ∀ i : Fin (d + 1), entry (transform d a b c e) i j = (colVec d j.1 a b c e).getD i.1 0 := by
    intro i
    unfold transform entry
    dsimp only
    rw [getElem?_mk_listOf _ _ i.1 i.isLt, Option.getD_some]
    have hj : j.1 < ((listOf (d + 1) fun j => colVec d j a b c e).map fun col => col.getD i.1 0).length := by
      rw [List.length_map, listOf_length]; exact j.isLt
    rw [Array.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
    change ((listOf (d + 1) fun j => colVec d j a b c e).map fun col => col.getD i.1 0)[j.1]'hj = _
    rw [List.getElem_map, listOf_getElem _ _ j.1 j.isLt]
  simp_rw [he]
  change mon d j.1 _ _ = evalLin d (colVec d j.1 a b c e) x y
  unfold colVec
  have hd : j.1 + (d - j.1) = d := by omega
  have hlen1 : (iterMulLin j.1 [1] a b).length = j.1 + 1 := by
    rw [iterMulLin_length]; simp; omega
  have h2 := evalLin_iterMulLin (d - j.1) j.1 (iterMulLin j.1 [1] a b) hlen1 c e x y
  rw [hd] at h2
  rw [h2]
  have h1 := evalLin_iterMulLin j.1 0 [1] rfl a b x y
  simp only [zero_add] at h1
  rw [h1]
  have h0 : evalLin 0 [1] x y = 1 := by simp [evalLin, mon]
  rw [h0]; unfold mon; ring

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

private lemma array_getD_eq {α : Type*} (a : Array α) (i : ℕ) (d : α) :
    a.getD i d = a[i]?.getD d := by
  by_cases h : i < a.size <;> simp [Array.getD, h]

private lemma getD_eq_entry (p : Table) (i j : ℕ) : (p.getD i #[]).getD j 0 = entry p i j := by
  rw [array_getD_eq, array_getD_eq]; rfl

def all11 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9 && f 10

lemma all11_at (f : ℕ → Bool) (h : all11 f = true) (i : Fin 11) : f i = true := by
  simp only [all11,Bool.and_eq_true] at h; fin_cases i <;> tauto

def dot11 (U p : Table) (i j : ℕ) : ℤ :=
  entry U i 0 * entry p 0 j + entry U i 1 * entry p 1 j + entry U i 2 * entry p 2 j +
  entry U i 3 * entry p 3 j + entry U i 4 * entry p 4 j + entry U i 5 * entry p 5 j +
  entry U i 6 * entry p 6 j + entry U i 7 * entry p 7 j + entry U i 8 * entry p 8 j +
  entry U i 9 * entry p 9 j + entry U i 10 * entry p 10 j

def projected (U V p : Table) (i j : ℕ) : ℤ :=
  entry V j 0 * dot11 U p i 0 + entry V j 1 * dot11 U p i 1 + entry V j 2 * dot11 U p i 2 +
  entry V j 3 * dot11 U p i 3 + entry V j 4 * dot11 U p i 4 + entry V j 5 * dot11 U p i 5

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
  checkRow6Val v0 d0 d1 d2 d3 d4 d5 sg && checkRow6Val v1 d0 d1 d2 d3 d4 d5 sg &&
  checkRow6Val v2 d0 d1 d2 d3 d4 d5 sg && checkRow6Val v3 d0 d1 d2 d3 d4 d5 sg &&
  checkRow6Val v4 d0 d1 d2 d3 d4 d5 sg && checkRow6Val v5 d0 d1 d2 d3 d4 d5 sg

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
  unfold checkRow6 at h; simp only [Bool.and_eq_true] at h
  fin_cases j <;> tauto

private def markCond (U V p : Table) (i j : ℕ) : Mark → Bool
  | .up => decide (0 ≤ projected U V p i j)
  | .down => decide (projected U V p i j ≤ 0)
  | .both => true

private lemma hasMark_spec (U V p : Table) (sg : Mark) (h : hasMark U V p sg = true)
    (i : Fin 11) (j : Fin 6) : markCond U V p i j sg = true := by
  unfold hasMark at h; dsimp only at h
  have hr := all11_at _ h i
  unfold hasMarkRow at hr; dsimp only at hr
  have H := checkRow6_spec V _ _ _ _ _ _ sg hr j
  rw [rowDot11F_eq, rowDot11F_eq, rowDot11F_eq, rowDot11F_eq, rowDot11F_eq, rowDot11F_eq] at H
  unfold checkRow6Val at H; dsimp only at H
  cases sg
  · simp only [getD_eq_entry, decide_eq_true_eq] at H; exact decide_eq_true H
  · simp only [getD_eq_entry, decide_eq_true_eq] at H; exact decide_eq_true H
  · rfl

lemma signFast (n k m l : ℤ) (U V p : Table) (s : Mark)
    (hU : U = transform 10 (k+1) k (n-k-1) (n-k))
    (hV : V = transform 5 (l+1) l (m-l-1) (m-l))
    (h : hasMark U V p s = true) :
    Pol n k m l p s := by
  intro x y v w hx hy hv hw
  have e1 : value p (rectX k x y) (rectY n k x y) (rectX l v w) (rectY m l v w) =
      value (tx U p) x y (rectX l v w) (rectY m l v w) :=
    tx_spec _ _ _ _ _ _ _ _ (fun j => hU ▸ basisMatrix 10 _ _ _ _ j x y)
  have e2 : value (tx U p) x y (rectX l v w) (rectY m l v w) = value (ty V (tx U p)) x y v w :=
    ty_spec _ _ _ _ _ _ _ _ (fun j => hV ▸ basisMatrix 5 _ _ _ _ j v w)
  rw [e1, e2]
  cases s with
  | up =>
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    have Hp : 0 ≤ projected U V p i j := of_decide_eq_true (hasMark_spec U V p .up h i j)
    rw [projected_eq]; have T : (0:ℝ) ≤ projected U V p i j := by exact_mod_cast Hp
    unfold mon; positivity
  | down =>
    apply Finset.sum_nonpos; intro i _; apply Finset.sum_nonpos; intro j _
    have Hp : projected U V p i j ≤ 0 := of_decide_eq_true (hasMark_spec U V p .down h i j)
    rw [projected_eq]; apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity); exact_mod_cast Hp
  | both => trivial

/- Signs certified in bounded chunks and inherited by descendants. -/

inductive BTree
  | l (u d : ℕ)
  | x (u d : ℕ) (L R : BTree)
  | y (u d : ℕ) (L R : BTree)

def applyMask (u d : ℕ) : ℕ → List Mark → List Mark
  | _, [] => []
  | i, m :: ms =>
    (if u.testBit i then .up else if d.testBit i then .down else m) :: applyMask u d (i + 1) ms

def checkUpdatesAux (U V : Table) (u d : ℕ) : ℕ → List Table → Bool
  | _, [] => true
  | i, p :: ps =>
    (if u.testBit i then hasMark U V p .up
     else if d.testBit i then hasMark U V p .down
     else true) && checkUpdatesAux U V u d (i + 1) ps

def checkUpdatesUV (U V : Table) (u d : ℕ) : Bool :=
  if u == 0 && d == 0 then true
  else checkUpdatesAux U V u d 0 tables

def checkTreeUV (n k m l : ℤ) (U V : Table) (ms : List Mark) : BTree → Bool
  | .l u d => checkUpdatesUV U V u d && decide ((bounds (applyMask u d 0 ms)).1 ≤ 4)
  | .x u d L R =>
    let ms' := applyMask u d 0 ms
    checkUpdatesUV U V u d &&
    checkTreeUV (2*n) (2*k) m l (transform 10 (2*k+1) (2*k) (2*n-2*k-1) (2*n-2*k)) V ms' L &&
    checkTreeUV (2*n) (2*k+1) m l (transform 10 (2*k+2) (2*k+1) (2*n-2*k-2) (2*n-2*k-1)) V ms' R
  | .y u d L R =>
    let ms' := applyMask u d 0 ms
    checkUpdatesUV U V u d &&
    checkTreeUV n k (2*m) (2*l) U (transform 5 (2*l+1) (2*l) (2*m-2*l-1) (2*m-2*l)) ms' L &&
    checkTreeUV n k (2*m) (2*l+1) U (transform 5 (2*l+2) (2*l+1) (2*m-2*l-2) (2*m-2*l-1)) ms' R

def checkTree (n k m l : ℤ) (ms : List Mark) (t : BTree) : Bool :=
  checkTreeUV n k m l (transform 10 (k+1) k (n-k-1) (n-k)) (transform 5 (l+1) l (m-l-1) (m-l)) ms t

def checkUpdates (n k m l : ℤ) (u d : ℕ) : Bool :=
  checkUpdatesUV (transform 10 (k+1) k (n-k-1) (n-k)) (transform 5 (l+1) l (m-l-1) (m-l)) u d

private def PolBox (n k m l : ℤ) (ms : List Mark) : Prop :=
  List.Forall₂ (fun s p => Pol n k m l p s) ms tables

private lemma applyMask_zero (ms : List Mark) (i : ℕ) : applyMask 0 0 i ms = ms := by
  induction ms generalizing i with
  | nil => rfl
  | cons m ms ih => simp [applyMask, ih]

private lemma checkUpdatesUV_sound (n k m l : ℤ) (U V : Table)
    (hU : U = transform 10 (k+1) k (n-k-1) (n-k))
    (hV : V = transform 5 (l+1) l (m-l-1) (m-l))
    (u d : ℕ) (ms : List Mark)
    (h : PolBox n k m l ms) (hc : checkUpdatesUV U V u d = true) :
    PolBox n k m l (applyMask u d 0 ms) := by
  unfold checkUpdatesUV at hc
  by_cases h0 : u = 0 ∧ d = 0
  · rcases h0 with ⟨rfl, rfl⟩; rw [applyMask_zero]; exact h
  · have hcond : (u == 0 && d == 0) = false := by
      cases hu : (u == 0) <;> cases hd : (d == 0) <;> simp_all
    rw [hcond] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
    unfold PolBox at h ⊢
    generalize hts : tables = ts at h hc ⊢
    clear hts
    suffices ∀ (i : ℕ) (ms : List Mark) (ts : List Table),
        List.Forall₂ (fun s p => Pol n k m l p s) ms ts →
        checkUpdatesAux U V u d i ts = true →
        List.Forall₂ (fun s p => Pol n k m l p s) (applyMask u d i ms) ts from this 0 ms ts h hc
    intro i ms ts h1 h2
    induction h1 generalizing i with
    | nil => exact .nil
    | cons hp _ ih =>
      simp only [checkUpdatesAux, Bool.and_eq_true] at h2
      refine .cons ?_ (ih (i + 1) h2.2)
      split_ifs with hu hd
      · rw [if_pos hu] at h2; exact signFast n k m l U V _ .up hU hV h2.1
      · rw [if_neg hu, if_pos hd] at h2; exact signFast n k m l U V _ .down hU hV h2.1
      · exact hp

private lemma carryBox {n k m l : ℤ} {ms : List Mark} (h : PolBox n k m l ms) (r a t b : ℤ)
    (h₀ : 0 ≤ a ∧ a < r ∧ 0 ≤ b ∧ b < t := by decide) : PolBox (n*r) (k*r+a) (m*t) (l*t+b) ms :=
  h.imp fun _ _ hp => carry hp r a t b h₀

private lemma carry_xL {n k m l : ℤ} {ms : List Mark} (h : PolBox n k m l ms) : PolBox (2*n) (2*k) m l ms := by
  have := carryBox h 2 0 1 0; rwa [mul_comm n 2, mul_comm k 2, add_zero, mul_one, mul_one, add_zero] at this

private lemma carry_xR {n k m l : ℤ} {ms : List Mark} (h : PolBox n k m l ms) : PolBox (2*n) (2*k+1) m l ms := by
  have := carryBox h 2 1 1 0; rwa [mul_comm n 2, mul_comm k 2, mul_one, mul_one, add_zero] at this

private lemma carry_yL {n k m l : ℤ} {ms : List Mark} (h : PolBox n k m l ms) : PolBox n k (2*m) (2*l) ms := by
  have := carryBox h 1 0 2 0; rwa [mul_one, mul_one, add_zero, mul_comm m 2, mul_comm l 2, add_zero] at this

private lemma carry_yR {n k m l : ℤ} {ms : List Mark} (h : PolBox n k m l ms) : PolBox n k (2*m) (2*l+1) ms := by
  have := carryBox h 1 0 2 1; rwa [mul_one, mul_one, add_zero, mul_comm m 2, mul_comm l 2] at this

private lemma checkTreeUV_sound (t : BTree) (n k m l : ℤ) (U V : Table)
    (hU : U = transform 10 (k+1) k (n-k-1) (n-k))
    (hV : V = transform 5 (l+1) l (m-l-1) (m-l))
    (ms : List Mark) (h : PolBox n k m l ms) (hc : checkTreeUV n k m l U V ms t = true) : BoxGood n k m l := by
  induction t generalizing n k m l U V ms with
  | l u d =>
    simp only [checkTreeUV, Bool.and_eq_true] at hc
    exact from_marks (checkUpdatesUV_sound n k m l U V hU hV u d ms h hc.1) (of_decide_eq_true hc.2)
  | x u d L R ihL ihR =>
    simp only [checkTreeUV, Bool.and_eq_true] at hc
    have h' := checkUpdatesUV_sound n k m l U V hU hV u d ms h hc.1.1
    have hR1 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    have hR2 : 2 * n - 2 * k - 2 = 2 * n - (2 * k + 1) - 1 := by omega
    have hR3 : 2 * n - 2 * k - 1 = 2 * n - (2 * k + 1) := by omega
    exact box_x n k m l
      (ihL (2*n) (2*k) m l _ V rfl hV _ (carry_xL h') hc.1.2)
      (ihR (2*n) (2*k+1) m l _ V (by rw [hR1, hR2, hR3]) hV _ (carry_xR h') hc.2)
  | y u d L R ihL ihR =>
    simp only [checkTreeUV, Bool.and_eq_true] at hc
    have h' := checkUpdatesUV_sound n k m l U V hU hV u d ms h hc.1.1
    have hR1 : 2 * l + 2 = (2 * l + 1) + 1 := by omega
    have hR2 : 2 * m - 2 * l - 2 = 2 * m - (2 * l + 1) - 1 := by omega
    have hR3 : 2 * m - 2 * l - 1 = 2 * m - (2 * l + 1) := by omega
    exact box_y n k m l
      (ihL n k (2*m) (2*l) U _ hU rfl _ (carry_yL h') hc.1.2)
      (ihR n k (2*m) (2*l+1) U _ hU (by rw [hR1, hR2, hR3]) _ (carry_yR h') hc.2)

private lemma polBox_cast {n n' k k' m m' l l' : ℤ} {ms : List Mark} (h : PolBox n k m l ms)
    (hn : n = n' := by rfl) (hk : k = k' := by rfl) (hm : m = m' := by rfl) (hl : l = l' := by rfl) :
    PolBox n' k' m' l' ms := hn ▸ hk ▸ hm ▸ hl ▸ h

private lemma checkUpdates_sound (n k m l : ℤ) (u d : ℕ) (ms : List Mark)
    (h : PolBox n k m l ms) (hc : checkUpdates n k m l u d = true) :
    PolBox n k m l (applyMask u d 0 ms) :=
  checkUpdatesUV_sound n k m l _ _ rfl rfl u d ms h hc

private lemma checkTree_sound (t : BTree) (n k m l : ℤ) (ms : List Mark)
    (h : PolBox n k m l ms) (hc : checkTree n k m l ms t = true) : BoxGood n k m l :=
  checkTreeUV_sound t n k m l _ _ rfl rfl ms h hc

private def ms0 : List Mark := List.replicate 35 .both
private def ms107 : List Mark := applyMask 0x600000fff 0xe000000 0 ms0
private def ms98 : List Mark := applyMask 0x180000000 0 0 ms107
private def ms97 : List Mark := applyMask 0x40000000 0x10000000 0 ms98
private def ms60 : List Mark := applyMask 0x20780000 0 0 ms97
private def ms95 : List Mark := applyMask 0x3000 0x1000000 0 ms97

private lemma ms107_eq : applyMask 0x600000fff 0xe000000 0 ms0 = ms107 := rfl
private lemma ms98_eq : applyMask 0x180000000 0 0 ms107 = ms98 := rfl
private lemma ms97_eq : applyMask 0x40000000 0x10000000 0 ms98 = ms97 := rfl
private lemma ms60_eq : applyMask 0x20780000 0 0 ms97 = ms60 := rfl
private lemma ms95_eq : applyMask 0x3000 0x1000000 0 ms97 = ms95 := rfl

private def t1 : BTree := (.x 0xff000 0x1000000 (.l 0x60300000 0) (.x 0 0x10800000 (.l 0x40300000 0) (.l 0 0x20400000)))
private def t3 : BTree := (.x 0x7f000 0x1000000 (.l 0x20780000 0) (.x 0 0x800000 (.l 0x180000 0) (.l 0 0x400000)))
private def t32 : BTree := (.y 0x800000 0 (.y 0x3000 0x1000000 (.y 0x44000 0 (.l 0x38000 0) (.x 0 0 (.y 0 0 (.l 0x28000 0) (.x 0 0 (.y 0 0 (.l 0x20000 0) (.x 0 0 (.l 0 0x10000) (.l 0x20000 0))) (.l 0x28000 0))) (.l 0x38000 0))) (.y 0 0 (.x 0x40000 0 (.y 0 0 (.x 0x4000 0 (.l 0 0x10000) (.y 0 0 (.l 0x20000 0) (.x 0 0 (.l 0 0x10000) (.l 0x20000 0)))) (.x 0 0x10000 (.l 0 0x28000) (.l 0x4000 0))) (.y 0x4000 0 (.l 0x28000 0) (.x 0 0 (.y 0 0 (.l 0x20000 0) (.x 0 0 (.l 0 0x10000) (.l 0x20000 0))) (.l 0x28000 0)))) (.x 0 0 (.l 0 0x38000) (.y 0x40000 0 (.x 0x4000 0 (.l 0 0x10000) (.y 0 0 (.l 0x20000 0) (.x 0 0 (.l 0 0x10000) (.l 0x20000 0)))) (.x 0 0x10000 (.l 0 0x28000) (.l 0x4000 0)))))) (.y 0 0x38000 (.x 0x1000 0 (.l 0 0x4000) (.y 0 0x1000000 (.l 0x2000 0) (.l 0 0x4000))) (.y 0 0x44000 (.l 0x1000 0) (.l 0 0x2000))))
private def t59 : BTree := (.y 0x1000 0x1000000 (.x 0x46000 0 (.y 0x800000 0 (.l 0x38000 0) (.y 0 0 (.l 0x38000 0) (.y 0 0 (.l 0x28000 0) (.x 0 0 (.y 0 0 (.l 0x20000 0) (.x 0 0 (.l 0 0x10000) (.l 0x20000 0))) (.l 0x28000 0))))) (.l 0x38000 0)) (.y 0 0 (.x 0x2000 0 (.y 0x800000 0 (.y 0x40000 0 (.x 0x4000 0 (.l 0 0x10000) (.y 0 0 (.l 0x20000 0) (.x 0 0 (.l 0 0x10000) (.y 0 0 (.l 0x28000 0) (.l 0 0x10000))))) (.x 0 0x10000 (.l 0 0x28000) (.l 0x4000 0))) (.l 0 0x38000)) (.x 0x44000 0 (.y 0x800000 0 (.y 0 0 (.l 0x28000 0) (.y 0 0 (.l 0x8000 0) (.l 0 0x10000))) (.l 0 0x10000)) (.y 0 0 (.l 0x28000 0) (.x 0 0 (.l 0x800000 0x10000) (.y 0 0 (.l 0x8000 0) (.l 0 0x30000)))))) (.x 0 0x38000 (.x 0x800000 0 (.l 0 0x44000) (.y 0 0 (.l 0x2000 0) (.l 0 0x44000))) (.l 0x2000 0))))
private def t83 : BTree := (.y 0x20000000 0 (.l 0x1fc000 0x800000) (.x 0 0 (.y 0x380000 0 (.y 0x44000 0x800000 (.l 0x38000 0) (.y 0x400000 0 (.l 0x8000 0) (.x 0 0 (.y 0 0 (.l 0x8000 0) (.l 0 0x30000)) (.l 0x8000 0)))) (.y 0x400000 0x20000 (.y 0x4000 0 (.x 0x40000 0x800000 (.l 0 0x10000) (.y 0 0 (.l 0x8000 0) (.l 0 0x10000))) (.l 0 0x10000)) (.l 0 0x58000))) (.x 0x4000 0x800000 (.y 0x380000 0 (.l 0x58000 0) (.y 0 0 (.y 0 0 (.l 0x48000 0) (.l 0 0x30000)) (.l 0 0x70000))) (.y 0 0x400000 (.l 0x1f8000 0) (.y 0 0 (.x 0x108000 0 (.y 0x280000 0 (.y 0 0 (.l 0x50000 0) (.l 0 0x20000)) (.l 0 0x20000)) (.y 0 0 (.l 0x90000 0) (.l 0 0x60000))) (.x 0 0x70000 (.l 0x300000 0) (.x 0 0 (.l 0x100000 0) (.l 0x8000 0x200000))))))))
private def t94 : BTree := (.y 0xc000 0xe00000 (.l 0x30000 0) (.x 0 0 (.y 0 0 (.l 0x30000 0) (.y 0 0 (.y 0 0 (.x 0x10000 0 (.x 0 0 (.x 0x20000000 0 (.l 0x180000 0) (.y 0 0 (.l 0xa0000 0) (.x 0 0 (.y 0 0 (.l 0x80000 0) (.l 0 0x60000)) (.l 0 0x140000)))) (.l 0 0x100000)) (.l 0 0x20180000)) (.l 0 0x60000)) (.l 0 0xe0000))) (.l 0 0x20180000)))
private def t106 : BTree := (.x 0xf000 0x31e00000 (.y 0x10000 0 (.x 0x20000 0 (.x 0x100040000 0 (.x 0 0 (.l 0x80080000 0) (.l 0 0x100000)) (.l 0 0x100000)) (.x 0 0x40100000 (.l 0x100000000 0) (.l 0 0x80000))) (.l 0x180000000 0x100000)) (.x 0 0x401c0000 (.y 0 0 (.l 0x10000 0) (.l 0x100000000 0)) (.l 0 0x80020000)))

private lemma okA :
    (checkUpdates 1 0 1 0 0x600000fff 0xe000000 &&
     checkUpdates 2 0 1 0 0x180000000 0 &&
     checkUpdates 2 0 2 1 0x40000000 0x10000000 &&
     checkUpdates 4 0 4 3 0x20780000 0 &&
     checkUpdates 4 1 4 3 0x3000 0x1000000 &&
     checkTree 2 0 2 0 ms98 t1 &&
     checkTree 2 0 4 2 ms97 t3 &&
     checkTree 2 1 1 0 ms107 t106) = true := by decide +kernel

private lemma okB : (checkTree 8 0 4 3 ms60 t32 && checkTree 8 3 4 3 ms95 t94) = true := by decide +kernel
private lemma okC : checkTree 8 1 4 3 ms60 t59 = true := by decide +kernel
private lemma okD : checkTree 8 2 4 3 ms95 t83 = true := by decide +kernel

lemma good_tables : Good tables := by
  have hlen : tables.length = 35 := by simp [tables, cfSpecs, cfSpecs0, cfSpecs1]
  have h0 : PolBox 1 0 1 0 ms0 := by
    unfold PolBox ms0
    rw [← hlen]
    induction tables with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (fun _ _ _ _ _ _ _ _ => trivial) ih
  have hA := okA; simp only [Bool.and_eq_true] at hA
  have hB := okB; simp only [Bool.and_eq_true] at hB
  have h107 : PolBox 1 0 1 0 ms107 := ms107_eq ▸ checkUpdates_sound 1 0 1 0 _ _ ms0 h0 hA.1.1.1.1.1.1.1
  have h98 : PolBox 2 0 1 0 ms98 := ms98_eq ▸ checkUpdates_sound 2 0 1 0 _ _ ms107 (polBox_cast (carry_xL h107)) hA.1.1.1.1.1.1.2
  have h97 : PolBox 2 0 2 1 ms97 := ms97_eq ▸ checkUpdates_sound 2 0 2 1 _ _ ms98 (polBox_cast (carry_yR h98)) hA.1.1.1.1.1.2
  have h96 : PolBox 2 0 4 3 ms97 := polBox_cast (carry_yR h97)
  have h60 : PolBox 4 0 4 3 ms60 := ms60_eq ▸ checkUpdates_sound 4 0 4 3 _ _ ms97 (polBox_cast (carry_xL h96)) hA.1.1.1.1.2
  have h95 : PolBox 4 1 4 3 ms95 := ms95_eq ▸ checkUpdates_sound 4 1 4 3 _ _ ms97 (polBox_cast (carry_xR h96)) hA.1.1.1.2
  exact box_root <| box_x 1 0 1 0
    (box_y 2 0 1 0
      (checkTree_sound t1 2 0 2 0 ms98 (polBox_cast (carry_yL h98)) hA.1.1.2)
      (box_y 2 0 2 1
        (checkTree_sound t3 2 0 4 2 ms97 (polBox_cast (carry_yL h97)) hA.1.2)
        (box_x 2 0 4 3
          (box_x 4 0 4 3
            (checkTree_sound t32 8 0 4 3 ms60 (polBox_cast (carry_xL h60)) hB.1)
            (checkTree_sound t59 8 1 4 3 ms60 (polBox_cast (carry_xR h60)) okC))
          (box_x 4 1 4 3
            (checkTree_sound t83 8 2 4 3 ms95 (polBox_cast (carry_xL h95)) okD)
            (checkTree_sound t94 8 3 4 3 ms95 (polBox_cast (carry_xR h95)) hB.2)))))
    (checkTree_sound t106 2 1 1 0 ms107 (polBox_cast (carry_xR h107)) hA.2)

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

lemma leading_cf (L M : ℝ) : coeffs L M 34 ≠ 0 := by unfold coeffs cfSpecs cfSpecs0 cfSpecs1 polyAM cfAt; norm_num [Array.getD]

lemma elim_ne_zero (L M : ℝ) : eliminant L M ≠ 0 := by
  have hd := pack_degree _ (leading_cf L M)
  intro hz; change pack _ = 0 at hz; rw [hz] at hd; simp at hd

private def evalCol {R : Type*} [CommRing R] (r : ℕ) (t : R) : R :=
  ∑ k : Fin 35, ((cfAt (cfSpecs.getD k.1 #[]) r : ℤ) : R) * t ^ (k : ℕ)

private def bTerm {R : Type*} [CommRing R] (r : ℕ) (u : R) : R :=
  match r with
  | 0 => b50 u | 1 => 2 * b40 u | 2 => 4 * b31 u | 3 => 4 * b30 u
  | 4 => 8 * b22 u | 5 => 8 * b21 u | 6 => 8 * b20 u | 7 => 16 * b12 u
  | 8 => 16 * b11 u | 9 => 16 * b10 u | 10 => 32 * b03 u | 11 => 32 * b02 u
  | 12 => 32 * b01 u | _ => 32 * b00 u

private lemma map_evalCol {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (r : ℕ) (t : R) :
    h (evalCol r t) = evalCol r (h t) := by
  simp [evalCol]

private lemma map_bTerm {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (r : ℕ) (u : R) :
    h (bTerm r u) = bTerm r (h u) := by
  match r with
  | 0 => simp [bTerm, b50, map_ofNat]
  | 1 => simp [bTerm, b40, map_ofNat]
  | 2 => simp [bTerm, b31, map_ofNat]
  | 3 => simp [bTerm, b30, map_ofNat]
  | 4 => simp [bTerm, b22, map_ofNat]
  | 5 => simp [bTerm, b21, map_ofNat]
  | 6 => simp [bTerm, b20, map_ofNat]
  | 7 => simp [bTerm, b12, map_ofNat]
  | 8 => simp [bTerm, b11, map_ofNat]
  | 9 => simp [bTerm, b10, map_ofNat]
  | 10 => simp [bTerm, b03, map_ofNat]
  | 11 => simp [bTerm, b02, map_ofNat]
  | 12 => simp [bTerm, b01, map_ofNat]
  | n + 13 => simp [bTerm, b00, map_ofNat]

private lemma evalCol_eq_bTerm_int :
    ∀ r : Fin 14, ∀ i : Fin 35, evalCol r.1 (i : ℤ) = bTerm r.1 ((i : ℤ) + 1) := by
  decide +kernel

private lemma evalCol_eq_bTerm (r : Fin 14) (t : ℝ) : evalCol r.1 t = bTerm r.1 (t + 1) := by
  let P : Polynomial ℝ := evalCol r.1 Polynomial.X - bTerm r.1 (Polynomial.X + 1)
  have hdeg1 : (evalCol r.1 (Polynomial.X : Polynomial ℝ)).natDegree ≤ 34 := by
    unfold evalCol
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    have hc : (((cfAt (cfSpecs.getD k.1 #[]) r.1 : ℤ) : Polynomial ℝ)).natDegree ≤ 0 := by
      have : ((cfAt (cfSpecs.getD k.1 #[]) r.1 : ℤ) : Polynomial ℝ) =
          Polynomial.C ((cfAt (cfSpecs.getD k.1 #[]) r.1 : ℤ) : ℝ) := by simp
      rw [this, Polynomial.natDegree_C]
    exact Polynomial.natDegree_mul_le.trans (by simp; omega)
  have hdeg2 : (bTerm r.1 ((Polynomial.X : Polynomial ℝ) + 1)).natDegree ≤ 34 := by
    have hcomp : bTerm r.1 ((Polynomial.X : Polynomial ℝ) + 1) = (bTerm r.1 Polynomial.X).comp (Polynomial.X + 1) := by
      have hm := map_bTerm (Polynomial.compRingHom ((Polynomial.X : Polynomial ℝ) + 1)) r.1 Polynomial.X
      simpa using hm.symm
    rw [hcomp]
    have h1 : ((Polynomial.X : Polynomial ℝ) + 1).natDegree ≤ 1 := by compute_degree
    have h2 : (bTerm r.1 (Polynomial.X : Polynomial ℝ)).natDegree ≤ 34 := by
      fin_cases r
      · show (b50 (X : ℝ[X])).natDegree ≤ 34; unfold b50; compute_degree!
      · show (2 * b40 (X : ℝ[X])).natDegree ≤ 34; unfold b40; compute_degree!
      · show (4 * b31 (X : ℝ[X])).natDegree ≤ 34; unfold b31; compute_degree!
      · show (4 * b30 (X : ℝ[X])).natDegree ≤ 34; unfold b30; compute_degree!
      · show (8 * b22 (X : ℝ[X])).natDegree ≤ 34; unfold b22; compute_degree!
      · show (8 * b21 (X : ℝ[X])).natDegree ≤ 34; unfold b21; compute_degree!
      · show (8 * b20 (X : ℝ[X])).natDegree ≤ 34; unfold b20; compute_degree!
      · show (16 * b12 (X : ℝ[X])).natDegree ≤ 34; unfold b12; compute_degree!
      · show (16 * b11 (X : ℝ[X])).natDegree ≤ 34; unfold b11; compute_degree!
      · show (16 * b10 (X : ℝ[X])).natDegree ≤ 34; unfold b10; compute_degree!
      · show (32 * b03 (X : ℝ[X])).natDegree ≤ 34; unfold b03; compute_degree!
      · show (32 * b02 (X : ℝ[X])).natDegree ≤ 34; unfold b02; compute_degree!
      · show (32 * b01 (X : ℝ[X])).natDegree ≤ 34; unfold b01; compute_degree!
      · show (32 * b00 (X : ℝ[X])).natDegree ≤ 34; unfold b00; compute_degree!
    exact Polynomial.natDegree_comp_le.trans (by nlinarith)
  have hdeg : P.natDegree < Fintype.card (Fin 35) := by
    have : P.natDegree ≤ 34 := (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
    simpa using Nat.lt_succ_of_le this
  have hzero : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (fun (i j : Fin 35) (h : (i : ℝ) = (j : ℝ)) => Fin.ext (by exact_mod_cast h)) (fun i => ?_) hdeg
    change (Polynomial.evalRingHom (i : ℝ)) P = 0
    simp only [P, map_sub, map_evalCol, map_bTerm, map_add, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have hi := congrArg (Int.castRingHom ℝ) (evalCol_eq_bTerm_int r i)
    rw [map_evalCol, map_bTerm] at hi
    simpa using sub_eq_zero.mpr hi
  have ht := congrArg (Polynomial.evalRingHom t) hzero
  simp only [P, map_sub, map_evalCol, map_bTerm, map_add, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero] at ht
  exact sub_eq_zero.mp ht

lemma eliminant_eval (L M t : ℝ) : (eliminant L M).eval t = 32*elim (t+1) L M := by
  rw [eliminant, pack_eval]
  simp only [coeffs, polyAM, add_mul, Finset.sum_add_distrib]
  have hf : ∀ (g : Fin 35 → ℝ) (c : ℝ), (∑ k : Fin 35, g k * (c * t^(k:ℕ))) = (∑ k : Fin 35, g k * t^(k:ℕ)) * c := by
    intro g c; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  have hf2 : ∀ (g : Fin 35 → ℝ) (c1 c2 : ℝ), (∑ k : Fin 35, g k * (c1 * (c2 * t^(k:ℕ)))) = (∑ k : Fin 35, g k * t^(k:ℕ)) * c1 * c2 := by
    intro g c1 c2; rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  have hf3 : ∀ (g : Fin 35 → ℝ) (c1 c2 c3 : ℝ), (∑ k : Fin 35, g k * (c1 * (c2 * (c3 * t^(k:ℕ))))) = (∑ k : Fin 35, g k * t^(k:ℕ)) * c1 * c2 * c3 := by
    intro g c1 c2 c3; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  simp only [mul_assoc, hf, hf2, hf3]
  have h0 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 0 : ℝ) * t^(k:ℕ) = b50 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨0, by decide⟩ t
  have h1 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 1 : ℝ) * t^(k:ℕ) = 2 * b40 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨1, by decide⟩ t
  have h2 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 2 : ℝ) * t^(k:ℕ) = 4 * b31 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨2, by decide⟩ t
  have h3 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 3 : ℝ) * t^(k:ℕ) = 4 * b30 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨3, by decide⟩ t
  have h4 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 4 : ℝ) * t^(k:ℕ) = 8 * b22 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨4, by decide⟩ t
  have h5 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 5 : ℝ) * t^(k:ℕ) = 8 * b21 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨5, by decide⟩ t
  have h6 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 6 : ℝ) * t^(k:ℕ) = 8 * b20 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨6, by decide⟩ t
  have h7 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 7 : ℝ) * t^(k:ℕ) = 16 * b12 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨7, by decide⟩ t
  have h8 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 8 : ℝ) * t^(k:ℕ) = 16 * b11 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨8, by decide⟩ t
  have h9 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 9 : ℝ) * t^(k:ℕ) = 16 * b10 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨9, by decide⟩ t
  have h10 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 10 : ℝ) * t^(k:ℕ) = 32 * b03 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨10, by decide⟩ t
  have h11 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 11 : ℝ) * t^(k:ℕ) = 32 * b02 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨11, by decide⟩ t
  have h12 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 12 : ℝ) * t^(k:ℕ) = 32 * b01 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨12, by decide⟩ t
  have h13 : ∑ k : Fin 35, (cfAt (cfSpecs.getD k.1 #[]) 13 : ℝ) * t^(k:ℕ) = 32 * b00 (t+1) := by simpa [evalCol, bTerm] using evalCol_eq_bTerm ⟨13, by decide⟩ t
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  unfold elim; ring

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

theorem OMA.solution :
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
