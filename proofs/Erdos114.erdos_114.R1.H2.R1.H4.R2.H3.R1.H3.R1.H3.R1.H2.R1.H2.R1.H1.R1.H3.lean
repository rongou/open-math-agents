import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

noncomputable section
open Polynomial Complex Finset Metric Set
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (z : ℂ) : Prop := p.derivative.eval z = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {z | IsCriticalPoint p z}
theorem root_radius_of_coefficient_sum (P : ℂ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (B : ℕ → ℝ) (hb : ∀ i<d, ‖P.coeff i‖ ≤ B i) (r : ℝ) (hr : 0<r)
    (hdom : (∑ i∈range d, B i*r^i)<‖P.coeff d‖*r^d)
    (z : ℂ) (hz : P.eval z=0) : ‖z‖<r := by
  by_contra! hout
  let t := ‖z‖/r
  have ht : 1 ≤ t := (one_le_div hr).mpr hout
  have hrt : r*t=‖z‖ := by dsimp [t]; field_simp
  have hsum := Polynomial.eval_eq_sum_range' (p:=P) (hdeg.trans_lt (Nat.lt_succ_self d)) z
  rw [hz,sum_range_succ] at hsum
  have htop : P.coeff d*z^d= -(∑ i∈range d, P.coeff i*z^i) := by
    linear_combination -hsum
  have he := congrArg norm htop
  simp only [norm_mul,norm_pow,norm_neg] at he
  have hh (i : ℕ) (hi : i∈range d) :
      ‖P.coeff i*z^i‖  ≤  B i*r^i*t^d := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow,←hrt,mul_pow,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb i hi') (pow_nonneg hr.le i))
      (pow_le_pow_right₀ ht hi'.le) (pow_nonneg (zero_le_one.trans ht) i)
      (mul_nonneg ((norm_nonneg _).trans (hb i hi')) (pow_nonneg hr.le i))
  have hle := (norm_sum_le (range d) (fun i => P.coeff i*z^i)).trans (sum_le_sum hh)
  rw [←sum_mul,←he,←hrt,mul_pow,←mul_assoc] at hle
  exact hdom.not_ge ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hle)


end EHP

noncomputable section

open Polynomial Finset Metric

namespace EHP

/-- The coefficients multiplying the derivative and the value difference
at a pair of critical points z and tz. Both auxiliary parameters are free. -/
def criticalPairDerivativeWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  1+b*(t^j-t^(n-1))

def criticalPairValueWeight (n j : ℕ) (t b : ℂ) : ℂ :=
  n*(1-t^(j+1))-(j+1:ℕ)*(1-t^n+b*(t^j-t^(n-1)))

private def pairDerivative (p : ℂ[X]) (n : ℕ) (t b : ℂ) : ℂ[X] :=
  C (1-b*t^(n-1))*p.derivative + C b*p.derivative.comp (C t*X)

private theorem pairDerivative_coeff (p : ℂ[X]) (n j : ℕ) (t b : ℂ) :
    (pairDerivative p n t b).coeff j =
      (j+1:ℕ)*p.coeff (j+1)*criticalPairDerivativeWeight n j t b := by
  simp only [pairDerivative, criticalPairDerivativeWeight, coeff_add, coeff_C_mul,
    comp_C_mul_X_coeff, coeff_derivative, Nat.cast_succ]
  ring

private def pairDifference (p : ℂ[X]) (n : ℕ) (t b : ℂ) : ℂ[X] :=
  C (n:ℂ)*(p-p.comp (C t*X)) -
    X*(C (1-t^n-b*t^(n-1))*p.derivative + C b*p.derivative.comp (C t*X))

private theorem pairDifference_coeff (p : ℂ[X]) (n j : ℕ) (t b : ℂ) :
    (pairDifference p n t b).coeff (j+1) =
      p.coeff (j+1)*criticalPairValueWeight n j t b := by
  simp only [pairDifference, criticalPairValueWeight, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_add, comp_C_mul_X_coeff, coeff_derivative, Nat.cast_succ]
  ring

/-- Two critical equations bound the radius and the value difference
simultaneously. The derivative weight is normalized to one at the top
degree, whereas the top coefficient of the difference vanishes. -/
theorem critical_chord_le_of_weight_bounds (p : ℂ[X]) (hp : p.Monic)
    (n : ℕ) (hn : 0<n) (hd : p.natDegree=n) (M : ℕ→ℝ)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ M j)
    (z t b a : ℂ) (hz : IsCriticalPoint p z) (hw : IsCriticalPoint p (t*z))
    (R K : ℝ) (hR : 0<R)
    (radius : (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*M (j+1)*
      ‖criticalPairDerivativeWeight n j t b‖*R^j) < n*R^(n-1))
    (chord : (∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1))
       ≤  n*K) :
    ‖p.eval z-p.eval (t*z)‖  ≤  K := by
  change p.derivative.eval z=0 at hz
  change p.derivative.eval (t*z)=0 at hw
  have last : n-1+1=n := by omega
  have pn : p.coeff n=1 := hd ▸ hp.coeff_natDegree
  let P := pairDerivative p n t b
  have pdeg : P.natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [pairDerivative_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+1)]
    simp
  have ptop : P.coeff (n-1)=(n:ℂ) := by
    rw [pairDerivative_coeff,last,pn]
    simp [criticalPairDerivativeWeight]
  have pzero : P.eval z=0 := by
    simp only [P,pairDerivative,eval_add,eval_mul,eval_C,eval_comp,eval_X,hz,hw,mul_zero,add_zero]
  have rz : ‖z‖<R := by
    apply root_radius_of_coefficient_sum P (n-1) pdeg
      (fun j => ((j+1:ℕ):ℝ)*M (j+1)*‖criticalPairDerivativeWeight n j t b‖) _ R hR _ z pzero
    · intro j hj
      rw [pairDerivative_coeff,norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cap _ (by omega) (by omega)) (Nat.cast_nonneg _)) (norm_nonneg _)
    · simpa only [ptop,Complex.norm_natCast] using radius
  let G := pairDifference p n t a
  have gdeg : G.natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pairDifference_coeff]
    rcases eq_or_lt_of_le (by omega : n ≤ j+1) with h|h
    · have hj : j=n-1 := by omega
      simp only [criticalPairValueWeight,hj,last,sub_self,mul_zero,add_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hd ▸ h),zero_mul]
  have gzero : G.coeff 0=0 := by
    simp [G,pairDifference,coeff_sub,coeff_C_mul,comp_C_mul_X_coeff]
  have gv : G.eval z=(n:ℂ)*(p.eval z-p.eval (t*z)) := by
    simp only [G,pairDifference,eval_sub,eval_mul,eval_C,eval_comp,eval_X,eval_add,
      hz,hw,mul_zero,add_zero,sub_zero]
  have es := Polynomial.eval_eq_sum_range' (p:=G) (gdeg.trans_lt (Nat.lt_succ_self _)) z
  rw [sum_range_succ',gzero,zero_mul,add_zero] at es
  have vals : (n:ℝ)*‖p.eval z-p.eval (t*z)‖  ≤ 
      ∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1) := by
    rw [←Complex.norm_natCast n,←norm_mul,←gv,es]
    apply (norm_sum_le ..).trans (sum_le_sum ?_)
    intro j hj
    have hj' := mem_range.mp hj
    rw [pairDifference_coeff,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (cap _ (by omega) (by omega)) (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) rz.le _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg ((norm_nonneg _).trans (cap _ (by omega) (by omega))) (norm_nonneg _))
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : 0<(n:ℝ))).mp (vals.trans chord)

/-- A cover of the closed unit disk of ratios gives a uniform bound on
the entire set of critical values. Coincident critical points are included. -/
theorem critical_diameter_le_of_ratio_cover (p : ℂ[X]) (hp : p.Monic)
    (n : ℕ) (hn : 0<n) (hd : p.natDegree=n) (M : ℕ→ℝ)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ M j) (K : ℝ) (hK : 0 ≤ K)
    (cover : ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ (R : ℝ) (b a : ℂ), 0<R ∧
      (∑ j ∈ range (n-1), ((j+1:ℕ):ℝ)*M (j+1)*‖criticalPairDerivativeWeight n j t b‖*R^j)
        < n*R^(n-1) ∧
      (∑ j ∈ range (n-1), M (j+1)*‖criticalPairValueWeight n j t a‖*R^(j+1))  ≤  n*K) :
    diam (criticalValues p)  ≤  K := by
  have ordered (z w : ℂ) (hz : IsCriticalPoint p z) (hw : IsCriticalPoint p w)
      (hle : ‖w‖ ≤ ‖z‖) : ‖p.eval z-p.eval w‖ ≤ K := by
    by_cases h : z=0
    · subst z
      have hw₀ : w=0 := norm_le_zero_iff.mp (by simpa only [norm_zero] using hle)
      simpa only [hw₀,sub_self,norm_zero] using hK
    let t := w/z
    have htz : t*z=w := div_mul_cancel₀ _ h
    have ht : ‖t‖ ≤ 1 := by
      rw [show ‖t‖=‖w‖/‖z‖ from norm_div ..]
      exact (div_le_one (norm_pos_iff.mpr h)).mpr hle
    obtain ⟨R,b,a,hR,r,c⟩ := cover t ht
    rw [←htz] at hw ⊢
    exact critical_chord_le_of_weight_bounds p hp n hn hd M cap z t b a hz hw R K hR r c
  apply diam_le_of_forall_dist_le hK
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [dist_eq_norm]
  rcases le_total ‖w‖ ‖z‖ with h|h
  · exact ordered z w hz hw h
  · rw [norm_sub_rev]; exact ordered w z hw hz h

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

open Finset
namespace EHP.Certificates.CriticalPair

def base : ℕ := 4096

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

def derivativeBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  (IntRectangle.realPoint (base^(n+1):ℕ)).add ((point w.bRe w.bIm).mul
    ((commonPower I n j).sub (commonPower I n (n-1))))

def valueBox (n j : ℕ) (I : IntRectangle) (w : Witness) : IntRectangle :=
  let P := commonPower I n
  ((P 0).sub (P (j+1)) |>.scale (n*base)).sub
    ((((P 0).sub (P n)).scale base |>.add ((point w.aRe w.aIm).mul
      ((P j).sub (P (n-1))))).scale (j+1))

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

private theorem derivativeBox_correct (n j : ℕ) (hj : j ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairDerivativeWeight n j t (decode w.bRe w.bIm)‖ ≤ (normBound n (derivativeBox n j I w):ℝ) := by
  apply normBound_correct
  have u := IntRectangle.add_mem (IntRectangle.realPoint_mem ((base^(n+1):ℕ):ℤ))
    (IntRectangle.mul_mem (point_correct w.bRe w.bIm)
      (IntRectangle.sub_mem (commonPower_correct I n j hj t h) (commonPower_correct I n (n-1) (Nat.sub_le ..) t h)))
  convert u using 1
  · rfl
  unfold criticalPairDerivativeWeight
  push_cast
  rw [pow_succ (base:ℂ) n]
  ring

private theorem valueBox_correct (n j : ℕ) (hj : j+1 ≤ n) (I : IntRectangle) (w : Witness)
    (t : ℂ) (h : I.Contains ((base:ℂ)*t)) :
    ‖criticalPairValueWeight n j t (decode w.aRe w.aIm)‖ ≤ (normBound n (valueBox n j I w):ℝ) := by
  apply normBound_correct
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

def root : IntRectangle := ⟨⟨-(base:ℤ),base⟩,⟨0,base⟩⟩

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

private theorem root_contains {t : ℂ} (ht : ‖t‖ ≤ 1) (hp : 0 ≤ t.im) :
    root.Contains ((base:ℂ)*t) := by
  have r := abs_le.mp ((Complex.abs_re_le_norm t).trans ht)
  have i := (le_abs_self t.im).trans ((Complex.abs_im_le_norm t).trans ht)
  change root.re.Contains (((base:ℂ)*t).re) ∧ root.im.Contains (((base:ℂ)*t).im)
  simp only [root,IntSpan.Contains,Int.cast_natCast,Int.cast_neg,Int.cast_zero,
    Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero]
  have hb : 0 ≤ (base:ℝ) := Nat.cast_nonneg _
  constructor <;> constructor
  · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left r.1 hb
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left r.2 hb
  · exact mul_nonneg hb hp
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left i hb

private theorem boundsAt_conj {n : ℕ} {M : ℕ→ℚ} {K : ℚ} {t : ℂ} (h : BoundsAt n M K (star t)) :
    BoundsAt n M K t := by
  obtain ⟨R,b,a,hr,rad,diff⟩ := h
  have ew (j : ℕ) : criticalPairDerivativeWeight n j t (star b) =
      star (criticalPairDerivativeWeight n j (star t) b) := by
    simp [criticalPairDerivativeWeight]
  have ev (j : ℕ) : criticalPairValueWeight n j t (star a) =
      star (criticalPairValueWeight n j (star t) a) := by
    simp [criticalPairValueWeight]
  refine ⟨R,star b,star a,hr,?_,?_⟩
  · simpa only [ew,norm_star] using! rad
  · simpa only [ev,norm_star] using! diff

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

theorem diameter_of_cover {n : ℕ} {M : ℕ→ℚ} {K : ℚ} (pos : ∀ j,0 ≤ M j)
    (cert : Covered n M K root) (p : ℂ[X]) (hp : p.Monic) (hn : 0<n) (hd : p.natDegree=n)
    (cap : ∀ j, 0<j → j<n → ‖p.coeff j‖ ≤ (M j:ℝ)) (hK : 0 ≤ K) :
    diam (criticalValues p) ≤ (K:ℝ) := by
  obtain ⟨tree,ok⟩ := cert
  apply critical_diameter_le_of_ratio_cover p hp n hn hd _ cap _ (by exact_mod_cast hK)
  intro t ht
  by_cases h : 0 ≤ t.im
  · exact tree.sound pos ok t ht (root_contains ht h)
  · apply boundsAt_conj
    have hc : ‖star t‖ ≤ 1 := by simpa only [norm_star] using ht
    exact tree.sound pos ok (star t) hc (root_contains hc (by
      simpa only [Complex.star_def,Complex.conj_im,neg_nonneg] using (le_of_not_ge h)))

end
end EHP.Certificates.CriticalPair

namespace EHP.Certificates.SexticSmallThird.MiddleFourthSharp
open CriticalPair





def caps : ℕ → ℚ
  | 1 => 575/1000
  | 2 => 786/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 6 caps Limit box

end EHP.Certificates.SexticSmallThird.MiddleFourthSharp

namespace EHP.Certificates.SexticSmallThird.MiddleFourthSharp
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113300 : BoxCovered ⟨⟨-256,-192⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.leaf ⟨4288,-1339,-1621,1567,-2973⟩) (.branch (.leaf ⟨4287,-1133,-1653,1323,-3119⟩) (.leaf ⟨4288,-984,-1690,1152,-3163⟩) (.leaf ⟨4286,-1107,-1716,1307,-2997⟩) (.leaf ⟨4288,-958,-1755,1135,-3034⟩)) (.branch (.leaf ⟨4283,-1373,-1691,1631,-2791⟩) (.leaf ⟨4284,-1228,-1738,1463,-2832⟩) (.leaf ⟨4282,-1348,-1754,1617,-2670⟩) (.leaf ⟨4283,-1204,-1802,1450,-2712⟩)) (.branch (.leaf ⟨4285,-1081,-1781,1293,-2876⟩) (.leaf ⟨4287,-932,-1820,1122,-2914⟩) (.leaf ⟨4285,-1056,-1846,1280,-2750⟩) (.leaf ⟨4286,-907,-1887,1110,-2796⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113301 : BoxCovered ⟨⟨-192,-128⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4289,-833,-1724,979,-3209⟩) (.leaf ⟨4290,-681,-1754,806,-3257⟩) (.leaf ⟨4289,-807,-1790,963,-3081⟩) (.leaf ⟨4289,-654,-1821,791,-3137⟩)) (.branch (.leaf ⟨4291,-526,-1781,631,-3307⟩) (.leaf ⟨4292,-371,-1803,456,-3358⟩) (.leaf ⟨4290,-500,-1849,617,-3187⟩) (.leaf ⟨4291,-344,-1872,442,-3239⟩)) (.branch (.leaf ⟨4288,-781,-1857,950,-2962⟩) (.leaf ⟨4288,-628,-1889,778,-3018⟩) (.leaf ⟨4287,-756,-1924,938,-2844⟩) (.leaf ⟨4287,-603,-1958,767,-2901⟩)) (.branch (.leaf ⟨4289,-474,-1917,604,-3069⟩) (.leaf ⟨4290,-318,-1942,430,-3122⟩) (.leaf ⟨4288,-448,-1987,594,-2953⟩) (.leaf ⟨4289,-292,-2012,420,-3007⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113302 : BoxCovered ⟨⟨-256,-192⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4281,-1324,-1819,1605,-2551⟩) (.leaf ⟨4282,-1179,-1868,1438,-2594⟩) (.leaf ⟨4280,-1300,-1884,1595,-2434⟩) (.leaf ⟨4281,-1155,-1935,1428,-2478⟩)) (.branch (.leaf ⟨4284,-1032,-1913,1269,-2632⟩) (.leaf ⟨4285,-883,-1955,1099,-2679⟩) (.leaf ⟨4283,-1008,-1981,1260,-2516⟩) (.leaf ⟨4284,-858,-2024,1090,-2564⟩)) (.branch (.leaf ⟨4279,-1277,-1951,1585,-2319⟩) (.leaf ⟨4280,-1132,-2003,1419,-2363⟩) (.leaf ⟨4278,-1254,-2020,1578,-2205⟩) (.leaf ⟨4279,-1109,-2072,1412,-2249⟩)) (.branch (.leaf ⟨4281,-984,-2050,1252,-2408⟩) (.leaf ⟨4282,-835,-2094,1083,-2456⟩) (.leaf ⟨4280,-962,-2120,1245,-2296⟩) (.leaf ⟨4281,-812,-2164,1077,-2344⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113303 : BoxCovered ⟨⟨-192,-128⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4286,-731,-1993,928,-2728⟩) (.leaf ⟨4286,-578,-2027,757,-2785⟩) (.leaf ⟨4284,-707,-2063,921,-2620⟩) (.leaf ⟨4285,-554,-2098,749,-2671⟩)) (.branch (.leaf ⟨4287,-423,-2057,585,-2838⟩) (.leaf ⟨4288,-267,-2083,411,-2893⟩) (.leaf ⟨4286,-399,-2128,577,-2725⟩) (.leaf ⟨4286,-242,-2155,405,-2787⟩)) (.branch (.leaf ⟨4283,-684,-2133,914,-2507⟩) (.leaf ⟨4284,-530,-2169,743,-2559⟩) (.leaf ⟨4282,-661,-2205,908,-2395⟩) (.leaf ⟨4283,-507,-2241,738,-2448⟩)) (.branch (.leaf ⟨4285,-375,-2200,571,-2614⟩) (.leaf ⟨4285,-218,-2228,400,-2677⟩) (.leaf ⟨4283,-352,-2273,567,-2510⟩) (.leaf ⟨4284,-196,-2300,396,-2568⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113310 : BoxCovered ⟨⟨-128,-64⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4292,-214,-1822,281,-3419⟩) (.leaf ⟨4292,-56,-1837,107,-3480⟩) (.leaf ⟨4291,-187,-1892,268,-3300⟩) (.leaf ⟨4291,-28,-1908,93,-3363⟩)) (.leaf ⟨4294,197,-1888,-166,-3502⟩) (.branch (.leaf ⟨4290,-160,-1962,256,-3184⟩) (.leaf ⟨4290,-1,-1979,82,-3247⟩) (.leaf ⟨4289,-134,-2033,246,-3069⟩) (.leaf ⟨4289,25,-2050,72,-3134⟩)) (.branch (.leaf ⟨4291,158,-1991,-94,-3307⟩) (.leaf ⟨4291,319,-1999,-269,-3374⟩) (.leaf ⟨4290,185,-2063,-103,-3194⟩) (.leaf ⟨4290,345,-2072,-277,-3262⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113311 : BoxCovered ⟨⟨-64,0⟩,⟨2432,2464⟩⟩ :=
  ⟨(.branch (.leaf ⟨4295,518,-1893,-518,-3632⟩) (.leaf ⟨4295,841,-1882,-867,-3774⟩) (.branch (.leaf ⟨4292,480,-2002,-444,-3437⟩) (.leaf ⟨4292,641,-2002,-619,-3508⟩) (.leaf ⟨4290,507,-2076,-452,-3332⟩) (.leaf ⟨4290,669,-2075,-626,-3404⟩)) (.leaf ⟨4293,898,-2029,-886,-3555⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113312 : BoxCovered ⟨⟨-128,-64⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4288,-109,-2105,238,-2956⟩) (.leaf ⟨4288,50,-2123,64,-3022⟩) (.leaf ⟨4287,-84,-2178,231,-2845⟩) (.leaf ⟨4287,75,-2196,58,-2911⟩)) (.branch (.leaf ⟨4289,210,-2136,-110,-3083⟩) (.leaf ⟨4289,371,-2145,-284,-3152⟩) (.leaf ⟨4288,235,-2209,-116,-2973⟩) (.leaf ⟨4288,396,-2218,-289,-3044⟩)) (.branch (.leaf ⟨4286,-60,-2250,227,-2735⟩) (.leaf ⟨4286,99,-2269,54,-2803⟩) (.leaf ⟨4284,-37,-2324,224,-2634⟩) (.leaf ⟨4285,122,-2342,51,-2695⟩)) (.branch (.leaf ⟨4286,259,-2283,-119,-2872⟩) (.leaf ⟨4287,421,-2292,-293,-2937⟩) (.leaf ⟨4285,282,-2356,-121,-2766⟩) (.leaf ⟨4285,444,-2366,-294,-2838⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113313 : BoxCovered ⟨⟨-64,0⟩,⟨2464,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4289,533,-2149,-458,-3223⟩) (.leaf ⟨4289,695,-2149,-632,-3296⟩) (.leaf ⟨4288,558,-2223,-463,-3116⟩) (.leaf ⟨4288,721,-2222,-636,-3190⟩)) (.branch (.leaf ⟨4289,858,-2144,-806,-3371⟩) (.leaf ⟨4289,1020,-2134,-979,-3448⟩) (.leaf ⟨4288,883,-2217,-810,-3266⟩) (.leaf ⟨4288,1046,-2208,-982,-3344⟩)) (.branch (.leaf ⟨4287,582,-2296,-466,-3010⟩) (.leaf ⟨4287,745,-2296,-639,-3085⟩) (.leaf ⟨4285,606,-2370,-466,-2912⟩) (.leaf ⟨4285,768,-2370,-639,-2988⟩)) (.branch (.leaf ⟨4287,907,-2291,-812,-3162⟩) (.leaf ⟨4286,1070,-2281,-983,-3247⟩) (.leaf ⟨4285,931,-2365,-811,-3066⟩) (.leaf ⟨4285,1093,-2355,-983,-3146⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113320 : BoxCovered ⟨⟨-256,-192⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4277,-1232,-2089,1571,-2092⟩) (.leaf ⟨4278,-1087,-2142,1406,-2137⟩) (.leaf ⟨4276,-1210,-2159,1566,-1981⟩) (.leaf ⟨4277,-1066,-2213,1402,-2027⟩)) (.branch (.leaf ⟨4279,-940,-2191,1240,-2184⟩) (.leaf ⟨4280,-790,-2236,1073,-2234⟩) (.leaf ⟨4278,-919,-2262,1236,-2074⟩) (.leaf ⟨4279,-769,-2308,1069,-2125⟩)) (.branch (.leaf ⟨4274,-1190,-2230,1561,-1879⟩) (.leaf ⟨4276,-1045,-2285,1398,-1918⟩) (.leaf ⟨4273,-1170,-2303,1558,-1771⟩) (.leaf ⟨4274,-1025,-2357,1396,-1817⟩)) (.branch (.leaf ⟨4277,-898,-2335,1233,-1966⟩) (.leaf ⟨4278,-749,-2381,1067,-2017⟩) (.leaf ⟨4275,-879,-2408,1232,-1866⟩) (.leaf ⟨4276,-729,-2455,1067,-1917⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113321 : BoxCovered ⟨⟨-192,-128⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4281,-639,-2277,904,-2285⟩) (.leaf ⟨4282,-486,-2313,735,-2339⟩) (.leaf ⟨4280,-618,-2350,902,-2177⟩) (.leaf ⟨4280,-464,-2387,733,-2238⟩)) (.branch (.leaf ⟨4282,-330,-2346,565,-2402⟩) (.leaf ⟨4283,-174,-2374,394,-2460⟩) (.leaf ⟨4281,-309,-2419,563,-2295⟩) (.leaf ⟨4281,-153,-2448,393,-2360⟩)) (.branch (.leaf ⟨4278,-598,-2423,901,-2076⟩) (.leaf ⟨4279,-444,-2460,732,-2132⟩) (.leaf ⟨4277,-578,-2497,901,-1971⟩) (.leaf ⟨4278,-425,-2535,733,-2027⟩)) (.branch (.leaf ⟨4280,-289,-2493,564,-2189⟩) (.leaf ⟨4280,-133,-2522,394,-2255⟩) (.leaf ⟨4278,-270,-2568,565,-2091⟩) (.leaf ⟨4278,-114,-2596,397,-2158⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113322 : BoxCovered ⟨⟨-256,-192⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4272,-1151,-2376,1557,-1665⟩) (.leaf ⟨4273,-1007,-2431,1395,-1711⟩) (.leaf ⟨4270,-1133,-2449,1556,-1567⟩) (.leaf ⟨4271,-989,-2505,1395,-1614⟩)) (.branch (.leaf ⟨4274,-860,-2482,1232,-1761⟩) (.leaf ⟨4275,-711,-2529,1067,-1812⟩) (.leaf ⟨4272,-842,-2557,1233,-1663⟩) (.leaf ⟨4273,-694,-2604,1069,-1715⟩)) (.branch (.leaf ⟨4269,-1116,-2524,1556,-1464⟩) (.leaf ⟨4270,-972,-2580,1396,-1511⟩) (.leaf ⟨4267,-1100,-2599,1556,-1369⟩) (.leaf ⟨4268,-956,-2655,1397,-1416⟩)) (.branch (.leaf ⟨4271,-826,-2632,1235,-1561⟩) (.leaf ⟨4272,-677,-2679,1072,-1613⟩) (.leaf ⟨4269,-810,-2707,1237,-1466⟩) (.leaf ⟨4270,-662,-2754,1076,-1519⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113323 : BoxCovered ⟨⟨-192,-128⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4276,-560,-2571,902,-1866⟩) (.leaf ⟨4276,-407,-2609,736,-1929⟩) (.leaf ⟨4274,-543,-2646,905,-1770⟩) (.leaf ⟨4275,-390,-2684,739,-1827⟩)) (.branch (.leaf ⟨4277,-252,-2642,568,-1988⟩) (.leaf ⟨4277,-96,-2671,400,-2056⟩) (.leaf ⟨4275,-235,-2717,572,-1893⟩) (.leaf ⟨4275,-79,-2745,405,-1961⟩)) (.branch (.leaf ⟨4273,-527,-2721,908,-1668⟩) (.leaf ⟨4273,-374,-2759,743,-1732⟩) (.leaf ⟨4271,-512,-2797,913,-1575⟩) (.leaf ⟨4271,-359,-2834,749,-1639⟩)) (.branch (.leaf ⟨4273,-220,-2792,578,-1799⟩) (.leaf ⟨4274,-64,-2820,411,-1862⟩) (.leaf ⟨4272,-205,-2867,584,-1700⟩) (.leaf ⟨4272,-49,-2895,418,-1769⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113330 : BoxCovered ⟨⟨-128,-64⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4283,-15,-2397,222,-2527⟩) (.leaf ⟨4283,144,-2416,51,-2596⟩) (.leaf ⟨4282,5,-2471,222,-2422⟩) (.leaf ⟨4282,165,-2490,51,-2491⟩)) (.branch (.leaf ⟨4284,304,-2430,-122,-2661⟩) (.leaf ⟨4284,466,-2439,-294,-2734⟩) (.leaf ⟨4282,325,-2504,-120,-2563⟩) (.leaf ⟨4283,486,-2513,-292,-2632⟩)) (.branch (.leaf ⟨4280,25,-2545,224,-2324⟩) (.leaf ⟨4281,185,-2564,53,-2388⟩) (.leaf ⟨4279,44,-2620,227,-2221⟩) (.leaf ⟨4279,203,-2639,57,-2293⟩)) (.branch (.leaf ⟨4281,345,-2578,-117,-2461⟩) (.leaf ⟨4281,506,-2587,-288,-2536⟩) (.leaf ⟨4280,364,-2652,-113,-2361⟩) (.leaf ⟨4280,525,-2661,-284,-2437⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113331 : BoxCovered ⟨⟨-64,0⟩,⟨2496,2528⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4284,628,-2444,-466,-2809⟩) (.leaf ⟨4284,790,-2444,-638,-2886⟩) (.leaf ⟨4283,648,-2518,-464,-2708⟩) (.leaf ⟨4283,811,-2517,-635,-2786⟩)) (.branch (.leaf ⟨4284,953,-2438,-810,-2965⟩) (.leaf ⟨4283,1115,-2428,-980,-3052⟩) (.leaf ⟨4282,973,-2511,-806,-2872⟩) (.leaf ⟨4282,1136,-2501,-977,-2954⟩)) (.branch (.leaf ⟨4281,668,-2591,-459,-2613⟩) (.leaf ⟨4281,830,-2590,-630,-2693⟩) (.leaf ⟨4280,686,-2665,-454,-2515⟩) (.leaf ⟨4280,848,-2664,-624,-2595⟩)) (.branch (.leaf ⟨4281,993,-2584,-801,-2774⟩) (.leaf ⟨4280,1155,-2573,-971,-2862⟩) (.leaf ⟨4279,1010,-2657,-794,-2683⟩) (.leaf ⟨4279,1173,-2646,-964,-2767⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113332 : BoxCovered ⟨⟨-128,-64⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4277,62,-2694,231,-2126⟩) (.leaf ⟨4278,221,-2713,62,-2192⟩) (.leaf ⟨4276,78,-2769,237,-2026⟩) (.leaf ⟨4276,237,-2787,69,-2099⟩)) (.branch (.leaf ⟨4278,381,-2726,-107,-2267⟩) (.leaf ⟨4278,542,-2735,-277,-2344⟩) (.leaf ⟨4276,397,-2800,-100,-2174⟩) (.leaf ⟨4277,558,-2809,-269,-2246⟩)) (.branch (.leaf ⟨4274,94,-2843,244,-1933⟩) (.leaf ⟨4275,252,-2861,76,-2001⟩) (.leaf ⟨4273,108,-2918,252,-1835⟩) (.leaf ⟨4273,266,-2935,85,-1910⟩)) (.branch (.leaf ⟨4275,412,-2874,-92,-2077⟩) (.leaf ⟨4275,572,-2882,-260,-2156⟩) (.leaf ⟨4273,425,-2948,0,0⟩) (.leaf ⟨4273,585,-2955,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113333 : BoxCovered ⟨⟨-64,0⟩,⟨2528,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4278,703,-2738,-447,-2423⟩) (.leaf ⟨4278,865,-2737,-617,-2504⟩) (.leaf ⟨4277,719,-2812,-439,-2326⟩) (.leaf ⟨4276,880,-2809,-607,-2414⟩)) (.branch (.leaf ⟨4278,1027,-2730,-786,-2587⟩) (.leaf ⟨4277,1189,-2717,-955,-2678⟩) (.leaf ⟨4276,1042,-2802,-776,-2498⟩) (.leaf ⟨4276,1204,-2789,-945,-2584⟩)) (.branch (.leaf ⟨4275,733,-2884,-429,-2236⟩) (.leaf ⟨4275,894,-2882,-597,-2319⟩) (.leaf ⟨4273,746,-2957,0,0⟩) (.leaf ⟨4273,907,-2953,0,0⟩)) (.branch (.leaf ⟨4274,1056,-2873,0,0⟩) (.leaf ⟨4274,1217,-2860,-933,-2497⟩) (.leaf ⟨4273,1068,-2945,0,0⟩) (.leaf ⟨4272,1229,-2931,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2131110 : BoxCovered ⟨⟨-128,-64⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4271,120,-2992,261,-1745⟩) (.leaf ⟨4271,278,-3009,0,0⟩) (.leaf ⟨4269,132,-3066,0,0⟩) (.leaf ⟨4269,289,-3083,0,0⟩)) (.branch (.leaf ⟨4271,437,-3021,0,0⟩) (.leaf ⟨4271,597,-3028,0,0⟩) (.leaf ⟨4270,448,-3094,0,0⟩) (.leaf ⟨4270,608,-3100,0,0⟩)) (.branch (.leaf ⟨4267,142,-3141,0,0⟩) (.leaf ⟨4268,299,-3157,0,0⟩) (.leaf ⟨4265,151,-3214,0,0⟩) (.leaf ⟨4266,308,-3230,0,0⟩)) (.branch (.leaf ⟨4268,457,-3167,0,0⟩) (.leaf ⟨4268,617,-3173,0,0⟩) (.leaf ⟨4266,465,-3240,0,0⟩) (.leaf ⟨4266,624,-3244,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2131111 : BoxCovered ⟨⟨-64,0⟩,⟨2560,2592⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4271,757,-3029,0,0⟩) (.leaf ⟨4271,918,-3025,0,0⟩) (.leaf ⟨4270,768,-3101,0,0⟩) (.leaf ⟨4269,928,-3096,0,0⟩)) (.branch (.leaf ⟨4271,1079,-3016,0,0⟩) (.leaf ⟨4270,1240,-3001,0,0⟩) (.leaf ⟨4269,1088,-3086,0,0⟩) (.leaf ⟨4268,1249,-3070,0,0⟩)) (.branch (.leaf ⟨4268,776,-3173,0,0⟩) (.leaf ⟨4267,936,-3167,0,0⟩) (.leaf ⟨4266,783,-3244,0,0⟩) (.leaf ⟨4265,943,-3237,0,0⟩)) (.branch (.leaf ⟨4267,1096,-3156,0,0⟩) (.leaf ⟨4266,1256,-3140,0,0⟩) (.leaf ⟨4265,1103,-3226,0,0⟩) (.leaf ⟨4264,1262,-3208,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2131112 : BoxCovered ⟨⟨-128,-64⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4263,158,-3288,0,0⟩) (.leaf ⟨4264,315,-3303,0,0⟩) (.leaf ⟨4261,164,-3361,0,0⟩) (.leaf ⟨4262,320,-3375,0,0⟩)) (.branch (.leaf ⟨4264,472,-3312,0,0⟩) (.leaf ⟨4264,630,-3316,0,0⟩) (.leaf ⟨4262,477,-3384,0,0⟩) (.leaf ⟨4262,635,-3387,0,0⟩)) (.leaf ⟨4263,248,-3478,266,-1195⟩) (.leaf ⟨4263,561,-3493,-55,-1356⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2131113 : BoxCovered ⟨⟨-64,0⟩,⟨2592,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4264,789,-3314,0,0⟩) (.leaf ⟨4263,948,-3307,0,0⟩) (.leaf ⟨4262,793,-3385,0,0⟩) (.leaf ⟨4261,952,-3377,0,0⟩)) (.leaf ⟨4266,1189,-3321,-744,-1879⟩) (.leaf ⟨4263,876,-3486,0,0⟩) (.leaf ⟨4262,1192,-3456,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3751,2366,26,1782,-5143⟩) (.outside) (.leaf ⟨3746,2343,44,1810,-5151⟩)) (.branch (.leaf ⟨3762,2403,73,1767,-5199⟩) (.leaf ⟨3771,2439,121,1754,-5256⟩) (.leaf ⟨3756,2379,91,1795,-5206⟩) (.leaf ⟨3766,2414,139,1783,-5262⟩)) (.branch (.outside) (.leaf ⟨3741,2320,62,1837,-5158⟩) (.outside) (.outside)) (.branch (.leaf ⟨3751,2355,108,1823,-5213⟩) (.leaf ⟨3761,2390,156,1811,-5268⟩) (.leaf ⟨3746,2332,126,1850,-5219⟩) (.leaf ⟨3756,2366,173,1839,-5274⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3781,2474,170,1742,-5314⟩) (.leaf ⟨3791,2508,221,1732,-5373⟩) (.leaf ⟨3776,2449,188,1771,-5320⟩) (.leaf ⟨3786,2483,238,1762,-5378⟩)) (.branch (.leaf ⟨3800,2542,273,1723,-5433⟩) (.leaf ⟨3810,2575,326,1716,-5494⟩) (.leaf ⟨3795,2516,289,1753,-5437⟩) (.leaf ⟨3804,2548,342,1747,-5497⟩)) (.branch (.leaf ⟨3771,2424,205,1800,-5325⟩) (.leaf ⟨3781,2457,255,1791,-5382⟩) (.leaf ⟨3766,2399,221,1828,-5330⟩) (.leaf ⟨3775,2432,271,1819,-5386⟩)) (.branch (.leaf ⟨3790,2490,306,1783,-5440⟩) (.leaf ⟨3800,2522,358,1777,-5500⟩) (.leaf ⟨3785,2464,322,1812,-5444⟩) (.leaf ⟨3795,2496,374,1807,-5502⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3741,2309,143,1877,-5225⟩) (.leaf ⟨3751,2342,190,1866,-5279⟩) (.leaf ⟨3736,2285,159,1904,-5231⟩) (.leaf ⟨3746,2318,206,1893,-5285⟩)) (.outside) (.branch (.leaf ⟨3731,2263,176,1930,-5237⟩) (.leaf ⟨3741,2295,222,1920,-5290⟩) (.outside) (.leaf ⟨3736,2271,238,1946,-5294⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200103 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3761,2375,238,1856,-5334⟩) (.leaf ⟨3770,2407,287,1848,-5390⟩) (.leaf ⟨3756,2351,254,1884,-5339⟩) (.leaf ⟨3765,2382,303,1876,-5394⟩)) (.branch (.leaf ⟨3780,2439,337,1841,-5447⟩) (.leaf ⟨3790,2469,389,1836,-5504⟩) (.leaf ⟨3775,2413,353,1869,-5450⟩) (.leaf ⟨3785,2444,404,1864,-5506⟩)) (.branch (.leaf ⟨3751,2327,270,1911,-5343⟩) (.leaf ⟨3761,2358,318,1903,-5397⟩) (.leaf ⟨3746,2303,285,1938,-5347⟩) (.leaf ⟨3756,2333,334,1930,-5401⟩)) (.branch (.leaf ⟨3770,2388,368,1897,-5452⟩) (.leaf ⟨3780,2418,419,1893,-5508⟩) (.leaf ⟨3766,2363,383,1925,-5455⟩) (.leaf ⟨3775,2392,433,1921,-5510⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211310 : BoxCovered ⟨⟨-256,-128⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4296,-1766,-811,2023,-5207⟩) (.leaf ⟨4299,-1478,-844,1685,-5282⟩) (.leaf ⟨4295,-1713,-894,1947,-4909⟩) (.leaf ⟨4298,-1424,-934,1606,-4981⟩)) (.branch (.leaf ⟨4301,-1186,-866,1344,-5368⟩) (.leaf ⟨4302,-891,-874,1001,-5465⟩) (.leaf ⟨4300,-1131,-962,1263,-5066⟩) (.leaf ⟨4302,-834,-977,915,-5155⟩)) (.branch (.leaf ⟨4295,-1659,-982,1873,-4606⟩) (.leaf ⟨4297,-1370,-1029,1533,-4686⟩) (.leaf ⟨4294,-1605,-1075,1807,-4317⟩) (.leaf ⟨4297,-1315,-1128,1464,-4389⟩)) (.branch (.leaf ⟨4299,-1075,-1063,1188,-4770⟩) (.leaf ⟨4301,-776,-1084,839,-4859⟩) (.leaf ⟨4299,-1019,-1169,1117,-4473⟩) (.leaf ⟨4300,-718,-1196,769,-4570⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211311 : BoxCovered ⟨⟨-128,0⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4304,-593,-870,652,-5559⟩) (.leaf ⟨4304,-294,-854,307,-5672⟩) (.leaf ⟨4303,-534,-979,567,-5255⟩) (.leaf ⟨4303,-232,-969,219,-5368⟩)) (.leaf ⟨4306,0,0,-265,-5676⟩) (.branch (.leaf ⟨4302,-474,-1093,489,-4960⟩) (.leaf ⟨4302,-169,-1088,139,-5073⟩) (.leaf ⟨4301,-414,-1211,418,-4672⟩) (.leaf ⟨4301,-106,-1212,67,-4786⟩)) (.branch (.leaf ⟨4303,137,-1070,-213,-5183⟩) (.leaf ⟨4304,443,-1039,-566,-5299⟩) (.leaf ⟨4302,203,-1199,-287,-4899⟩) (.leaf ⟨4303,513,-1172,-640,-5017⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211312 : BoxCovered ⟨⟨-256,-128⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4293,-1551,-1174,1747,-4034⟩) (.leaf ⟨4296,-1260,-1233,1403,-4106⟩) (.leaf ⟨4292,-1497,-1278,1692,-3757⟩) (.leaf ⟨4295,-1206,-1343,1348,-3830⟩)) (.branch (.leaf ⟨4298,-963,-1280,1056,-4191⟩) (.leaf ⟨4299,-661,-1313,706,-4289⟩) (.leaf ⟨4296,-907,-1396,1003,-3923⟩) (.leaf ⟨4298,-603,-1435,651,-4016⟩)) (.branch (.leaf ⟨4291,-1444,-1387,1644,-3486⟩) (.leaf ⟨4293,-1151,-1458,1302,-3568⟩) (.leaf ⟨4290,-1391,-1501,1602,-3223⟩) (.leaf ⟨4292,-1098,-1579,1261,-3306⟩)) (.branch (.leaf ⟨4295,-852,-1517,955,-3656⟩) (.leaf ⟨4296,-546,-1561,605,-3758⟩) (.branch (.leaf ⟨4291,-886,-1596,1014,-3457⟩) (.leaf ⟨4292,-735,-1624,840,-3504⟩) (.leaf ⟨4290,-860,-1660,996,-3332⟩) (.leaf ⟨4291,-707,-1689,822,-3380⟩)) (.branch (.leaf ⟨4293,-581,-1648,665,-3552⟩) (.leaf ⟨4293,-426,-1669,490,-3609⟩) (.leaf ⟨4292,-554,-1714,647,-3429⟩) (.leaf ⟨4293,-398,-1736,472,-3479⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211313 : BoxCovered ⟨⟨-128,0⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4300,-354,-1333,354,-4392⟩) (.leaf ⟨4300,-43,-1340,3,-4509⟩) (.leaf ⟨4298,-294,-1460,301,-4129⟩) (.leaf ⟨4299,19,-1471,-53,-4241⟩)) (.branch (.leaf ⟨4301,269,-1331,-351,-4624⟩) (.leaf ⟨4302,582,-1309,-705,-4745⟩) (.leaf ⟨4300,334,-1468,-407,-4359⟩) (.leaf ⟨4300,650,-1449,-759,-4490⟩)) (.branch (.leaf ⟨4297,-235,-1592,254,-3867⟩) (.leaf ⟨4298,80,-1607,-100,-3982⟩) (.leaf ⟨4295,-177,-1727,216,-3620⟩) (.leaf ⟨4296,139,-1746,-137,-3738⟩)) (.branch (.leaf ⟨4298,397,-1607,-452,-4110⟩) (.leaf ⟨4299,716,-1592,-805,-4238⟩) (.leaf ⟨4297,459,-1749,-490,-3863⟩) (.leaf ⟨4297,780,-1736,-840,-4002⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211320 : BoxCovered ⟨⟨-512,-384⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.leaf ⟨4266,-3168,-700,3864,-2466⟩) (.branch (.leaf ⟨4264,-2884,-887,3463,-2693⟩) (.leaf ⟨4269,-2657,-1032,3169,-2716⟩) (.leaf ⟨4262,-2830,-976,3424,-2446⟩) (.leaf ⟨4268,-2604,-1128,3132,-2461⟩)) (.leaf ⟨4264,-3060,-870,3789,-1978⟩) (.branch (.leaf ⟨4261,-2777,-1072,3388,-2198⟩) (.leaf ⟨4266,-2552,-1230,3098,-2219⟩) (.leaf ⟨4260,-2725,-1174,3356,-1957⟩) (.leaf ⟨4265,-2502,-1339,3068,-1977⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211321 : BoxCovered ⟨⟨-384,-256⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4274,-2416,-1170,2866,-2745⟩) (.leaf ⟨4278,-2163,-1299,2553,-2788⟩) (.leaf ⟨4273,-2364,-1272,2830,-2490⟩) (.leaf ⟨4277,-2112,-1407,2518,-2533⟩)) (.branch (.leaf ⟨4282,-1899,-1418,2231,-2838⟩) (.leaf ⟨4285,-1624,-1526,1903,-2902⟩) (.leaf ⟨4281,-1848,-1532,2198,-2584⟩) (.leaf ⟨4284,-1574,-1645,1871,-2650⟩)) (.branch (.leaf ⟨4271,-2314,-1380,2798,-2248⟩) (.leaf ⟨4275,-2062,-1521,2489,-2292⟩) (.leaf ⟨4270,-2265,-1495,2771,-2006⟩) (.leaf ⟨4274,-2014,-1642,2464,-2050⟩)) (.branch (.leaf ⟨4279,-1799,-1652,2171,-2344⟩) (.leaf ⟨4282,-1525,-1771,1847,-2411⟩) (.leaf ⟨4277,-1752,-1778,2149,-2110⟩) (.leaf ⟨4280,-1478,-1901,1827,-2179⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211322 : BoxCovered ⟨⟨-512,-384⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.leaf ⟨4262,-2957,-1070,3723,-1524⟩) (.branch (.leaf ⟨4258,-2676,-1284,3326,-1731⟩) (.leaf ⟨4263,-2454,-1454,3042,-1750⟩) (.leaf ⟨4256,-2629,-1401,3299,-1513⟩) (.leaf ⟨4261,-2408,-1577,3018,-1530⟩)) (.leaf ⟨4259,-2863,-1301,3664,-1120⟩) (.branch (.leaf ⟨4255,-2585,-1525,3275,-1298⟩) (.leaf ⟨4260,-2365,-1706,2998,-1313⟩) (.leaf ⟨4253,-2544,-1657,3252,-1102⟩) (.leaf ⟨4257,-2326,-1843,2979,-1120⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211323 : BoxCovered ⟨⟨-384,-256⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4268,-2218,-1616,2748,-1778⟩) (.leaf ⟨4272,-1969,-1768,2444,-1823⟩) (.leaf ⟨4266,-2173,-1744,2728,-1558⟩) (.leaf ⟨4270,-1925,-1901,2428,-1602⟩)) (.branch (.leaf ⟨4275,-1707,-1909,2132,-1883⟩) (.leaf ⟨4278,-1433,-2037,1812,-1953⟩) (.leaf ⟨4273,-1664,-2046,2119,-1663⟩) (.leaf ⟨4276,-1392,-2177,1802,-1734⟩)) (.branch (.leaf ⟨4264,-2132,-1878,2711,-1346⟩) (.leaf ⟨4268,-1885,-2039,2415,-1389⟩) (.leaf ⟨4262,-2094,-2018,2697,-1143⟩) (.leaf ⟨4265,-1848,-2182,2404,-1191⟩)) (.branch (.leaf ⟨4271,-1625,-2187,2109,-1450⟩) (.leaf ⟨4274,-1353,-2322,1796,-1521⟩) (.leaf ⟨4269,-1589,-2333,2103,-1244⟩) (.leaf ⟨4271,-1318,-2470,1794,-1322⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211330 : BoxCovered ⟨⟨-256,-128⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2113300 box2113301 box2113302 box2113303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211331 : BoxCovered ⟨⟨-128,0⟩,⟨2432,2496⟩⟩ :=
  covered_branch box2113310 box2113311 box2113312 box2113313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211332 : BoxCovered ⟨⟨-256,-128⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2113320 box2113321 box2113322 box2113323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211333 : BoxCovered ⟨⟨-128,0⟩,⟨2496,2560⟩⟩ :=
  covered_branch box2113330 box2113331 box2113332 box2113333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213100 : BoxCovered ⟨⟨-512,-384⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.leaf ⟨4256,-2784,-1563,3605,-772⟩) (.branch (.leaf ⟨4250,-2506,-1795,3229,-924⟩) (.leaf ⟨4255,-2290,-1985,2961,-931⟩) (.leaf ⟨4248,-2473,-1940,3206,-754⟩) (.leaf ⟨4253,-2259,-2133,2945,-755⟩)) (.leaf ⟨4253,-2722,-1857,3542,-495⟩) (.branch (.leaf ⟨4245,-2445,-2092,3183,-605⟩) (.leaf ⟨4250,-2232,-2287,2927,-600⟩) (.leaf ⟨4243,-2422,-2249,3159,-468⟩) (.leaf ⟨4247,-2211,-2445,2909,-460⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213101 : BoxCovered ⟨⟨-384,-256⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4259,-2060,-2164,2684,-957⟩) (.leaf ⟨4263,-1815,-2331,2396,-996⟩) (.leaf ⟨4257,-2030,-2314,2672,-776⟩) (.leaf ⟨4260,-1787,-2483,2389,-818⟩)) (.branch (.leaf ⟨4266,-1558,-2483,2100,-1054⟩) (.leaf ⟨4268,-1288,-2621,1795,-1130⟩) (.leaf ⟨4263,-1530,-2637,2098,-872⟩) (.leaf ⟨4265,-1262,-2775,1798,-947⟩)) (.branch (.leaf ⟨4254,-2005,-2470,2660,-615⟩) (.leaf ⟨4257,-1763,-2639,2383,-651⟩) (.leaf ⟨4251,-1985,-2629,2648,-468⟩) (.leaf ⟨4254,-1744,-2798,2377,-498⟩)) (.branch (.leaf ⟨4260,-1508,-2793,2097,-702⟩) (.leaf ⟨4262,-1240,-2930,1803,-773⟩) (.leaf ⟨4257,-1490,-2951,2097,-543⟩) (.leaf ⟨4259,-1224,-3087,1808,-609⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213102 : BoxCovered ⟨⟨-512,-384⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.leaf ⟨4248,-2684,-2177,3468,-308⟩) (.branch (.leaf ⟨4240,-2405,-2411,3132,-355⟩) (.leaf ⟨4244,-2195,-2608,2889,-339⟩) (.leaf ⟨4237,-2394,-2578,3103,-262⟩) (.leaf ⟨4241,-2185,-2773,2867,-236⟩)) (.leaf ⟨4244,-2672,-2519,3383,-201⟩) (.leaf ⟨4251,-2288,-2932,2953,-81⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213103 : BoxCovered ⟨⟨-384,-256⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4248,-1970,-2791,2635,-338⟩) (.leaf ⟨4251,-1731,-2959,2371,-360⟩) (.leaf ⟨4244,-1962,-2955,2619,-231⟩) (.leaf ⟨4247,-1723,-3122,2362,-243⟩)) (.branch (.leaf ⟨4253,-1478,-3111,2097,-403⟩) (.leaf ⟨4255,-1214,-3245,1814,-463⟩) (.leaf ⟨4249,-1472,-3272,2095,-278⟩) (.leaf ⟨4251,-1208,-3404,1819,-331⟩)) (.branch (.leaf ⟨4240,-1959,-3122,2601,-142⟩) (.leaf ⟨4243,-1722,-3286,2351,-144⟩) (.leaf ⟨4237,-1963,-3290,2581,-68⟩) (.leaf ⟨4239,-1726,-3451,2337,-64⟩)) (.branch (.leaf ⟨4245,-1471,-3433,2091,-170⟩) (.leaf ⟨4247,-1209,-3562,1822,-214⟩) (.leaf ⟨4241,-1477,-3595,2085,-79⟩) (.leaf ⟨4243,-1215,-3721,1823,-113⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213110 : BoxCovered ⟨⟨-256,-128⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4270,-1007,-2742,1483,-1219⟩) (.branch (.leaf ⟨4268,-796,-2783,1241,-1367⟩) (.leaf ⟨4269,-648,-2830,1080,-1420⟩) (.leaf ⟨4266,-783,-2859,1245,-1276⟩) (.leaf ⟨4267,-635,-2906,1086,-1329⟩)) (.leaf ⟨4267,-982,-2895,1491,-1035⟩) (.branch (.leaf ⟨4265,-771,-2936,1251,-1180⟩) (.leaf ⟨4265,-623,-2982,1092,-1239⟩) (.leaf ⟨4263,-760,-3012,1257,-1092⟩) (.leaf ⟨4263,-613,-3059,1099,-1151⟩))) (.branch (.branch (.leaf ⟨4269,-498,-2872,918,-1482⟩) (.leaf ⟨4270,-346,-2910,755,-1541⟩) (.leaf ⟨4268,-485,-2948,925,-1385⟩) (.leaf ⟨4268,-333,-2985,763,-1450⟩)) (.branch (.leaf ⟨4270,-192,-2942,591,-1608⟩) (.leaf ⟨4270,-36,-2970,427,-1678⟩) (.leaf ⟨4268,-180,-3017,600,-1518⟩) (.leaf ⟨4269,-25,-3045,436,-1582⟩)) (.branch (.leaf ⟨4266,-474,-3024,932,-1295⟩) (.leaf ⟨4266,-322,-3061,771,-1360⟩) (.leaf ⟨4264,-464,-3100,940,-1207⟩) (.leaf ⟨4264,-312,-3136,780,-1272⟩)) (.branch (.leaf ⟨4267,-169,-3093,609,-1423⟩) (.leaf ⟨4267,-14,-3119,0,0⟩) (.leaf ⟨4265,-160,-3168,0,0⟩) (.leaf ⟨4265,-5,-3194,0,0⟩))) (.branch (.leaf ⟨4264,-962,-3050,1501,-858⟩) (.leaf ⟨4265,-673,-3151,1192,-963⟩) (.leaf ⟨4260,-947,-3205,1511,-697⟩) (.leaf ⟨4261,-660,-3304,1208,-799⟩)) (.branch (.branch (.leaf ⟨4262,-455,-3176,949,-1121⟩) (.leaf ⟨4263,-304,-3212,790,-1180⟩) (.leaf ⟨4260,-447,-3252,958,-1036⟩) (.leaf ⟨4261,-297,-3287,0,0⟩)) (.branch (.leaf ⟨4263,-152,-3242,0,0⟩) (.leaf ⟨4263,3,-3268,0,0⟩) (.leaf ⟨4261,-145,-3317,0,0⟩) (.leaf ⟨4261,9,-3342,0,0⟩)) (.leaf ⟨4262,-364,-3383,898,-916⟩) (.leaf ⟨4262,-61,-3441,584,-1051⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213111 : BoxCovered ⟨⟨-128,0⟩,⟨2560,2624⟩⟩ :=
  covered_branch box2131110 box2131111 box2131112 box2131113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213112 : BoxCovered ⟨⟨-256,-128⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4257,-938,-3361,1524,-540⟩) (.leaf ⟨4257,-652,-3458,1225,-644⟩) (.leaf ⟨4253,-934,-3517,1535,-401⟩) (.leaf ⟨4253,-650,-3610,1242,-499⟩)) (.branch (.leaf ⟨4258,-358,-3534,921,-757⟩) (.leaf ⟨4258,-56,-3589,611,-891⟩) (.leaf ⟨4254,-357,-3683,945,-608⟩) (.leaf ⟨4253,-57,-3735,640,-744⟩)) (.branch (.leaf ⟨4248,-936,-3673,1544,-281⟩) (.leaf ⟨4249,-653,-3763,1260,-366⟩) (.leaf ⟨4244,-943,-3828,1553,-170⟩) (.leaf ⟨4245,-662,-3914,1276,-247⟩)) (.branch (.leaf ⟨4249,-361,-3832,967,-474⟩) (.leaf ⟨4249,-63,-3881,0,0⟩) (.leaf ⟨4245,-372,-3980,990,-348⟩) (.leaf ⟨4244,-75,-4025,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213113 : BoxCovered ⟨⟨-128,0⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4258,251,-3622,298,-1039⟩) (.leaf ⟨4259,562,-3634,0,0⟩) (.leaf ⟨4254,249,-3765,0,0⟩) (.leaf ⟨4255,558,-3773,0,0⟩)) (.branch (.leaf ⟨4259,876,-3623,0,0⟩) (.leaf ⟨4258,1190,-3590,0,0⟩) (.leaf ⟨4254,870,-3759,0,0⟩) (.leaf ⟨4254,1182,-3723,0,0⟩)) (.branch (.leaf ⟨4250,240,-3907,0,0⟩) (.leaf ⟨4250,548,-3912,0,0⟩) (.leaf ⟨4245,227,-4048,0,0⟩) (.leaf ⟨4245,533,-4049,0,0⟩)) (.branch (.leaf ⟨4250,858,-3894,0,0⟩) (.leaf ⟨4249,1168,-3854,0,0⟩) (.leaf ⟨4245,841,-4028,0,0⟩) (.leaf ⟨4244,1149,-3984,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2048,2176⟩⟩ :=
  covered_branch box200100 box200101 box200102 box200103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3891,2609,415,1725,-5588⟩) (.leaf ⟨3909,2671,527,1722,-5714⟩) (.leaf ⟨3883,2555,446,1786,-5591⟩) (.leaf ⟨3901,2614,556,1785,-5713⟩)) (.branch (.leaf ⟨3927,2729,643,1728,-5845⟩) (.leaf ⟨3944,2783,763,1742,-5979⟩) (.leaf ⟨3919,2670,671,1793,-5839⟩) (.leaf ⟨3936,2723,789,1809,-5969⟩)) (.branch (.leaf ⟨3874,2501,476,1846,-5592⟩) (.leaf ⟨3893,2558,585,1847,-5711⟩) (.leaf ⟨3866,2448,504,1904,-5594⟩) (.leaf ⟨3885,2503,612,1906,-5709⟩)) (.branch (.leaf ⟨3911,2612,698,1856,-5833⟩) (.leaf ⟨3929,2663,815,1873,-5958⟩) (.leaf ⟨3903,2555,723,1916,-5826⟩) (.leaf ⟨3921,2604,839,1935,-5947⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.branch (.outside) (.leaf ⟨3731,2248,254,1972,-5299⟩) (.outside) (.leaf ⟨3726,2225,269,1998,-5304⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3741,2279,301,1964,-5351⟩) (.leaf ⟨3751,2309,349,1957,-5404⟩) (.leaf ⟨3736,2255,316,1990,-5355⟩) (.leaf ⟨3746,2285,363,1983,-5407⟩)) (.branch (.leaf ⟨3761,2338,398,1952,-5457⟩) (.leaf ⟨3771,2367,448,1948,-5511⟩) (.leaf ⟨3756,2313,412,1978,-5459⟩) (.leaf ⟨3766,2342,462,1975,-5513⟩)) (.branch (.leaf ⟨3731,2232,330,2016,-5358⟩) (.leaf ⟨3741,2260,378,2009,-5410⟩) (.leaf ⟨3726,2208,345,2041,-5362⟩) (.leaf ⟨3737,2237,392,2035,-5412⟩)) (.branch (.leaf ⟨3751,2289,426,2005,-5461⟩) (.leaf ⟨3761,2316,476,2002,-5514⟩) (.leaf ⟨3746,2264,440,2031,-5463⟩) (.leaf ⟨3756,2291,489,2028,-5515⟩))) (.outside) (.branch (.branch (.leaf ⟨3722,2185,359,2066,-5365⟩) (.leaf ⟨3732,2213,406,2060,-5415⟩) (.outside) (.leaf ⟨3727,2189,419,2085,-5417⟩)) (.branch (.leaf ⟨3742,2240,454,2056,-5465⟩) (.leaf ⟨3752,2267,502,2054,-5516⟩) (.leaf ⟨3737,2216,467,2081,-5466⟩) (.leaf ⟨3747,2242,515,2079,-5517⟩)) (.branch (.outside) (.leaf ⟨3723,2166,433,2109,-5419⟩) (.outside) (.leaf ⟨3718,2143,446,2133,-5421⟩)) (.branch (.leaf ⟨3733,2192,480,2106,-5468⟩) (.leaf ⟨3743,2218,528,2104,-5517⟩) (.leaf ⟨3728,2168,493,2130,-5469⟩) (.leaf ⟨3738,2193,541,2129,-5518⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3858,2396,532,1960,-5594⟩) (.leaf ⟨3877,2448,638,1963,-5705⟩) (.leaf ⟨3850,2344,558,2014,-5594⟩) (.leaf ⟨3869,2395,663,2019,-5701⟩)) (.branch (.leaf ⟨3895,2498,748,1975,-5819⟩) (.leaf ⟨3914,2546,862,1994,-5935⟩) (.leaf ⟨3888,2443,772,2031,-5811⟩) (.leaf ⟨3906,2488,885,2052,-5923⟩)) (.branch (.leaf ⟨3842,2293,584,2066,-5593⟩) (.leaf ⟨3861,2342,687,2072,-5697⟩) (.leaf ⟨3834,2242,609,2117,-5592⟩) (.leaf ⟨3853,2289,711,2123,-5692⟩)) (.branch (.leaf ⟨3880,2388,795,2085,-5803⟩) (.leaf ⟨3899,2431,906,2107,-5910⟩) (.leaf ⟨3873,2333,817,2137,-5794⟩) (.leaf ⟨3892,2375,927,2159,-5897⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3723,2145,505,2154,-5470⟩) (.leaf ⟨3733,2169,553,2153,-5518⟩) (.leaf ⟨3719,2121,518,2178,-5471⟩) (.leaf ⟨3729,2145,565,2176,-5518⟩)) (.outside) (.branch (.leaf ⟨3714,2098,530,2201,-5472⟩) (.leaf ⟨3724,2121,577,2200,-5518⟩) (.outside) (.leaf ⟨3720,2098,588,2223,-5518⟩))) (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3716,2074,600,2245,-5518⟩) (.outside) (.leaf ⟨3711,2051,611,2267,-5518⟩)) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20031 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3826,2192,632,2166,-5590⟩) (.leaf ⟨3846,2237,733,2173,-5687⟩) (.leaf ⟨3819,2143,655,2213,-5588⟩) (.leaf ⟨3838,2186,754,2221,-5681⟩)) (.branch (.leaf ⟨3866,2280,838,2188,-5785⟩) (.leaf ⟨3885,2319,946,2210,-5884⟩) (.leaf ⟨3858,2227,858,2236,-5775⟩) (.leaf ⟨3877,2264,965,2259,-5870⟩)) (.branch (.leaf ⟨3811,2095,676,2259,-5585⟩) (.leaf ⟨3831,2136,775,2267,-5675⟩) (.leaf ⟨3804,2047,697,2302,-5582⟩) (.leaf ⟨3824,2086,794,2311,-5669⟩)) (.branch (.leaf ⟨3851,2174,877,2283,-5766⟩) (.leaf ⟨3870,2210,983,2305,-5857⟩) (.leaf ⟨3844,2123,895,2327,-5756⟩) (.leaf ⟨3863,2157,999,2350,-5844⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20032 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2432,2560⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20033 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3797,2000,717,2345,-5580⟩) (.leaf ⟨3817,2037,813,2354,-5663⟩) (.branch (.outside) (.leaf ⟨3710,1974,755,2377,-5597⟩) (.outside) (.outside)) (.leaf ⟨3810,1988,830,2395,-5657⟩)) (.branch (.leaf ⟨3837,2072,912,2370,-5747⟩) (.leaf ⟨3856,2104,1015,2393,-5830⟩) (.leaf ⟨3830,2021,929,2411,-5737⟩) (.leaf ⟨3849,2052,1030,2434,-5817⟩)) (.branch (.outside) (.leaf ⟨3803,1940,848,2434,-5651⟩) (.outside) (.leaf ⟨3795,1893,863,2472,-5644⟩)) (.branch (.leaf ⟨3823,1972,944,2450,-5727⟩) (.leaf ⟨3843,2000,1047,2473,-5804⟩) (.leaf ⟨3816,1922,961,2488,-5718⟩) (.leaf ⟨3836,1948,1062,2510,-5791⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3961,2835,887,1766,-6116⟩) (.leaf ⟨3978,2884,1015,1801,-6256⟩) (.leaf ⟨3954,2773,912,1834,-6101⟩) (.leaf ⟨3971,2820,1038,1870,-6235⟩)) (.branch (.leaf ⟨3994,2929,1146,1847,-6398⟩) (.leaf ⟨4010,2972,1281,1905,-6543⟩) (.leaf ⟨3987,2863,1168,1917,-6372⟩) (.leaf ⟨4003,2904,1301,1976,-6511⟩)) (.branch (.leaf ⟨3946,2711,936,1900,-6085⟩) (.leaf ⟨3963,2756,1060,1937,-6214⟩) (.leaf ⟨3939,2650,958,1963,-6069⟩) (.leaf ⟨3956,2693,1081,2001,-6193⟩)) (.branch (.leaf ⟨3980,2798,1188,1985,-6345⟩) (.leaf ⟨3996,2837,1320,2044,-6478⟩) (.leaf ⟨3973,2733,1208,2049,-6318⟩) (.leaf ⟨3990,2770,1339,2109,-6445⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20101 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4025,3011,1420,1977,-6690⟩) (.leaf ⟨4041,3047,1562,2063,-6837⟩) (.leaf ⟨4019,2941,1438,2049,-6650⟩) (.leaf ⟨4034,2975,1579,2135,-6790⟩)) (.branch (.leaf ⟨4056,3080,1708,2165,-6984⟩) (.leaf ⟨4070,3109,1858,2283,-7130⟩) (.leaf ⟨4050,3006,1724,2236,-6929⟩) (.leaf ⟨4065,3033,1872,2353,-7067⟩)) (.branch (.leaf ⟨4013,2872,1456,2117,-6611⟩) (.leaf ⟨4028,2905,1595,2203,-6743⟩) (.leaf ⟨4006,2804,1473,2182,-6571⟩) (.leaf ⟨4022,2834,1610,2267,-6697⟩)) (.branch (.leaf ⟨4044,2933,1738,2303,-6875⟩) (.leaf ⟨4059,2958,1885,2419,-7005⟩) (.leaf ⟨4038,2861,1752,2367,-6821⟩) (.leaf ⟨4054,2883,1898,2482,-6943⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3932,2590,980,2023,-6052⟩) (.leaf ⟨3949,2631,1102,2062,-6171⟩) (.leaf ⟨3924,2530,1001,2081,-6035⟩) (.leaf ⟨3942,2570,1121,2120,-6149⟩)) (.branch (.leaf ⟨3966,2669,1227,2111,-6291⟩) (.leaf ⟨3983,2704,1356,2171,-6412⟩) (.leaf ⟨3960,2606,1245,2169,-6264⟩) (.leaf ⟨3977,2639,1372,2230,-6379⟩)) (.branch (.leaf ⟨3917,2471,1021,2137,-6018⟩) (.leaf ⟨3935,2509,1140,2176,-6127⟩) (.leaf ⟨3910,2413,1040,2190,-6001⟩) (.leaf ⟨3928,2449,1157,2229,-6105⟩)) (.branch (.leaf ⟨3953,2544,1262,2225,-6237⟩) (.leaf ⟨3970,2575,1388,2285,-6346⟩) (.leaf ⟨3946,2482,1278,2279,-6209⟩) (.leaf ⟨3964,2511,1403,2338,-6313⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20103 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4000,2736,1488,2243,-6532⟩) (.leaf ⟨4016,2765,1624,2328,-6651⟩) (.leaf ⟨3994,2669,1503,2301,-6493⟩) (.leaf ⟨4010,2696,1639,2386,-6605⟩)) (.branch (.leaf ⟨4033,2789,1765,2427,-6768⟩) (.leaf ⟨4049,2809,1910,2540,-6883⟩) (.leaf ⟨4027,2718,1778,2483,-6716⟩) (.leaf ⟨4043,2733,1922,2594,-6823⟩)) (.branch (.leaf ⟨3988,2603,1518,2357,-6454⟩) (.leaf ⟨4004,2627,1652,2440,-6560⟩) (.leaf ⟨3981,2537,1531,2409,-6416⟩) (.leaf ⟨3999,2559,1665,2491,-6516⟩)) (.branch (.leaf ⟨4021,2646,1790,2536,-6664⟩) (.leaf ⟨4038,2657,1935,2645,-6764⟩) (.leaf ⟨4016,2574,1803,2585,-6613⟩) (.leaf ⟨4033,2579,1949,2692,-6707⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4085,3134,2012,2418,-7275⟩) (.leaf ⟨4100,3154,2170,2573,-7416⟩) (.leaf ⟨4080,3056,2024,2487,-7203⟩) (.leaf ⟨4095,3072,2182,2640,-7334⟩)) (.branch (.leaf ⟨4115,3164,2333,2748,-7551⟩) (.leaf ⟨4129,3161,2502,2944,-7680⟩) (.leaf ⟨4110,3077,2344,2811,-7460⟩) (.leaf ⟨4125,3065,2513,3003,-7578⟩)) (.branch (.leaf ⟨4075,2978,2037,2552,-7132⟩) (.leaf ⟨4090,2989,2193,2702,-7254⟩) (.leaf ⟨4070,2899,2049,2612,-7062⟩) (.leaf ⟨4086,2905,2205,2759,-7175⟩)) (.branch (.leaf ⟨4106,2988,2356,2870,-7370⟩) (.leaf ⟨4121,2965,2526,3058,-7478⟩) (.leaf ⟨4101,2895,2369,2924,-7282⟩) (.leaf ⟨4116,2858,2540,3107,-7381⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4143,3136,2676,3161,-7800⟩) (.leaf ⟨4157,3076,2856,3402,-7909⟩) (.leaf ⟨4139,3026,2688,3216,-7687⟩) (.leaf ⟨4153,2947,2868,3451,-7784⟩)) (.branch (.leaf ⟨4170,2968,3037,3667,-8004⟩) (.leaf ⟨4183,2799,3215,3957,-8081⟩) (.leaf ⟨4166,2814,3049,3708,-7867⟩) (.leaf ⟨4179,2615,3224,3988,-7933⟩)) (.branch (.leaf ⟨4135,2909,2702,3265,-7577⟩) (.leaf ⟨4149,2807,2883,3493,-7663⟩) (.leaf ⟨4131,2782,2718,3309,-7469⟩) (.leaf ⟨4145,2653,2900,3530,-7546⟩)) (.branch (.leaf ⟨4163,2645,3063,3742,-7735⟩) (.leaf ⟨4174,2415,3236,4013,-7790⟩) (.leaf ⟨4158,2459,3080,3772,-7607⟩) (.leaf ⟨4170,2196,3251,4033,-7651⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4065,2820,2061,2668,-6993⟩) (.leaf ⟨4081,2819,2218,2812,-7098⟩) (.leaf ⟨4060,2739,2073,2720,-6926⟩) (.leaf ⟨4076,2729,2232,2861,-7023⟩)) (.branch (.leaf ⟨4097,2797,2383,2973,-7196⟩) (.leaf ⟨4112,2743,2556,3152,-7286⟩) (.leaf ⟨4092,2692,2399,3018,-7112⟩) (.leaf ⟨4108,2615,2576,3192,-7194⟩)) (.branch (.leaf ⟨4055,2656,2087,2768,-6860⟩) (.leaf ⟨4071,2633,2248,2906,-6949⟩) (.leaf ⟨4050,2567,2103,2813,-6795⟩) (.leaf ⟨4067,2527,2269,2947,-6877⟩)) (.branch (.leaf ⟨4087,2576,2420,3059,-7031⟩) (.leaf ⟨4103,2472,2602,3228,-7104⟩) (.leaf ⟨4083,2446,2447,3096,-6952⟩) (.leaf ⟨4098,2309,2636,3260,-7017⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4127,2642,2737,3348,-7365⟩) (.leaf ⟨4141,2482,2921,3562,-7432⟩) (.leaf ⟨4122,2485,2761,3382,-7264⟩) (.leaf ⟨4136,2290,2948,3590,-7322⟩)) (.branch (.leaf ⟨4153,2254,3102,3796,-7484⟩) (.leaf ⟨4165,1957,3270,4048,-7518⟩) (.leaf ⟨4148,2026,3129,3815,-7364⟩) (.leaf ⟨4159,1696,3293,4058,-7390⟩)) (.branch (.leaf ⟨4118,2308,2792,3412,-7166⟩) (.leaf ⟨4131,2075,2981,3613,-7215⟩) (.leaf ⟨4112,2107,2831,3438,-7071⟩) (.leaf ⟨4125,1835,3024,3632,-7113⟩)) (.branch (.leaf ⟨4142,1775,3162,3830,-7250⟩) (.leaf ⟨4152,1414,3323,4063,-7267⟩) (.leaf ⟨4136,1499,3204,3841,-7139⟩) (.leaf ⟨4145,1110,3360,4065,-7149⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3903,2356,1058,2241,-5983⟩) (.leaf ⟨3922,2390,1174,2280,-6083⟩) (.leaf ⟨3896,2299,1076,2290,-5966⟩) (.leaf ⟨3915,2331,1190,2329,-6061⟩)) (.branch (.leaf ⟨3940,2421,1293,2329,-6182⟩) (.leaf ⟨3958,2448,1417,2389,-6281⟩) (.leaf ⟨3933,2360,1308,2378,-6156⟩) (.leaf ⟨3951,2386,1431,2436,-6249⟩)) (.branch (.leaf ⟨3889,2243,1092,2336,-5948⟩) (.leaf ⟨3908,2274,1205,2375,-6039⟩) (.leaf ⟨3883,2188,1107,2381,-5931⟩) (.leaf ⟨3902,2216,1220,2420,-6017⟩)) (.branch (.leaf ⟨3927,2300,1323,2424,-6129⟩) (.leaf ⟨3945,2323,1444,2481,-6218⟩) (.leaf ⟨3920,2241,1337,2467,-6103⟩) (.leaf ⟨3939,2261,1458,2524,-6187⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20121 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3975,2472,1545,2458,-6378⟩) (.leaf ⟨3993,2490,1678,2539,-6472⟩) (.leaf ⟨3969,2406,1558,2505,-6340⟩) (.leaf ⟨3987,2421,1691,2584,-6429⟩)) (.branch (.leaf ⟨4010,2500,1817,2631,-6563⟩) (.leaf ⟨4027,2531,1942,2736,-6650⟩) (.leaf ⟨4004,2448,1814,2675,-6515⟩) (.leaf ⟨4022,2409,1984,2777,-6596⟩)) (.branch (.leaf ⟨3963,2341,1572,2548,-6304⟩) (.leaf ⟨3981,2349,1706,2626,-6387⟩) (.leaf ⟨3957,2273,1587,2590,-6268⟩) (.leaf ⟨3975,2274,1725,2666,-6346⟩)) (.branch (.leaf ⟨3999,2343,1851,2715,-6467⟩) (.leaf ⟨4017,2311,2010,2815,-6542⟩) (.leaf ⟨3993,2316,1827,2752,-6421⟩) (.leaf ⟨4011,2327,1959,2849,-6490⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20122 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3876,2133,1123,2423,-5914⟩) (.leaf ⟨3895,2159,1234,2462,-5996⟩) (.leaf ⟨3869,2079,1138,2464,-5897⟩) (.leaf ⟨3888,2103,1249,2501,-5975⟩)) (.branch (.leaf ⟨3914,2181,1351,2508,-6077⟩) (.leaf ⟨3932,2197,1473,2564,-6156⟩) (.leaf ⟨3907,2121,1366,2547,-6052⟩) (.leaf ⟨3926,2131,1491,2602,-6127⟩)) (.branch (.leaf ⟨3862,2027,1148,2502,-5880⟩) (.leaf ⟨3881,2050,1256,2539,-5954⟩) (.leaf ⟨3855,1975,1160,2539,-5863⟩) (.leaf ⟨3875,1996,1266,2575,-5934⟩)) (.branch (.leaf ⟨3901,2059,1384,2584,-6027⟩) (.leaf ⟨3920,2061,1514,2637,-6098⟩) (.leaf ⟨3894,2015,1376,2619,-6003⟩) (.leaf ⟨3913,2032,1488,2671,-6070⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20123 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3951,2203,1605,2628,-6233⟩) (.leaf ⟨3969,2239,1706,2703,-6306⟩) (.leaf ⟨3945,2128,1628,2665,-6199⟩) (.leaf ⟨3963,2177,1713,2737,-6267⟩)) (.branch (.leaf ⟨3988,2252,1833,2787,-6375⟩) (.leaf ⟨4006,2260,1963,2881,-6439⟩) (.leaf ⟨3982,2188,1838,2819,-6331⟩) (.leaf ⟨4001,2195,1967,2911,-6390⟩)) (.branch (.leaf ⟨3939,2104,1598,2699,-6165⟩) (.leaf ⟨3957,2116,1718,2769,-6229⟩) (.leaf ⟨3932,2045,1604,2731,-6133⟩) (.leaf ⟨3951,2055,1723,2799,-6192⟩)) (.branch (.leaf ⟨3976,2124,1842,2849,-6289⟩) (.leaf ⟨3995,2130,1969,2937,-6343⟩) (.leaf ⟨3970,2062,1845,2876,-6247⟩) (.leaf ⟨3990,2066,1971,2962,-6297⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20130 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4045,2471,2123,2854,-6732⟩) (.leaf ⟨4062,2409,2296,2985,-6808⟩) (.leaf ⟨4040,2364,2150,2892,-6671⟩) (.leaf ⟨4057,2274,2332,3019,-6740⟩)) (.branch (.leaf ⟨4078,2297,2482,3129,-6875⟩) (.leaf ⟨4093,2122,2680,3288,-6933⟩) (.leaf ⟨4073,2125,2529,3159,-6800⟩) (.leaf ⟨4087,1907,2736,3312,-6852⟩)) (.branch (.leaf ⟨4034,2403,2091,2926,-6611⟩) (.leaf ⟨4052,2116,2380,3050,-6674⟩) (.leaf ⟨4029,2334,2095,2958,-6554⟩) (.leaf ⟨4046,1930,2445,3077,-6610⟩)) (.branch (.leaf ⟨4067,1924,2590,3185,-6728⟩) (.leaf ⟨4081,1661,2809,3334,-6773⟩) (.leaf ⟨4062,1691,2671,3209,-6659⟩) (.leaf ⟨4075,1382,2900,3352,-6697⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20131 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4107,1878,2881,3460,-6980⟩) (.leaf ⟨4119,1567,3078,3647,-7014⟩) (.leaf ⟨4100,1620,2945,3479,-6892⟩) (.leaf ⟨4112,1272,3143,3659,-6919⟩)) (.branch (.leaf ⟨4129,1199,3256,3848,-7033⟩) (.leaf ⟨4136,787,3405,4063,-7036⟩) (.leaf ⟨4120,876,3318,3852,-6931⟩) (.leaf ⟨4127,447,3457,4058,-6927⟩)) (.branch (.leaf ⟨4094,1332,3024,3494,-6807⟩) (.leaf ⟨4103,951,3223,3667,-6828⟩) (.leaf ⟨4086,1015,3120,3506,-6725⟩) (.leaf ⟨4094,608,3314,3673,-6740⟩)) (.branch (.leaf ⟨4111,533,3390,3853,-6834⟩) (.leaf ⟨4117,97,3516,4050,-6824⟩) (.leaf ⟨4101,178,3470,3850,-6741⟩) (.leaf ⟨4116,-259,3579,4039,-6725⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20132 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4024,2266,2097,2986,-6498⟩) (.leaf ⟨4041,1711,2531,3102,-6549⟩) (.leaf ⟨4019,1723,2391,3012,-6443⟩) (.leaf ⟨4035,1457,2641,3124,-6489⟩)) (.branch (.leaf ⟨4055,1423,2772,3229,-6591⟩) (.leaf ⟨4067,1072,3011,3367,-6624⟩) (.leaf ⟨4048,1123,2896,3246,-6527⟩) (.leaf ⟨4059,736,3140,3379,-6554⟩)) (.branch (.leaf ⟨4014,1485,2507,3036,-6391⟩) (.leaf ⟨4028,1169,2776,3144,-6432⟩) (.leaf ⟨4008,1212,2649,3057,-6341⟩) (.leaf ⟨4021,853,2931,3161,-6377⟩)) (.branch (.leaf ⟨4040,795,3040,3261,-6464⟩) (.leaf ⟨4050,383,3280,3389,-6487⟩) (.leaf ⟨4031,451,3195,3274,-6405⟩) (.leaf ⟨4039,27,3424,3396,-6423⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20133 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4077,674,3231,3515,-6646⟩) (.leaf ⟨4084,250,3416,3675,-6656⟩) (.leaf ⟨4067,317,3353,3522,-6571⟩) (.leaf ⟨4078,-114,3524,3675,-6576⟩)) (.branch (.leaf ⟨4098,-184,3556,3845,-6651⟩) (.leaf ⟨4118,-613,3643,4025,-6631⟩) (.leaf ⟨4101,-542,3642,3837,-6566⟩) (.leaf ⟨4119,-956,3705,4009,-6541⟩)) (.branch (.leaf ⟨4058,-45,3480,3526,-6499⟩) (.leaf ⟨4083,-472,3630,3672,-6499⟩) (.leaf ⟨4064,-399,3604,3527,-6430⟩) (.leaf ⟨4085,-815,3728,3667,-6426⟩)) (.branch (.leaf ⟨4103,-887,3724,3827,-6485⟩) (.leaf ⟨4119,-1283,3761,3991,-6455⟩) (.leaf ⟨4103,-1212,3795,3815,-6407⟩) (.leaf ⟨4117,-1587,3807,3971,-6374⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20300 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3849,1923,1172,2574,-5847⟩) (.leaf ⟨3868,1943,1276,2609,-5914⟩) (.leaf ⟨3842,1872,1182,2607,-5832⟩) (.leaf ⟨3862,1890,1285,2642,-5895⟩)) (.branch (.leaf ⟨3888,1960,1384,2652,-5980⟩) (.leaf ⟨3907,1975,1495,2702,-6042⟩) (.leaf ⟨3881,1906,1392,2683,-5957⟩) (.leaf ⟨3901,1919,1501,2732,-6016⟩)) (.branch (.leaf ⟨3835,1821,1191,2639,-5816⟩) (.leaf ⟨3855,1838,1293,2672,-5877⟩) (.leaf ⟨3828,1771,1200,2668,-5802⟩) (.leaf ⟨3848,1787,1301,2701,-5859⟩)) (.branch (.leaf ⟨3875,1852,1398,2712,-5935⟩) (.leaf ⟨3894,1864,1506,2759,-5990⟩) (.leaf ⟨3868,1799,1404,2740,-5913⟩) (.leaf ⟨3888,1809,1511,2785,-5965⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20301 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3926,1986,1609,2760,-6101⟩) (.leaf ⟨3946,1995,1727,2826,-6157⟩) (.leaf ⟨3920,1929,1614,2788,-6071⟩) (.leaf ⟨3940,1936,1730,2852,-6122⟩)) (.branch (.leaf ⟨3965,2001,1848,2901,-6208⟩) (.leaf ⟨3985,2003,1972,2984,-6253⟩) (.leaf ⟨3959,1940,1849,2924,-6169⟩) (.leaf ⟨3980,1941,1972,3004,-6210⟩)) (.branch (.leaf ⟨3914,1872,1618,2814,-6042⟩) (.leaf ⟨3933,1877,1732,2875,-6089⟩) (.leaf ⟨3908,1816,1621,2838,-6013⟩) (.leaf ⟨3928,1820,1734,2897,-6058⟩)) (.branch (.leaf ⟨3954,1880,1850,2945,-6132⟩) (.leaf ⟨3974,674,2859,3021,-6170⟩) (.leaf ⟨3949,1821,1850,2964,-6097⟩) (.leaf ⟨3965,381,3024,3037,-6131⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20302 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3821,1722,1208,2697,-5789⟩) (.leaf ⟨3841,1736,1307,2728,-5842⟩) (.leaf ⟨3815,1674,1215,2723,-5777⟩) (.leaf ⟨3835,1686,1313,2753,-5826⟩)) (.branch (.leaf ⟨3861,1747,1409,2765,-5893⟩) (.leaf ⟨3881,1755,1515,2809,-5942⟩) (.leaf ⟨3855,1696,1414,2789,-5874⟩) (.leaf ⟨3875,1702,1518,2832,-5919⟩)) (.branch (.leaf ⟨3808,1626,1222,2749,-5763⟩) (.leaf ⟨3828,1637,1318,2777,-5811⟩) (.outside) (.leaf ⟨3821,1588,1322,2800,-5799⟩)) (.branch (.leaf ⟨3848,1645,1418,2812,-5856⟩) (.leaf ⟨3868,1650,1520,2852,-5898⟩) (.leaf ⟨3841,1595,1420,2833,-5839⟩) (.leaf ⟨3862,1598,1521,2872,-5878⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20303 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3901,1761,1623,2860,-5986⟩) (.leaf ⟨3922,1763,1735,2917,-6027⟩) (.leaf ⟨3895,1706,1625,2880,-5961⟩) (.leaf ⟨3916,1707,1735,2935,-5998⟩)) (.branch (.leaf ⟨3943,1762,1849,2981,-6063⟩) (.leaf ⟨3953,108,3161,3051,-6094⟩) (.leaf ⟨3934,224,3016,2996,-6031⟩) (.leaf ⟨3949,-132,3259,3064,-6059⟩)) (.branch (.leaf ⟨3889,1652,1625,2899,-5936⟩) (.leaf ⟨3911,1651,1734,2951,-5971⟩) (.leaf ⟨3883,1599,1625,2916,-5914⟩) (.leaf ⟨3900,128,2948,2966,-5945⟩)) (.branch (.leaf ⟨3920,1,3108,3010,-6001⟩) (.leaf ⟨3947,-335,3314,3075,-6025⟩) (.leaf ⟨3919,-187,3158,3022,-5972⟩) (.leaf ⟨3942,-498,3327,3084,-5994⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20310 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4002,912,2812,3075,-6292⟩) (.leaf ⟨4013,522,3097,3175,-6324⟩) (.leaf ⟨3994,597,2985,3092,-6245⟩) (.leaf ⟨4003,192,3260,3188,-6273⟩)) (.branch (.leaf ⟨4021,106,3351,3284,-6348⟩) (.leaf ⟨4043,-317,3559,3401,-6361⟩) (.leaf ⟨4022,-224,3493,3292,-6293⟩) (.leaf ⟨4047,-636,3674,3404,-6302⟩)) (.branch (.leaf ⟨3984,285,3150,3106,-6201⟩) (.leaf ⟨3998,-120,3404,3198,-6225⟩) (.leaf ⟨3973,-8,3292,3118,-6159⟩) (.leaf ⟨4001,-400,3514,3207,-6179⟩)) (.branch (.leaf ⟨4025,-524,3608,3298,-6240⟩) (.leaf ⟨4047,-918,3758,3405,-6246⟩) (.leaf ⟨4025,-785,3686,3302,-6190⟩) (.leaf ⟨4044,-1158,3807,3405,-6193⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20311 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4067,-732,3713,3527,-6364⟩) (.leaf ⟨4086,-1131,3810,3660,-6356⟩) (.leaf ⟨4067,-1034,3800,3524,-6302⟩) (.leaf ⟨4084,-1415,3871,3652,-6289⟩)) (.branch (.leaf ⟨4101,-1510,3852,3801,-6334⟩) (.leaf ⟨4114,-1865,3840,3949,-6297⟩) (.leaf ⟨4098,-1775,3889,3786,-6264⟩) (.leaf ⟨4109,-2113,3856,3926,-6225⟩)) (.branch (.leaf ⟨4065,-1297,3857,3520,-6242⟩) (.leaf ⟨4080,-1660,3904,3641,-6227⟩) (.leaf ⟨4060,-1518,3880,3514,-6186⟩) (.leaf ⟨4074,-1865,3907,3629,-6167⟩)) (.branch (.leaf ⟨4092,-2005,3902,3769,-6198⟩) (.leaf ⟨4102,-2329,3854,3902,-6156⟩) (.leaf ⟨4085,-2197,3890,3750,-6136⟩) (.leaf ⟨4094,-2512,3830,3876,-6092⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20312 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3976,-268,3397,3129,-6118⟩) (.leaf ⟨4000,-640,3584,3214,-6135⟩) (.leaf ⟨3975,-487,3458,3138,-6079⟩) (.leaf ⟨3996,-835,3611,3219,-6093⟩)) (.branch (.leaf ⟨4021,-1002,3723,3305,-6143⟩) (.leaf ⟨4038,-1353,3818,3402,-6143⟩) (.leaf ⟨4014,-1174,3721,3306,-6099⟩) (.leaf ⟨4029,-1506,3792,3399,-6096⟩)) (.branch (.leaf ⟨3970,-665,3477,3146,-6043⟩) (.leaf ⟨3988,-988,3599,3222,-6054⟩) (.leaf ⟨3962,-804,3458,3152,-6009⟩) (.leaf ⟨3978,-1105,3555,3225,-6018⟩)) (.branch (.leaf ⟨4004,-1306,3685,3305,-6057⟩) (.leaf ⟨4018,-1620,3736,3393,-6052⟩) (.leaf ⟨3993,-1403,3620,3303,-6019⟩) (.leaf ⟨4005,-1702,3656,3387,-6012⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20313 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4053,-1696,3869,3506,-6133⟩) (.leaf ⟨4065,-2029,3880,3616,-6112⟩) (.leaf ⟨4042,-1833,3826,3497,-6083⟩) (.leaf ⟨4054,-2154,3825,3601,-6060⟩)) (.branch (.leaf ⟨4075,-2351,3852,3730,-6078⟩) (.leaf ⟨4084,-2660,3784,3849,-6032⟩) (.leaf ⟨4064,-2468,3788,3709,-6024⟩) (.leaf ⟨4072,-2772,3716,3822,-5976⟩)) (.branch (.leaf ⟨4030,-1933,3756,3487,-6037⟩) (.leaf ⟨4041,-2243,3745,3585,-6012⟩) (.leaf ⟨4017,-2001,3665,3475,-5995⟩) (.leaf ⟨4027,-2302,3646,3568,-5968⟩)) (.branch (.leaf ⟨4050,-2550,3702,3687,-5975⟩) (.leaf ⟨4060,-2850,3627,3793,-5925⟩) (.leaf ⟨4036,-2601,3598,3665,-5929⟩) (.leaf ⟨4045,-2897,3521,3765,-5878⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3814,1540,1326,2821,-5784⟩) (.outside) (.outside)) (.branch (.leaf ⟨3835,1545,1423,2853,-5824⟩) (.leaf ⟨3856,1547,1522,2890,-5860⟩) (.leaf ⟨3828,1497,1424,2871,-5810⟩) (.leaf ⟨3849,1497,1522,2906,-5843⟩)) (.outside) (.branch (.leaf ⟨3822,1449,1425,2888,-5795⟩) (.leaf ⟨3843,1448,1521,2922,-5828⟩) (.leaf ⟨3815,1401,1425,2905,-5779⟩) (.leaf ⟨3831,67,2678,2936,-5815⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3877,1547,1625,2932,-5892⟩) (.leaf ⟨3889,-47,2995,2980,-5922⟩) (.leaf ⟨3866,81,2830,2946,-5874⟩) (.leaf ⟨3885,-191,3005,2992,-5900⟩)) (.branch (.leaf ⟨3914,-339,3168,3033,-5946⟩) (.leaf ⟨3934,-626,3305,3092,-5965⟩) (.leaf ⟨3906,-459,3146,3043,-5921⟩) (.leaf ⟨3924,-725,3257,3099,-5938⟩)) (.branch (.leaf ⟨3855,-55,2841,2960,-5857⟩) (.leaf ⟨3877,-305,2984,3003,-5880⟩) (.leaf ⟨3848,-165,2823,2972,-5842⟩) (.leaf ⟨3867,-396,2942,3013,-5863⟩)) (.branch (.leaf ⟨3896,-553,3100,3051,-5900⟩) (.leaf ⟨3912,-800,3190,3104,-5915⟩) (.leaf ⟨3884,-627,3037,3059,-5881⟩) (.leaf ⟨3899,-858,3111,3109,-5895⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨3818,-39,2664,2949,-5801⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3839,-254,2785,2984,-5828⟩) (.leaf ⟨3856,-468,2884,3022,-5849⟩) (.leaf ⟨3828,-325,2732,2994,-5815⟩) (.leaf ⟨3844,-526,2816,3031,-5838⟩)) (.branch (.leaf ⟨3871,-684,2963,3065,-5866⟩) (.leaf ⟨3885,-902,3024,3113,-5879⟩) (.leaf ⟨3858,-729,2882,3072,-5855⟩) (.leaf ⟨3871,-936,2934,3117,-5868⟩)) (.branch (.leaf ⟨3817,-383,2671,3004,-5802⟩) (.leaf ⟨3831,-572,2742,3039,-5828⟩) (.outside) (.leaf ⟨3818,-610,2665,3046,-5818⟩)) (.branch (.leaf ⟨3845,-765,2799,3077,-5846⟩) (.leaf ⟨3856,-962,2842,3120,-5861⟩) (.leaf ⟨3831,-794,2714,3083,-5840⟩) (.leaf ⟨3842,-984,2751,3124,-5858⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20330 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3951,-910,3410,3156,-5978⟩) (.leaf ⟨3966,-1191,3486,3226,-5985⟩) (.leaf ⟨3939,-989,3341,3160,-5950⟩) (.leaf ⟨3953,-1254,3400,3225,-5955⟩)) (.branch (.leaf ⟨3979,-1473,3535,3300,-5984⟩) (.leaf ⟨3991,-1757,3559,3379,-5975⟩) (.leaf ⟨3965,-1521,3436,3296,-5953⟩) (.leaf ⟨3976,-1793,3450,3371,-5943⟩)) (.branch (.leaf ⟨3926,-1048,3257,3162,-5925⟩) (.leaf ⟨3938,-1298,3303,3224,-5929⟩) (.leaf ⟨3912,-1092,3165,3164,-5904⟩) (.leaf ⟨3923,-1330,3201,3223,-5908⟩)) (.branch (.leaf ⟨3949,-1553,3329,3291,-5927⟩) (.leaf ⟨3960,-1813,3336,3362,-5916⟩) (.leaf ⟨3934,-1574,3219,3286,-5905⟩) (.leaf ⟨3943,-1823,3219,3353,-5895⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20331 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4001,-2045,3558,3463,-5957⟩) (.leaf ⟨4011,-2335,3533,3551,-5929⟩) (.leaf ⟨3986,-2069,3442,3450,-5924⟩) (.leaf ⟨3995,-2350,3412,3533,-5895⟩)) (.branch (.leaf ⟨4020,-2627,3482,3642,-5889⟩) (.leaf ⟨4030,-2918,3403,3736,-5836⟩) (.leaf ⟨4004,-2633,3357,3619,-5854⟩) (.leaf ⟨4013,-2917,3278,3707,-5800⟩)) (.branch (.leaf ⟨3969,-2079,3322,3437,-5897⟩) (.leaf ⟨3977,-2350,3287,3515,-5867⟩) (.leaf ⟨3952,-2079,3200,3424,-5876⟩) (.leaf ⟨3960,-2340,3161,3497,-5846⟩)) (.branch (.leaf ⟨3987,-2625,3229,3595,-5824⟩) (.leaf ⟨3996,-2901,3148,3678,-5769⟩) (.leaf ⟨3969,-2606,3100,3573,-5802⟩) (.leaf ⟨3978,-2873,3018,3650,-5745⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20332 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3897,-1124,3068,3165,-5888⟩) (.leaf ⟨3908,-1352,3096,3221,-5892⟩) (.leaf ⟨3882,-1148,2970,3166,-5877⟩) (.leaf ⟨3892,-1366,2991,3219,-5882⟩)) (.branch (.leaf ⟨3918,-1585,3107,3281,-5890⟩) (.leaf ⟨3927,-1826,3102,3344,-5880⟩) (.leaf ⟨3902,-1591,2997,3276,-5881⟩) (.leaf ⟨3910,-1822,2987,3336,-5873⟩)) (.branch (.leaf ⟨3867,-1166,2872,3167,-5871⟩) (.leaf ⟨3877,-1376,2887,3218,-5878⟩) (.leaf ⟨3852,-1179,2775,3169,-5871⟩) (.leaf ⟨3861,-1382,2785,3217,-5881⟩)) (.branch (.leaf ⟨3886,-1592,2888,3272,-5879⟩) (.leaf ⟨3894,-1815,2874,3329,-5873⟩) (.leaf ⟨3870,-1590,2782,3269,-5885⟩) (.leaf ⟨3877,-1805,2765,3324,-5883⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20333 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3935,-2072,3078,3411,-5861⟩) (.leaf ⟨3943,-2324,3036,3480,-5831⟩) (.leaf ⟨3918,-2060,2959,3399,-5855⟩) (.leaf ⟨3925,-2302,2914,3465,-5826⟩)) (.branch (.leaf ⟨3951,-2580,2973,3551,-5787⟩) (.leaf ⟨3959,-2838,2890,3623,-5729⟩) (.leaf ⟨3933,-2548,2849,3531,-5781⟩) (.leaf ⟨3941,-2797,2764,3598,-5721⟩)) (.branch (.leaf ⟨3901,-2044,2843,3389,-5858⟩) (.leaf ⟨3908,-2277,2795,3451,-5829⟩) (.leaf ⟨3884,-2025,2731,3381,-5871⟩) (.leaf ⟨3890,-2250,2681,3440,-5845⟩)) (.branch (.leaf ⟨3915,-2514,2729,3513,-5785⟩) (.leaf ⟨3923,-2754,2643,3575,-5722⟩) (.leaf ⟨3898,-2480,2613,3498,-5798⟩) (.leaf ⟨3905,-2708,2525,3555,-5733⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21000 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4194,2559,3380,4271,-8139⟩) (.leaf ⟨4203,2248,3522,4611,-8172⟩) (.leaf ⟨4190,2346,3385,4291,-7978⟩) (.leaf ⟨4199,2006,3520,4618,-8000⟩)) (.branch (.leaf ⟨4211,1867,3630,4975,-8178⟩) (.leaf ⟨4217,1427,3694,5363,-8151⟩) (.leaf ⟨4206,1603,3619,4967,-7994⟩) (.leaf ⟨4211,1147,3671,5338,-7956⟩)) (.branch (.leaf ⟨4185,2115,3392,4305,-7824⟩) (.leaf ⟨4193,1748,3519,4619,-7834⟩) (.leaf ⟨4180,1865,3401,4314,-7675⟩) (.leaf ⟨4188,1473,3521,4615,-7676⟩)) (.branch (.leaf ⟨4200,1324,3608,4954,-7818⟩) (.leaf ⟨4205,855,3648,5308,-7770⟩) (.leaf ⟨4193,1032,3599,4935,-7649⟩) (.leaf ⟨4198,553,3626,5273,-7593⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21001 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.leaf ⟨4267,534,3662,5960,-7934⟩) (.leaf ⟨4271,-563,3391,6829,-7624⟩) (.leaf ⟨4249,-59,3576,5841,-7535⟩) (.leaf ⟨4273,-1115,3249,6618,-7200⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21002 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4174,1597,3414,4318,-7532⟩) (.leaf ⟨4181,1183,3525,4607,-7524⟩) (.leaf ⟨4167,1309,3431,4317,-7396⟩) (.leaf ⟨4173,877,3532,4594,-7378⟩)) (.branch (.leaf ⟨4186,727,3591,4912,-7489⟩) (.leaf ⟨4190,244,3605,5234,-7424⟩) (.leaf ⟨4178,413,3585,4886,-7335⟩) (.leaf ⟨4183,-72,3584,5192,-7264⟩)) (.branch (.leaf ⟨4160,1004,3453,4313,-7264⟩) (.leaf ⟨4165,558,3542,4577,-7239⟩) (.leaf ⟨4151,682,3481,4304,-7139⟩) (.leaf ⟨4156,228,3557,4556,-7107⟩)) (.branch (.leaf ⟨4169,90,3582,4855,-7189⟩) (.leaf ⟨4183,-389,3565,5146,-7111⟩) (.leaf ⟨4167,-238,3580,4821,-7051⟩) (.leaf ⟨4182,-707,3545,5098,-6967⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21003 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.leaf ⟨4256,-661,3488,5709,-7177⟩) (.leaf ⟨4275,-1646,3104,6399,-6825⟩) (.branch (.leaf ⟨4196,-869,3486,5448,-7002⟩) (.leaf ⟨4207,-1341,3341,5758,-6859⟩) (.leaf ⟨4195,-1169,3449,5383,-6853⟩) (.leaf ⟨4204,-1617,3289,5676,-6707⟩)) (.branch (.leaf ⟨4215,-1798,3128,6073,-6681⟩) (.leaf ⟨4221,-2231,2845,6388,-6465⟩) (.leaf ⟨4212,-2044,3062,5972,-6527⟩) (.leaf ⟨4216,-2446,2769,6267,-6311⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4142,347,3514,4292,-7019⟩) (.leaf ⟨4150,-108,3574,4532,-6981⟩) (.leaf ⟨4132,2,3551,4276,-6905⟩) (.leaf ⟨4151,-447,3593,4506,-6861⟩)) (.branch (.leaf ⟨4167,-566,3579,4785,-6919⟩) (.leaf ⟨4181,-1019,3526,5047,-6830⟩) (.leaf ⟨4166,-891,3579,4746,-6793⟩) (.leaf ⟨4179,-1323,3507,4994,-6700⟩)) (.branch (.leaf ⟨4134,-346,3592,4258,-6795⟩) (.leaf ⟨4151,-783,3613,4477,-6746⟩) (.leaf ⟨4135,-691,3634,4237,-6691⟩) (.leaf ⟨4150,-1111,3633,4445,-6638⟩)) (.branch (.leaf ⟨4165,-1208,3578,4704,-6674⟩) (.leaf ⟨4176,-1615,3486,4939,-6578⟩) (.leaf ⟨4163,-1512,3576,4661,-6562⟩) (.leaf ⟨4173,-1892,3464,4883,-6462⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4192,-1459,3412,5317,-6712⟩) (.leaf ⟨4201,-1880,3236,5593,-6564⟩) (.leaf ⟨4189,-1737,3375,5249,-6580⟩) (.leaf ⟨4197,-2129,3183,5509,-6429⟩)) (.branch (.leaf ⟨4207,-2277,2996,5871,-6383⟩) (.leaf ⟨4211,-2644,2693,6147,-6167⟩) (.leaf ⟨4202,-2494,2931,5769,-6248⟩) (.leaf ⟨4206,-2827,2619,6028,-6033⟩)) (.branch (.leaf ⟨4185,-2001,3336,5180,-6455⟩) (.leaf ⟨4192,-2362,3130,5424,-6303⟩) (.leaf ⟨4181,-2249,3297,5110,-6337⟩) (.leaf ⟨4187,-2579,3076,5340,-6185⟩)) (.branch (.leaf ⟨4197,-2694,2866,5669,-6121⟩) (.leaf ⟨4199,-2993,2547,5910,-5909⟩) (.leaf ⟨4191,-2879,2803,5568,-6003⟩) (.leaf ⟨4192,-3144,2478,5793,-5792⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4135,-1029,3674,4214,-6592⟩) (.leaf ⟨4149,-1426,3650,4412,-6535⟩) (.leaf ⟨4134,-1352,3711,4189,-6498⟩) (.leaf ⟨4146,-1724,3663,4376,-6437⟩)) (.branch (.leaf ⟨4160,-1801,3571,4616,-6456⟩) (.leaf ⟨4169,-2153,3439,4826,-6354⟩) (.leaf ⟨4156,-2073,3563,4570,-6355⟩) (.leaf ⟨4164,-2397,3412,4768,-6251⟩)) (.branch (.leaf ⟨4132,-1656,3742,4162,-6409⟩) (.leaf ⟨4143,-2004,3671,4340,-6345⟩) (.leaf ⟨4129,-1937,3765,4133,-6325⟩) (.leaf ⟨4138,-2262,3672,4301,-6258⟩)) (.branch (.leaf ⟨4151,-2326,3550,4523,-6260⟩) (.leaf ⟨4158,-2623,3382,4709,-6155⟩) (.leaf ⟨4145,-2561,3533,4474,-6171⟩) (.leaf ⟨4151,-2833,3350,4650,-6064⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4176,-2480,3256,5040,-6227⟩) (.leaf ⟨4181,-2779,3022,5255,-6074⟩) (.leaf ⟨4170,-2694,3213,4969,-6123⟩) (.leaf ⟨4174,-2964,2969,5171,-5970⟩)) (.branch (.leaf ⟨4184,-3047,2740,5469,-5893⟩) (.leaf ⟨4185,-3280,2411,5678,-5684⟩) (.leaf ⟨4176,-3202,2679,5370,-5791⟩) (.leaf ⟨4176,-3404,2346,5565,-5585⟩)) (.branch (.leaf ⟨4163,-2893,3170,4898,-6026⟩) (.leaf ⟨4166,-3134,2915,5086,-5873⟩) (.leaf ⟨4155,-3077,3125,4827,-5935⟩) (.leaf ⟨4158,-3292,2862,5003,-5783⟩)) (.branch (.leaf ⟨4168,-3343,2620,5273,-5695⟩) (.leaf ⟨4168,-3516,2285,5453,-5492⟩) (.leaf ⟨4159,-3474,2561,5176,-5607⟩) (.leaf ⟨4159,-3619,2226,5344,-5406⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21110 : BoxCovered ⟨⟨-512,-256⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4274,-3885,-60,5368,-8496⟩) (.leaf ⟨4282,-3727,-78,4858,-8781⟩) (.leaf ⟨4274,-3869,-71,5234,-8105⟩) (.leaf ⟨4283,-3691,-99,4720,-8359⟩)) (.branch (.leaf ⟨4290,-3400,-84,4328,-9082⟩) (.leaf ⟨4295,-2927,-55,0,0⟩) (.leaf ⟨4290,-3335,-119,4186,-8639⟩) (.leaf ⟨4296,-2843,-106,3635,-8939⟩)) (.branch (.leaf ⟨4274,-3850,-83,5100,-7683⟩) (.leaf ⟨4283,-3647,-123,4581,-7910⟩) (.leaf ⟨4274,-3825,-99,4964,-7230⟩) (.leaf ⟨4284,-3594,-153,4438,-7423⟩)) (.branch (.leaf ⟨4291,-3263,-160,4037,-8156⟩) (.leaf ⟨4297,-2756,-166,3476,-8426⟩) (.leaf ⟨4291,-3183,-210,3885,-7648⟩) (.leaf ⟨4298,-2664,-235,3309,-7881⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21111 : BoxCovered ⟨⟨-256,0⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.leaf ⟨4306,0,0,2875,-9667⟩) (.leaf ⟨4306,0,0,1802,-10434⟩) (.branch (.leaf ⟨4302,-2197,-123,2902,-8714⟩) (.leaf ⟨4305,-1630,-27,2325,-9024⟩) (.leaf ⟨4302,-2103,-214,2721,-8146⟩) (.leaf ⟨4305,-1534,-140,2125,-8426⟩)) (.leaf ⟨4306,0,0,1356,-9207⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21112 : BoxCovered ⟨⟨-512,-256⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4274,-3923,-88,4828,-6748⟩) (.leaf ⟨4284,-3531,-191,4293,-6914⟩) (.leaf ⟨4274,-3913,-96,4690,-6239⟩) (.leaf ⟨4284,-3458,-238,4146,-6378⟩)) (.branch (.leaf ⟨4292,-3096,-269,3728,-7103⟩) (.leaf ⟨4298,-2569,-316,3139,-7315⟩) (.leaf ⟨4292,-3002,-339,3569,-6540⟩) (.leaf ⟨4298,-2471,-408,2965,-6725⟩)) (.branch (.leaf ⟨4273,-3706,-173,4553,-5715⟩) (.leaf ⟨4283,-3374,-296,4000,-5830⟩) (.leaf ⟨4273,-3645,-215,4418,-5166⟩) (.leaf ⟨4283,-3281,-368,3856,-5258⟩)) (.branch (.leaf ⟨4292,-2904,-422,3410,-5959⟩) (.leaf ⟨4298,-2369,-515,2793,-6120⟩) (.leaf ⟨4292,-2801,-519,3256,-5366⟩) (.leaf ⟨4298,-2266,-636,2626,-5507⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21113 : BoxCovered ⟨⟨-256,0⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4303,-2007,-316,2531,-7543⟩) (.leaf ⟨4306,-1436,-266,1913,-7793⟩) (.leaf ⟨4303,-1908,-432,2340,-6926⟩) (.leaf ⟨4306,-1335,-405,1702,-7151⟩)) (.branch (.leaf ⟨4306,0,0,1298,-8074⟩) (.leaf ⟨4306,0,0,684,-8358⟩) (.leaf ⟨4306,0,0,1064,-7407⟩) (.leaf ⟨4306,0,0,424,-7668⟩)) (.branch (.leaf ⟨4303,-1806,-562,2151,-6298⟩) (.leaf ⟨4306,-1230,-560,1494,-6501⟩) (.branch (.leaf ⟨4297,-1871,-658,2190,-5821⟩) (.leaf ⟨4299,-1585,-679,1860,-5910⟩) (.leaf ⟨4296,-1819,-732,2106,-5517⟩) (.leaf ⟨4299,-1532,-759,1770,-5594⟩)) (.leaf ⟨4306,-1122,-731,1298,-5855⟩)) (.branch (.leaf ⟨4306,0,0,835,-6738⟩) (.leaf ⟨4306,0,0,172,-6982⟩) (.leaf ⟨4306,0,0,621,-6079⟩) (.leaf ⟨4306,0,0,-60,-6314⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21130 : BoxCovered ⟨⟨-512,-256⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4272,-3570,-272,4288,-4615⟩) (.leaf ⟨4282,-3180,-456,3719,-4688⟩) (.leaf ⟨4271,-3482,-345,4165,-4060⟩) (.leaf ⟨4281,-3073,-561,3592,-4118⟩)) (.branch (.leaf ⟨4291,-2694,-632,3111,-4779⟩) (.branch (.leaf ⟨4289,-2324,-708,2682,-5077⟩) (.leaf ⟨4293,-2048,-765,2355,-5136⟩) (.leaf ⟨4289,-2271,-779,2609,-4775⟩) (.leaf ⟨4292,-1995,-842,2281,-4840⟩)) (.branch (.leaf ⟨4279,-2740,-683,3177,-4393⟩) (.leaf ⟨4284,-2484,-773,2863,-4433⟩) (.leaf ⟨4279,-2686,-751,3114,-4102⟩) (.leaf ⟨4283,-2430,-847,2799,-4147⟩)) (.branch (.leaf ⟨4288,-2217,-854,2540,-4484⟩) (.leaf ⟨4292,-1942,-924,2210,-4539⟩) (.leaf ⟨4287,-2164,-934,2476,-4197⟩) (.leaf ⟨4291,-1888,-1011,2144,-4251⟩))) (.branch (.leaf ⟨4270,-3383,-440,4053,-3510⟩) (.leaf ⟨4280,-2964,-687,3478,-3557⟩) (.leaf ⟨4268,-3277,-557,3952,-2979⟩) (.branch (.leaf ⟨4266,-2994,-729,3554,-3219⟩) (.leaf ⟨4271,-2765,-860,3258,-3243⟩) (.leaf ⟨4265,-2938,-805,3506,-2953⟩) (.leaf ⟨4270,-2710,-943,3211,-2977⟩))) (.branch (.branch (.leaf ⟨4278,-2631,-823,3056,-3821⟩) (.leaf ⟨4283,-2376,-926,2739,-3857⟩) (.leaf ⟨4277,-2577,-901,3001,-3545⟩) (.leaf ⟨4282,-2322,-1011,2685,-3580⟩)) (.branch (.leaf ⟨4287,-2110,-1020,2415,-3906⟩) (.leaf ⟨4290,-1835,-1102,2084,-3967⟩) (.leaf ⟨4286,-2056,-1111,2361,-3628⟩) (.leaf ⟨4289,-1781,-1200,2030,-3690⟩)) (.branch (.leaf ⟨4276,-2523,-985,2951,-3273⟩) (.leaf ⟨4281,-2269,-1101,2636,-3308⟩) (.leaf ⟨4275,-2469,-1074,2906,-3006⟩) (.leaf ⟨4280,-2216,-1197,2591,-3041⟩)) (.branch (.leaf ⟨4285,-2003,-1207,2312,-3356⟩) (.leaf ⟨4288,-1728,-1303,1981,-3418⟩) (.leaf ⟨4284,-1951,-1309,2269,-3090⟩) (.leaf ⟨4287,-1676,-1411,1939,-3153⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21131 : BoxCovered ⟨⟨-256,0⟩,⟨2304,2432⟩⟩ :=
  covered_branch box211310 box211311 box211312 box211313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21132 : BoxCovered ⟨⟨-512,-256⟩,⟨2432,2560⟩⟩ :=
  covered_branch box211320 box211321 box211322 box211323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21133 : BoxCovered ⟨⟨-256,0⟩,⟨2432,2560⟩⟩ :=
  covered_branch box211330 box211331 box211332 box211333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4124,-2195,3776,4103,-6245⟩) (.leaf ⟨4132,-2500,3666,4262,-6176⟩) (.leaf ⟨4118,-2427,3776,4072,-6170⟩) (.leaf ⟨4125,-2715,3650,4222,-6099⟩)) (.branch (.leaf ⟨4139,-2777,3510,4425,-6088⟩) (.leaf ⟨4144,-3027,3314,4590,-5980⟩) (.leaf ⟨4131,-2976,3482,4375,-6009⟩) (.leaf ⟨4136,-3207,3275,4530,-5900⟩)) (.branch (.leaf ⟨4110,-2632,3760,4039,-6099⟩) (.leaf ⟨4117,-2908,3624,4181,-6026⟩) (.leaf ⟨4101,-2807,3728,4006,-6033⟩) (.leaf ⟨4109,-3077,3585,4139,-5958⟩)) (.branch (.leaf ⟨4123,-3156,3446,4325,-5936⟩) (.leaf ⟨4128,-3373,3232,4470,-5826⟩) (.leaf ⟨4115,-3318,3402,4275,-5867⟩) (.leaf ⟨4119,-3526,3183,4411,-5758⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4147,-3248,3079,4756,-5850⟩) (.leaf ⟨4150,-3439,2809,4920,-5699⟩) (.leaf ⟨4139,-3408,3032,4685,-5771⟩) (.leaf ⟨4141,-3577,2756,4839,-5621⟩)) (.branch (.leaf ⟨4150,-3595,2505,5081,-5525⟩) (.leaf ⟨4150,-3714,2169,5236,-5327⟩) (.leaf ⟨4141,-3710,2449,4988,-5449⟩) (.leaf ⟨4140,-3805,2115,5131,-5255⟩)) (.branch (.leaf ⟨4131,-3558,2983,4615,-5698⟩) (.leaf ⟨4132,-3708,2703,4758,-5549⟩) (.leaf ⟨4122,-3699,2931,4546,-5629⟩) (.leaf ⟨4123,-3835,2649,4678,-5482⟩)) (.branch (.leaf ⟨4132,-3821,2395,4896,-5379⟩) (.leaf ⟨4130,-3895,2064,5028,-5188⟩) (.leaf ⟨4122,-3931,2342,4806,-5315⟩) (.leaf ⟨4118,-3534,692,4927,-5127⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4092,-2951,3677,3972,-5971⟩) (.leaf ⟨4100,-3219,3531,4097,-5895⟩) (.leaf ⟨4081,-3062,3607,3937,-5914⟩) (.leaf ⟨4089,-3331,3461,4055,-5837⟩)) (.branch (.leaf ⟨4106,-3458,3347,4224,-5803⟩) (.leaf ⟨4110,-3663,3127,4351,-5694⟩) (.leaf ⟨4095,-3572,3278,4174,-5744⟩) (.leaf ⟨4099,-3780,3061,4292,-5635⟩)) (.branch (.leaf ⟨4068,-3139,3518,3902,-5861⟩) (.leaf ⟨4077,-3411,3375,4012,-5783⟩) (.leaf ⟨4054,-3185,3413,3867,-5813⟩) (.leaf ⟨4063,-3460,3273,3970,-5734⟩)) (.branch (.leaf ⟨4083,-3658,3196,4123,-5690⟩) (.leaf ⟨4088,-3873,2983,4234,-5580⟩) (.leaf ⟨4070,-3713,3099,4073,-5640⟩) (.leaf ⟨4075,-3938,2893,4176,-5531⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4112,-3830,2874,4477,-5566⟩) (.leaf ⟨4113,-3957,2593,4600,-5420⟩) (.leaf ⟨4102,-3948,2811,4409,-5508⟩) (.leaf ⟨4103,-4073,2533,4522,-5364⟩)) (.branch (.leaf ⟨4112,-4041,2288,4717,-5255⟩) (.leaf ⟨4104,-3494,698,4828,-5072⟩) (.leaf ⟨4101,-3463,788,4631,-5201⟩) (.leaf ⟨4090,-3453,704,4732,-5022⟩)) (.branch (.leaf ⟨4091,-4049,2739,4342,-5454⟩) (.leaf ⟨4092,-4180,2466,4446,-5312⟩) (.leaf ⟨4078,-4126,2656,4276,-5406⟩) (.leaf ⟨4080,-4270,2391,4372,-5264⟩)) (.branch (.leaf ⟨4086,-3419,794,4546,-5153⟩) (.leaf ⟨4075,-3411,707,4638,-4977⟩) (.leaf ⟨4070,-3375,798,4463,-5109⟩) (.leaf ⟨4059,-3369,710,4546,-4936⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21220 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4039,-3203,3296,3831,-5770⟩) (.leaf ⟨4047,-3479,3159,3928,-5690⟩) (.leaf ⟨4022,-3199,3171,3796,-5732⟩) (.leaf ⟨4031,-3473,3037,3886,-5651⟩)) (.branch (.leaf ⟨4055,-3738,2991,4024,-5595⟩) (.leaf ⟨4061,-3972,2791,4119,-5485⟩) (.leaf ⟨4039,-3734,2873,3975,-5555⟩) (.leaf ⟨4045,-3976,2680,4063,-5445⟩)) (.branch (.leaf ⟨4004,-3176,3042,3761,-5700⟩) (.leaf ⟨4013,-3446,2909,3845,-5617⟩) (.leaf ⟨3986,-3141,2912,3727,-5675⟩) (.leaf ⟨3995,-3405,2781,3804,-5589⟩)) (.branch (.leaf ⟨4021,-3707,2749,3927,-5520⟩) (.leaf ⟨4028,-3953,2562,4008,-5410⟩) (.leaf ⟨4003,-3662,2624,3880,-5491⟩) (.leaf ⟨4010,-3908,2441,3954,-5379⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21221 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4065,-4174,2562,4211,-5361⟩) (.leaf ⟨4066,-3335,894,4299,-5222⟩) (.leaf ⟨4050,-4191,2458,4147,-5321⟩) (.leaf ⟨4049,-3287,896,4228,-5184⟩)) (.branch (.leaf ⟨4053,-3330,800,4381,-5069⟩) (.leaf ⟨4044,-3326,712,4456,-4900⟩) (.leaf ⟨4037,-3284,802,4302,-5034⟩) (.leaf ⟨4028,-3283,713,4369,-4868⟩)) (.branch (.leaf ⟨4034,-4177,2347,4085,-5286⟩) (.leaf ⟨4031,-3239,897,4158,-5150⟩) (.leaf ⟨4016,-4136,2231,4024,-5255⟩) (.leaf ⟨4013,-3190,897,4090,-5121⟩)) (.branch (.leaf ⟨4020,-3238,803,4225,-5003⟩) (.leaf ⟨4012,-3239,713,4285,-4840⟩) (.leaf ⟨4003,-3192,802,4150,-4976⟩) (.leaf ⟨3996,-3195,711,4203,-4815⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21222 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3968,-3097,2783,3695,-5656⟩) (.leaf ⟨3977,-3353,2653,3766,-5568⟩) (.leaf ⟨3949,-3047,2658,3664,-5645⟩) (.leaf ⟨3958,-3295,2528,3728,-5553⟩)) (.branch (.leaf ⟨3984,-3605,2499,3835,-5467⟩) (.leaf ⟨3991,-3847,2319,3902,-5354⟩) (.leaf ⟨3965,-3539,2376,3791,-5450⟩) (.leaf ⟨3972,-3775,2200,3851,-5334⟩)) (.branch (.leaf ⟨3931,-2994,2536,3635,-5641⟩) (.leaf ⟨3939,-3233,2408,3694,-5546⟩) (.leaf ⟨3912,-2938,2419,3610,-5649⟩) (.leaf ⟨3920,-3168,2291,3662,-5547⟩)) (.branch (.leaf ⟨3946,-3468,2257,3750,-5438⟩) (.leaf ⟨3953,-3696,2084,3802,-5318⟩) (.leaf ⟨3927,-3393,2143,3710,-5432⟩) (.leaf ⟨3934,-3614,1972,3756,-5308⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21223 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3998,-4076,2115,3965,-5229⟩) (.leaf ⟨3995,-3141,895,4024,-5096⟩) (.leaf ⟨3979,-4000,2000,3907,-5207⟩) (.leaf ⟨3976,-3092,892,3959,-5074⟩)) (.branch (.leaf ⟨3986,-3146,800,4077,-4952⟩) (.leaf ⟨3980,-3151,709,4123,-4794⟩) (.leaf ⟨3968,-3099,797,4006,-4932⟩) (.leaf ⟨3964,-3107,706,4045,-4776⟩)) (.branch (.leaf ⟨3959,-3916,1888,3851,-5190⟩) (.leaf ⟨3957,-3043,888,3897,-5057⟩) (.leaf ⟨3940,-3825,1780,3798,-5176⟩) (.leaf ⟨3939,-2994,883,3836,-5042⟩)) (.branch (.leaf ⟨3951,-3052,793,3937,-4914⟩) (.leaf ⟨3947,-3062,701,3969,-4761⟩) (.leaf ⟨3933,-3006,787,3870,-4901⟩) (.leaf ⟨3930,-3017,696,3896,-4749⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21300 : BoxCovered ⟨⟨-1024,-768⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.leaf ⟨4187,-3600,89,5685,-2418⟩) (.leaf ⟨4206,-3626,-8,5404,-1742⟩) (.leaf ⟨4175,-3548,78,5322,-2386⟩) (.leaf ⟨4198,-3578,-55,5056,-1684⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21301 : BoxCovered ⟨⟨-768,-512⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4196,-3663,-70,5120,-1468⟩) (.leaf ⟨4212,-3683,-112,4821,-1223⟩) (.leaf ⟨4192,-3641,-80,4973,-1327⟩) (.leaf ⟨4209,-3663,-123,4692,-1048⟩)) (.branch (.leaf ⟨4229,-3706,-152,4470,-1013⟩) (.leaf ⟨4244,-3121,-1137,4064,-859⟩) (.leaf ⟨4226,-3687,-164,4360,-806⟩) (.leaf ⟨4241,-3052,-1412,3977,-617⟩)) (.branch (.leaf ⟨4188,-3619,-90,4819,-1252⟩) (.leaf ⟨4205,-3641,-135,4553,-951⟩) (.leaf ⟨4183,-3596,-101,4660,-1233⟩) (.leaf ⟨4201,-3619,-147,4406,-920⟩)) (.branch (.leaf ⟨4223,-3666,-177,4240,-680⟩) (.leaf ⟨4238,-3006,-1722,3879,-460⟩) (.leaf ⟨4220,-3645,-190,4110,-631⟩) (.leaf ⟨4234,-2990,-2062,3769,-387⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21302 : BoxCovered ⟨⟨-1024,-768⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.leaf ⟨4162,-3501,54,4977,-2423⟩) (.leaf ⟨4188,-3528,-42,4714,-1751⟩) (.leaf ⟨4149,-3437,50,4655,-2498⟩) (.branch (.leaf ⟨4132,-3478,-30,4546,-2011⟩) (.leaf ⟨4150,-3499,-84,4383,-1694⟩) (.leaf ⟨4125,-3451,-40,4392,-2070⟩) (.leaf ⟨4144,-3472,-95,4230,-1766⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21303 : BoxCovered ⟨⟨-768,-512⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4178,-3572,-112,4500,-1257⟩) (.leaf ⟨4197,-3596,-159,4256,-940⟩) (.leaf ⟨4174,-3548,-124,4342,-1309⟩) (.leaf ⟨4193,-3573,-172,4106,-998⟩)) (.branch (.leaf ⟨4217,-3624,-205,3974,-644⟩) (.leaf ⟨4229,-3006,-2425,3650,-387⟩) (.leaf ⟨4214,-3601,-219,3835,-702⟩) (.leaf ⟨4224,-3058,-2803,3526,-440⟩)) (.branch (.leaf ⟨4169,-3523,-136,4187,-1382⟩) (.leaf ⟨4189,-3549,-186,3958,-1080⟩) (.leaf ⟨4164,-3497,-149,4038,-1467⟩) (.leaf ⟨4185,-3524,-200,3815,-1177⟩)) (.branch (.leaf ⟨4209,-3403,-2724,3696,-793⟩) (.leaf ⟨4218,-3145,-3188,3400,-531⟩) (.leaf ⟨4204,-3536,-3124,3560,-900⟩) (.leaf ⟨4212,-3265,-3570,3275,-644⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21310 : BoxCovered ⟨⟨-512,-256⟩,⟨2560,2688⟩⟩ :=
  covered_branch box213100 box213101 box213102 box213103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21311 : BoxCovered ⟨⟨-256,0⟩,⟨2560,2688⟩⟩ :=
  covered_branch box213110 box213111 box213112 box213113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21312 : BoxCovered ⟨⟨-512,-256⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4238,-2690,-2876,3286,-177⟩) (.leaf ⟨4245,-2307,-3279,2882,-22⟩) (.leaf ⟨4232,-2739,-3242,3181,-215⟩) (.leaf ⟨4238,-2354,-3630,2800,-36⟩)) (.branch (.branch (.leaf ⟨4232,-1973,-3459,2556,-21⟩) (.leaf ⟨4235,-1737,-3617,2321,-3⟩) (.leaf ⟨4228,-1989,-3628,2529,10⟩) (.leaf ⟨4230,-1754,-3782,2301,35⟩)) (.branch (.leaf ⟨4237,-1488,-3757,2076,-7⟩) (.leaf ⟨4239,-1228,-3879,1822,-30⟩) (.leaf ⟨4232,-1506,-3919,2063,42⟩) (.leaf ⟨4234,-1246,-4037,1818,30⟩)) (.leaf ⟨4241,-1910,-3959,2383,83⟩) (.branch (.leaf ⟨4228,-1529,-4081,2048,76⟩) (.leaf ⟨4229,-1270,-4195,1810,72⟩) (.leaf ⟨4223,-1559,-4242,2029,89⟩) (.leaf ⟨4224,-1300,-4352,1798,96⟩))) (.branch (.leaf ⟨4225,-2819,-3610,3071,-299⟩) (.leaf ⟨4230,-2429,-3981,2710,-106⟩) (.leaf ⟨4217,-2928,-3974,2960,-413⟩) (.leaf ⟨4221,-2530,-4327,2616,-214⟩)) (.branch (.leaf ⟨4233,-1982,-4292,2317,39⟩) (.leaf ⟨4234,-1487,-4536,1893,123⟩) (.leaf ⟨4224,-2079,-4621,2244,-54⟩) (.leaf ⟨4225,-1580,-4849,1844,56⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21313 : BoxCovered ⟨⟨-256,0⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4240,-957,-3982,1560,-77⟩) (.leaf ⟨4240,-676,-4065,1289,-148⟩) (.leaf ⟨4235,-976,-4136,1563,-5⟩) (.leaf ⟨4235,-696,-4215,1300,-65⟩)) (.branch (.leaf ⟨4240,-388,-4127,1011,-239⟩) (.leaf ⟨4240,-93,-4168,0,0⟩) (.leaf ⟨4235,-409,-4274,0,0⟩) (.leaf ⟨4235,-115,-4311,0,0⟩)) (.branch (.leaf ⟨4230,-1001,-4290,1563,48⟩) (.leaf ⟨4230,-722,-4365,1308,1⟩) (.leaf ⟨4225,-1031,-4443,1559,84⟩) (.leaf ⟨4225,-753,-4514,1312,49⟩)) (.branch (.leaf ⟨4230,-436,-4419,0,0⟩) (.leaf ⟨4229,-144,-4453,0,0⟩) (.leaf ⟨4225,-468,-4565,0,0⟩) (.leaf ⟨4224,-177,-4595,0,0⟩))) (.branch (.branch (.leaf ⟨4240,208,-4188,0,0⟩) (.leaf ⟨4240,512,-4185,0,0⟩) (.leaf ⟨4235,184,-4327,0,0⟩) (.leaf ⟨4235,486,-4321,0,0⟩)) (.branch (.leaf ⟨4240,818,-4161,0,0⟩) (.leaf ⟨4239,1125,-4114,0,0⟩) (.leaf ⟨4235,791,-4293,0,0⟩) (.leaf ⟨4234,1096,-4243,0,0⟩)) (.branch (.leaf ⟨4229,154,-4465,0,0⟩) (.leaf ⟨4229,455,-4456,0,0⟩) (.leaf ⟨4223,119,-4604,0,0⟩) (.leaf ⟨4224,419,-4591,0,0⟩)) (.leaf ⟨4239,891,-4466,0,0⟩)) (.branch (.leaf ⟨4233,-950,-4706,1439,134⟩) (.leaf ⟨4230,-382,-4797,955,58⟩) (.leaf ⟨4223,-1044,-5004,1418,104⟩) (.leaf ⟨4219,-478,-5082,965,75⟩)) (.branch (.leaf ⟨4227,207,-4805,0,0⟩) (.leaf ⟨4228,805,-4727,0,0⟩) (.leaf ⟨4215,108,-5078,0,0⟩) (.leaf ⟨4216,702,-4990,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21320 : BoxCovered ⟨⟨-1024,-768⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.leaf ⟨4135,-3378,32,4360,-2592⟩) (.branch (.leaf ⟨4119,-3422,-51,4244,-2135⟩) (.leaf ⟨4138,-3445,-107,4083,-1844⟩) (.leaf ⟨4112,-3393,-62,4102,-2202⟩) (.leaf ⟨4132,-3417,-119,3943,-1925⟩)) (.leaf ⟨4121,-3317,14,4090,-2694⟩) (.branch (.leaf ⟨4105,-3364,-73,3967,-2271⟩) (.leaf ⟨4126,-3388,-132,3810,-2008⟩) (.leaf ⟨4098,-3334,-85,3838,-2342⟩) (.leaf ⟨4119,-3359,-145,3682,-2090⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21321 : BoxCovered ⟨⟨-768,-512⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4158,-3470,-162,3894,-1559⟩) (.leaf ⟨4180,-3498,-215,3676,-1282⟩) (.leaf ⟨4153,-3443,-175,3757,-1653⟩) (.leaf ⟨4176,-3472,-230,3544,-1389⟩)) (.branch (.leaf ⟨4198,-3699,-3509,3430,-1017⟩) (.leaf ⟨4204,-3410,-3938,3154,-769⟩) (.leaf ⟨4190,-3873,-3862,3304,-1137⟩) (.leaf ⟨4195,-3567,-4275,3037,-900⟩)) (.branch (.leaf ⟨4148,-3415,-189,3627,-1749⟩) (.leaf ⟨4171,-3445,-245,3418,-1497⟩) (.leaf ⟨4142,-3387,-204,3502,-1844⟩) (.leaf ⟨4164,-4424,-3955,3298,-1605⟩)) (.branch (.leaf ⟨4181,-4033,-4158,3184,-1257⟩) (.leaf ⟨4185,-3712,-4558,2925,-1031⟩) (.leaf ⟨4169,-4147,-4375,3070,-1376⟩) (.leaf ⟨4174,-3818,-4763,2819,-1161⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21322 : BoxCovered ⟨⟨-1024,-768⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4052,-3259,31,3954,-2896⟩) (.leaf ⟨4070,-3280,-34,3845,-2654⟩) (.leaf ⟨4043,-3226,21,3837,-2944⟩) (.leaf ⟨4063,-3247,-45,3727,-2713⟩)) (.branch (.leaf ⟨4091,-3303,-97,3714,-2412⟩) (.leaf ⟨4113,-3329,-158,3561,-2173⟩) (.leaf ⟨4084,-3272,-109,3597,-2482⟩) (.leaf ⟨4107,-3298,-172,3445,-2254⟩)) (.branch (.leaf ⟨4034,-3192,10,3724,-2993⟩) (.leaf ⟨4055,-3215,-57,3615,-2772⟩) (.leaf ⟨4025,-3158,-1,3617,-3043⟩) (.leaf ⟨4047,-3181,-69,3507,-2832⟩)) (.branch (.leaf ⟨4077,-3240,-122,3485,-2552⟩) (.leaf ⟨4100,-3267,-186,3335,-2335⟩) (.leaf ⟨4069,-3207,-135,3378,-2622⟩) (.leaf ⟨4087,-4660,-3269,3229,-2414⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21323 : BoxCovered ⟨⟨-768,-512⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4137,-3357,-218,3384,-1938⟩) (.leaf ⟨4151,-4478,-4090,3184,-1711⟩) (.leaf ⟨4129,-4690,-3722,3271,-2031⟩) (.leaf ⟨4135,-4452,-4135,3076,-1814⟩)) (.branch (.leaf ⟨4156,-4194,-4497,2962,-1493⟩) (.leaf ⟨4160,-3862,-4875,2718,-1289⟩) (.leaf ⟨4140,-4168,-4528,2859,-1608⟩) (.leaf ⟨4144,-3841,-4895,2621,-1414⟩)) (.branch (.leaf ⟨4112,-4600,-3714,3164,-2122⟩) (.leaf ⟨4118,-4362,-4111,2972,-1916⟩) (.leaf ⟨4093,-4465,-3662,3061,-2211⟩) (.leaf ⟨4099,-4232,-4041,2874,-2016⟩)) (.branch (.leaf ⟨4122,-4083,-4489,2761,-1720⟩) (.leaf ⟨4126,-3763,-4842,2530,-1535⟩) (.leaf ⟨4103,-3959,-4403,2668,-1829⟩) (.leaf ⟨4106,-3650,-4741,2443,-1653⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21330 : BoxCovered ⟨⟨-512,-256⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4209,-3060,-4325,2851,-544⟩) (.leaf ⟨4213,-2653,-4661,2521,-344⟩) (.leaf ⟨4200,-3204,-4647,2745,-682⟩) (.leaf ⟨4203,-2787,-4970,2428,-487⟩)) (.branch (.leaf ⟨4214,-2195,-4940,2167,-179⟩) (.leaf ⟨4214,-1693,-5154,1788,-53⟩) (.leaf ⟨4204,-2323,-5236,2089,-321⟩) (.leaf ⟨4203,-1818,-5439,1728,-189⟩)) (.branch (.leaf ⟨4189,-3339,-4918,2643,-822⟩) (.leaf ⟨4191,-2915,-5231,2338,-635⟩) (.leaf ⟨4177,-3439,-5114,2545,-962⟩) (.leaf ⟨4178,-3015,-5421,2251,-783⟩)) (.branch (.leaf ⟨4192,-2448,-5489,2012,-472⟩) (.leaf ⟨4191,-1942,-5687,1667,-339⟩) (.leaf ⟨4178,-2550,-5675,1937,-626⟩) (.leaf ⟨4177,-2048,-5872,1606,-494⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21331 : BoxCovered ⟨⟨-256,0⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4212,-1155,-5296,1386,20⟩) (.leaf ⟨4208,-590,-5363,961,31⟩) (.leaf ⟨4201,-1279,-5573,1347,-98⟩) (.leaf ⟨4196,-715,-5632,947,-61⟩)) (.branch (.leaf ⟨4203,-8,-5349,0,0⟩) (.leaf ⟨4203,584,-5254,0,0⟩) (.leaf ⟨4191,-135,-5614,0,0⟩) (.leaf ⟨4189,453,-5514,0,0⟩)) (.branch (.leaf ⟨4188,-1405,-5817,1304,-240⟩) (.leaf ⟨4183,-844,-5875,925,-185⟩) (.leaf ⟨4174,-1517,-6005,1260,-394⟩) (.leaf ⟨4169,-964,-6069,899,-328⟩)) (.branch (.leaf ⟨4178,-267,-5857,0,0⟩) (.leaf ⟨4175,316,-5760,0,0⟩) (.leaf ⟨4163,-395,-6058,0,0⟩) (.leaf ⟨4159,182,-5971,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21332 : BoxCovered ⟨⟨-512,-256⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4162,-3486,-5218,2453,-1100⟩) (.leaf ⟨4163,-3067,-5519,2168,-929⟩) (.leaf ⟨4146,-3471,-5229,2364,-1234⟩) (.leaf ⟨4146,-3064,-5525,2089,-1071⟩)) (.branch (.leaf ⟨4163,-2610,-5773,1866,-778⟩) (.leaf ⟨4161,-2119,-5973,1547,-651⟩) (.leaf ⟨4145,-2620,-5778,1797,-928⟩) (.leaf ⟨4144,-2146,-5982,1491,-806⟩)) (.branch (.leaf ⟨4127,-3406,-5166,2281,-1364⟩) (.leaf ⟨4128,-3012,-5455,2014,-1210⟩) (.leaf ⟨4108,-3305,-5053,2201,-1491⟩) (.leaf ⟨4108,-2927,-5333,1943,-1344⟩)) (.branch (.leaf ⟨4127,-2586,-5705,1732,-1073⟩) (.leaf ⟨4125,-2131,-5910,1436,-957⟩) (.leaf ⟨4107,-2519,-5577,1670,-1214⟩) (.leaf ⟨4105,-2084,-5780,1385,-1104⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21333 : BoxCovered ⟨⟨-256,0⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4158,-1601,-6113,1215,-551⟩) (.leaf ⟨4154,-1060,-6188,870,-481⟩) (.leaf ⟨4141,-1645,-6131,1171,-708⟩) (.leaf ⟨4136,-1124,-6221,841,-638⟩)) (.branch (.leaf ⟨4148,-504,-6193,0,0⟩) (.leaf ⟨4142,59,-6124,0,0⟩) (.leaf ⟨4131,-587,-6245,0,0⟩) (.leaf ⟨4124,-41,-6200,0,0⟩)) (.branch (.leaf ⟨4122,-1652,-6066,1129,-863⟩) (.leaf ⟨4118,-1152,-6169,811,-794⟩) (.leaf ⟨4102,-1627,-5939,1088,-1014⟩) (.leaf ⟨4098,-1151,-6050,783,-947⟩)) (.leaf ⟨4147,-398,-6171,318,-814⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3837,-1189,2680,3171,-5876⟩) (.leaf ⟨3846,-1384,2686,3218,-5890⟩) (.leaf ⟨3822,-1196,2587,3175,-5886⟩) (.leaf ⟨3831,-1384,2590,3220,-5905⟩)) (.branch (.leaf ⟨3854,-1585,2680,3268,-5899⟩) (.leaf ⟨3862,-1794,2659,3321,-5900⟩) (.leaf ⟨3839,-1580,2580,3270,-5920⟩) (.leaf ⟨3845,-1778,2556,3322,-5931⟩)) (.branch (.leaf ⟨3808,-1200,2497,3179,-5895⟩) (.leaf ⟨3816,-1382,2497,3225,-5925⟩) (.leaf ⟨3794,-1204,2410,3183,-5904⟩) (.leaf ⟨3802,-1379,2406,3230,-5944⟩)) (.branch (.leaf ⟨3823,-1570,2484,3274,-5951⟩) (.leaf ⟨3829,-1762,2457,3327,-5970⟩) (.leaf ⟨3808,-1560,2390,3281,-5984⟩) (.leaf ⟨3814,-1746,2362,3334,-6014⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3868,-2006,2623,3377,-5893⟩) (.leaf ⟨3873,-2221,2570,3433,-5872⟩) (.leaf ⟨3851,-1982,2517,3376,-5929⟩) (.leaf ⟨3856,-2190,2463,3431,-5912⟩)) (.branch (.leaf ⟨3880,-2441,2501,3488,-5825⟩) (.leaf ⟨3887,-2662,2413,3540,-5756⟩) (.leaf ⟨3862,-2401,2392,3482,-5868⟩) (.leaf ⟨3869,-2614,2304,3529,-5793⟩)) (.branch (.leaf ⟨3835,-1960,2417,3380,-5975⟩) (.leaf ⟨3839,-2159,2361,3434,-5967⟩) (.leaf ⟨3819,-1935,2319,3389,-6033⟩) (.leaf ⟨3823,-2127,2262,3444,-6032⟩)) (.branch (.leaf ⟨3845,-2362,2289,3483,-5922⟩) (.leaf ⟨3851,-2565,2200,3526,-5845⟩) (.leaf ⟨3828,-2322,2189,3491,-5993⟩) (.leaf ⟨3833,-2517,2101,3530,-5915⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3779,-1203,2325,3187,-5912⟩) (.leaf ⟨3787,-1374,2319,3236,-5966⟩) (.leaf ⟨3765,-1203,2243,3190,-5914⟩) (.leaf ⟨3772,-1367,2234,3243,-5986⟩)) (.branch (.leaf ⟨3793,-1549,2300,3290,-6021⟩) (.leaf ⟨3798,-1727,2270,3347,-6070⟩) (.leaf ⟨3778,-1536,2214,3301,-6057⟩) (.leaf ⟨3782,-1708,2181,3364,-6130⟩)) (.branch (.outside) (.leaf ⟨3757,-1359,2152,3249,-6000⟩) (.outside) (.outside)) (.branch (.leaf ⟨3763,-1522,2130,3312,-6090⟩) (.leaf ⟨3767,-1688,2095,3382,-6184⟩) (.leaf ⟨3748,-1508,2049,3322,-6116⟩) (.leaf ⟨3752,-1668,2013,3400,-6233⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3803,-1910,2225,3404,-6101⟩) (.leaf ⟨3806,-2095,2167,3462,-6117⟩) (.leaf ⟨3786,-1884,2135,3428,-6186⟩) (.leaf ⟨3790,-2062,2076,3487,-6210⟩)) (.branch (.leaf ⟨3810,-2281,2094,3510,-6088⟩) (.leaf ⟨3815,-2468,2005,3544,-6003⟩) (.leaf ⟨3793,-2241,2002,3538,-6195⟩) (.leaf ⟨3798,-2420,1914,3568,-6105⟩)) (.branch (.leaf ⟨3771,-1858,2049,3452,-6261⟩) (.leaf ⟨3773,-2029,1988,3523,-6321⟩) (.leaf ⟨3755,-1831,1965,3483,-6344⟩) (.leaf ⟨3757,-1995,1904,3564,-6432⟩)) (.branch (.leaf ⟨3775,-2200,1915,3580,-6328⟩) (.leaf ⟨3780,-2372,1826,3606,-6235⟩) (.leaf ⟨3758,-2160,1830,3632,-6470⟩) (.leaf ⟨3763,-2325,1743,3656,-6376⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23000 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3894,-2884,2306,3588,-5665⟩) (.leaf ⟨3901,-3102,2179,3633,-5556⟩) (.leaf ⟨3876,-2826,2198,3571,-5693⟩) (.leaf ⟨3883,-3037,2073,3608,-5574⟩)) (.branch (.leaf ⟨3908,-3318,2033,3674,-5434⟩) (.leaf ⟨3914,-3529,1865,3712,-5304⟩) (.leaf ⟨3889,-3242,1928,3641,-5443⟩) (.leaf ⟨3895,-3444,1763,3671,-5305⟩)) (.branch (.leaf ⟨3857,-2768,2094,3561,-5738⟩) (.leaf ⟨3864,-2970,1970,3589,-5604⟩) (.leaf ⟨3839,-2711,1995,3558,-5794⟩) (.leaf ⟨3846,-2904,1872,3575,-5643⟩)) (.branch (.leaf ⟨3870,-3167,1827,3613,-5460⟩) (.leaf ⟨3876,-3359,1665,3633,-5311⟩) (.leaf ⟨3852,-3093,1732,3588,-5483⟩) (.leaf ⟨3858,-3277,1573,3597,-5321⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23001 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3920,-3732,1677,3747,-5168⟩) (.leaf ⟨3920,-2945,877,3778,-5031⟩) (.leaf ⟨3901,-3638,1578,3697,-5163⟩) (.leaf ⟨3901,-2897,869,3722,-5024⟩)) (.branch (.leaf ⟨3915,-2959,781,3805,-4890⟩) (.leaf ⟨3913,-2972,690,3825,-4739⟩) (.leaf ⟨3897,-2912,774,3742,-4882⟩) (.leaf ⟨3898,-2927,683,3756,-4731⟩)) (.branch (.leaf ⟨3882,-3545,1485,3651,-5162⟩) (.leaf ⟨3882,-2848,861,3668,-5019⟩) (.leaf ⟨3863,-3452,1396,3606,-5164⟩) (.leaf ⟨3863,-2800,851,3616,-5018⟩)) (.branch (.leaf ⟨3879,-2866,766,3682,-4876⟩) (.leaf ⟨3883,-2882,675,3689,-4725⟩) (.leaf ⟨3862,-2819,757,3623,-4872⟩) (.leaf ⟨3868,-2838,666,3624,-4722⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23002 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3821,-2655,1901,3563,-5867⟩) (.leaf ⟨3827,-2838,1779,3569,-5699⟩) (.leaf ⟨3803,-2598,1810,3578,-5957⟩) (.leaf ⟨3809,-2774,1690,3570,-5764⟩)) (.branch (.leaf ⟨3833,-3019,1640,3569,-5518⟩) (.leaf ⟨3839,-3194,1485,3566,-5338⟩) (.leaf ⟨3815,-2946,1554,3554,-5557⟩) (.leaf ⟨3820,-3112,1401,3539,-5361⟩)) (.branch (.leaf ⟨3786,-2543,1723,3603,-6059⟩) (.leaf ⟨3791,-2710,1605,3580,-5842⟩) (.leaf ⟨3768,-2488,1640,3643,-6187⟩) (.leaf ⟨3773,-2648,1524,3600,-5933⟩)) (.branch (.leaf ⟨3797,-2874,1471,3546,-5604⟩) (.leaf ⟨3802,-3033,1321,3514,-5386⟩) (.leaf ⟨3779,-2804,1392,3544,-5659⟩) (.leaf ⟨3784,-2955,1245,3493,-5414⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23003 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3845,-3362,1311,3564,-5169⟩) (.leaf ⟨3844,-2752,841,3566,-5019⟩) (.leaf ⟨3826,-3272,1231,3525,-5179⟩) (.leaf ⟨3825,-2704,830,3518,-5022⟩)) (.branch (.leaf ⟨3847,-2773,747,3565,-4868⟩) (.leaf ⟨3853,-2793,656,3560,-4720⟩) (.leaf ⟨3831,-2727,736,3509,-4867⟩) (.leaf ⟨3839,-2748,646,3498,-4719⟩)) (.branch (.leaf ⟨3807,-2631,913,3488,-5191⟩) (.leaf ⟨3809,-2657,818,3471,-5024⟩) (.leaf ⟨3787,-2583,900,3455,-5208⟩) (.leaf ⟨3793,-2610,805,3424,-5026⟩)) (.branch (.leaf ⟨3816,-2681,725,3454,-4866⟩) (.leaf ⟨3824,-2704,635,3439,-4721⟩) (.leaf ⟨3801,-2636,713,3401,-4867⟩) (.leaf ⟨3807,-3473,509,3381,-4725⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23010 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.leaf ⟨3996,-2971,555,3797,-4484⟩) (.leaf ⟨4005,-3001,391,3782,-4153⟩) (.leaf ⟨3971,-2886,539,3648,-4484⟩) (.leaf ⟨3983,-2921,374,3616,-4174⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23011 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.leaf ⟨4021,-3035,236,3718,-3793⟩) (.branch (.leaf ⟨3982,-3081,129,3681,-3493⟩) (.leaf ⟨3998,-3102,58,3606,-3294⟩) (.leaf ⟨3971,-3045,120,3585,-3527⟩) (.leaf ⟨3988,-3066,47,3508,-3336⟩)) (.branch (.leaf ⟨3930,-2968,260,3606,-3917⟩) (.leaf ⟨3945,-2988,184,3556,-3741⟩) (.leaf ⟨3919,-2930,251,3522,-3938⟩) (.leaf ⟨3934,-2950,174,3470,-3769⟩)) (.branch (.leaf ⟨3961,-3008,109,3493,-3561⟩) (.leaf ⟨3978,-3030,36,3414,-3379⟩) (.leaf ⟨3950,-2971,98,3404,-3597⟩) (.leaf ⟨3968,-2993,25,3325,-3422⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23012 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3861,-2812,569,3552,-4573⟩) (.leaf ⟨3870,-2832,483,3537,-4425⟩) (.leaf ⟨3847,-2769,559,3486,-4576⟩) (.leaf ⟨3853,-3907,140,3467,-4433⟩)) (.branch (.leaf ⟨3879,-4123,-83,3515,-4275⟩) (.leaf ⟨3893,-2871,320,3483,-4120⟩) (.leaf ⟨3862,-3988,-122,3442,-4288⟩) (.leaf ⟨3879,-4052,-397,3407,-4138⟩)) (.branch (.leaf ⟨3830,-3689,337,3422,-4582⟩) (.leaf ⟨3834,-3782,97,3400,-4443⟩) (.leaf ⟨3812,-3574,289,3360,-4589⟩) (.leaf ⟨3816,-3660,56,3335,-4454⟩)) (.branch (.leaf ⟨3846,-3857,-157,3371,-4302⟩) (.leaf ⟨3862,-3914,-422,3334,-4158⟩) (.leaf ⟨3829,-3729,-189,3303,-4318⟩) (.leaf ⟨3845,-3781,-444,3263,-4179⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23013 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3907,-2891,241,3440,-3961⟩) (.leaf ⟨3923,-2912,163,3386,-3799⟩) (.leaf ⟨3894,-4092,-683,3362,-3986⟩) (.leaf ⟨3909,-4112,-979,3306,-3829⟩)) (.branch (.leaf ⟨3940,-4261,-1289,3319,-3633⟩) (.leaf ⟨3952,-4233,-1610,3238,-3465⟩) (.leaf ⟨3922,-4106,-1281,3237,-3670⟩) (.leaf ⟨3934,-4076,-1589,3156,-3509⟩)) (.branch (.leaf ⟨3877,-3950,-698,3286,-4011⟩) (.leaf ⟨3891,-3965,-981,3228,-3861⟩) (.leaf ⟨3860,-3813,-709,3214,-4038⟩) (.leaf ⟨3874,-3824,-982,3154,-3893⟩)) (.branch (.leaf ⟨3905,-3957,-1272,3159,-3708⟩) (.leaf ⟨3916,-3924,-1567,3076,-3553⟩) (.leaf ⟨3887,-3813,-1261,3083,-3746⟩) (.leaf ⟨3898,-3779,-1544,3000,-3597⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3750,-2433,1561,3698,-6335⟩) (.leaf ⟨3755,-2586,1446,3631,-6038⟩) (.leaf ⟨3733,-2380,1486,3765,-6491⟩) (.leaf ⟨3738,-2526,1373,3668,-6144⟩)) (.branch (.leaf ⟨3761,-2735,1317,3547,-5720⟩) (.leaf ⟨3766,-2878,1173,3475,-5444⟩) (.leaf ⟨3743,-2668,1246,3556,-5784⟩) (.leaf ⟨3748,-2455,965,3460,-5475⟩)) (.branch (.leaf ⟨3715,-2327,1414,3852,-6675⟩) (.leaf ⟨3720,-2466,1302,3718,-6266⟩) (.leaf ⟨3698,-2275,1344,3948,-6858⟩) (.leaf ⟨3703,-2408,1235,3769,-6375⟩)) (.branch (.leaf ⟨3726,-2601,1178,3565,-5841⟩) (.leaf ⟨3731,-2407,948,3443,-5500⟩) (.leaf ⟨3708,-2322,1024,3578,-5899⟩) (.leaf ⟨3716,-2360,930,3419,-5510⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3770,-2535,885,3421,-5219⟩) (.leaf ⟨3778,-2564,791,3379,-5028⟩) (.leaf ⟨3755,-2488,870,3385,-5225⟩) (.leaf ⟨3762,-3055,783,3334,-5031⟩)) (.branch (.leaf ⟨3785,-3262,657,3349,-4870⟩) (.leaf ⟨3790,-3369,457,3325,-4730⟩) (.leaf ⟨3768,-3166,602,3299,-4874⟩) (.leaf ⟨3772,-3267,408,3270,-4737⟩)) (.branch (.leaf ⟨3739,-2854,890,3350,-5232⟩) (.leaf ⟨3746,-2969,726,3290,-5034⟩) (.leaf ⟨3723,-2776,832,3315,-5237⟩) (.leaf ⟨3729,-2885,673,3248,-5039⟩)) (.branch (.leaf ⟨3751,-3074,550,3250,-4879⟩) (.leaf ⟨3755,-3168,362,3217,-4744⟩) (.leaf ⟨3734,-2984,502,3202,-4884⟩) (.leaf ⟨3739,-3073,319,3165,-4752⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3681,-2223,1279,4056,-7044⟩) (.leaf ⟨3687,-2351,1171,3811,-6458⟩) (.leaf ⟨3665,-2173,1216,4158,-7199⟩) (.leaf ⟨3670,-2185,1076,3846,-6520⟩)) (.branch (.leaf ⟨3693,-2275,1004,3573,-5920⟩) (.leaf ⟨3701,-2590,920,3392,-5513⟩) (.leaf ⟨3678,-2228,983,3558,-5921⟩) (.leaf ⟨3685,-2522,865,3363,-5511⟩)) (.branch (.leaf ⟨3648,-2090,1145,4238,-7298⟩) (.leaf ⟨3656,-2139,1053,3829,-6489⟩) (.leaf ⟨3634,-2045,1120,4164,-7134⟩) (.leaf ⟨3643,-2185,996,3764,-6380⟩)) (.branch (.leaf ⟨3664,-2350,937,3522,-5888⟩) (.leaf ⟨3671,-2456,812,3321,-5490⟩) (.leaf ⟨3650,-2291,884,3470,-5833⟩) (.leaf ⟨3656,-2392,762,3276,-5465⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3707,-2701,777,3278,-5238⟩) (.leaf ⟨3713,-2804,622,3204,-5041⟩) (.leaf ⟨3692,-2627,725,3238,-5234⟩) (.leaf ⟨3697,-2724,574,3161,-5043⟩)) (.branch (.leaf ⟨3718,-2897,456,3154,-4890⟩) (.leaf ⟨3722,-2980,279,3114,-4762⟩) (.leaf ⟨3702,-2813,413,3107,-4896⟩) (.leaf ⟨3706,-2891,241,3065,-4772⟩)) (.branch (.leaf ⟨3677,-2556,676,3196,-5226⟩) (.leaf ⟨3682,-2647,529,3116,-5043⟩) (.leaf ⟨3662,-2486,629,3151,-5216⟩) (.leaf ⟨3666,-2573,487,3072,-5044⟩)) (.branch (.leaf ⟨3686,-2731,372,3061,-4902⟩) (.leaf ⟨3690,-2804,206,3017,-4783⟩) (.leaf ⟨3671,-2651,334,3015,-4909⟩) (.leaf ⟨3674,-2720,173,2970,-4795⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23030 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3794,-3463,244,3300,-4598⟩) (.leaf ⟨3798,-3543,19,3272,-4467⟩) (.leaf ⟨3777,-3355,202,3242,-4607⟩) (.leaf ⟨3781,-3429,-16,3211,-4481⟩)) (.branch (.leaf ⟨3813,-3607,-218,3237,-4335⟩) (.leaf ⟨3829,-3653,-464,3195,-4201⟩) (.leaf ⟨3797,-3488,-244,3174,-4353⟩) (.leaf ⟨3813,-3530,-482,3129,-4224⟩)) (.branch (.leaf ⟨3759,-3251,162,3186,-4619⟩) (.leaf ⟨3765,-3319,-48,3152,-4496⟩) (.leaf ⟨3742,-3150,126,3131,-4631⟩) (.leaf ⟨3751,-3214,-78,3094,-4512⟩)) (.branch (.leaf ⟨3781,-3373,-268,3112,-4373⟩) (.leaf ⟨3797,-3411,-497,3066,-4248⟩) (.leaf ⟨3766,-3263,-290,3053,-4393⟩) (.leaf ⟨3781,-3297,-511,3005,-4273⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23031 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3844,-3681,-719,3144,-4065⟩) (.leaf ⟨3857,-3689,-982,3083,-3926⟩) (.leaf ⟨3827,-3554,-728,3077,-4093⟩) (.leaf ⟨3841,-3559,-980,3014,-3959⟩)) (.branch (.leaf ⟨3870,-3675,-1250,3011,-3785⟩) (.leaf ⟨3881,-3640,-1521,2927,-3642⟩) (.leaf ⟨3853,-3543,-1237,2941,-3823⟩) (.leaf ⟨3864,-3506,-1498,2857,-3686⟩)) (.branch (.leaf ⟨3811,-3432,-734,3012,-4122⟩) (.leaf ⟨3824,-3434,-977,2948,-3993⟩) (.leaf ⟨3795,-3314,-739,2949,-4152⟩) (.leaf ⟨3808,-3313,-972,2884,-4028⟩)) (.branch (.leaf ⟨3836,-3416,-1224,2874,-3863⟩) (.leaf ⟨3847,-3378,-1474,2790,-3731⟩) (.leaf ⟨3820,-3294,-1210,2810,-3902⟩) (.leaf ⟨3830,-3256,-1450,2726,-3776⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23032 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3725,-3052,92,3078,-4644⟩) (.leaf ⟨3735,-3111,-105,3039,-4529⟩) (.leaf ⟨3709,-2958,60,3026,-4658⟩) (.leaf ⟨3721,-3012,-130,2985,-4547⟩)) (.branch (.leaf ⟨3751,-3156,-310,2996,-4415⟩) (.leaf ⟨3766,-3187,-523,2946,-4299⟩) (.leaf ⟨3736,-3054,-328,2940,-4437⟩) (.leaf ⟨3751,-3080,-534,2889,-4326⟩)) (.branch (.leaf ⟨3693,-2866,31,2976,-4674⟩) (.leaf ⟨3706,-2917,-153,2933,-4566⟩) (.leaf ⟨3677,-2778,3,2928,-4690⟩) (.leaf ⟨3692,-2825,-174,2883,-4586⟩)) (.branch (.leaf ⟨3721,-2954,-344,2887,-4460⟩) (.leaf ⟨3735,-2978,-542,2835,-4353⟩) (.leaf ⟨3707,-2859,-359,2835,-4484⟩) (.leaf ⟨3721,-2879,-550,2782,-4381⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23033 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3779,-3201,-742,2889,-4182⟩) (.leaf ⟨3792,-3198,-967,2823,-4062⟩) (.leaf ⟨3764,-3092,-745,2831,-4213⟩) (.leaf ⟨3776,-3087,-961,2764,-4098⟩)) (.branch (.leaf ⟨3803,-3177,-1195,2748,-3942⟩) (.leaf ⟨3813,-3138,-1425,2664,-3820⟩) (.leaf ⟨3787,-3065,-1180,2689,-3982⟩) (.leaf ⟨3797,-3025,-1401,2604,-3865⟩)) (.branch (.leaf ⟨3749,-2987,-746,2775,-4244⟩) (.leaf ⟨3761,-2980,-954,2708,-4133⟩) (.leaf ⟨3734,-2886,-746,2721,-4276⟩) (.leaf ⟨3745,-2877,-946,2653,-4169⟩)) (.branch (.leaf ⟨3771,-2957,-1164,2632,-4022⟩) (.leaf ⟨3781,-2916,-1376,2547,-3910⟩) (.leaf ⟨3756,-2853,-1148,2577,-4062⟩) (.leaf ⟨3765,-2812,-1352,2492,-3954⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23100 : BoxCovered ⟨⟨-1024,-768⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4017,-3124,-12,3514,-3093⟩) (.leaf ⟨4039,-3148,-81,3404,-2891⟩) (.leaf ⟨4008,-3089,-24,3415,-3144⟩) (.leaf ⟨4030,-3113,-94,3305,-2951⟩)) (.branch (.leaf ⟨4059,-4654,-2826,3276,-2691⟩) (.leaf ⟨4067,-4500,-3209,3129,-2493⟩) (.leaf ⟨4040,-4482,-2771,3178,-2759⟩) (.leaf ⟨4048,-4330,-3137,3033,-2570⟩)) (.branch (.leaf ⟨3999,-3053,-36,3321,-3194⟩) (.leaf ⟨4011,-4427,-2355,3211,-3010⟩) (.leaf ⟨3982,-4341,-1968,3230,-3245⟩) (.leaf ⟨3992,-4257,-2308,3121,-3068⟩)) (.branch (.leaf ⟨4020,-4310,-2710,3085,-2826⟩) (.leaf ⟨4028,-4166,-3063,2942,-2646⟩) (.leaf ⟨4001,-4144,-2648,2996,-2893⟩) (.leaf ⟨4008,-3997,-2981,2855,-2721⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23101 : BoxCovered ⟨⟨-768,-512⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4074,-4308,-3584,2964,-2299⟩) (.leaf ⟨4079,-4080,-3946,2781,-2113⟩) (.leaf ⟨4054,-4143,-3494,2871,-2386⟩) (.leaf ⟨4059,-3922,-3839,2692,-2208⟩)) (.branch (.leaf ⟨4083,-3816,-4291,2579,-1935⟩) (.leaf ⟨4086,-3517,-4614,2361,-1768⟩) (.leaf ⟨4063,-3676,-4179,2495,-2039⟩) (.leaf ⟨4065,-3378,-4476,2282,-1880⟩)) (.branch (.leaf ⟨4034,-3983,-3404,2783,-2470⟩) (.leaf ⟨4039,-3768,-3732,2607,-2301⟩) (.leaf ⟨4014,-3820,-3306,2698,-2553⟩) (.leaf ⟨4019,-3611,-3619,2526,-2392⟩)) (.branch (.leaf ⟨4042,-3521,-4045,2415,-2140⟩) (.leaf ⟨4044,-3239,-4334,2208,-1989⟩) (.leaf ⟨4022,-3372,-3916,2339,-2238⟩) (.leaf ⟨4024,-3105,-4196,2137,-2095⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23102 : BoxCovered ⟨⟨-1024,-768⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3963,-4177,-1934,3144,-3296⟩) (.leaf ⟨3973,-4094,-2260,3035,-3127⟩) (.leaf ⟨3945,-4019,-1900,3061,-3347⟩) (.leaf ⟨3954,-3935,-2211,2952,-3185⟩)) (.branch (.leaf ⟨3981,-3979,-2582,2911,-2959⟩) (.leaf ⟨3988,-3836,-2900,2772,-2795⟩) (.leaf ⟨3962,-3823,-2519,2829,-3025⟩) (.leaf ⟨3969,-3683,-2823,2692,-2867⟩)) (.branch (.leaf ⟨3927,-3867,-1865,2981,-3398⟩) (.leaf ⟨3936,-3783,-2162,2873,-3243⟩) (.leaf ⟨3909,-3721,-1830,2905,-3448⟩) (.leaf ⟨3917,-3638,-2114,2798,-3300⟩)) (.branch (.leaf ⟨3944,-3673,-2457,2752,-3089⟩) (.leaf ⟨3950,-3537,-2747,2616,-2939⟩) (.leaf ⟨3925,-3530,-2396,2677,-3153⟩) (.leaf ⟨3931,-3397,-2673,2544,-3009⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23103 : BoxCovered ⟨⟨-768,-512⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3994,-3664,-3211,2618,-2635⟩) (.leaf ⟨3998,-3461,-3508,2449,-2481⟩) (.leaf ⟨3975,-3515,-3118,2541,-2715⟩) (.leaf ⟨3979,-3319,-3402,2376,-2568⟩)) (.branch (.leaf ⟨4002,-3231,-3792,2266,-2335⟩) (.leaf ⟨4004,-2974,-4058,2069,-2198⟩) (.leaf ⟨3982,-3097,-3672,2197,-2429⟩) (.leaf ⟨3984,-2849,-3925,2005,-2298⟩)) (.branch (.leaf ⟨3955,-3373,-3029,2468,-2793⟩) (.leaf ⟨3959,-3184,-3299,2306,-2653⟩) (.leaf ⟨3936,-3238,-2942,2398,-2870⟩) (.leaf ⟨3940,-3055,-3200,2239,-2736⟩)) (.branch (.leaf ⟨3962,-2969,-3557,2131,-2520⟩) (.leaf ⟨3964,-2730,-3797,1944,-2396⟩) (.leaf ⟨3943,-2848,-3445,2068,-2610⟩) (.leaf ⟨3944,-2617,-3674,1885,-2491⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23120 : BoxCovered ⟨⟨-1024,-768⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3891,-3581,-1794,2832,-3499⟩) (.leaf ⟨3899,-3499,-2067,2725,-3357⟩) (.leaf ⟨3873,-3448,-1760,2763,-3549⟩) (.leaf ⟨3882,-3367,-2020,2656,-3413⟩)) (.branch (.leaf ⟨3907,-3393,-2337,2606,-3216⟩) (.leaf ⟨3913,-3263,-2601,2475,-3079⟩) (.leaf ⟨3889,-3263,-2278,2538,-3278⟩) (.leaf ⟨3895,-3136,-2531,2408,-3147⟩)) (.branch (.leaf ⟨3856,-3320,-1725,2695,-3599⟩) (.leaf ⟨3864,-3240,-1975,2590,-3469⟩) (.leaf ⟨3839,-3197,-1690,2631,-3649⟩) (.leaf ⟨3847,-3118,-1929,2526,-3524⟩)) (.branch (.leaf ⟨3871,-3138,-2221,2473,-3340⟩) (.leaf ⟨3877,-3014,-2463,2345,-3214⟩) (.leaf ⟨3854,-3018,-2166,2411,-3401⟩) (.leaf ⟨3859,-2898,-2396,2284,-3280⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23121 : BoxCovered ⟨⟨-768,-512⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3918,-3109,-2858,2331,-2946⟩) (.leaf ⟨3921,-2932,-3104,2175,-2818⟩) (.leaf ⟨3899,-2986,-2776,2267,-3020⟩) (.leaf ⟨3903,-2814,-3011,2114,-2898⟩)) (.branch (.leaf ⟨3924,-2732,-3337,2008,-2697⟩) (.leaf ⟨3925,-2510,-3556,1830,-2584⟩) (.leaf ⟨3905,-2621,-3234,1951,-2782⟩) (.leaf ⟨3907,-2407,-3442,1777,-2675⟩)) (.branch (.leaf ⟨3881,-2869,-2697,2206,-3093⟩) (.leaf ⟨3885,-2702,-2921,2056,-2976⟩) (.leaf ⟨3863,-2757,-2620,2148,-3164⟩) (.leaf ⟨3867,-2596,-2834,2001,-3053⟩)) (.branch (.leaf ⟨3887,-2516,-3134,1896,-2866⟩) (.leaf ⟨3888,-2309,-3332,1726,-2763⟩) (.leaf ⟨3869,-2415,-3037,1844,-2948⟩) (.leaf ⟨3870,-2216,-3226,1678,-2850⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23122 : BoxCovered ⟨⟨-1024,-768⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3822,-3079,-1656,2569,-3699⟩) (.leaf ⟨3830,-3001,-1885,2465,-3579⟩) (.leaf ⟨3806,-2967,-1622,2510,-3749⟩) (.leaf ⟨3813,-2890,-1842,2407,-3633⟩)) (.branch (.leaf ⟨3836,-2904,-2111,2351,-3461⟩) (.leaf ⟨3842,-2786,-2332,2226,-3346⟩) (.leaf ⟨3819,-2794,-2058,2294,-3520⟩) (.leaf ⟨3825,-2680,-2269,2171,-3410⟩)) (.branch (.leaf ⟨3790,-2859,-1589,2453,-3798⟩) (.leaf ⟨3797,-2783,-1799,2351,-3687⟩) (.leaf ⟨3773,-2755,-1555,2399,-3847⟩) (.leaf ⟨3780,-2681,-1757,2297,-3741⟩)) (.branch (.leaf ⟨3803,-2690,-2006,2239,-3579⟩) (.leaf ⟨3808,-2578,-2208,2118,-3473⟩) (.leaf ⟨3786,-2589,-1956,2186,-3637⟩) (.leaf ⟨3791,-2481,-2149,2067,-3535⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23123 : BoxCovered ⟨⟨-768,-512⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3846,-2650,-2546,2092,-3234⟩) (.leaf ⟨3849,-2494,-2750,1948,-3128⟩) (.leaf ⟨3829,-2547,-2474,2039,-3303⟩) (.leaf ⟨3831,-2396,-2669,1897,-3202⟩)) (.branch (.leaf ⟨3851,-2319,-2944,1794,-3027⟩) (.leaf ⟨3852,-2128,-3124,1632,-2934⟩) (.leaf ⟨3834,-2228,-2854,1747,-3106⟩) (.leaf ⟨3835,-2043,-3026,1588,-3016⟩)) (.branch (.leaf ⟨3812,-2449,-2404,1988,-3371⟩) (.leaf ⟨3814,-2303,-2590,1849,-3274⟩) (.leaf ⟨3795,-2356,-2336,1939,-3438⟩) (.leaf ⟨3798,-2214,-2514,1803,-3345⟩)) (.branch (.leaf ⟨3817,-2141,-2767,1702,-3182⟩) (.leaf ⟨3818,-1962,-2931,1546,-3097⟩) (.leaf ⟨3800,-2057,-2683,1658,-3257⟩) (.leaf ⟨3801,-1885,-2840,1506,-3175⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3629,-2132,943,3669,-6237⟩) (.outside) (.leaf ⟨3616,-2080,893,3549,-6068⟩)) (.branch (.leaf ⟨3636,-2233,834,3404,-5761⟩) (.leaf ⟨3642,-2329,714,3223,-5430⟩) (.leaf ⟨3623,-2177,786,3325,-5676⟩) (.leaf ⟨3628,-2267,669,3166,-5394⟩)) (.outside) (.branch (.leaf ⟨3609,-2121,740,3246,-5599⟩) (.leaf ⟨3614,-2208,626,3107,-5359⟩) (.outside) (.leaf ⟨3600,-2149,586,3049,-5327⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3647,-2418,585,3105,-5205⟩) (.leaf ⟨3652,-2500,446,3026,-5043⟩) (.leaf ⟨3633,-2352,543,3056,-5192⟩) (.leaf ⟨3637,-2429,409,2982,-5044⟩)) (.branch (.leaf ⟨3655,-2574,299,2970,-4917⟩) (.leaf ⟨3659,-2638,142,2924,-4808⟩) (.leaf ⟨3641,-2499,265,2926,-4925⟩) (.leaf ⟨3643,-2559,114,2879,-4822⟩)) (.branch (.leaf ⟨3619,-2288,504,3008,-5180⟩) (.leaf ⟨3622,-2361,373,2938,-5046⟩) (.leaf ⟨3605,-2225,466,2960,-5170⟩) (.leaf ⟨3608,-2294,339,2894,-5049⟩)) (.branch (.leaf ⟨3626,-2426,234,2883,-4935⟩) (.leaf ⟨3628,-2483,87,2836,-4837⟩) (.leaf ⟨3611,-2356,204,2841,-4946⟩) (.leaf ⟨3614,-2409,62,2794,-4852⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3712,3840⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3591,-2164,431,2913,-5164⟩) (.leaf ⟨3595,-2230,307,2851,-5053⟩) (.outside) (.outside)) (.branch (.leaf ⟨3597,-2287,176,2800,-4957⟩) (.leaf ⟨3600,-2337,38,2753,-4869⟩) (.leaf ⟨3583,-2221,150,2760,-4971⟩) (.leaf ⟨3585,-2268,17,2713,-4887⟩)) (.outside) (.branch (.outside) (.leaf ⟨3572,-2200,-4,2675,-4906⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23210 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3663,-2692,-22,2880,-4707⟩) (.leaf ⟨3678,-2735,-194,2835,-4607⟩) (.leaf ⟨3650,-2610,-45,2834,-4724⟩) (.leaf ⟨3664,-2649,-211,2788,-4629⟩)) (.branch (.leaf ⟨3693,-2766,-372,2786,-4509⟩) (.leaf ⟨3706,-2784,-556,2731,-4409⟩) (.leaf ⟨3679,-2677,-384,2738,-4534⟩) (.leaf ⟨3692,-2693,-561,2682,-4438⟩)) (.branch (.leaf ⟨3636,-2530,-67,2790,-4743⟩) (.leaf ⟨3651,-2566,-228,2742,-4652⟩) (.leaf ⟨3623,-2452,-87,2747,-4763⟩) (.leaf ⟨3638,-2486,-242,2698,-4675⟩)) (.branch (.leaf ⟨3665,-2591,-394,2691,-4560⟩) (.leaf ⟨3678,-2605,-565,2634,-4468⟩) (.leaf ⟨3652,-2508,-403,2646,-4587⟩) (.leaf ⟨3664,-2519,-568,2589,-4497⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23211 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3719,-2789,-745,2669,-4308⟩) (.leaf ⟨3730,-2778,-937,2601,-4205⟩) (.leaf ⟨3704,-2695,-743,2620,-4341⟩) (.leaf ⟨3715,-2683,-928,2550,-4242⟩)) (.branch (.leaf ⟨3741,-2753,-1132,2524,-4102⟩) (.leaf ⟨3750,-2712,-1328,2439,-3999⟩) (.leaf ⟨3725,-2657,-1115,2473,-4142⟩) (.leaf ⟨3734,-2616,-1303,2389,-4043⟩)) (.branch (.leaf ⟨3690,-2605,-740,2571,-4374⟩) (.leaf ⟨3701,-2592,-918,2501,-4278⟩) (.leaf ⟨3676,-2518,-737,2525,-4407⟩) (.leaf ⟨3686,-2504,-908,2455,-4315⟩)) (.branch (.leaf ⟨3711,-2565,-1098,2424,-4183⟩) (.leaf ⟨3719,-2524,-1279,2340,-4087⟩) (.leaf ⟨3696,-2477,-1081,2377,-4223⟩) (.leaf ⟨3704,-2436,-1255,2293,-4131⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23212 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3611,-2377,-106,2705,-4784⟩) (.leaf ⟨3625,-2408,-256,2656,-4699⟩) (.leaf ⟨3598,-2305,-123,2665,-4805⟩) (.leaf ⟨3612,-2333,-268,2615,-4724⟩)) (.branch (.leaf ⟨3638,-2428,-411,2603,-4614⟩) (.leaf ⟨3651,-2437,-570,2545,-4528⟩) (.leaf ⟨3625,-2351,-418,2561,-4642⟩) (.leaf ⟨3637,-2358,-571,2502,-4558⟩)) (.branch (.leaf ⟨3586,-2235,-139,2626,-4827⟩) (.leaf ⟨3600,-2261,-279,2575,-4749⟩) (.leaf ⟨3574,-2167,-153,2589,-4850⟩) (.leaf ⟨3587,-2191,-289,2537,-4775⟩)) (.branch (.leaf ⟨3612,-2276,-424,2521,-4670⟩) (.leaf ⟨3624,-2282,-572,2461,-4589⟩) (.leaf ⟨3600,-2205,-429,2482,-4698⟩) (.leaf ⟨3611,-2208,-572,2421,-4621⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23213 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3662,-2435,-733,2480,-4440⟩) (.leaf ⟨3673,-2420,-898,2410,-4352⟩) (.leaf ⟨3648,-2354,-728,2437,-4474⟩) (.leaf ⟨3658,-2338,-887,2366,-4389⟩)) (.branch (.leaf ⟨3682,-2392,-1064,2332,-4263⟩) (.leaf ⟨3690,-2351,-1231,2248,-4175⟩) (.leaf ⟨3667,-2310,-1047,2289,-4304⟩) (.leaf ⟨3675,-2269,-1207,2205,-4219⟩)) (.branch (.leaf ⟨3635,-2277,-723,2395,-4508⟩) (.leaf ⟨3645,-2260,-876,2324,-4426⟩) (.leaf ⟨3622,-2202,-717,2355,-4542⟩) (.leaf ⟨3631,-2184,-865,2284,-4463⟩)) (.branch (.leaf ⟨3653,-2231,-1030,2247,-4344⟩) (.leaf ⟨3661,-2191,-1184,2163,-4262⟩) (.leaf ⟨3640,-2156,-1013,2206,-4384⟩) (.leaf ⟨3647,-2116,-1161,2123,-4305⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23300 : BoxCovered ⟨⟨-1024,-768⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3758,-2656,-1523,2347,-3896⟩) (.leaf ⟨3764,-2583,-1716,2245,-3794⟩) (.leaf ⟨3742,-2560,-1491,2296,-3944⟩) (.leaf ⟨3749,-2489,-1676,2196,-3846⟩)) (.branch (.leaf ⟨3770,-2493,-1906,2136,-3694⟩) (.leaf ⟨3775,-2388,-2092,2018,-3597⟩) (.leaf ⟨3754,-2401,-1858,2088,-3750⟩) (.leaf ⟨3759,-2299,-2036,1971,-3657⟩)) (.branch (.leaf ⟨3727,-2469,-1459,2248,-3992⟩) (.leaf ⟨3733,-2398,-1637,2149,-3898⟩) (.leaf ⟨3712,-2381,-1428,2202,-4040⟩) (.leaf ⟨3718,-2312,-1598,2103,-3949⟩)) (.branch (.leaf ⟨3738,-2313,-1811,2041,-3806⟩) (.leaf ⟨3743,-2213,-1981,1927,-3717⟩) (.leaf ⟨3723,-2229,-1766,1997,-3861⟩) (.leaf ⟨3727,-2132,-1928,1884,-3776⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23301 : BoxCovered ⟨⟨-768,-512⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3778,-2266,-2270,1892,-3503⟩) (.leaf ⟨3781,-2129,-2441,1758,-3414⟩) (.leaf ⟨3762,-2181,-2207,1847,-3568⟩) (.leaf ⟨3765,-2048,-2370,1716,-3483⟩)) (.branch (.leaf ⟨3783,-1978,-2602,1617,-3330⟩) (.leaf ⟨3784,-1811,-2752,1468,-3252⟩) (.leaf ⟨3767,-1901,-2524,1577,-3402⟩) (.leaf ⟨3768,-1741,-2667,1431,-3328⟩)) (.branch (.leaf ⟨3747,-2099,-2145,1805,-3631⟩) (.leaf ⟨3749,-1971,-2301,1675,-3550⟩) (.leaf ⟨3731,-2021,-2085,1764,-3694⟩) (.leaf ⟨3734,-1896,-2235,1636,-3615⟩)) (.branch (.leaf ⟨3751,-1829,-2448,1539,-3473⟩) (.leaf ⟨3752,-1674,-2585,1396,-3401⟩) (.leaf ⟨3735,-1759,-2375,1503,-3542⟩) (.leaf ⟨3736,-1610,-2506,1363,-3473⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23302 : BoxCovered ⟨⟨-1024,-768⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3697,-2297,-1397,2157,-4087⟩) (.leaf ⟨3703,-2229,-1561,2059,-4000⟩) (.leaf ⟨3682,-2216,-1367,2114,-4134⟩) (.leaf ⟨3688,-2150,-1524,2017,-4051⟩)) (.branch (.leaf ⟨3708,-2148,-1721,1954,-3916⟩) (.leaf ⟨3712,-2053,-1877,1843,-3834⟩) (.leaf ⟨3693,-2070,-1678,1914,-3970⟩) (.leaf ⟨3697,-1978,-1827,1803,-3891⟩)) (.branch (.leaf ⟨3668,-2138,-1337,2073,-4181⟩) (.leaf ⟨3674,-2073,-1488,1977,-4101⟩) (.leaf ⟨3654,-2064,-1308,2034,-4227⟩) (.leaf ⟨3660,-2000,-1453,1938,-4150⟩)) (.branch (.leaf ⟨3679,-1996,-1636,1874,-4023⟩) (.leaf ⟨3683,-1907,-1779,1765,-3947⟩) (.leaf ⟨3664,-1925,-1594,1837,-4075⟩) (.leaf ⟨3668,-1838,-1732,1729,-4003⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23303 : BoxCovered ⟨⟨-768,-512⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3716,-1946,-2027,1724,-3755⟩) (.leaf ⟨3718,-1825,-2170,1599,-3680⟩) (.leaf ⟨3701,-1874,-1971,1687,-3815⟩) (.leaf ⟨3703,-1757,-2108,1564,-3744⟩)) (.branch (.leaf ⟨3719,-1693,-2305,1468,-3610⟩) (.leaf ⟨3720,-1549,-2430,1331,-3544⟩) (.leaf ⟨3704,-1629,-2237,1435,-3676⟩) (.leaf ⟨3704,-1490,-2356,1300,-3613⟩)) (.branch (.leaf ⟨3686,-1805,-1917,1650,-3875⟩) (.leaf ⟨3688,-1692,-2048,1529,-3806⟩) (.leaf ⟨3671,-1739,-1864,1616,-3933⟩) (.leaf ⟨3673,-1630,-1989,1497,-3867⟩)) (.branch (.leaf ⟨3689,-1568,-2171,1403,-3741⟩) (.leaf ⟨3689,-1434,-2285,1271,-3681⟩) (.leaf ⟨3674,-1510,-2107,1372,-3805⟩) (.leaf ⟨3674,-1380,-2217,1243,-3748⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23320 : BoxCovered ⟨⟨-1024,-768⟩,⟨3840,3968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3640,-1992,-1279,1996,-4273⟩) (.leaf ⟨3646,-1930,-1418,1901,-4199⟩) (.leaf ⟨3627,-1923,-1251,1959,-4319⟩) (.leaf ⟨3632,-1862,-1385,1865,-4248⟩)) (.branch (.leaf ⟨3650,-1856,-1554,1801,-4127⟩) (.leaf ⟨3654,-1772,-1686,1694,-4058⟩) (.leaf ⟨3636,-1791,-1515,1766,-4179⟩) (.leaf ⟨3640,-1708,-1642,1661,-4112⟩)) (.branch (.leaf ⟨3614,-1857,-1224,1924,-4364⟩) (.leaf ⟨3619,-1797,-1352,1831,-4296⟩) (.leaf ⟨3601,-1794,-1197,1890,-4409⟩) (.leaf ⟨3605,-1735,-1320,1798,-4344⟩)) (.branch (.leaf ⟨3623,-1728,-1477,1732,-4230⟩) (.leaf ⟨3626,-1648,-1599,1629,-4165⟩) (.leaf ⟨3609,-1667,-1440,1700,-4280⟩) (.leaf ⟨3613,-1589,-1557,1598,-4218⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23321 : BoxCovered ⟨⟨-768,-512⟩,⟨3840,3968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3657,-1676,-1813,1583,-3991⟩) (.leaf ⟨3659,-1570,-1933,1465,-3928⟩) (.leaf ⟨3642,-1616,-1763,1551,-4048⟩) (.leaf ⟨3644,-1513,-1878,1435,-3987⟩)) (.branch (.leaf ⟨3659,-1454,-2046,1343,-3868⟩) (.leaf ⟨3659,-1329,-2151,1216,-3813⟩) (.leaf ⟨3645,-1401,-1987,1315,-3930⟩) (.leaf ⟨3645,-1280,-2087,1190,-3878⟩)) (.branch (.leaf ⟨3628,-1558,-1715,1520,-4104⟩) (.leaf ⟨3630,-1458,-1825,1406,-4046⟩) (.leaf ⟨3615,-1502,-1668,1491,-4159⟩) (.leaf ⟨3616,-1406,-1774,1379,-4103⟩)) (.branch (.leaf ⟨3631,-1350,-1929,1288,-3991⟩) (.leaf ⟨3630,-1233,-2025,1165,-3941⟩) (.leaf ⟨3617,-1301,-1874,1262,-4051⟩) (.leaf ⟨3616,-1188,-1966,1142,-4002⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23322 : BoxCovered ⟨⟨-1024,-768⟩,⟨3968,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3587,-1733,-1170,1858,-4454⟩) (.leaf ⟨3592,-1675,-1289,1766,-4391⟩) (.outside) (.outside)) (.branch (.leaf ⟨3596,-1609,-1404,1670,-4330⟩) (.leaf ⟨3599,-1533,-1516,1568,-4270⟩) (.leaf ⟨3583,-1553,-1369,1640,-4379⟩) (.leaf ⟨3586,-1480,-1477,1540,-4322⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23323 : BoxCovered ⟨⟨-768,-512⟩,⟨3968,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3601,-1449,-1623,1463,-4214⟩) (.leaf ⟨3602,-1356,-1725,1352,-4160⟩) (.leaf ⟨3587,-1398,-1579,1435,-4267⟩) (.leaf ⟨3589,-1307,-1677,1327,-4216⟩)) (.branch (.leaf ⟨3603,-1254,-1820,1238,-4110⟩) (.leaf ⟨3602,-1145,-1908,1119,-4063⟩) (.leaf ⟨3589,-1209,-1768,1214,-4168⟩) (.leaf ⟨3589,-1103,-1853,1097,-4123⟩)) (.branch (.leaf ⟨3574,-1349,-1537,1409,-4320⟩) (.leaf ⟨3575,-1261,-1630,1302,-4271⟩) (.outside) (.outside)) (.branch (.leaf ⟨3575,-1166,-1718,1191,-4224⟩) (.leaf ⟨3575,-1064,-1799,1076,-4182⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2000 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2048,2304⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2001 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20010 box20011 box20012 box20013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2002 : BoxCovered ⟨⟨-4096,-3584⟩,⟨2304,2560⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2003 : BoxCovered ⟨⟨-3584,-3072⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20030 box20031 box20032 box20033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2010 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20100 box20101 box20102 box20103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2011 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2048,2304⟩⟩ :=
  covered_branch box20110 box20111 box20112 box20113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2012 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20120 box20121 box20122 box20123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2013 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2304,2560⟩⟩ :=
  covered_branch box20130 box20131 box20132 box20133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2030 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20300 box20301 box20302 box20303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2031 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2560,2816⟩⟩ :=
  covered_branch box20310 box20311 box20312 box20313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20320 box20321 box20322 box20323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2033 : BoxCovered ⟨⟨-2560,-2048⟩,⟨2816,3072⟩⟩ :=
  covered_branch box20330 box20331 box20332 box20333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2100 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2048,2304⟩⟩ :=
  covered_branch box21000 box21001 box21002 box21003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2101 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4285,-1686,2794,7722,-7116⟩) (.leaf ⟨4285,-2759,1845,8510,-6465⟩) (.leaf ⟨4284,-2143,2607,7404,-6685⟩) (.leaf ⟨4280,-3074,1635,8095,-6039⟩)) (.branch (.leaf ⟨4275,-3949,237,8884,-5999⟩) (.leaf ⟨4263,-3926,173,8685,-6065⟩) (.leaf ⟨4265,-3915,251,8447,-5555⟩) (.leaf ⟨4254,-3894,181,8309,-5551⟩)) (.branch (.leaf ⟨4280,-2555,2422,7089,-6309⟩) (.leaf ⟨4272,-3325,1437,7694,-5672⟩) (.leaf ⟨4275,-2906,2244,6780,-5983⟩) (.leaf ⟨4260,-3865,365,7307,-5357⟩)) (.branch (.leaf ⟨4254,-3877,264,8030,-5148⟩) (.leaf ⟨4245,-3859,188,7960,-5026⟩) (.leaf ⟨4242,-3836,276,7626,-4788⟩) (.leaf ⟨4235,-3820,193,7618,-4519⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2102 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2304,2560⟩⟩ :=
  covered_branch box21020 box21021 box21022 box21023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2103 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4266,-3192,2079,6480,-5703⟩) (.leaf ⟨4246,-3817,382,6935,-5090⟩) (.leaf ⟨4256,-3802,510,6191,-5462⟩) (.leaf ⟨4230,-3765,397,6579,-4866⟩)) (.branch (.leaf ⟨4230,-3791,286,7232,-4480⟩) (.leaf ⟨4225,-3779,197,7272,-4058⟩) (.leaf ⟨4216,-3744,294,6844,-4231⟩) (.leaf ⟨4213,-3735,199,6911,-3682⟩)) (.branch (.leaf ⟨4237,-3741,530,5912,-5258⟩) (.leaf ⟨4213,-3710,411,6241,-4681⟩) (.leaf ⟨4217,-3676,548,5645,-5085⟩) (.leaf ⟨4195,-3651,421,5920,-4530⟩)) (.branch (.leaf ⟨4200,-3693,304,6467,-4040⟩) (.leaf ⟨4201,-3688,199,6539,-3402⟩) (.leaf ⟨4185,-3639,307,6105,-3896⟩) (.leaf ⟨4188,-3638,198,6163,-3220⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2110 : BoxCovered ⟨⟨-1024,-512⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4259,-3915,114,8203,-6426⟩) (.leaf ⟨4261,-3914,60,7591,-6866⟩) (.leaf ⟨4252,-3885,116,7881,-5852⟩) (.leaf ⟨4256,-3887,57,7304,-6237⟩)) (.branch (.leaf ⟨4269,-3923,10,6863,-7324⟩) (.leaf ⟨4281,-3940,-34,6008,-7807⟩) (.leaf ⟨4266,-3898,3,6595,-6629⟩) (.branch (.leaf ⟨4257,-3918,-31,6039,-7253⟩) (.leaf ⟨4265,-3930,-53,5587,-7466⟩) (.leaf ⟨4256,-3907,-36,5911,-6854⟩) (.leaf ⟨4265,-3919,-59,5456,-7038⟩))) (.branch (.leaf ⟨4245,-3852,117,7590,-5222⟩) (.leaf ⟨4251,-3857,53,7041,-5526⟩) (.leaf ⟨4237,-3817,117,7310,-4564⟩) (.leaf ⟨4245,-3825,47,6792,-4751⟩)) (.branch (.branch (.leaf ⟨4238,-3874,10,6580,-6117⟩) (.leaf ⟨4245,-3883,-17,6202,-6281⟩) (.leaf ⟨4235,-3860,6,6456,-5723⟩) (.leaf ⟨4243,-3870,-22,6078,-5859⟩)) (.branch (.leaf ⟨4254,-3895,-42,5784,-6436⟩) (.leaf ⟨4264,-3908,-66,5326,-6589⟩) (.leaf ⟨4253,-3882,-49,5658,-5984⟩) (.leaf ⟨4263,-3896,-73,5195,-6113⟩)) (.branch (.leaf ⟨4232,-3845,1,6334,-5308⟩) (.leaf ⟨4241,-3856,-28,5956,-5415⟩) (.leaf ⟨4229,-3830,-4,6213,-4876⟩) (.leaf ⟨4239,-3841,-34,5835,-4951⟩)) (.branch (.leaf ⟨4251,-3869,-56,5533,-5517⟩) (.leaf ⟨4262,-3884,-81,5065,-5614⟩) (.leaf ⟨4249,-3855,-63,5409,-5030⟩) (.leaf ⟨4261,-3872,-90,4937,-5096⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2111 : BoxCovered ⟨⟨-512,0⟩,⟨2048,2304⟩⟩ :=
  covered_branch box21110 box21111 box21112 box21113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2112 : BoxCovered ⟨⟨-1024,-512⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4228,-3779,115,7027,-3914⟩) (.leaf ⟨4238,-3790,40,6548,-3945⟩) (.leaf ⟨4219,-3739,111,6729,-3326⟩) (.leaf ⟨4231,-3753,31,6299,-3159⟩)) (.branch (.branch (.leaf ⟨4226,-3814,-9,6095,-4430⟩) (.leaf ⟨4236,-3826,-41,5716,-4481⟩) (.leaf ⟨4223,-3797,-15,5977,-3976⟩) (.leaf ⟨4234,-3811,-48,5599,-3995⟩)) (.branch (.leaf ⟨4248,-3841,-71,5288,-4521⟩) (.leaf ⟨4260,-3858,-99,4812,-4565⟩) (.leaf ⟨4246,-3826,-79,5171,-4012⟩) (.leaf ⟨4259,-3845,-108,4693,-4028⟩)) (.branch (.leaf ⟨4219,-3780,-22,5861,-3531⟩) (.leaf ⟨4231,-3794,-56,5486,-3515⟩) (.leaf ⟨4216,-3762,-28,5746,-3088⟩) (.leaf ⟨4228,-3777,-64,5376,-3044⟩)) (.branch (.leaf ⟨4244,-3811,-88,5059,-3503⟩) (.leaf ⟨4257,-3830,-118,4581,-3500⟩) (.leaf ⟨4242,-3795,-97,4954,-3001⟩) (.leaf ⟨4256,-3816,-129,4478,-2974⟩))) (.branch (.leaf ⟨4209,-3695,106,6404,-2865⟩) (.leaf ⟨4223,-3713,20,6032,-2482⟩) (.leaf ⟨4198,-3649,98,6051,-2566⟩) (.leaf ⟨4215,-3671,7,5735,-1995⟩)) (.branch (.branch (.leaf ⟨4212,-3743,-36,5629,-2673⟩) (.leaf ⟨4225,-3760,-72,5268,-2591⟩) (.leaf ⟨4208,-3724,-44,5511,-2291⟩) (.leaf ⟨4222,-3742,-81,5162,-2168⟩)) (.branch (.leaf ⟨4239,-3779,-107,4853,-2524⟩) (.leaf ⟨4254,-3800,-140,4385,-2472⟩) (.leaf ⟨4237,-3762,-117,4758,-2068⟩) (.leaf ⟨4252,-3410,-531,4300,-1997⟩)) (.branch (.leaf ⟨4205,-3705,-52,5389,-1950⟩) (.leaf ⟨4219,-3723,-91,5054,-1789⟩) (.leaf ⟨4201,-3684,-61,5259,-1673⟩) (.leaf ⟨4216,-3704,-101,4942,-1469⟩)) (.branch (.leaf ⟨4234,-3744,-128,4665,-1659⟩) (.leaf ⟨4249,-3307,-698,4220,-1566⟩) (.leaf ⟨4232,-3726,-140,4570,-1299⟩) (.leaf ⟨4247,-3208,-899,4144,-1177⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113 : BoxCovered ⟨⟨-512,0⟩,⟨2304,2560⟩⟩ :=
  covered_branch box21130 box21131 box21132 box21133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2120 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2560,2816⟩⟩ :=
  covered_branch box21200 box21201 box21202 box21203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2121 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4196,-3608,563,5391,-4941⟩) (.leaf ⟨4176,-3588,429,5617,-4410⟩) (.leaf ⟨4173,-3536,575,5150,-4822⟩) (.leaf ⟨4155,-3523,435,5331,-4316⟩)) (.branch (.leaf ⟨4169,-3582,309,5761,-3796⟩) (.leaf ⟨4174,-3585,194,5794,-3120⟩) (.leaf ⟨4153,-3525,310,5436,-3730⟩) (.leaf ⟨4160,-3529,188,5442,-3079⟩)) (.branch (.leaf ⟨4149,-3461,583,4921,-4725⟩) (.leaf ⟨4133,-3454,437,5062,-4246⟩) (.leaf ⟨4124,-3384,587,4705,-4648⟩) (.leaf ⟨4113,-3384,437,4811,-4194⟩)) (.branch (.leaf ⟨4135,-3458,303,5133,-3692⟩) (.leaf ⟨4145,-3472,179,5111,-3079⟩) (.leaf ⟨4117,-3392,298,4850,-3676⟩) (.leaf ⟨4129,-3410,170,4804,-3105⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2122 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2816,3072⟩⟩ :=
  covered_branch box21220 box21221 box21222 box21223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2123 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4097,-3304,588,4501,-4589⟩) (.leaf ⟨4092,-3310,433,4576,-4160⟩) (.leaf ⟨4070,-3223,585,4308,-4544⟩) (.leaf ⟨4070,-3235,427,4356,-4141⟩)) (.branch (.leaf ⟨4099,-3324,290,4587,-3677⟩) (.leaf ⟨4113,-3347,157,4520,-3149⟩) (.leaf ⟨4080,-3255,280,4344,-3692⟩) (.leaf ⟨4096,-3281,143,4259,-3205⟩)) (.branch (.leaf ⟨4044,-3140,578,4127,-4513⟩) (.leaf ⟨4049,-3159,417,4151,-4135⟩) (.leaf ⟨4020,-3056,568,3957,-4493⟩) (.leaf ⟨4027,-3081,405,3960,-4139⟩)) (.branch (.leaf ⟨4060,-3183,267,4119,-3717⟩) (.leaf ⟨4079,-3214,126,4020,-3269⟩) (.leaf ⟨4041,-3110,253,3911,-3752⟩) (.leaf ⟨4062,-3144,108,3799,-3338⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2130 : BoxCovered ⟨⟨-1024,-512⟩,⟨2560,2816⟩⟩ :=
  covered_branch box21300 box21301 box21302 box21303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2131 : BoxCovered ⟨⟨-512,0⟩,⟨2560,2816⟩⟩ :=
  covered_branch box21310 box21311 box21312 box21313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2132 : BoxCovered ⟨⟨-1024,-512⟩,⟨2816,3072⟩⟩ :=
  covered_branch box21320 box21321 box21322 box21323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2133 : BoxCovered ⟨⟨-512,0⟩,⟨2816,3072⟩⟩ :=
  covered_branch box21330 box21331 box21332 box21333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2210 : BoxCovered ⟨⟨-3072,-2560⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.outside) (.leaf ⟨3805,-641,2587,3052,-5807⟩) (.outside) (.outside)) (.branch (.leaf ⟨3817,-818,2630,3088,-5835⟩) (.leaf ⟨3828,-1000,2661,3128,-5858⟩) (.leaf ⟨3803,-838,2546,3093,-5830⟩) (.leaf ⟨3813,-1014,2572,3132,-5860⟩)) (.outside) (.branch (.leaf ⟨3789,-854,2464,3097,-5822⟩) (.leaf ⟨3799,-1024,2486,3136,-5861⟩) (.outside) (.leaf ⟨3785,-1033,2402,3139,-5859⟩))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2211 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3072,3328⟩⟩ :=
  covered_branch box22110 box22111 box22112 box22113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2212 : BoxCovered ⟨⟨-3072,-2560⟩,⟨3328,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2213 : BoxCovered ⟨⟨-2560,-2048⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.branch (.leaf ⟨3733,-1492,1971,3331,-6133⟩) (.leaf ⟨3737,-1647,1934,3418,-6273⟩) (.outside) (.leaf ⟨3722,-1625,1857,3433,-6300⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3739,-1803,1885,3516,-6423⟩) (.leaf ⟨3741,-1961,1824,3610,-6544⟩) (.leaf ⟨3724,-1776,1808,3544,-6480⟩) (.leaf ⟨3726,-1928,1746,3656,-6638⟩)) (.branch (.leaf ⟨3742,-2120,1750,3691,-6611⟩) (.leaf ⟨3745,-2277,1662,3725,-6548⟩) (.leaf ⟨3726,-2079,1672,3758,-6757⟩) (.leaf ⟨3729,-2231,1586,3799,-6712⟩)) (.branch (.leaf ⟨3709,-1748,1733,3569,-6520⟩) (.leaf ⟨3710,-1894,1672,3704,-6729⟩) (.leaf ⟨3695,-1720,1662,3580,-6527⟩) (.leaf ⟨3695,-1860,1600,3742,-6785⟩)) (.branch (.leaf ⟨3710,-2039,1598,3832,-6898⟩) (.leaf ⟨3711,-2184,1512,3900,-6916⟩) (.leaf ⟨3694,-2000,1527,3906,-7025⟩) (.leaf ⟨3694,-2138,1442,4008,-7114⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3680,-1826,1531,3767,-6809⟩) (.outside) (.outside)) (.branch (.leaf ⟨3679,-1960,1459,3965,-7107⟩) (.leaf ⟨3678,-2093,1374,4118,-7292⟩) (.leaf ⟨3664,-1921,1393,4002,-7138⟩) (.leaf ⟨3661,-2048,1310,4235,-7466⟩)) (.outside) (.branch (.outside) (.leaf ⟨3647,-2004,1248,4290,-7507⟩) (.outside) (.outside)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2300 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3072,3328⟩⟩ :=
  covered_branch box23000 box23001 box23002 box23003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2301 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3072,3328⟩⟩ :=
  covered_branch box23010 box23011 box23012 box23013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2302 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23020 box23021 box23022 box23023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2303 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23030 box23031 box23032 box23033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2310 : BoxCovered ⟨⟨-1024,-512⟩,⟨3072,3328⟩⟩ :=
  covered_branch box23100 box23101 box23102 box23103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2311 : BoxCovered ⟨⟨-512,0⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4087,-3185,-4913,2126,-1614⟩) (.leaf ⟨4087,-2823,-5181,1876,-1474⟩) (.leaf ⟨4066,-3059,-4760,2054,-1733⟩) (.leaf ⟨4066,-2711,-5017,1811,-1601⟩)) (.branch (.leaf ⟨4086,-2433,-5417,1612,-1351⟩) (.leaf ⟨4085,-2018,-5615,1336,-1246⟩) (.leaf ⟨4066,-2350,-5261,1556,-1484⟩) (.leaf ⟨4064,-1955,-5456,1289,-1384⟩)) (.branch (.leaf ⟨4046,-2937,-4611,1986,-1849⟩) (.leaf ⟨4045,-2599,-4849,1751,-1724⟩) (.leaf ⟨4025,-2810,-4454,1921,-1962⟩) (.leaf ⟨4025,-2491,-4687,1693,-1842⟩)) (.branch (.leaf ⟨4045,-2247,-5073,1503,-1613⟩) (.leaf ⟨4043,-1868,-5258,1245,-1518⟩) (.leaf ⟨4024,-2148,-4892,1453,-1737⟩) (.leaf ⟨4022,-1786,-5068,1203,-1647⟩))) (.branch (.branch (.leaf ⟨4082,-1582,-5773,1050,-1161⟩) (.leaf ⟨4078,-1129,-5887,755,-1097⟩) (.leaf ⟨4061,-1526,-5588,1013,-1303⟩) (.leaf ⟨4057,-1094,-5702,729,-1242⟩)) (.leaf ⟨4110,-427,-5883,298,-1115⟩) (.leaf ⟨4091,-1240,-5369,827,-1477⟩) (.leaf ⟨4069,-411,-5503,278,-1400⟩)) (.branch (.branch (.leaf ⟨4004,-2691,-4303,1859,-2072⟩) (.leaf ⟨4004,-2384,-4525,1638,-1958⟩) (.leaf ⟨3984,-2577,-4158,1801,-2178⟩) (.leaf ⟨3984,-2282,-4369,1585,-2070⟩)) (.branch (.leaf ⟨4003,-2055,-4718,1405,-1858⟩) (.leaf ⟨4002,-1708,-4886,1163,-1772⟩) (.leaf ⟨3983,-1967,-4554,1360,-1975⟩) (.leaf ⟨3981,-1635,-4712,1125,-1893⟩)) (.branch (.leaf ⟨3964,-2468,-4019,1745,-2282⟩) (.leaf ⟨3964,-2185,-4219,1536,-2179⟩) (.leaf ⟨3945,-2365,-3885,1692,-2382⟩) (.leaf ⟨3945,-2093,-4076,1488,-2284⟩)) (.leaf ⟨4028,-1689,-4395,1185,-2104⟩)) (.branch (.leaf ⟨4050,-1134,-4985,773,-1737⟩) (.leaf ⟨4029,-383,-5121,260,-1668⟩) (.leaf ⟨4010,-1038,-4634,723,-1981⟩) (.leaf ⟨3989,-350,-4756,243,-1919⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2312 : BoxCovered ⟨⟨-1024,-512⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23120 box23121 box23122 box23123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2313 : BoxCovered ⟨⟨-512,0⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3926,-2267,-3757,1641,-2480⟩) (.leaf ⟨3926,-2006,-3938,1443,-2387⟩) (.leaf ⟨3907,-2174,-3633,1593,-2576⟩) (.leaf ⟨3907,-1923,-3806,1400,-2487⟩)) (.leaf ⟨3989,-1549,-4096,1113,-2321⟩) (.branch (.leaf ⟨3889,-2085,-3514,1547,-2669⟩) (.leaf ⟨3889,-1843,-3678,1359,-2584⟩) (.leaf ⟨3871,-2000,-3400,1503,-2760⟩) (.leaf ⟨3870,-1768,-3556,1320,-2679⟩)) (.leaf ⟨3952,-1423,-3820,1048,-2527⟩)) (.branch (.leaf ⟨3971,-952,-4311,679,-2210⟩) (.leaf ⟨3951,-321,-4422,228,-2154⟩) (.leaf ⟨3934,-873,-4015,639,-2426⟩) (.leaf ⟨3913,-295,-4115,215,-2374⟩)) (.branch (.branch (.leaf ⟨3853,-1919,-3290,1461,-2848⟩) (.leaf ⟨3852,-1696,-3439,1283,-2771⟩) (.leaf ⟨3835,-1842,-3184,1422,-2934⟩) (.leaf ⟨3835,-1628,-3326,1248,-2861⟩)) (.leaf ⟨3916,-1309,-3566,989,-2720⟩) (.branch (.leaf ⟨3818,-1769,-3082,1384,-3018⟩) (.leaf ⟨3817,-1562,-3217,1214,-2948⟩) (.leaf ⟨3801,-1699,-2984,1347,-3101⟩) (.leaf ⟨3800,-1500,-3113,1182,-3033⟩)) (.leaf ⟨3881,-1205,-3332,935,-2904⟩)) (.branch (.leaf ⟨3898,-803,-3743,602,-2629⟩) (.leaf ⟨3877,-271,-3833,202,-2582⟩) (.leaf ⟨3863,-739,-3493,569,-2821⟩) (.leaf ⟨3842,-249,-3575,191,-2779⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2320 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23200 box23201 box23202 box23203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2321 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23210 box23211 box23212 box23213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2322 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3840,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2323 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.branch (.outside) (.leaf ⟨3575,-2123,-298,2500,-4801⟩) (.outside) (.outside)) (.branch (.leaf ⟨3587,-2135,-433,2444,-4727⟩) (.leaf ⟨3598,-2137,-571,2383,-4652⟩) (.outside) (.leaf ⟨3586,-2069,-569,2346,-4684⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3609,-2130,-711,2317,-4577⟩) (.leaf ⟨3618,-2112,-853,2245,-4501⟩) (.leaf ⟨3596,-2061,-704,2279,-4611⟩) (.leaf ⟨3605,-2042,-841,2208,-4538⟩)) (.branch (.leaf ⟨3626,-2083,-996,2168,-4424⟩) (.leaf ⟨3634,-2043,-1138,2085,-4348⟩) (.leaf ⟨3613,-2013,-978,2130,-4464⟩) (.leaf ⟨3620,-1973,-1115,2048,-4391⟩)) (.branch (.leaf ⟨3583,-1994,-697,2243,-4646⟩) (.leaf ⟨3592,-1975,-829,2171,-4575⟩) (.outside) (.outside)) (.branch (.leaf ⟨3600,-1946,-961,2094,-4504⟩) (.leaf ⟨3607,-1907,-1093,2012,-4434⟩) (.leaf ⟨3587,-1881,-944,2060,-4544⟩) (.leaf ⟨3594,-1842,-1071,1977,-4476⟩))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2330 : BoxCovered ⟨⟨-1024,-512⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23300 box23301 box23302 box23303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2331 : BoxCovered ⟨⟨-512,0⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3784,-1632,-2889,1312,-3181⟩) (.leaf ⟨3783,-1441,-3012,1151,-3117⟩) (.leaf ⟨3768,-1568,-2798,1279,-3259⟩) (.leaf ⟨3767,-1384,-2916,1121,-3198⟩)) (.leaf ⟨3847,-1111,-3116,886,-3078⟩) (.branch (.leaf ⟨3751,-1507,-2710,1248,-3336⟩) (.leaf ⟨3750,-1330,-2823,1093,-3277⟩) (.leaf ⟨3735,-1449,-2626,1217,-3411⟩) (.leaf ⟨3734,-1278,-2733,1066,-3355⟩)) (.leaf ⟨3814,-1025,-2916,842,-3244⟩)) (.branch (.leaf ⟨3829,-681,-3262,539,-3003⟩) (.leaf ⟨3808,-229,-3336,181,-2964⟩) (.leaf ⟨3796,-628,-3049,511,-3175⟩) (.leaf ⟨3776,-211,-3117,172,-3140⟩)) (.branch (.branch (.leaf ⟨3720,-1394,-2544,1188,-3484⟩) (.leaf ⟨3718,-1229,-2647,1041,-3431⟩) (.leaf ⟨3704,-1341,-2466,1160,-3556⟩) (.leaf ⟨3703,-1182,-2564,1016,-3505⟩)) (.leaf ⟨3782,-947,-2732,801,-3402⟩) (.branch (.leaf ⟨3689,-1290,-2390,1134,-3627⟩) (.leaf ⟨3687,-1137,-2484,992,-3578⟩) (.leaf ⟨3674,-1241,-2317,1109,-3696⟩) (.leaf ⟨3672,-1094,-2406,970,-3649⟩)) (.leaf ⟨3751,-876,-2561,764,-3553⟩)) (.branch (.leaf ⟨3764,-579,-2853,486,-3339⟩) (.leaf ⟨3744,-195,-2914,163,-3307⟩) (.leaf ⟨3733,-536,-2671,463,-3495⟩) (.leaf ⟨3712,-180,-2727,155,-3466⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2332 : BoxCovered ⟨⟨-1024,-512⟩,⟨3840,4096⟩⟩ :=
  covered_branch box23320 box23321 box23322 box23323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2333 : BoxCovered ⟨⟨-512,0⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3659,-1195,-2246,1084,-3763⟩) (.leaf ⟨3657,-1053,-2332,948,-3718⟩) (.leaf ⟨3644,-1150,-2179,1061,-3829⟩) (.leaf ⟨3643,-1013,-2261,928,-3786⟩)) (.leaf ⟨3721,-811,-2402,730,-3697⟩) (.branch (.leaf ⟨3630,-1108,-2113,1039,-3894⟩) (.leaf ⟨3628,-976,-2192,908,-3853⟩) (.leaf ⟨3615,-1067,-2050,1017,-3958⟩) (.leaf ⟨3614,-940,-2125,889,-3919⟩)) (.leaf ⟨3691,-751,-2255,699,-3835⟩)) (.branch (.leaf ⟨3702,-496,-2503,443,-3644⟩) (.leaf ⟨3682,-167,-2554,148,-3617⟩) (.leaf ⟨3673,-459,-2347,423,-3787⟩) (.leaf ⟨3653,-154,-2394,142,-3762⟩)) (.branch (.branch (.leaf ⟨3601,-1028,-1989,997,-4021⟩) (.leaf ⟨3599,-905,-2061,871,-3983⟩) (.leaf ⟨3587,-991,-1930,977,-4082⟩) (.leaf ⟨3586,-872,-1999,854,-4046⟩)) (.branch (.leaf ⟨3597,-776,-2124,742,-3950⟩) (.leaf ⟨3594,-642,-2177,611,-3922⟩) (.leaf ⟨3583,-748,-2059,727,-4014⟩) (.leaf ⟨3580,-618,-2110,599,-3987⟩)) (.branch (.leaf ⟨3574,-955,-1873,958,-4143⟩) (.leaf ⟨3572,-840,-1939,837,-4108⟩) (.leaf ⟨3560,-921,-1818,940,-4202⟩) (.leaf ⟨3558,-810,-1881,821,-4169⟩)) (.branch (.leaf ⟨3569,-720,-1997,713,-4077⟩) (.leaf ⟨3566,-596,-2046,587,-4052⟩) (.leaf ⟨3556,-694,-1937,699,-4139⟩) (.leaf ⟨3553,-574,-1983,575,-4115⟩))) (.branch (.leaf ⟨3644,-425,-2203,406,-3924⟩) (.leaf ⟨3624,-143,-2246,136,-3901⟩) (.leaf ⟨3617,-395,-2069,390,-4055⟩) (.leaf ⟨3597,-133,-2108,130,-4034⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200 : BoxCovered ⟨⟨-4096,-3072⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2000 box2001 box2002 box2003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box201 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2010 box2011 box2012 box2013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box202 : BoxCovered ⟨⟨-4096,-3072⟩,⟨2560,3072⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3809,1873,977,2524,-5709⟩) (.leaf ⟨3829,1897,1078,2545,-5778⟩) (.leaf ⟨3802,1827,985,2558,-5700⟩) (.leaf ⟨3822,1850,1082,2579,-5766⟩)) (.outside) (.branch (.leaf ⟨3795,1780,998,2591,-5691⟩) (.leaf ⟨3815,1802,1093,2612,-5755⟩) (.outside) (.leaf ⟨3808,1754,1103,2642,-5745⟩))) (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3801,1706,1112,2671,-5732⟩) (.outside) (.outside)) (.outside) (.outside))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box203 : BoxCovered ⟨⟨-3072,-2048⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2030 box2031 box2032 box2033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2100 box2101 box2102 box2103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211 : BoxCovered ⟨⟨-1024,0⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2110 box2111 box2112 box2113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2120 box2121 box2122 box2123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box213 : BoxCovered ⟨⟨-1024,0⟩,⟨2560,3072⟩⟩ :=
  covered_branch box2130 box2131 box2132 box2133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box220 : BoxCovered ⟨⟨-4096,-3072⟩,⟨3072,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box221 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2210 box2211 box2212 box2213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box222 : BoxCovered ⟨⟨-4096,-3072⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box223 : BoxCovered ⟨⟨-3072,-2048⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box230 : BoxCovered ⟨⟨-2048,-1024⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2300 box2301 box2302 box2303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box231 : BoxCovered ⟨⟨-1024,0⟩,⟨3072,3584⟩⟩ :=
  covered_branch box2310 box2311 box2312 box2313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box232 : BoxCovered ⟨⟨-2048,-1024⟩,⟨3584,4096⟩⟩ :=
  covered_branch box2320 box2321 box2322 box2323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box233 : BoxCovered ⟨⟨-1024,0⟩,⟨3584,4096⟩⟩ :=
  covered_branch box2330 box2331 box2332 box2333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20 : BoxCovered ⟨⟨-4096,-2048⟩,⟨2048,3072⟩⟩ :=
  covered_branch box200 box201 box202 box203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21 : BoxCovered ⟨⟨-2048,0⟩,⟨2048,3072⟩⟩ :=
  covered_branch box210 box211 box212 box213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22 : BoxCovered ⟨⟨-4096,-2048⟩,⟨3072,4096⟩⟩ :=
  covered_branch box220 box221 box222 box223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23 : BoxCovered ⟨⟨-2048,0⟩,⟨3072,4096⟩⟩ :=
  covered_branch box230 box231 box232 box233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2 : BoxCovered ⟨⟨-4096,0⟩,⟨2048,4096⟩⟩ :=
  covered_branch box20 box21 box22 box23

end EHP.Certificates.SexticSmallThird.MiddleFourthSharp
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SexticSmallThird.MiddleFourthSharp.caps j := by unfold EHP.Certificates.SexticSmallThird.MiddleFourthSharp.caps; split <;> norm_num
  have inside : (⟨⟨-4096,0⟩,⟨2048,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SexticSmallThird.MiddleFourthSharp.box2
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SexticSmallThird.MiddleFourthSharp.caps, Finset.sum_range_succ] at h ⊢
  exact h

