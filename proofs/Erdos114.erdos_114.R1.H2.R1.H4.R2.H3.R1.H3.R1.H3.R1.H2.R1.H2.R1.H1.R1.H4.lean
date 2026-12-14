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
theorem box300220 : BoxCovered ⟨⟨0,128⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4295,1164,-1854,-1215,-3924⟩) (.leaf ⟨4294,1486,-1808,-1558,-4086⟩) (.leaf ⟨4293,1223,-2001,-1232,-3709⟩) (.leaf ⟨4292,1545,-1955,-1574,-3875⟩)) (.branch (.leaf ⟨4293,1804,-1744,-1897,-4254⟩) (.leaf ⟨4291,2119,-1664,-2228,-4432⟩) (.leaf ⟨4291,1865,-1890,-1912,-4048⟩) (.leaf ⟨4289,2180,-1808,-2243,-4231⟩)) (.branch (.leaf ⟨4291,1277,-2148,-1242,-3501⟩) (.leaf ⟨4290,1600,-2101,-1583,-3672⟩) (.leaf ⟨4288,1326,-2294,-1242,-3305⟩) (.leaf ⟨4287,1649,-2245,-1582,-3480⟩)) (.branch (.leaf ⟨4289,1920,-2035,-1919,-3849⟩) (.leaf ⟨4286,2235,-1950,-2248,-4042⟩) (.leaf ⟨4286,1969,-2177,-1917,-3662⟩) (.leaf ⟨4284,2284,-2090,-2246,-3855⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box300221 : BoxCovered ⟨⟨128,256⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4289,2427,-1566,-2553,-4616⟩) (.leaf ⟨4285,2728,-1452,-2867,-4814⟩) (.leaf ⟨4286,2489,-1708,-2566,-4424⟩) (.leaf ⟨4283,2790,-1591,-2881,-4622⟩)) (.leaf ⟨4289,3195,-1317,-3347,-4972⟩) (.branch (.leaf ⟨4284,2544,-1847,-2571,-4235⟩) (.leaf ⟨4281,2845,-1727,-2886,-4438⟩) (.leaf ⟨4281,2592,-1984,-2567,-4058⟩) (.leaf ⟨4278,2893,-1860,-2881,-4264⟩)) (.leaf ⟨4286,3303,-1579,-3354,-4616⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box300222 : BoxCovered ⟨⟨0,128⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4286,1369,-2439,-1237,-3110⟩) (.leaf ⟨4285,1692,-2388,-1575,-3290⟩) (.branch (.leaf ⟨4280,1317,-2557,-1141,-2947⟩) (.leaf ⟨4279,1479,-2536,-1309,-3040⟩) (.leaf ⟨4278,1335,-2629,-1133,-2858⟩) (.leaf ⟨4278,1497,-2607,-1301,-2946⟩)) (.leaf ⟨4282,1729,-2530,-1560,-3109⟩)) (.branch (.leaf ⟨4283,2012,-2318,-1907,-3481⟩) (.leaf ⟨4281,2326,-2228,-2235,-3679⟩) (.leaf ⟨4280,2048,-2456,-1891,-3305⟩) (.leaf ⟨4278,2361,-2363,-2218,-3507⟩)) (.branch (.branch (.leaf ⟨4277,1351,-2700,-1124,-2765⟩) (.leaf ⟨4276,1512,-2678,-1292,-2859⟩) (.leaf ⟨4275,1366,-2771,-1113,-2678⟩) (.leaf ⟨4274,1527,-2748,-1280,-2773⟩)) (.leaf ⟨4279,1760,-2669,-1538,-2933⟩) (.leaf ⟨4276,1465,-2865,-1178,-2574⟩) (.leaf ⟨4275,1785,-2805,-1511,-2766⟩)) (.branch (.leaf ⟨4277,2078,-2592,-1868,-3134⟩) (.leaf ⟨4275,2390,-2495,-2194,-3340⟩) (.leaf ⟨4274,2101,-2725,-1839,-2966⟩) (.leaf ⟨4272,2412,-2625,-2163,-3177⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box300223 : BoxCovered ⟨⟨128,256⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4278,2634,-2118,-2556,-3886⟩) (.leaf ⟨4275,2933,-1991,-2869,-4097⟩) (.leaf ⟨4275,2668,-2250,-2538,-3719⟩) (.leaf ⟨4272,2966,-2118,-2850,-3935⟩)) (.leaf ⟨4281,3379,-1828,-3326,-4292⟩) (.branch (.leaf ⟨4272,2695,-2378,-2513,-3556⟩) (.leaf ⟨4269,2991,-2243,-2825,-3777⟩) (.leaf ⟨4269,2715,-2504,-2481,-3398⟩) (.leaf ⟨4265,3010,-2365,-2792,-3627⟩)) (.branch (.leaf ⟨4265,3278,-2090,-3128,-4005⟩) (.leaf ⟨4260,3552,-1920,-3422,-4239⟩) (.leaf ⟨4261,3294,-2208,-3095,-3859⟩) (.leaf ⟨4257,3567,-2034,-3390,-4094⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box302000 : BoxCovered ⟨⟨0,128⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4273,1485,-3003,-1147,-2401⟩) (.leaf ⟨4272,1803,-2940,-1478,-2598⟩) (.leaf ⟨4269,1499,-3139,-1112,-2236⟩) (.leaf ⟨4268,1815,-3072,-1439,-2437⟩)) (.branch (.leaf ⟨4270,2118,-2856,-1804,-2807⟩) (.leaf ⟨4268,2427,-2752,-2127,-3022⟩) (.leaf ⟨4267,2128,-2985,-1764,-2645⟩) (.leaf ⟨4264,2435,-2877,-2085,-2869⟩)) (.branch (.leaf ⟨4265,1506,-3273,-1071,-2074⟩) (.leaf ⟨4264,1821,-3203,-1397,-2278⟩) (.leaf ⟨4261,1508,-3405,-1027,-1915⟩) (.leaf ⟨4260,1821,-3332,-1349,-2122⟩)) (.branch (.leaf ⟨4263,2132,-3112,-1719,-2490⟩) (.leaf ⟨4260,2437,-3000,-2039,-2718⟩) (.leaf ⟨4259,2130,-3237,-1670,-2337⟩) (.leaf ⟨4256,2433,-3122,-1987,-2569⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box302001 : BoxCovered ⟨⟨128,256⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4265,2728,-2628,-2444,-3246⟩) (.leaf ⟨4262,3021,-2485,-2754,-3476⟩) (.leaf ⟨4261,2735,-2749,-2401,-3098⟩) (.leaf ⟨4258,3026,-2603,-2710,-3331⟩)) (.branch (.leaf ⟨4258,3304,-2324,-3057,-3713⟩) (.leaf ⟨4253,3575,-2146,-3351,-3956⟩) (.leaf ⟨4254,3307,-2438,-3013,-3572⟩) (.leaf ⟨4249,3576,-2256,-3307,-3820⟩)) (.branch (.leaf ⟨4258,2735,-2869,-2353,-2947⟩) (.leaf ⟨4254,3024,-2718,-2662,-3189⟩) (.leaf ⟨4253,2729,-2987,-2300,-2806⟩) (.leaf ⟨4250,3016,-2833,-2608,-3048⟩)) (.branch (.leaf ⟨4250,3303,-2550,-2963,-3434⟩) (.leaf ⟨4245,3570,-2365,-3257,-3686⟩) (.leaf ⟨4246,3293,-2661,-2909,-3298⟩) (.leaf ⟨4241,3559,-2472,-3203,-3554⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box302002 : BoxCovered ⟨⟨0,128⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4257,1504,-3535,0,0⟩) (.leaf ⟨4256,1815,-3459,-1298,-1968⟩) (.leaf ⟨4253,1494,-3664,0,0⟩) (.leaf ⟨4252,1803,-3584,0,0⟩)) (.branch (.leaf ⟨4254,2122,-3361,-1617,-2191⟩) (.leaf ⟨4252,2423,-3242,-1932,-2421⟩) (.leaf ⟨4250,2108,-3483,-1560,-2041⟩) (.leaf ⟨4248,2407,-3360,-1873,-2275⟩)) (.branch (.leaf ⟨4248,1478,-3792,0,0⟩) (.leaf ⟨4247,1785,-3709,0,0⟩) (.leaf ⟨4243,1457,-3919,0,0⟩) (.leaf ⟨4242,1763,-3832,0,0⟩)) (.branch (.leaf ⟨4245,2089,-3604,-1500,-1898⟩) (.leaf ⟨4243,2386,-3478,-1810,-2134⟩) (.leaf ⟨4240,2064,-3724,0,0⟩) (.leaf ⟨4238,2360,-3596,-1745,-1995⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box302003 : BoxCovered ⟨⟨128,256⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4249,2717,-3103,-2244,-2662⟩) (.leaf ⟨4246,3002,-2946,-2550,-2908⟩) (.leaf ⟨4245,2700,-3218,-2183,-2520⟩) (.leaf ⟨4241,2983,-3058,-2488,-2774⟩)) (.branch (.leaf ⟨4242,3278,-2770,-2851,-3162⟩) (.leaf ⟨4237,3542,-2578,-3145,-3422⟩) (.leaf ⟨4237,3257,-2879,-2788,-3031⟩) (.leaf ⟨4233,3519,-2683,-3082,-3292⟩)) (.branch (.leaf ⟨4240,2677,-3333,-2118,-2382⟩) (.leaf ⟨4237,2958,-3169,-2422,-2635⟩) (.leaf ⟨4235,2648,-3447,-2051,-2245⟩) (.leaf ⟨4232,2929,-3280,-2353,-2502⟩)) (.branch (.leaf ⟨4233,3230,-2987,-2722,-2897⟩) (.leaf ⟨4228,3491,-2789,-3015,-3166⟩) (.leaf ⟨4228,3199,-3095,-2652,-2767⟩) (.leaf ⟨4224,3458,-2894,-2944,-3036⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30020 : BoxCovered ⟨⟨0,256⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4306,0,0,-955,-5925⟩) (.leaf ⟨4306,0,0,-1633,-6188⟩) (.leaf ⟨4306,0,0,-1133,-5334⟩) (.leaf ⟨4306,0,0,-1816,-5610⟩)) (.branch (.leaf ⟨4303,1945,-410,-2280,-6484⟩) (.leaf ⟨4298,2489,-166,-2891,-6802⟩) (.leaf ⟨4302,2135,-705,-2466,-5929⟩) (.leaf ⟨4297,2698,-463,-3082,-6265⟩)) (.branch (.branch (.leaf ⟨4301,895,-1272,-1052,-4885⟩) (.leaf ⟨4301,1207,-1221,-1399,-5024⟩) (.leaf ⟨4300,966,-1415,-1108,-4627⟩) (.leaf ⟨4300,1281,-1366,-1455,-4770⟩)) (.branch (.leaf ⟨4300,1516,-1155,-1739,-5174⟩) (.leaf ⟨4298,1822,-1075,-2071,-5335⟩) (.leaf ⟨4298,1594,-1302,-1793,-4930⟩) (.leaf ⟨4297,1902,-1223,-2127,-5089⟩)) (.branch (.leaf ⟨4299,1035,-1560,-1154,-4379⟩) (.leaf ⟨4298,1353,-1513,-1498,-4533⟩) (.leaf ⟨4297,1101,-1707,-1189,-4147⟩) (.leaf ⟨4296,1421,-1660,-1533,-4305⟩)) (.branch (.leaf ⟨4297,1668,-1450,-1838,-4691⟩) (.leaf ⟨4295,1979,-1371,-2171,-4861⟩) (.leaf ⟨4295,1739,-1597,-1872,-4468⟩) (.leaf ⟨4293,2052,-1518,-2204,-4642⟩))) (.branch (.leaf ⟨4301,2313,-1002,-2603,-5425⟩) (.leaf ⟨4295,2889,-757,-3217,-5786⟩) (.leaf ⟨4298,2474,-1295,-2688,-4979⟩) (.leaf ⟨4293,3056,-1043,-3305,-5355⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30021 : BoxCovered ⟨⟨256,512⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4291,3002,119,-3456,-7138⟩) (.leaf ⟨4283,3477,442,-3975,-7479⟩) (.leaf ⟨4289,3227,-174,-3649,-6625⟩) (.leaf ⟨4279,3715,158,-4164,-6997⟩)) (.leaf ⟨4293,4235,855,-4851,-7639⟩) (.branch (.leaf ⟨4287,3428,-460,-3787,-6166⟩) (.leaf ⟨4276,3921,-114,-4302,-6563⟩) (.leaf ⟨4284,3599,-733,-3874,-5760⟩) (.leaf ⟨4273,4092,-371,-4390,-6175⟩)) (.branch (.leaf ⟨4265,4361,274,-4765,-6956⟩) (.leaf ⟨4254,4741,698,-5173,-7341⟩) (.leaf ⟨4260,4527,35,-4851,-6595⟩) (.leaf ⟨4249,4899,478,-5260,-6998⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30022 : BoxCovered ⟨⟨0,256⟩,⟨2432,2560⟩⟩ :=
  covered_branch box300220 box300221 box300222 box300223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30023 : BoxCovered ⟨⟨256,512⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4281,3736,-992,-3918,-5391⟩) (.leaf ⟨4270,4225,-613,-4436,-5825⟩) (.leaf ⟨4277,3840,-1237,-3923,-5057⟩) (.leaf ⟨4265,4321,-840,-4442,-5513⟩)) (.branch (.leaf ⟨4256,4653,-188,-4898,-6265⟩) (.leaf ⟨4242,5014,273,-5304,-6695⟩) (.leaf ⟨4251,4740,-398,-4907,-5969⟩) (.leaf ⟨4235,5090,79,-5315,-6419⟩)) (.branch (.leaf ⟨4272,3909,-1470,-3895,-4752⟩) (.leaf ⟨4260,4382,-1056,-4417,-5224⟩) (.leaf ⟨4267,3947,-1691,-3840,-4465⟩) (.leaf ⟨4255,4412,-1261,-4365,-4953⟩)) (.branch (.leaf ⟨4246,4792,-597,-4887,-5695⟩) (.leaf ⟨4229,5132,-105,-5299,-6162⟩) (.leaf ⟨4240,4813,-787,-4839,-5443⟩) (.leaf ⟨4223,5145,-282,-5258,-5923⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30200 : BoxCovered ⟨⟨0,256⟩,⟨2560,2688⟩⟩ :=
  covered_branch box302000 box302001 box302002 box302003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30201 : BoxCovered ⟨⟨256,512⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4261,3957,-1903,-3760,-4194⟩) (.leaf ⟨4249,4414,-1459,-4288,-4699⟩) (.leaf ⟨4254,3941,-2109,-3658,-3936⟩) (.leaf ⟨4242,4391,-1651,-4190,-4458⟩)) (.branch (.leaf ⟨4234,4807,-972,-4769,-5204⟩) (.leaf ⟨4217,5131,-454,-5195,-5698⟩) (.leaf ⟨4228,4777,-1152,-4678,-4976⟩) (.leaf ⟨4210,5095,-623,-5113,-5486⟩)) (.branch (.leaf ⟨4247,3901,-2312,-3536,-3682⟩) (.leaf ⟨4235,4346,-1841,-4074,-4222⟩) (.leaf ⟨4239,3842,-2513,-3398,-3434⟩) (.leaf ⟨4227,4281,-2031,-3940,-3991⟩)) (.branch (.leaf ⟨4220,4726,-1330,-4568,-4759⟩) (.leaf ⟨4203,5039,-791,-5014,-5282⟩) (.leaf ⟨4213,4658,-1509,-4442,-4543⟩) (.leaf ⟨4196,4967,-960,-4898,-5083⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30202 : BoxCovered ⟨⟨0,256⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4238,1431,-4045,0,0⟩) (.leaf ⟨4237,1735,-3955,0,0⟩) (.leaf ⟨4233,1400,-4171,0,0⟩) (.leaf ⟨4232,1702,-4078,0,0⟩)) (.branch (.leaf ⟨4235,2034,-3844,0,0⟩) (.leaf ⟨4233,2328,-3713,-1677,-1857⟩) (.leaf ⟨4230,2000,-3964,0,0⟩) (.leaf ⟨4228,2292,-3830,0,0⟩)) (.branch (.leaf ⟨4227,1364,-4297,0,0⟩) (.leaf ⟨4226,1664,-4201,0,0⟩) (.leaf ⟨4222,1323,-4423,0,0⟩) (.leaf ⟨4221,1622,-4325,0,0⟩)) (.branch (.leaf ⟨4225,1960,-4084,0,0⟩) (.leaf ⟨4223,2251,-3947,0,0⟩) (.leaf ⟨4219,1917,-4205,0,0⟩) (.leaf ⟨4217,2206,-4065,0,0⟩))) (.branch (.branch (.leaf ⟨4230,2615,-3561,-1981,-2109⟩) (.leaf ⟨4227,2894,-3391,-2281,-2368⟩) (.leaf ⟨4225,2578,-3676,-1909,-1974⟩) (.leaf ⟨4222,2855,-3503,-2207,-2236⟩)) (.branch (.leaf ⟨4223,3163,-3203,-2578,-2637⟩) (.leaf ⟨4219,3421,-2999,-2870,-2910⟩) (.leaf ⟨4218,3122,-3312,-2502,-2507⟩) (.leaf ⟨4214,3379,-3105,-2793,-2783⟩)) (.branch (.leaf ⟨4220,2535,-3790,-1834,-1841⟩) (.leaf ⟨4217,2811,-3615,-2130,-2104⟩) (.leaf ⟨4215,2489,-3906,-1759,-1710⟩) (.leaf ⟨4212,2764,-3728,-2051,-1973⟩)) (.leaf ⟨4230,3183,-3374,-2510,-2362⟩)) (.branch (.leaf ⟨4228,1403,-4565,0,0⟩) (.leaf ⟨4228,1988,-4319,-1197,-1083⟩) (.leaf ⟨4216,1295,-4819,0,0⟩) (.leaf ⟨4216,1875,-4565,-1064,-881⟩)) (.branch (.leaf ⟨4225,2549,-3994,-1768,-1566⟩) (.leaf ⟨4220,3077,-3597,-2340,-2107⟩) (.leaf ⟨4214,2433,-4232,-1612,-1334⟩) (.leaf ⟨4210,2957,-3827,-2166,-1859⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30203 : BoxCovered ⟨⟨256,512⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4231,3763,-2716,-3245,-3184⟩) (.leaf ⟨4219,4199,-2223,-3791,-3760⟩) (.leaf ⟨4222,3669,-2923,-3080,-2936⟩) (.leaf ⟨4211,4102,-2419,-3628,-3526⟩)) (.branch (.leaf ⟨4205,4573,-1690,-4301,-4331⟩) (.leaf ⟨4188,4881,-1132,-4769,-4888⟩) (.leaf ⟨4197,4474,-1877,-4146,-4117⟩) (.leaf ⟨4180,4782,-1308,-4625,-4693⟩)) (.branch (.leaf ⟨4212,3560,-3136,-2905,-2690⟩) (.leaf ⟨4202,3991,-2623,-3454,-3292⟩) (.leaf ⟨4203,3438,-3358,-2722,-2439⟩) (.leaf ⟨4193,3869,-2836,-3269,-3053⟩)) (.branch (.leaf ⟨4188,4363,-2071,-3979,-3902⟩) (.leaf ⟨4172,4672,-1492,-4469,-4496⟩) (.leaf ⟨4180,4242,-2274,-3798,-3678⟩) (.leaf ⟨4163,4552,-1684,-4300,-4297⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30220 : BoxCovered ⟨⟨0,256⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4204,1173,-5076,0,0⟩) (.leaf ⟨4204,1749,-4816,-942,-721⟩) (.leaf ⟨4190,1039,-5333,0,0⟩) (.leaf ⟨4192,1612,-5071,-833,-615⟩)) (.branch (.leaf ⟨4203,2304,-4478,-1461,-1132⟩) (.leaf ⟨4199,2825,-4067,-1995,-1631⟩) (.leaf ⟨4191,2164,-4730,-1323,-975⟩) (.leaf ⟨4188,2684,-4316,-1830,-1430⟩)) (.branch (.leaf ⟨4176,898,-5581,0,0⟩) (.leaf ⟨4178,1467,-5322,-743,-570⟩) (.leaf ⟨4161,756,-5803,0,0⟩) (.leaf ⟨4163,1320,-5555,-669,-578⟩)) (.branch (.leaf ⟨4178,2016,-4983,-1200,-870⟩) (.leaf ⟨4175,2535,-4570,-1678,-1274⟩) (.leaf ⟨4164,1865,-5226,-1095,-821⟩) (.leaf ⟨4162,2381,-4821,-1541,-1163⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30221 : BoxCovered ⟨⟨256,512⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4192,3306,-3591,-2537,-2201⟩) (.leaf ⟨4183,3737,-3061,-3078,-2815⟩) (.leaf ⟨4182,3164,-3835,-2352,-1972⟩) (.leaf ⟨4173,3596,-3298,-2882,-2580⟩)) (.branch (.leaf ⟨4170,4111,-2489,-3610,-3455⟩) (.leaf ⟨4155,4425,-1888,-4120,-4089⟩) (.leaf ⟨4161,3973,-2717,-3412,-3225⟩) (.leaf ⟨4146,4290,-2105,-3929,-3878⟩)) (.branch (.leaf ⟨4170,3015,-4089,-2175,-1774⟩) (.leaf ⟨4162,3448,-3548,-2688,-2357⟩) (.leaf ⟨4158,2861,-4345,-2009,-1609⟩) (.leaf ⟨4151,3295,-3806,-2499,-2153⟩)) (.branch (.leaf ⟨4151,3828,-2959,-3210,-2997⟩) (.leaf ⟨4137,4149,-2337,-3730,-3660⟩) (.leaf ⟨4141,3678,-3214,-3007,-2773⟩) (.leaf ⟨4127,4004,-2584,-3526,-3442⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30222 : BoxCovered ⟨⟨0,256⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4144,623,-5977,0,0⟩) (.leaf ⟨4148,1178,-5749,-609,-630⟩) (.leaf ⟨4126,506,-6080,0,0⟩) (.leaf ⟨4131,1047,-5884,-562,-717⟩)) (.branch (.leaf ⟨4149,1716,-5442,-1007,-822⟩) (.leaf ⟨4149,2227,-5055,-1421,-1102⟩) (.leaf ⟨4133,1573,-5608,-934,-866⟩) (.leaf ⟨4134,2078,-5251,-1319,-1091⟩)) (.leaf ⟨4147,629,-6022,-338,-843⟩) (.branch (.leaf ⟨4116,1444,-5706,-873,-942⟩) (.leaf ⟨4117,1937,-5390,-1233,-1123⟩) (.leaf ⟨4097,1331,-5728,-824,-1042⟩) (.leaf ⟨4100,1808,-5458,-1160,-1186⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30223 : BoxCovered ⟨⟨256,512⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4146,2705,-4593,-1857,-1485⟩) (.leaf ⟨4140,3140,-4063,-2320,-1977⟩) (.leaf ⟨4132,2551,-4816,-1724,-1413⟩) (.leaf ⟨4127,2985,-4308,-2156,-1844⟩)) (.branch (.leaf ⟨4130,3526,-3475,-2809,-2567⟩) (.leaf ⟨4118,3855,-2843,-3317,-3220⟩) (.leaf ⟨4119,3372,-3734,-2619,-2382⟩) (.leaf ⟨4108,3706,-3107,-3111,-3010⟩)) (.branch (.leaf ⟨4117,2402,-4994,-1608,-1387⟩) (.leaf ⟨4114,2832,-4521,-2008,-1752⟩) (.leaf ⟨4100,2261,-5111,-1509,-1402⟩) (.leaf ⟨4099,2684,-4684,-1879,-1706⟩)) (.branch (.leaf ⟨4107,3219,-3975,-2441,-2232⟩) (.leaf ⟨4097,3556,-3366,-2911,-2819⟩) (.leaf ⟨4094,3069,-4180,-2280,-2121⟩) (.leaf ⟨4086,3408,-3604,-2721,-2652⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32010 : BoxCovered ⟨⟨512,768⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4062,3551,-3204,-3008,-3109⟩) (.leaf ⟨4048,3785,-2548,-3514,-3780⟩) (.leaf ⟨4050,3409,-3403,-2821,-2958⟩) (.leaf ⟨4037,3650,-2784,-3309,-3597⟩)) (.branch (.leaf ⟨4028,3961,-1856,-4051,-4487⟩) (.leaf ⟨4004,4077,-1155,-4583,-5154⟩) (.leaf ⟨4020,3833,-2114,-3841,-4296⟩) (.leaf ⟨3997,3958,-1417,-4391,-4988⟩)) (.branch (.leaf ⟨4036,3270,-3551,-2649,-2841⟩) (.leaf ⟨4026,3514,-2985,-3110,-3429⟩) (.leaf ⟨4021,3133,-3645,-2494,-2756⟩) (.leaf ⟨4013,3380,-3138,-2924,-3289⟩)) (.branch (.leaf ⟨4011,3706,-2353,-3631,-4110⟩) (.leaf ⟨3990,3840,-1675,-4191,-4815⟩) (.leaf ⟨4000,3578,-2558,-3428,-3936⟩) (.leaf ⟨3982,3722,-1915,-3986,-4639⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32011 : BoxCovered ⟨⟨768,1024⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.leaf ⟨4025,4089,-271,-5080,-5787⟩) (.leaf ⟨4004,4007,880,-5707,-6566⟩) (.leaf ⟨4023,3881,-768,-2971,-2771⟩) (.leaf ⟨3975,3830,484,-5524,-6408⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32012 : BoxCovered ⟨⟨512,768⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4005,3000,-3685,-2354,-2703⟩) (.leaf ⟨3999,3246,-3240,-2753,-3176⟩) (.leaf ⟨3988,2871,-3679,-2230,-2680⟩) (.leaf ⟨3983,3115,-3292,-2599,-3095⟩)) (.branch (.leaf ⟨3988,3450,-2719,-3231,-3779⟩) (.leaf ⟨3973,3603,-2126,-3779,-4465⟩) (.leaf ⟨3975,3321,-2832,-3045,-3642⟩) (.leaf ⟨3962,3483,-2298,-3578,-4302⟩)) (.branch (.leaf ⟨3970,2748,-3639,-2121,-2682⟩) (.leaf ⟨3967,2987,-3301,-2458,-3040⟩) (.leaf ⟨3952,2631,-3574,-2023,-2703⟩) (.leaf ⟨3949,2863,-3276,-2333,-3012⟩)) (.branch (.leaf ⟨3960,3193,-2899,-2875,-3532⟩) (.leaf ⟨3950,3361,-2425,-3383,-4150⟩) (.leaf ⟨3944,3067,-2924,-2718,-3448⟩) (.leaf ⟨3936,3238,-2509,-3199,-4019⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32013 : BoxCovered ⟨⟨768,1024⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.leaf ⟨4019,3678,-1262,-2802,-2911⟩) (.leaf ⟨3942,3663,37,-5335,-6257⟩) (.branch (.leaf ⟨3934,3481,-1878,-3970,-4841⟩) (.leaf ⟨3910,3997,943,-4577,-5500⟩) (.leaf ⟨3923,3367,-2021,-3774,-4689⟩) (.leaf ⟨3899,3905,870,-4407,-5374⟩)) (.leaf ⟨3942,3504,-431,-2891,-3347⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32030 : BoxCovered ⟨⟨512,768⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3934,2510,-3556,-1936,-2739⟩) (.leaf ⟨3932,2744,-3227,-2220,-3004⟩) (.leaf ⟨3915,2415,-3402,-1859,-2788⟩) (.leaf ⟨3914,2631,-3163,-2120,-3016⟩)) (.branch (.leaf ⟨3928,2945,-2917,-2574,-3385⟩) (.leaf ⟨3921,3116,-2553,-3026,-3906⟩) (.leaf ⟨3911,2826,-2886,-2444,-3347⟩) (.leaf ⟨3906,2996,-2565,-2863,-3812⟩)) (.branch (.leaf ⟨3897,2315,-3307,-1789,-2845⟩) (.leaf ⟨3897,2516,-3134,-2030,-3041⟩) (.leaf ⟨3880,2216,-3226,-1726,-2909⟩) (.leaf ⟨3879,2421,-3008,-1950,-3079⟩)) (.branch (.leaf ⟨3894,2713,-2838,-2327,-3328⟩) (.leaf ⟨3890,2879,-2552,-2713,-3741⟩) (.leaf ⟨3877,2604,-2780,-2222,-3326⟩) (.leaf ⟨3873,2766,-2521,-2578,-3690⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32031 : BoxCovered ⟨⟨768,1024⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3911,3251,-2123,-3581,-4545⟩) (.leaf ⟨3887,3815,800,-4232,-5247⟩) (.leaf ⟨3897,3135,-2186,-3397,-4415⟩) (.leaf ⟨3876,3726,734,-4048,-5112⟩)) (.leaf ⟨3941,3340,-859,-2745,-3454⟩) (.branch (.leaf ⟨3882,3019,-2218,-3222,-4300⟩) (.leaf ⟨3865,3639,670,-3859,-4976⟩) (.leaf ⟨3867,2906,-2225,-3054,-4199⟩) (.leaf ⟨3854,3554,609,-3668,-4841⟩)) (.branch (.leaf ⟨3841,3511,836,-4523,-5623⟩) (.leaf ⟨3818,3378,992,-5028,-6089⟩) (.leaf ⟨3830,3431,772,-4359,-5511⟩) (.leaf ⟨3806,3303,925,-4915,-6015⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32032 : BoxCovered ⟨⟨512,768⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3862,2130,-3115,-1668,-2976⟩) (.leaf ⟨3862,2319,-2944,-1877,-3125⟩) (.leaf ⟨3845,2043,-3026,-1616,-3047⟩) (.leaf ⟨3845,2228,-2854,-1812,-3178⟩)) (.branch (.leaf ⟨3860,2500,-2714,-2127,-3339⟩) (.leaf ⟨3857,2658,-2479,-2452,-3656⟩) (.leaf ⟨3843,2401,-2645,-2042,-3363⟩) (.leaf ⟨3840,2554,-2428,-2340,-3640⟩)) (.branch (.leaf ⟨3828,1962,-2931,-1567,-3119⟩) (.leaf ⟨3828,2141,-2767,-1753,-3236⟩) (.leaf ⟨3811,1886,-2837,-1522,-3191⟩) (.leaf ⟨3811,2059,-2678,-1698,-3297⟩)) (.branch (.leaf ⟨3826,2307,-2574,-1966,-3398⟩) (.leaf ⟨3824,2455,-2373,-2238,-3637⟩) (.leaf ⟨3810,2217,-2504,-1897,-3439⟩) (.leaf ⟨3808,2356,-2336,-2146,-3646⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32033 : BoxCovered ⟨⟨768,1024⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3852,2795,-2212,-2895,-4113⟩) (.leaf ⟨3843,3470,550,-3478,-4712⟩) (.leaf ⟨3836,2688,-2186,-2750,-4047⟩) (.leaf ⟨3829,2801,-1911,-3303,-4602⟩)) (.branch (.leaf ⟨3819,3353,711,-4187,-5394⟩) (.leaf ⟨3795,3230,861,-4791,-5935⟩) (.leaf ⟨3808,3276,652,-4007,-5274⟩) (.leaf ⟨3785,3159,800,-4653,-5848⟩)) (.branch (.leaf ⟨3820,2586,-2150,-2615,-3997⟩) (.leaf ⟨3814,2697,-1901,-3137,-4506⟩) (.leaf ⟨3804,2487,-2109,-2492,-3962⟩) (.leaf ⟨3799,2597,-1881,-2979,-4423⟩)) (.branch (.leaf ⟨3796,3200,596,-3827,-5155⟩) (.leaf ⟨3774,3088,742,-4509,-5756⟩) (.leaf ⟨3785,3126,543,-3640,-5034⟩) (.leaf ⟨3762,3018,686,-4358,-5661⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32210 : BoxCovered ⟨⟨512,768⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3795,1811,-2752,-1480,-3264⟩) (.leaf ⟨3795,1978,-2602,-1648,-3360⟩) (.leaf ⟨3779,1741,-2667,-1441,-3336⟩) (.leaf ⟨3779,1901,-2524,-1602,-3424⟩)) (.branch (.leaf ⟨3794,2129,-2441,-1834,-3486⟩) (.leaf ⟨3792,2266,-2270,-2063,-3667⟩) (.leaf ⟨3778,2048,-2370,-1777,-3537⟩) (.leaf ⟨3776,2184,-2197,-1989,-3696⟩)) (.branch (.leaf ⟨3763,1674,-2585,-1404,-3407⟩) (.leaf ⟨3763,1829,-2448,-1559,-3489⟩) (.leaf ⟨3747,1610,-2506,-1369,-3478⟩) (.leaf ⟨3747,1759,-2375,-1519,-3554⟩)) (.branch (.leaf ⟨3762,1971,-2301,-1725,-3591⟩) (.leaf ⟨3760,2101,-2138,-1922,-3731⟩) (.leaf ⟨3746,1897,-2232,-1677,-3647⟩) (.leaf ⟨3745,2021,-2085,-1860,-3771⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32211 : BoxCovered ⟨⟨768,1024⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3788,2393,-2063,-2379,-3943⟩) (.leaf ⟨3784,2500,-1853,-2830,-4354⟩) (.leaf ⟨3773,2303,-2016,-2276,-3935⟩) (.leaf ⟨3768,2407,-1820,-2694,-4302⟩)) (.branch (.leaf ⟨3774,3053,492,-3453,-4918⟩) (.leaf ⟨3751,2950,632,-4193,-5557⟩) (.leaf ⟨3762,2496,-1606,-3273,-4813⟩) (.leaf ⟨3740,2883,581,-4019,-5448⟩)) (.branch (.leaf ⟨3757,2217,-1967,-2184,-3940⟩) (.leaf ⟨3753,2318,-1784,-2566,-4261⟩) (.leaf ⟨3742,2134,-1918,-2101,-3953⟩) (.leaf ⟨3738,2233,-1746,-2449,-4234⟩)) (.branch (.leaf ⟨3748,2405,-1586,-3108,-4726⟩) (.leaf ⟨3729,2817,532,-3837,-5336⟩) (.leaf ⟨3733,2318,-1561,-2955,-4654⟩) (.leaf ⟨3718,2752,485,-3650,-5223⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32212 : BoxCovered ⟨⟨512,768⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3731,1549,-2430,-1336,-3548⟩) (.leaf ⟨3732,1693,-2305,-1481,-3619⟩) (.leaf ⟨3716,1490,-2356,-1304,-3616⟩) (.leaf ⟨3716,1629,-2236,-1445,-3683⟩)) (.branch (.leaf ⟨3731,1825,-2170,-1632,-3705⟩) (.leaf ⟨3729,1947,-2024,-1805,-3816⟩) (.leaf ⟨3716,1757,-2108,-1591,-3763⟩) (.leaf ⟨3714,1875,-1969,-1754,-3863⟩)) (.branch (.leaf ⟨3700,1434,-2285,-1274,-3683⟩) (.leaf ⟨3701,1568,-2171,-1412,-3747⟩) (.leaf ⟨3686,1380,-2217,-1245,-3749⟩) (.leaf ⟨3686,1510,-2107,-1380,-3810⟩)) (.branch (.leaf ⟨3701,1692,-2048,-1552,-3821⟩) (.leaf ⟨3700,1805,-1917,-1707,-3913⟩) (.leaf ⟨3686,1630,-1989,-1516,-3879⟩) (.leaf ⟨3685,1740,-1862,-1664,-3963⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32213 : BoxCovered ⟨⟨768,1024⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3727,2056,-1870,-2026,-3975⟩) (.leaf ⟨3723,2152,-1707,-2343,-4220⟩) (.leaf ⟨3712,1980,-1822,-1958,-4004⟩) (.leaf ⟨3709,2073,-1667,-2245,-4216⟩)) (.branch (.leaf ⟨3719,2234,-1534,-2807,-4591⟩) (.leaf ⟨3706,2688,440,-3466,-5118⟩) (.leaf ⟨3704,2154,-1504,-2673,-4545⟩) (.leaf ⟨3695,2626,397,-3280,-5016⟩)) (.branch (.leaf ⟨3697,1908,-1775,-1897,-4038⟩) (.leaf ⟨3694,1998,-1628,-2160,-4223⟩) (.leaf ⟨3683,1839,-1729,-1841,-4075⟩) (.leaf ⟨3680,1925,-1594,-2081,-4237⟩)) (.branch (.leaf ⟨3690,2077,-1473,-2547,-4509⟩) (.leaf ⟨3684,2143,-1310,-3100,-4925⟩) (.leaf ⟨3676,2003,-1442,-2434,-4486⟩) (.leaf ⟨3670,2068,-1287,-2943,-4856⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32230 : BoxCovered ⟨⟨512,768⟩,⟨3840,3968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3671,1329,-2151,-1218,-3815⟩) (.leaf ⟨3672,1454,-2046,-1349,-3872⟩) (.leaf ⟨3656,1280,-2087,-1192,-3878⟩) (.leaf ⟨3657,1401,-1987,-1320,-3933⟩)) (.branch (.leaf ⟨3671,1571,-1932,-1482,-3937⟩) (.leaf ⟨3671,1676,-1813,-1623,-4015⟩) (.leaf ⟨3657,1513,-1878,-1449,-3995⟩) (.leaf ⟨3656,1616,-1762,-1586,-4067⟩)) (.branch (.leaf ⟨3641,1233,-2025,-1167,-3941⟩) (.leaf ⟨3643,1350,-1929,-1293,-3993⟩) (.leaf ⟨3627,1188,-1966,-1143,-4003⟩) (.leaf ⟨3629,1301,-1874,-1266,-4053⟩)) (.branch (.leaf ⟨3643,1458,-1825,-1419,-4052⟩) (.leaf ⟨3642,1558,-1715,-1551,-4120⟩) (.leaf ⟨3629,1406,-1774,-1390,-4108⟩) (.leaf ⟨3628,1502,-1668,-1518,-4172⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32231 : BoxCovered ⟨⟨768,1024⟩,⟨3840,3968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3669,1772,-1686,-1790,-4116⟩) (.leaf ⟨3666,1856,-1554,-2011,-4259⟩) (.leaf ⟨3654,1709,-1640,-1744,-4159⟩) (.leaf ⟨3652,1791,-1515,-1949,-4286⟩)) (.branch (.leaf ⟨3662,1932,-1410,-2331,-4475⟩) (.leaf ⟨3657,1996,-1264,-2793,-4798⟩) (.leaf ⟨3648,1865,-1378,-2241,-4475⟩) (.leaf ⟨3643,1927,-1239,-2662,-4757⟩)) (.branch (.leaf ⟨3640,1648,-1597,-1702,-4204⟩) (.leaf ⟨3638,1728,-1477,-1893,-4318⟩) (.leaf ⟨3627,1589,-1557,-1662,-4250⟩) (.leaf ⟨3624,1668,-1438,-1843,-4353⟩)) (.branch (.leaf ⟨3634,1799,-1347,-2162,-4484⟩) (.leaf ⟨3630,1860,-1214,-2545,-4731⟩) (.leaf ⟨3621,1737,-1316,-2092,-4500⟩) (.leaf ⟨3617,1796,-1189,-2448,-4719⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32232 : BoxCovered ⟨⟨512,768⟩,⟨3968,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3613,1145,-1908,-1120,-4064⟩) (.leaf ⟨3614,1254,-1820,-1241,-4111⟩) (.leaf ⟨3599,1103,-1853,-1098,-4123⟩) (.leaf ⟨3601,1209,-1768,-1217,-4169⟩)) (.branch (.leaf ⟨3615,1356,-1725,-1362,-4164⟩) (.leaf ⟨3615,1449,-1623,-1487,-4224⟩) (.leaf ⟨3601,1307,-1677,-1335,-4219⟩) (.leaf ⟨3601,1398,-1579,-1458,-4276⟩)) (.branch (.leaf ⟨3585,1064,-1799,-1077,-4182⟩) (.leaf ⟨3587,1166,-1718,-1194,-4225⟩) (.outside) (.outside)) (.branch (.leaf ⟨3588,1261,-1630,-1310,-4274⟩) (.leaf ⟨3588,1349,-1537,-1430,-4328⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32233 : BoxCovered ⟨⟨768,1024⟩,⟨3968,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3613,1534,-1515,-1626,-4296⟩) (.leaf ⟨3611,1609,-1404,-1798,-4390⟩) (.leaf ⟨3600,1480,-1477,-1592,-4344⟩) (.leaf ⟨3597,1554,-1368,-1757,-4430⟩)) (.branch (.leaf ⟨3608,1675,-1289,-2032,-4523⟩) (.leaf ⟨3603,1735,-1164,-2371,-4722⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32300 : BoxCovered ⟨⟨1024,1280⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3729,2843,763,-4745,-6025⟩) (.leaf ⟨3708,2732,884,-4981,-6284⟩) (.leaf ⟨3718,2780,709,-4625,-5953⟩) (.leaf ⟨3697,2674,829,-4909,-6239⟩)) (.leaf ⟨3767,2614,-108,-2611,-4274⟩) (.branch (.leaf ⟨3707,2719,658,-4493,-5873⟩) (.leaf ⟨3686,2617,776,-4832,-6192⟩) (.leaf ⟨3696,2658,609,-4348,-5786⟩) (.leaf ⟨3675,2561,725,-4746,-6141⟩)) (.branch (.leaf ⟨3665,2511,885,-4907,-6357⟩) (.leaf ⟨3645,2403,985,-4876,-6461⟩) (.leaf ⟨3655,2459,833,-4854,-6323⟩) (.leaf ⟨3634,2355,932,-4833,-6430⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32301 : BoxCovered ⟨⟨1280,1536⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.leaf ⟨3753,2386,734,-2734,-4472⟩) (.leaf ⟨3730,2097,1241,-2830,-4661⟩) (.branch (.leaf ⟨3624,2293,1077,-4817,-6544⟩) (.leaf ⟨3604,2181,1161,-4753,-6617⟩) (.leaf ⟨3614,2249,1023,-4779,-6512⟩) (.leaf ⟨3594,2141,1105,-4718,-6585⟩)) (.branch (.leaf ⟨3583,2067,1236,-4687,-6683⟩) (.leaf ⟨3563,1953,1303,-4621,-6742⟩) (.leaf ⟨3574,2032,1180,-4656,-6651⟩) (.leaf ⟨3554,1922,1247,-4594,-6709⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32302 : BoxCovered ⟨⟨1024,1280⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3685,2599,562,-4187,-5689⟩) (.leaf ⟨3664,2505,676,-4651,-6085⟩) (.leaf ⟨3674,2540,517,-4013,-5585⟩) (.leaf ⟨3654,2451,630,-4538,-6018⟩)) (.branch (.leaf ⟨3644,2408,782,-4798,-6288⟩) (.leaf ⟨3624,2308,880,-4790,-6400⟩) (.leaf ⟨3633,2357,734,-4737,-6251⟩) (.leaf ⟨3613,2262,831,-4748,-6372⟩)) (.branch (.leaf ⟨3663,2483,474,-3826,-5475⟩) (.leaf ⟨3643,2397,585,-4408,-5941⟩) (.leaf ⟨3652,2426,434,-3630,-5364⟩) (.leaf ⟨3632,2344,542,-4255,-5849⟩)) (.branch (.leaf ⟨3623,2308,688,-4668,-6210⟩) (.leaf ⟨3603,2216,783,-4705,-6345⟩) (.leaf ⟨3612,2258,643,-4585,-6161⟩) (.leaf ⟨3592,2170,737,-4660,-6318⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32303 : BoxCovered ⟨⟨1280,1536⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3604,2206,970,-4741,-6483⟩) (.leaf ⟨3584,2102,1052,-4684,-6555⟩) (.leaf ⟨3593,2163,919,-4704,-6455⟩) (.leaf ⟨3574,2063,1000,-4650,-6527⟩)) (.branch (.leaf ⟨3564,1997,1126,-4625,-6620⟩) (.leaf ⟨3544,1890,1192,-4566,-6679⟩) (.leaf ⟨3554,1962,1074,-4595,-6592⟩) (.leaf ⟨3535,1859,1140,-4538,-6650⟩)) (.branch (.leaf ⟨3583,2121,871,-4667,-6429⟩) (.leaf ⟨3564,2025,951,-4616,-6500⟩) (.leaf ⟨3573,2079,824,-4630,-6405⟩) (.leaf ⟨3554,1987,903,-4582,-6475⟩)) (.branch (.leaf ⟨3545,1927,1024,-4564,-6564⟩) (.leaf ⟨3525,1828,1090,-4511,-6622⟩) (.leaf ⟨3535,1892,976,-4533,-6539⟩) (.leaf ⟨3516,1797,1041,-4483,-6596⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3000 : BoxCovered ⟨⟨0,512⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4306,0,0,797,-11204⟩) (.leaf ⟨4306,0,0,-102,-11929⟩) (.leaf ⟨4306,0,0,233,-9855⟩) (.leaf ⟨4306,0,0,-815,-10469⟩)) (.branch (.leaf ⟨4306,0,0,-874,-12559⟩) (.leaf ⟨4297,1812,3087,-1464,-13113⟩) (.leaf ⟨4306,0,0,-1760,-11007⟩) (.leaf ⟨4300,2383,2552,-2553,-11483⟩)) (.branch (.leaf ⟨4306,0,0,-376,-8423⟩) (.leaf ⟨4306,0,0,-1562,-8957⟩) (.branch (.leaf ⟨4306,0,0,-487,-7233⟩) (.leaf ⟨4306,0,0,-1136,-7489⟩) (.leaf ⟨4306,0,0,-738,-6560⟩) (.leaf ⟨4306,0,0,-1405,-6816⟩)) (.branch (.leaf ⟨4305,1556,158,-1764,-7755⟩) (.leaf ⟨4301,2050,421,-2352,-8044⟩) (.leaf ⟨4304,1750,-121,-2045,-7094⟩) (.leaf ⟨4299,2270,131,-2645,-7398⟩))) (.branch (.leaf ⟨4306,0,0,-2652,-9454⟩) (.leaf ⟨4301,3021,1983,-3583,-9931⟩) (.branch (.leaf ⟨4296,2512,714,-2904,-8337⟩) (.leaf ⟨4289,2939,1032,-3408,-8637⟩) (.leaf ⟨4294,2760,417,-3211,-7704⟩) (.leaf ⟨4286,3215,735,-3723,-8026⟩)) (.leaf ⟨4298,3669,1404,-4362,-8642⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3001 : BoxCovered ⟨⟨512,1024⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4280,2043,3764,-1876,-13551⟩) (.leaf ⟨4258,2163,4360,-2143,-13833⟩) (.leaf ⟨4285,2778,3234,-3158,-11896⟩) (.leaf ⟨4265,3071,3879,-3599,-12199⟩)) (.branch (.leaf ⟨4231,2237,4875,-2290,-13954⟩) (.leaf ⟨4201,2321,5343,-2357,-13913⟩) (.leaf ⟨4241,3296,4496,-3889,-12383⟩) (.leaf ⟨4215,3454,5109,-4053,-12442⟩)) (.branch (.leaf ⟨4287,3569,2689,-4300,-10393⟩) (.leaf ⟨4269,3986,3410,-4817,-10786⟩) (.leaf ⟨4285,4310,2165,-5107,-9205⟩) (.leaf ⟨4268,4755,2981,-5618,-9722⟩)) (.branch (.leaf ⟨4246,4261,4144,-5125,-11103⟩) (.leaf ⟨4221,4355,4882,-5253,-11323⟩) (.leaf ⟨4246,4974,3822,-5896,-10170⟩) (.leaf ⟨4220,4944,4644,-5962,-10524⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3002 : BoxCovered ⟨⟨0,512⟩,⟨2304,2560⟩⟩ :=
  covered_branch box30020 box30021 box30022 box30023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3003 : BoxCovered ⟨⟨512,1024⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4280,4888,1695,-5586,-8308⟩) (.leaf ⟨4263,5287,2602,-6075,-8931⟩) (.leaf ⟨4273,5262,1285,-5824,-7616⟩) (.leaf ⟨4256,5596,2263,-6305,-8316⟩)) (.branch (.leaf ⟨4241,5415,3520,-6325,-9477⟩) (.leaf ⟨4216,5277,4388,-6367,-9915⟩) (.leaf ⟨4235,5645,3228,-6552,-8925⟩) (.leaf ⟨4209,5434,4117,-6587,-9419⟩)) (.branch (.leaf ⟨4262,5456,923,-5894,-7065⟩) (.leaf ⟨4246,5732,1949,-6384,-7817⟩) (.branch (.leaf ⟨4215,5401,410,-5658,-6601⟩) (.leaf ⟨4201,5596,936,-5960,-7017⟩) (.leaf ⟨4207,5404,244,-5622,-6379⟩) (.leaf ⟨4193,5590,779,-5931,-6805⟩)) (.leaf ⟨4233,5747,1651,-6362,-7397⟩)) (.branch (.leaf ⟨4225,5728,2941,-6643,-8470⟩) (.leaf ⟨4199,5475,3836,-6694,-8999⟩) (.leaf ⟨4212,5712,2657,-6648,-8081⟩) (.leaf ⟨4186,5440,3551,-6725,-8633⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3020 : BoxCovered ⟨⟨0,512⟩,⟨2560,2816⟩⟩ :=
  covered_branch box30200 box30201 box30202 box30203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3021 : BoxCovered ⟨⟨512,1024⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4198,5383,82,-5566,-6173⟩) (.leaf ⟨4185,5563,626,-5885,-6607⟩) (.leaf ⟨4190,5342,-78,-5494,-5975⟩) (.leaf ⟨4175,5517,473,-5821,-6423⟩)) (.leaf ⟨4217,5677,1360,-6271,-7033⟩) (.branch (.leaf ⟨4183,5282,-237,-5406,-5784⟩) (.leaf ⟨4166,5455,321,-5744,-6247⟩) (.leaf ⟨4176,5208,-397,-5303,-5599⟩) (.leaf ⟨4156,5379,168,-5654,-6080⟩)) (.leaf ⟨4199,5548,1070,-6128,-6708⟩)) (.branch (.leaf ⟨4198,5629,2375,-6593,-7739⟩) (.leaf ⟨4171,5353,3264,-6706,-8309⟩) (.leaf ⟨4181,5499,2094,-6495,-7436⟩) (.leaf ⟨4155,5230,2978,-6649,-8018⟩)) (.branch (.branch (.leaf ⟨4168,5121,-560,-5187,-5421⟩) (.leaf ⟨4146,5292,13,-5552,-5918⟩) (.leaf ⟨4160,5022,-727,-5058,-5244⟩) (.leaf ⟨4138,5194,-146,-5440,-5757⟩)) (.leaf ⟨4179,5376,777,-5945,-6410⟩) (.branch (.leaf ⟨4152,4914,-901,-4917,-5066⟩) (.leaf ⟨4130,5089,-310,-5316,-5596⟩) (.leaf ⟨4144,4797,-1082,-4764,-4886⟩) (.leaf ⟨4122,4976,-481,-5181,-5436⟩)) (.leaf ⟨4156,5175,471,-5728,-6132⟩)) (.branch (.leaf ⟨4162,5337,1811,-6365,-7162⟩) (.leaf ⟨4138,5084,2694,-6565,-7754⟩) (.leaf ⟨4142,5153,1524,-6208,-6911⟩) (.leaf ⟨4119,4920,2411,-6458,-7515⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3022 : BoxCovered ⟨⟨0,512⟩,⟨2816,3072⟩⟩ :=
  covered_branch box30220 box30221 box30222 box30223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3023 : BoxCovered ⟨⟨512,1024⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4136,4673,-1274,-4599,-4702⟩) (.leaf ⟨4114,4856,-661,-5035,-5274⟩) (.leaf ⟨4127,4543,-1479,-4423,-4515⟩) (.leaf ⟨4106,4731,-852,-4878,-5108⟩)) (.leaf ⟨4132,4952,143,-5482,-5862⟩) (.branch (.leaf ⟨4119,4407,-1698,-4236,-4317⟩) (.leaf ⟨4098,4602,-1056,-4710,-4937⟩) (.leaf ⟨4110,4268,-1932,-4040,-4115⟩) (.leaf ⟨4090,4469,-1275,-4531,-4759⟩)) (.leaf ⟨4115,4713,-221,-5194,-5574⟩)) (.branch (.leaf ⟨4120,4952,1227,-6028,-6677⟩) (.leaf ⟨4099,4746,2128,-6334,-7297⟩) (.leaf ⟨4096,4741,912,-5828,-6455⟩) (.leaf ⟨4078,4564,1841,-6195,-7095⟩)) (.branch (.branch (.leaf ⟨4102,4126,-2182,-3834,-3903⟩) (.leaf ⟨4081,4333,-1510,-4343,-4576⟩) (.leaf ⟨4093,3982,-2443,-3625,-3692⟩) (.leaf ⟨4073,4196,-1761,-4144,-4383⟩)) (.leaf ⟨4106,4464,-636,-3231,-1872⟩) (.branch (.leaf ⟨4083,3837,-2709,-3415,-3485⟩) (.leaf ⟨4065,4059,-2023,-3937,-4183⟩) (.leaf ⟨4073,3693,-2967,-3207,-3287⟩) (.leaf ⟨4057,3922,-2289,-3725,-3979⟩)) (.leaf ⟨4098,4213,-1114,-3020,-2065⟩)) (.branch (.leaf ⟨4069,4524,567,-5609,-6242⟩) (.leaf ⟨4055,4378,1544,-6043,-6907⟩) (.leaf ⟨4040,4305,177,-5371,-6032⟩) (.leaf ⟨4031,4191,1228,-5880,-6732⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3030 : BoxCovered ⟨⟨1024,1536⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4139,4887,3975,-6621,-8732⟩) (.leaf ⟨4098,4273,4453,-6343,-9016⟩) (.leaf ⟨4123,4778,3672,-6591,-8447⟩) (.leaf ⟨4081,4186,4124,-6321,-8735⟩)) (.branch (.leaf ⟨4049,3581,4695,-5912,-9175⟩) (.leaf ⟨3997,2888,4774,-5411,-9234⟩) (.leaf ⟨4033,3528,4356,-5895,-8902⟩) (.leaf ⟨3982,2875,4446,-5412,-8975⟩)) (.branch (.leaf ⟨4105,4651,3373,-6535,-8187⟩) (.leaf ⟨4064,4087,3807,-6272,-8475⟩) (.leaf ⟨4087,4513,3081,-6457,-7949⟩) (.leaf ⟨4047,3981,3504,-6204,-8236⟩)) (.branch (.leaf ⟨4017,3467,4035,-5856,-8648⟩) (.leaf ⟨3967,2853,4137,-5397,-8734⟩) (.leaf ⟨4000,3398,3732,-5804,-8413⟩) (.leaf ⟨3952,2822,3845,-5371,-8510⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3031 : BoxCovered ⟨⟨1536,2048⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3942,2232,4754,-4913,-9213⟩) (.leaf ⟨3886,1627,4661,-4449,-9129⟩) (.leaf ⟨3929,2256,4447,-4939,-8975⟩) (.leaf ⟨3874,1682,4379,-4501,-8913⟩)) (.branch (.leaf ⟨3826,1077,4512,-4033,-8993⟩) (.leaf ⟨3764,583,4317,-3667,-8818⟩) (.leaf ⟨3816,1157,4256,-4106,-8802⟩) (.leaf ⟨3756,683,4088,-3758,-8652⟩)) (.branch (.leaf ⟨3915,2269,4156,-4952,-8751⟩) (.leaf ⟨3862,1725,4111,-4540,-8710⟩) (.leaf ⟨3902,2272,3882,-4955,-8543⟩) (.leaf ⟨3849,1757,3856,-4568,-8520⟩)) (.branch (.leaf ⟨3806,1225,4012,-4167,-8621⟩) (.leaf ⟨3748,770,3868,-3836,-8493⟩) (.leaf ⟨3796,1280,3779,-4217,-8450⟩) (.leaf ⟨3739,846,3657,-3903,-8342⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3032 : BoxCovered ⟨⟨1024,1536⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4068,4368,2797,-6363,-7731⟩) (.leaf ⟨4029,3869,3217,-6122,-8015⟩) (.leaf ⟨4048,4218,2521,-6257,-7531⟩) (.leaf ⟨4010,3755,2945,-6031,-7812⟩)) (.branch (.leaf ⟨3984,3324,3448,-5742,-8196⟩) (.leaf ⟨3937,2784,3572,-5338,-8302⟩) (.leaf ⟨3966,3246,3181,-5674,-7995⟩) (.leaf ⟨3921,2740,3314,-5299,-8109⟩)) (.branch (.leaf ⟨4028,4067,2250,-6142,-7348⟩) (.leaf ⟨3991,3639,2687,-5935,-7626⟩) (.leaf ⟨4007,3915,1980,-6021,-7179⟩) (.leaf ⟨3972,3523,2440,-5835,-7455⟩)) (.branch (.leaf ⟨3949,3165,2931,-5602,-7810⟩) (.leaf ⟨3905,2690,3074,-5255,-7931⟩) (.leaf ⟨3931,3081,2697,-5528,-7640⟩) (.leaf ⟨3889,2637,2846,-5207,-7765⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3033 : BoxCovered ⟨⟨1536,2048⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3887,2266,3623,-4950,-8348⟩) (.leaf ⟨3837,1778,3615,-4588,-8341⟩) (.leaf ⟨3873,2252,3378,-4938,-8166⟩) (.leaf ⟨3824,1792,3386,-4600,-8173⟩)) (.branch (.leaf ⟨3785,1326,3556,-4257,-8288⟩) (.leaf ⟨3731,911,3455,-3961,-8199⟩) (.leaf ⟨3774,1362,3344,-4289,-8136⟩) (.leaf ⟨3721,966,3262,-4009,-8063⟩)) (.branch (.leaf ⟨3859,2232,3148,-4920,-7997⟩) (.leaf ⟨3811,1797,3168,-4605,-8016⟩) (.leaf ⟨3844,2206,2930,-4897,-7840⟩) (.leaf ⟨3798,1795,2963,-4603,-7869⟩)) (.branch (.leaf ⟨3762,1389,3143,-4314,-7993⟩) (.leaf ⟨3712,1012,3077,-4050,-7935⟩) (.leaf ⟨3751,1409,2951,-4331,-7858⟩) (.leaf ⟨3702,1049,2901,-4083,-7813⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3120 : BoxCovered ⟨⟨2048,2560⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.leaf ⟨3890,9,3865,-3270,-8436⟩) (.branch (.leaf ⟨3636,-568,3554,-2870,-8145⟩) (.leaf ⟨3615,-847,3268,-2696,-7896⟩) (.leaf ⟨3619,-433,3404,-2988,-8048⟩) (.leaf ⟨3597,-708,3141,-2817,-7819⟩)) (.branch (.leaf ⟨3687,364,3689,-3548,-8334⟩) (.leaf ⟨3622,4,3483,-3301,-8152⟩) (.leaf ⟨3680,455,3501,-3628,-8203⟩) (.leaf ⟨3617,107,3317,-3392,-8041⟩)) (.branch (.leaf ⟨3601,-310,3256,-3096,-7953⟩) (.leaf ⟨3580,-580,3016,-2928,-7744⟩) (.leaf ⟨3583,-198,3113,-3193,-7862⟩) (.leaf ⟨3564,-462,2893,-3031,-7670⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3121 : BoxCovered ⟨⟨2560,3072⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3597,-1079,2976,-2562,-7643⟩) (.leaf ⟨3579,-1268,2683,-2464,-7392⟩) (.leaf ⟨3579,-938,2871,-2684,-7586⟩) (.leaf ⟨3561,-1127,2598,-2585,-7351⟩)) (.branch (.leaf ⟨3563,-1416,2393,-2399,-7144⟩) (.leaf ⟨3544,-1527,2109,-2364,-6903⟩) (.leaf ⟨3546,-1277,2327,-2518,-7119⟩) (.leaf ⟨3529,-1391,2061,-2480,-6891⟩)) (.branch (.leaf ⟨3561,-807,2767,-2797,-7528⟩) (.leaf ⟨3544,-995,2514,-2698,-7310⟩) (.leaf ⟨3544,-686,2664,-2902,-7471⟩) (.leaf ⟨3527,-873,2429,-2804,-7268⟩)) (.branch (.leaf ⟨3528,-1147,2261,-2630,-7092⟩) (.leaf ⟨3513,-1264,2012,-2589,-6877⟩) (.leaf ⟨3511,-1025,2194,-2735,-7064⟩) (.leaf ⟨3496,-1145,1960,-2692,-6863⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3122 : BoxCovered ⟨⟨2048,2560⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3673,535,3320,-3699,-8079⟩) (.leaf ⟨3612,200,3157,-3473,-7935⟩) (.leaf ⟨3666,606,3146,-3761,-7960⟩) (.leaf ⟨3607,282,3002,-3546,-7833⟩)) (.branch (.leaf ⟨3565,-97,2972,-3282,-7773⟩) (.leaf ⟨3547,-354,2772,-3125,-7598⟩) (.leaf ⟨3545,-5,2836,-3363,-7688⟩) (.leaf ⟨3529,-256,2654,-3210,-7529⟩)) (.branch (.leaf ⟨3658,667,2978,-3815,-7847⟩) (.leaf ⟨3601,356,2852,-3611,-7736⟩) (.leaf ⟨3650,720,2817,-3862,-7740⟩) (.leaf ⟨3594,420,2707,-3668,-7643⟩)) (.branch (.leaf ⟨3540,78,2704,-3435,-7606⟩) (.leaf ⟨3511,-166,2539,-3289,-7461⟩) (.leaf ⟨3536,153,2575,-3501,-7527⟩) (.leaf ⟨3493,-84,2427,-3361,-7397⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3123 : BoxCovered ⟨⟨2560,3072⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3529,-575,2562,-2999,-7415⟩) (.leaf ⟨3509,-760,2345,-2902,-7227⟩) (.leaf ⟨3513,-472,2461,-3088,-7360⟩) (.leaf ⟨3494,-655,2261,-2994,-7186⟩)) (.branch (.leaf ⟨3494,-912,2126,-2833,-7037⟩) (.leaf ⟨3479,-1033,1908,-2789,-6847⟩) (.leaf ⟨3477,-806,2058,-2925,-7009⟩) (.outside)) (.branch (.leaf ⟨3496,-377,2363,-3171,-7307⟩) (.leaf ⟨3480,-557,2178,-3079,-7146⟩) (.leaf ⟨3479,-290,2266,-3247,-7255⟩) (.leaf ⟨3464,-467,2096,-3157,-7107⟩)) (.branch (.leaf ⟨3462,-708,1990,-3011,-6981⟩) (.outside) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3200 : BoxCovered ⟨⟨0,512⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4109,503,-5824,-305,-1125⟩) (.branch (.leaf ⟨4078,1236,-5680,-782,-1156⟩) (.leaf ⟨4081,1693,-5455,-1099,-1273⟩) (.leaf ⟨4058,1156,-5576,-746,-1278⟩) (.leaf ⟨4062,1593,-5390,-1046,-1375⟩)) (.leaf ⟨4068,432,-5484,-281,-1404⟩) (.leaf ⟨4091,1263,-5290,-836,-1495⟩)) (.branch (.branch (.leaf ⟨4083,2132,-5158,-1424,-1448⟩) (.leaf ⟨4082,2544,-4785,-1767,-1702⟩) (.leaf ⟨4064,2014,-5139,-1351,-1519⟩) (.leaf ⟨4065,2413,-4819,-1669,-1728⟩)) (.branch (.leaf ⟨4079,2924,-4333,-2137,-2054⟩) (.leaf ⟨4073,3261,-3804,-2547,-2521⟩) (.leaf ⟨4063,2784,-4425,-2011,-2024⟩) (.leaf ⟨4058,3118,-3952,-2391,-2430⟩)) (.branch (.leaf ⟨4045,1907,-5067,-1288,-1607⟩) (.leaf ⟨4046,2291,-4795,-1585,-1781⟩) (.leaf ⟨4025,1811,-4957,-1233,-1705⟩) (.leaf ⟨4027,2179,-4723,-1512,-1851⟩)) (.branch (.leaf ⟨4046,2651,-4455,-1901,-2027⟩) (.leaf ⟨4043,2980,-4042,-2250,-2373⟩) (.leaf ⟨4028,2526,-4431,-1805,-2058⟩) (.leaf ⟨4026,2846,-4074,-2126,-2350⟩))) (.branch (.leaf ⟨4030,383,-5121,-261,-1669⟩) (.leaf ⟨4051,1141,-4963,-776,-1744⟩) (.leaf ⟨3991,350,-4756,-244,-1919⟩) (.leaf ⟨4013,1038,-4634,-725,-1984⟩)) (.branch (.branch (.leaf ⟨4005,1724,-4824,-1183,-1810⟩) (.leaf ⟨4008,2076,-4620,-1447,-1934⟩) (.leaf ⟨3985,1644,-4678,-1139,-1917⟩) (.leaf ⟨3988,1980,-4496,-1389,-2026⟩)) (.branch (.leaf ⟨4009,2409,-4367,-1720,-2109⟩) (.leaf ⟨4008,2719,-4058,-2017,-2356⟩) (.leaf ⟨3990,2299,-4273,-1646,-2174⟩) (.leaf ⟨3990,2598,-4004,-1920,-2383⟩)) (.leaf ⟨4030,1694,-4376,-1193,-2116⟩) (.branch (.leaf ⟨3971,2185,-4219,-1579,-2250⟩) (.leaf ⟨3971,2484,-3923,-1835,-2429⟩) (.leaf ⟨3952,2093,-4076,-1520,-2333⟩) (.leaf ⟨3952,2376,-3827,-1760,-2487⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3201 : BoxCovered ⟨⟨512,1024⟩,⟨3072,3328⟩⟩ :=
  covered_branch box32010 box32011 box32012 box32013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3202 : BoxCovered ⟨⟨0,512⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3952,321,-4422,-228,-2154⟩) (.leaf ⟨3975,952,-4311,-680,-2211⟩) (.leaf ⟨3915,295,-4115,-215,-2374⟩) (.leaf ⟨3938,873,-4015,-639,-2426⟩)) (.branch (.leaf ⟨3994,1549,-4096,-1117,-2326⟩) (.branch (.leaf ⟨3933,2006,-3938,-1466,-2420⟩) (.leaf ⟨3934,2267,-3757,-1692,-2554⟩) (.leaf ⟨3914,1926,-3794,-1416,-2509⟩) (.leaf ⟨3915,2179,-3612,-1630,-2628⟩)) (.leaf ⟨3957,1423,-3820,-1050,-2529⟩) (.branch (.leaf ⟨3896,1843,-3678,-1371,-2599⟩) (.leaf ⟨3897,2088,-3501,-1575,-2705⟩) (.leaf ⟨3878,1768,-3556,-1329,-2689⟩) (.leaf ⟨3879,2002,-3392,-1524,-2785⟩))) (.branch (.leaf ⟨3879,271,-3833,-202,-2582⟩) (.leaf ⟨3902,803,-3743,-602,-2629⟩) (.leaf ⟨3844,249,-3575,-191,-2779⟩) (.leaf ⟨3867,739,-3493,-569,-2821⟩)) (.branch (.leaf ⟨3921,1309,-3566,-990,-2721⟩) (.branch (.leaf ⟨3860,1697,-3437,-1289,-2778⟩) (.leaf ⟨3862,1919,-3290,-1476,-2865⟩) (.leaf ⟨3843,1628,-3326,-1252,-2865⟩) (.leaf ⟨3844,1843,-3181,-1433,-2946⟩)) (.leaf ⟨3887,1205,-3332,-935,-2904⟩) (.branch (.leaf ⟨3826,1562,-3217,-1217,-2951⟩) (.leaf ⟨3827,1770,-3080,-1392,-3027⟩) (.leaf ⟨3809,1500,-3113,-1184,-3036⟩) (.leaf ⟨3811,1699,-2984,-1353,-3107⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3203 : BoxCovered ⟨⟨512,1024⟩,⟨3328,3584⟩⟩ :=
  covered_branch box32030 box32031 box32032 box32033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3210 : BoxCovered ⟨⟨1024,1536⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3985,3764,1702,-5895,-7024⟩) (.leaf ⟨3953,3406,2202,-5735,-7299⟩) (.leaf ⟨3962,3616,1407,-5767,-6881⟩) (.leaf ⟨3932,3290,1967,-5634,-7156⟩)) (.branch (.leaf ⟨3914,2996,2475,-5452,-7484⟩) (.leaf ⟨3873,2580,2633,-5157,-7613⟩) (.leaf ⟨3896,2910,2266,-5375,-7340⟩) (.leaf ⟨3856,2520,2435,-5103,-7472⟩)) (.branch (.leaf ⟨3936,3475,1079,-5637,-6750⟩) (.leaf ⟨3912,3177,1727,-5533,-7025⟩) (.leaf ⟨3908,3346,709,-5506,-6629⟩) (.leaf ⟨3890,3069,1472,-5433,-6906⟩)) (.branch (.leaf ⟨3877,2824,2065,-5298,-7209⟩) (.leaf ⟨3839,2458,2249,-5048,-7342⟩) (.leaf ⟨3858,2738,1868,-5220,-7088⟩) (.leaf ⟨3821,2396,2066,-4992,-7223⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3211 : BoxCovered ⟨⟨1536,2048⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3830,2175,2726,-4869,-7694⟩) (.leaf ⟨3785,1788,2769,-4596,-7732⟩) (.leaf ⟨3815,2140,2533,-4838,-7559⟩) (.leaf ⟨3771,1775,2585,-4585,-7605⟩)) (.branch (.leaf ⟨3739,1422,2769,-4343,-7732⟩) (.leaf ⟨3691,1080,2732,-4110,-7700⟩) (.leaf ⟨3726,1428,2596,-4348,-7615⟩) (.leaf ⟨3680,1103,2572,-4131,-7593⟩)) (.branch (.leaf ⟨3799,2102,2352,-4804,-7434⟩) (.leaf ⟨3757,1757,2412,-4569,-7487⟩) (.leaf ⟨3783,2060,2181,-4767,-7318⟩) (.leaf ⟨3743,1736,2248,-4550,-7377⟩)) (.branch (.leaf ⟨3714,1429,2433,-4349,-7505⟩) (.leaf ⟨3669,1121,2419,-4147,-7493⟩) (.leaf ⟨3701,1426,2278,-4346,-7403⟩) (.leaf ⟨3657,1133,2274,-4157,-7399⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3212 : BoxCovered ⟨⟨1024,1536⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3878,3226,301,-2935,-3734⟩) (.leaf ⟨3867,2969,1189,-5334,-6797⟩) (.leaf ⟨3856,3109,-109,-2801,-3818⟩) (.leaf ⟨3842,2880,871,-2949,-4073⟩)) (.branch (.leaf ⟨3839,2656,1670,-5143,-6978⟩) (.leaf ⟨3803,2332,1896,-4934,-7114⟩) (.leaf ⟨3819,2578,1462,-5066,-6878⟩) (.leaf ⟨3786,2262,1758,-4876,-7014⟩)) (.branch (.leaf ⟨3858,2979,-468,-2677,-3902⟩) (.leaf ⟨3815,2798,528,-2828,-4139⟩) (.branch (.leaf ⟨3751,2971,877,-4954,-6153⟩) (.leaf ⟨3729,2850,1002,-5114,-6371⟩) (.leaf ⟨3740,2907,819,-4854,-6091⟩) (.leaf ⟨3718,2791,942,-5050,-6328⟩)) (.leaf ⟨3785,2713,189,-2715,-4206⟩)) (.branch (.leaf ⟨3798,2508,1237,-2943,-4368⟩) (.leaf ⟨3768,2195,1616,-4817,-6923⟩) (.leaf ⟨3776,2445,991,-2835,-4419⟩) (.leaf ⟨3749,2151,1408,-2925,-4621⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3213 : BoxCovered ⟨⟨1536,2048⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3767,2015,2022,-4728,-7212⟩) (.leaf ⟨3728,1710,2094,-4528,-7276⟩) (.leaf ⟨3751,1969,1872,-4687,-7114⟩) (.leaf ⟨3714,1682,1949,-4503,-7182⟩)) (.branch (.leaf ⟨3687,1418,2131,-4339,-7308⟩) (.leaf ⟨3646,1140,2136,-4164,-7312⟩) (.leaf ⟨3674,1406,1992,-4329,-7220⟩) (.leaf ⟨3633,1143,2004,-4166,-7231⟩)) (.branch (.leaf ⟨3734,1921,1731,-4644,-7025⟩) (.leaf ⟨3698,1651,1812,-4476,-7096⟩) (.leaf ⟨3716,1871,1599,-4600,-6943⟩) (.leaf ⟨3683,1618,1683,-4447,-7017⟩)) (.branch (.leaf ⟨3660,1391,1860,-4315,-7139⟩) (.leaf ⟨3621,1142,1880,-4165,-7156⟩) (.leaf ⟨3646,1373,1736,-4299,-7064⟩) (.leaf ⟨3608,1137,1762,-4161,-7087⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3220 : BoxCovered ⟨⟨0,512⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3810,229,-3336,-181,-2964⟩) (.leaf ⟨3833,681,-3262,-539,-3003⟩) (.leaf ⟨3777,211,-3117,-172,-3140⟩) (.leaf ⟨3800,628,-3049,-511,-3175⟩)) (.branch (.leaf ⟨3853,1111,-3116,-886,-3079⟩) (.branch (.leaf ⟨3792,1441,-3012,-1152,-3118⟩) (.leaf ⟨3794,1632,-2889,-1317,-3185⟩) (.leaf ⟨3775,1384,-2915,-1122,-3199⟩) (.leaf ⟨3777,1569,-2797,-1283,-3262⟩)) (.leaf ⟨3820,1025,-2916,-842,-3244⟩) (.branch (.leaf ⟨3759,1330,-2823,-1094,-3278⟩) (.leaf ⟨3761,1507,-2710,-1250,-3338⟩) (.leaf ⟨3743,1278,-2733,-1067,-3356⟩) (.leaf ⟨3745,1449,-2625,-1219,-3413⟩))) (.branch (.leaf ⟨3745,195,-2914,-163,-3307⟩) (.leaf ⟨3768,579,-2853,-486,-3339⟩) (.leaf ⟨3714,180,-2727,-155,-3466⟩) (.leaf ⟨3737,536,-2671,-463,-3495⟩)) (.branch (.leaf ⟨3788,947,-2732,-801,-3402⟩) (.branch (.leaf ⟨3727,1229,-2647,-1041,-3431⟩) (.leaf ⟨3730,1394,-2544,-1190,-3486⟩) (.leaf ⟨3712,1182,-2564,-1016,-3505⟩) (.leaf ⟨3714,1341,-2466,-1162,-3557⟩)) (.leaf ⟨3757,876,-2561,-764,-3553⟩) (.branch (.leaf ⟨3696,1137,-2484,-993,-3578⟩) (.leaf ⟨3699,1290,-2390,-1135,-3627⟩) (.leaf ⟨3681,1094,-2406,-970,-3649⟩) (.leaf ⟨3684,1241,-2317,-1109,-3696⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3221 : BoxCovered ⟨⟨512,1024⟩,⟨3584,3840⟩⟩ :=
  covered_branch box32210 box32211 box32212 box32213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3222 : BoxCovered ⟨⟨0,512⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3684,167,-2554,-148,-3617⟩) (.leaf ⟨3706,496,-2503,-443,-3644⟩) (.leaf ⟨3655,154,-2394,-142,-3762⟩) (.leaf ⟨3677,459,-2347,-423,-3787⟩)) (.branch (.leaf ⟨3727,811,-2402,-730,-3697⟩) (.branch (.leaf ⟨3666,1053,-2332,-949,-3718⟩) (.leaf ⟨3669,1195,-2246,-1085,-3764⟩) (.leaf ⟨3651,1013,-2261,-928,-3787⟩) (.leaf ⟨3654,1150,-2179,-1061,-3830⟩)) (.leaf ⟨3697,751,-2255,-699,-3835⟩) (.branch (.leaf ⟨3637,976,-2192,-908,-3853⟩) (.leaf ⟨3639,1108,-2113,-1039,-3895⟩) (.leaf ⟨3622,940,-2125,-889,-3919⟩) (.leaf ⟨3625,1067,-2050,-1018,-3958⟩))) (.branch (.leaf ⟨3626,143,-2246,-136,-3901⟩) (.leaf ⟨3649,425,-2203,-406,-3924⟩) (.leaf ⟨3598,133,-2108,-130,-4034⟩) (.leaf ⟨3620,395,-2069,-390,-4055⟩)) (.branch (.branch (.leaf ⟨3600,642,-2177,-611,-3922⟩) (.leaf ⟨3605,776,-2124,-742,-3950⟩) (.leaf ⟨3586,618,-2110,-599,-3987⟩) (.leaf ⟨3590,748,-2059,-727,-4014⟩)) (.branch (.leaf ⟨3608,905,-2061,-871,-3983⟩) (.leaf ⟨3611,1028,-1989,-997,-4021⟩) (.leaf ⟨3594,872,-1999,-854,-4046⟩) (.leaf ⟨3597,991,-1930,-977,-4082⟩)) (.branch (.leaf ⟨3572,596,-2046,-587,-4052⟩) (.leaf ⟨3577,720,-1997,-713,-4077⟩) (.leaf ⟨3559,574,-1983,-575,-4115⟩) (.leaf ⟨3563,694,-1937,-699,-4140⟩)) (.branch (.leaf ⟨3580,840,-1939,-837,-4108⟩) (.leaf ⟨3583,955,-1873,-958,-4143⟩) (.leaf ⟨3567,810,-1881,-821,-4169⟩) (.leaf ⟨3569,921,-1818,-940,-4202⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3223 : BoxCovered ⟨⟨512,1024⟩,⟨3840,4096⟩⟩ :=
  covered_branch box32230 box32231 box32232 box32233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3230 : BoxCovered ⟨⟨1024,1536⟩,⟨3584,3840⟩⟩ :=
  covered_branch box32300 box32301 box32302 box32303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3231 : BoxCovered ⟨⟨1536,2048⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3699,1821,1476,-2902,-4838⟩) (.leaf ⟨3666,1583,1562,-4416,-6945⟩) (.leaf ⟨3681,1769,1360,-2820,-4870⟩) (.leaf ⟨3650,1547,1448,-2878,-5022⟩)) (.branch (.leaf ⟨3632,1352,1620,-4281,-6996⟩) (.leaf ⟨3594,1129,1650,-4154,-7023⟩) (.leaf ⟨3617,1329,1509,-4261,-6933⟩) (.outside)) (.branch (.branch (.leaf ⟨3525,1784,1251,-4506,-6731⟩) (.leaf ⟨3506,1677,1303,-4447,-6777⟩) (.leaf ⟨3516,1756,1199,-4482,-6702⟩) (.leaf ⟨3497,1653,1251,-4425,-6748⟩)) (.branch (.leaf ⟨3487,1571,1348,-4388,-6816⟩) (.leaf ⟨3468,1466,1386,-4329,-6850⟩) (.outside) (.outside)) (.branch (.leaf ⟨3506,1729,1148,-4457,-6674⟩) (.outside) (.outside) (.outside)) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3232 : BoxCovered ⟨⟨1024,1536⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3641,2370,394,-3432,-5256⟩) (.leaf ⟨3621,2292,501,-4075,-5742⟩) (.leaf ⟨3629,2316,357,-3247,-5163⟩) (.leaf ⟨3610,2241,462,-3878,-5626⟩)) (.branch (.leaf ⟨3601,2210,601,-4476,-6094⟩) (.leaf ⟨3581,2125,693,-4612,-6289⟩) (.leaf ⟨3590,2162,560,-4322,-5999⟩) (.leaf ⟨3571,2081,651,-4525,-6234⟩)) (.branch (.leaf ⟨3618,2262,321,-3081,-5088⟩) (.leaf ⟨3598,2190,424,-3701,-5527⟩) (.leaf ⟨3607,2209,287,-2948,-5039⟩) (.leaf ⟨3587,2141,388,-3574,-5464⟩)) (.branch (.leaf ⟨3579,2115,521,-4175,-5909⟩) (.leaf ⟨3560,2037,611,-4464,-6198⟩) (.outside) (.outside))) (.branch (.branch (.leaf ⟨3563,2038,779,-4594,-6382⟩) (.leaf ⟨3544,1949,857,-4549,-6451⟩) (.leaf ⟨3552,1997,736,-4558,-6360⟩) (.outside)) (.branch (.leaf ⟨3525,1858,929,-4503,-6515⟩) (.outside) (.outside) (.outside)) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3233 : BoxCovered ⟨⟨1536,2048⟩,⟨3840,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box300 : BoxCovered ⟨⟨0,1024⟩,⟨2048,2560⟩⟩ :=
  covered_branch box3000 box3001 box3002 box3003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box301 : BoxCovered ⟨⟨1024,2048⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4303,2985,6062,-4518,-12278⟩) (.leaf ⟨4268,2400,7047,-4236,-11913⟩) (.branch (.leaf ⟨4192,4226,5590,-5205,-11450⟩) (.leaf ⟨4157,3856,6208,-4998,-11486⟩) (.leaf ⟨4190,4664,5391,-5847,-10771⟩) (.leaf ⟨4153,4161,6004,-5573,-10907⟩)) (.leaf ⟨4295,3017,6688,-5232,-11028⟩)) (.branch (.leaf ⟨4182,1017,7251,-3394,-11330⟩) (.leaf ⟨4089,-414,6532,-2549,-10508⟩) (.leaf ⟨4187,1410,6599,-4103,-10680⟩) (.leaf ⟨4041,31,5926,-3086,-10044⟩)) (.branch (.branch (.leaf ⟨4185,4897,5147,-6222,-10236⟩) (.leaf ⟨4148,4318,5742,-5927,-10432⟩) (.leaf ⟨4177,4998,4873,-6440,-9787⟩) (.leaf ⟨4140,4381,5443,-6143,-10022⟩)) (.branch (.leaf ⟨4105,3590,6116,-5516,-10507⟩) (.leaf ⟨4052,2785,6236,-5021,-10470⟩) (.leaf ⟨4093,3637,5773,-5717,-10131⟩) (.leaf ⟨4040,2843,5860,-5212,-10127⟩)) (.branch (.leaf ⟨4167,5012,4581,-6561,-9395⟩) (.leaf ⟨4128,4382,5121,-6267,-9655⟩) (.leaf ⟨4154,4969,4280,-6615,-9046⟩) (.leaf ⟨4114,4342,4788,-6329,-9322⟩)) (.branch (.leaf ⟨4080,3643,5412,-5837,-9788⟩) (.leaf ⟨4026,2875,5484,-5326,-9809⟩) (.leaf ⟨4065,3621,5049,-5897,-9470⟩) (.leaf ⟨4012,2888,5121,-5387,-9511⟩))) (.branch (.leaf ⟨4182,1666,5871,-4426,-10085⟩) (.leaf ⟨4039,384,5345,-3444,-9603⟩) (.branch (.leaf ⟨3969,2144,5419,-4795,-9739⟩) (.leaf ⟨3908,1475,5268,-4291,-9600⟩) (.leaf ⟨3956,2196,5078,-4868,-9468⟩) (.leaf ⟨3897,1559,4958,-4382,-9357⟩)) (.leaf ⟨4039,659,4801,-3697,-9194⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box302 : BoxCovered ⟨⟨0,1024⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3020 box3021 box3022 box3023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box303 : BoxCovered ⟨⟨1024,2048⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3030 box3031 box3032 box3033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box310 : BoxCovered ⟨⟨2048,3072⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4080,-3095,2922,-1934,-9583⟩) (.leaf ⟨4021,-3051,2261,-1500,-8671⟩) (.leaf ⟨4036,-994,5085,-2377,-9284⟩) (.leaf ⟨4033,-1706,4199,-1916,-8505⟩)) (.branch (.leaf ⟨3969,-2956,1658,-1296,-7826⟩) (.leaf ⟨3907,-2809,1113,-1266,-7071⟩) (.leaf ⟨3988,-2675,1712,-1676,-7761⟩) (.leaf ⟨3929,-2557,1192,-1605,-7080⟩)) (.branch (.leaf ⟨3986,-593,4661,-2736,-8989⟩) (.leaf ⟨3993,-1295,3911,-2273,-8330⟩) (.leaf ⟨3935,-262,4253,-3030,-8705⟩) (.leaf ⟨3949,-942,3624,-2579,-8153⟩)) (.branch (.leaf ⟨3996,-1760,3154,-2013,-7680⟩) (.branch (.leaf ⟨3601,-2405,1361,-1843,-7233⟩) (.leaf ⟨3559,-2345,1124,-1828,-6936⟩) (.leaf ⟨3606,-2284,1387,-1996,-7212⟩) (.leaf ⟨3564,-2231,1155,-1975,-6928⟩)) (.branch (.leaf ⟨3632,-1395,3186,-2289,-7759⟩) (.leaf ⟨3614,-1581,2848,-2197,-7471⟩) (.leaf ⟨3614,-1232,3081,-2431,-7701⟩) (.leaf ⟨3597,-1419,2766,-2335,-7432⟩)) (.branch (.leaf ⟨3595,-1722,2518,-2139,-7191⟩) (.leaf ⟨3569,-2120,1183,-2113,-6921⟩) (.leaf ⟨3579,-1564,2456,-2273,-7169⟩) (.leaf ⟨3559,-1671,2154,-2242,-6913⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box311 : BoxCovered ⟨⟨3072,4096⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3827,-2614,627,-1362,-6410⟩) (.leaf ⟨3725,-2371,205,-1545,-5840⟩) (.leaf ⟨3853,-2392,729,-1658,-6472⟩) (.leaf ⟨3755,-2182,329,-1802,-5938⟩)) (.outside) (.branch (.branch (.leaf ⟨3516,-2273,901,-1842,-6656⟩) (.leaf ⟨3471,-2190,693,-1879,-6394⟩) (.leaf ⟨3521,-2166,938,-1982,-6659⟩) (.leaf ⟨3476,-2091,735,-2012,-6405⟩)) (.branch (.leaf ⟨3423,-2097,501,-1936,-6154⟩) (.outside) (.leaf ⟨3430,-2006,547,-2063,-6169⟩) (.outside)) (.branch (.leaf ⟨3527,-2063,971,-2113,-6664⟩) (.leaf ⟨3482,-1995,774,-2137,-6419⟩) (.leaf ⟨3531,-1962,1001,-2237,-6668⟩) (.leaf ⟨3488,-1901,808,-2255,-6433⟩)) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box312 : BoxCovered ⟨⟨2048,3072⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3120 box3121 box3122 box3123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box313 : BoxCovered ⟨⟨3072,4096⟩,⟨2560,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3524,-1603,1835,-2354,-6670⟩) (.outside) (.leaf ⟨3510,-1473,1803,-2466,-6670⟩) (.outside)) (.outside) (.branch (.leaf ⟨3496,-1350,1769,-2572,-6668⟩) (.outside) (.outside) (.outside)) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box320 : BoxCovered ⟨⟨0,1024⟩,⟨3072,3584⟩⟩ :=
  covered_branch box3200 box3201 box3202 box3203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box321 : BoxCovered ⟨⟨1024,2048⟩,⟨3072,3584⟩⟩ :=
  covered_branch box3210 box3211 box3212 box3213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box322 : BoxCovered ⟨⟨0,1024⟩,⟨3584,4096⟩⟩ :=
  covered_branch box3220 box3221 box3222 box3223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box323 : BoxCovered ⟨⟨1024,2048⟩,⟨3584,4096⟩⟩ :=
  covered_branch box3230 box3231 box3232 box3233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box30 : BoxCovered ⟨⟨0,2048⟩,⟨2048,3072⟩⟩ :=
  covered_branch box300 box301 box302 box303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31 : BoxCovered ⟨⟨2048,4096⟩,⟨2048,3072⟩⟩ :=
  covered_branch box310 box311 box312 box313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32 : BoxCovered ⟨⟨0,2048⟩,⟨3072,4096⟩⟩ :=
  covered_branch box320 box321 box322 box323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33 : BoxCovered ⟨⟨2048,4096⟩,⟨3072,4096⟩⟩ :=
  ⟨(.branch (.branch (.branch (.branch (.leaf ⟨3641,765,2663,-3902,-7639⟩) (.leaf ⟨3588,478,2568,-3718,-7555⟩) (.leaf ⟨3632,803,2516,-3935,-7544⟩) (.leaf ⟨3580,527,2435,-3762,-7472⟩)) (.branch (.leaf ⟨3531,219,2451,-3559,-7452⟩) (.leaf ⟨3473,-10,2318,-3426,-7335⟩) (.leaf ⟨3526,279,2332,-3612,-7381⟩) (.leaf ⟨3467,57,2212,-3485,-7275⟩)) (.branch (.leaf ⟨3622,834,2375,-3963,-7454⟩) (.leaf ⟨3573,571,2306,-3800,-7393⟩) (.leaf ⟨3613,860,2241,-3986,-7370⟩) (.leaf ⟨3565,608,2183,-3833,-7319⟩)) (.branch (.leaf ⟨3520,332,2216,-3658,-7314⟩) (.leaf ⟨3463,117,2109,-3538,-7219⟩) (.leaf ⟨3513,378,2105,-3699,-7250⟩) (.leaf ⟨3459,171,2010,-3586,-7166⟩))) (.branch (.branch (.leaf ⟨3461,-211,2171,-3316,-7206⟩) (.leaf ⟨3448,-385,2016,-3230,-7069⟩) (.leaf ⟨3443,-139,2079,-3380,-7158⟩) (.outside)) (.outside) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3602,880,2112,-4004,-7292⟩) (.leaf ⟨3556,639,2065,-3861,-7250⟩) (.leaf ⟨3591,896,1990,-4018,-7218⟩) (.leaf ⟨3547,666,1952,-3884,-7185⟩)) (.branch (.leaf ⟨3507,419,1998,-3736,-7190⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3580,907,1874,-4027,-7150⟩) (.leaf ⟨3538,688,1845,-3904,-7125⟩) (.leaf ⟨3569,914,1763,-4034,-7087⟩) (.outside)) (.outside)) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3 : BoxCovered ⟨⟨0,4096⟩,⟨2048,4096⟩⟩ :=
  covered_branch box30 box31 box32 box33

end EHP.Certificates.SexticSmallThird.MiddleFourthSharp
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SexticSmallThird.MiddleFourthSharp.caps j := by unfold EHP.Certificates.SexticSmallThird.MiddleFourthSharp.caps; split <;> norm_num
  have inside : (⟨⟨0,4096⟩,⟨2048,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SexticSmallThird.MiddleFourthSharp.box3
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SexticSmallThird.MiddleFourthSharp.caps, Finset.sum_range_succ] at h ⊢
  exact h

