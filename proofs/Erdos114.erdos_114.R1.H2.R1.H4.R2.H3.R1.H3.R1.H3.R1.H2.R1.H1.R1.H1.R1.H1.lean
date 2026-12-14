import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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

namespace EHP.Certificates.SexticSmallThird.SmallFourth
open CriticalPair





def caps : ℕ → ℚ
  | 1 => 670/1000
  | 2 => 715/1000
  | 3 => 600/1000
  | 4 => 600/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 6 caps Limit box

end EHP.Certificates.SexticSmallThird.SmallFourth

namespace EHP.Certificates.SexticSmallThird.SmallFourth
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023130 : BoxCovered ⟨⟨-3648,-3616⟩,⟨1440,1456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3880,-818,-2701,6717,1423⟩) (.leaf ⟨3884,-821,-2721,6694,1415⟩) (.leaf ⟨3880,-808,-2703,6692,1405⟩) (.leaf ⟨3885,-811,-2723,6666,1394⟩)) (.branch (.leaf ⟨3888,-825,-2741,6669,1404⟩) (.leaf ⟨3893,-829,-2761,6640,1389⟩) (.leaf ⟨3889,-815,-2743,6639,1380⟩) (.leaf ⟨3893,-819,-2763,6608,1364⟩)) (.branch (.leaf ⟨3881,-798,-2705,6664,1385⟩) (.leaf ⟨3885,-802,-2725,6638,1372⟩) (.leaf ⟨3882,-788,-2707,6635,1362⟩) (.leaf ⟨3886,-792,-2727,6606,1347⟩)) (.branch (.leaf ⟨3890,-805,-2745,6607,1355⟩) (.leaf ⟨3894,-809,-2765,6574,1336⟩) (.leaf ⟨3890,-795,-2747,6574,1329⟩) (.leaf ⟨3895,-799,-2767,6538,1306⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023131 : BoxCovered ⟨⟨-3616,-3584⟩,⟨1440,1456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3897,-833,-2781,6609,1371⟩) (.leaf ⟨3902,-837,-2802,6574,1349⟩) (.leaf ⟨3898,-823,-2783,6574,1343⟩) (.leaf ⟨3902,-827,-2804,6537,1319⟩)) (.branch (.leaf ⟨3906,-841,-2822,6536,1324⟩) (.leaf ⟨3910,-845,-2843,6495,1295⟩) (.leaf ⟨3907,-831,-2824,6495,1289⟩) (.leaf ⟨3911,-834,-2845,6451,1256⟩)) (.branch (.leaf ⟨3899,-813,-2785,6537,1312⟩) (.leaf ⟨3903,-816,-2806,6497,1284⟩) (.leaf ⟨3899,-802,-2787,6499,1279⟩) (.leaf ⟨3903,-806,-2807,6457,1249⟩)) (.branch (.leaf ⟨3907,-820,-2826,6454,1253⟩) (.leaf ⟨3912,-824,-2847,6405,1215⟩) (.leaf ⟨3908,-810,-2828,6409,1212⟩) (.leaf ⟨3912,-814,-2849,6358,1172⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023132 : BoxCovered ⟨⟨-3648,-3616⟩,⟨1456,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3882,-778,-2708,6606,1339⟩) (.leaf ⟨3887,-782,-2728,6573,1321⟩) (.leaf ⟨3883,-768,-2710,6573,1313⟩) (.leaf ⟨3887,-772,-2730,6540,1293⟩)) (.branch (.leaf ⟨3891,-785,-2748,6539,1299⟩) (.leaf ⟨3895,-789,-2768,6501,1274⟩) (.leaf ⟨3891,-775,-2750,6502,1269⟩) (.leaf ⟨3896,-779,-2770,6460,1239⟩)) (.branch (.leaf ⟨3883,-758,-2712,6540,1286⟩) (.leaf ⟨3888,-762,-2732,6503,1262⟩) (.leaf ⟨3884,-748,-2714,6504,1256⟩) (.leaf ⟨3888,-752,-2733,6465,1229⟩)) (.branch (.leaf ⟨3892,-765,-2752,6463,1234⟩) (.leaf ⟨3896,-768,-2772,6419,1203⟩) (.leaf ⟨3893,-755,-2754,6421,1197⟩) (.leaf ⟨3897,-758,-2774,6374,1162⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023133 : BoxCovered ⟨⟨-3616,-3584⟩,⟨1456,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3900,-792,-2789,6458,1243⟩) (.leaf ⟨3904,-796,-2809,6412,1209⟩) (.leaf ⟨3900,-782,-2791,6416,1206⟩) (.leaf ⟨3905,-786,-2811,6365,1167⟩)) (.branch (.leaf ⟨3909,-800,-2830,6361,1169⟩) (.leaf ⟨3913,-803,-2851,6306,1125⟩) (.leaf ⟨3909,-789,-2832,6312,1124⟩) (.leaf ⟨3914,-793,-2852,6252,1074⟩)) (.branch (.leaf ⟨3901,-772,-2792,6369,1165⟩) (.leaf ⟨3905,-775,-2813,6317,1123⟩) (.leaf ⟨3902,-762,-2794,6321,1120⟩) (.leaf ⟨3906,-765,-2815,6265,1075⟩)) (.branch (.leaf ⟨3910,-779,-2833,6258,1075⟩) (.leaf ⟨3914,-782,-2854,6196,1022⟩) (.leaf ⟨3910,-768,-2835,6204,1023⟩) (.leaf ⟨3914,2476,-1287,6138,966⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023210 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1472,1488⟩⟩ :=
  ⟨(.branch (.leaf ⟨3833,-686,-2426,6773,1303⟩) (.leaf ⟨3842,-692,-2462,6753,1314⟩) (.leaf ⟨3834,-668,-2429,6741,1286⟩) (.branch (.leaf ⟨3824,-677,-2455,6742,1306⟩) (.leaf ⟨3829,-680,-2473,6730,1309⟩) (.leaf ⟨3825,-668,-2456,6725,1296⟩) (.leaf ⟨3829,-671,-2474,6712,1298⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023211 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1472,1488⟩⟩ :=
  ⟨(.branch (.leaf ⟨3851,-698,-2498,6728,1320⟩) (.branch (.leaf ⟨3840,-707,-2524,6726,1338⟩) (.leaf ⟨3845,-710,-2543,6710,1337⟩) (.leaf ⟨3841,-698,-2526,6706,1325⟩) (.leaf ⟨3845,-701,-2544,6689,1324⟩)) (.branch (.leaf ⟨3833,-683,-2491,6717,1312⟩) (.leaf ⟨3837,-686,-2509,6702,1313⟩) (.leaf ⟨3833,-674,-2492,6698,1300⟩) (.leaf ⟨3838,-676,-2511,6681,1299⟩)) (.branch (.leaf ⟨3842,-688,-2527,6685,1311⟩) (.leaf ⟨3846,-691,-2546,6667,1308⟩) (.leaf ⟨3842,-679,-2529,6663,1297⟩) (.leaf ⟨3846,-682,-2547,6644,1292⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023212 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1488,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3816,-653,-2422,6731,1278⟩) (.leaf ⟨3821,-656,-2440,6719,1282⟩) (.leaf ⟨3817,-645,-2424,6713,1267⟩) (.leaf ⟨3821,-647,-2441,6701,1271⟩)) (.branch (.leaf ⟨3825,-659,-2458,6707,1285⟩) (.leaf ⟨3830,-662,-2476,6692,1286⟩) (.leaf ⟨3826,-650,-2459,6687,1273⟩) (.leaf ⟨3830,-653,-2477,6672,1273⟩)) (.branch (.leaf ⟨3817,-636,-2425,6696,1257⟩) (.leaf ⟨3822,-638,-2443,6682,1259⟩) (.leaf ⟨3818,-627,-2426,6676,1244⟩) (.leaf ⟨3822,-630,-2444,6662,1246⟩)) (.branch (.leaf ⟨3826,-641,-2460,6667,1260⟩) (.leaf ⟨3831,-644,-2478,6650,1258⟩) (.leaf ⟨3827,-632,-2462,6646,1245⟩) (.leaf ⟨3831,-635,-2480,6628,1243⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023213 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1488,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3834,-664,-2494,6677,1286⟩) (.leaf ⟨3838,-667,-2512,6660,1284⟩) (.leaf ⟨3834,-655,-2495,6656,1272⟩) (.leaf ⟨3839,-658,-2513,6636,1268⟩)) (.branch (.leaf ⟨3843,-670,-2530,6640,1280⟩) (.leaf ⟨3847,-673,-2549,6618,1274⟩) (.leaf ⟨3843,-661,-2532,6616,1263⟩) (.leaf ⟨3848,-664,-2550,6592,1254⟩)) (.branch (.leaf ⟨3835,-646,-2496,6632,1256⟩) (.leaf ⟨3839,-649,-2515,6612,1251⟩) (.leaf ⟨3836,-637,-2498,6608,1238⟩) (.leaf ⟨3840,-640,-2516,6586,1231⟩)) (.branch (.leaf ⟨3844,-652,-2533,6589,1243⟩) (.leaf ⟨3848,-654,-2551,6564,1233⟩) (.leaf ⟨3844,-642,-2534,6562,1222⟩) (.leaf ⟨3849,-645,-2553,6534,1209⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023230 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1504,1520⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3819,-618,-2428,6656,1231⟩) (.leaf ⟨3823,-621,-2445,6640,1231⟩) (.leaf ⟨3819,-609,-2429,6635,1217⟩) (.leaf ⟨3823,-612,-2446,6618,1216⟩)) (.branch (.leaf ⟨3827,-623,-2463,6623,1230⟩) (.leaf ⟨3832,-626,-2481,6604,1225⟩) (.leaf ⟨3828,-614,-2464,6599,1212⟩) (.leaf ⟨3832,-617,-2482,6578,1207⟩)) (.branch (.leaf ⟨3820,-601,-2430,6611,1200⟩) (.leaf ⟨3824,-603,-2448,6594,1198⟩) (.leaf ⟨3820,-592,-2431,6588,1183⟩) (.leaf ⟨3825,-594,-2449,6567,1179⟩)) (.branch (.leaf ⟨3828,-605,-2465,6574,1194⟩) (.leaf ⟨3833,-608,-2483,6551,1186⟩) (.leaf ⟨3829,-596,-2467,6546,1172⟩) (.leaf ⟨3833,-599,-2485,6522,1164⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023231 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1504,1520⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3836,-628,-2499,6583,1219⟩) (.leaf ⟨3841,-631,-2517,6558,1210⟩) (.leaf ⟨3837,-619,-2500,6555,1198⟩) (.leaf ⟨3841,-622,-2518,6530,1188⟩)) (.branch (.leaf ⟨3845,-633,-2536,6532,1199⟩) (.leaf ⟨3849,-636,-2554,6504,1185⟩) (.leaf ⟨3845,-624,-2537,6502,1175⟩) (.leaf ⟨3850,-627,-2555,6470,1157⟩)) (.branch (.leaf ⟨3837,-610,-2501,6526,1176⟩) (.leaf ⟨3842,-612,-2520,6498,1163⟩) (.leaf ⟨3838,-601,-2503,6495,1151⟩) (.leaf ⟨3842,-603,-2521,6466,1137⟩)) (.branch (.leaf ⟨3846,-615,-2538,6468,1147⟩) (.leaf ⟨3851,-617,-2557,6434,1127⟩) (.leaf ⟨3847,-606,-2539,6432,1117⟩) (.leaf ⟨3851,-608,-2558,6397,1096⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023232 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1520,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3821,-583,-2432,6561,1164⟩) (.leaf ⟨3825,-585,-2450,6541,1158⟩) (.leaf ⟨3821,-574,-2433,6535,1144⟩) (.leaf ⟨3826,-576,-2451,6511,1135⟩)) (.branch (.leaf ⟨3829,-587,-2468,6518,1151⟩) (.leaf ⟨3834,-590,-2486,6491,1139⟩) (.leaf ⟨3830,-579,-2469,6487,1126⟩) (.leaf ⟨3835,-581,-2487,6458,1112⟩)) (.branch (.leaf ⟨3822,-565,-2434,6505,1120⟩) (.leaf ⟨3826,-567,-2452,6481,1112⟩) (.leaf ⟨3822,-557,-2435,6475,1097⟩) (.leaf ⟨3827,-559,-2453,6448,1084⟩)) (.branch (.leaf ⟨3831,-570,-2470,6453,1098⟩) (.leaf ⟨3835,-572,-2488,6424,1084⟩) (.leaf ⟨3831,-561,-2471,6419,1070⟩) (.leaf ⟨3836,-563,-2489,6386,1052⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023233 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1520,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3838,-592,-2504,6463,1125⟩) (.leaf ⟨3843,-594,-2522,6430,1107⟩) (.leaf ⟨3839,-583,-2505,6427,1096⟩) (.leaf ⟨3843,-585,-2523,6394,1076⟩)) (.branch (.leaf ⟨3847,-596,-2540,6396,1087⟩) (.leaf ⟨3852,-599,-2559,6356,1061⟩) (.leaf ⟨3848,-587,-2541,6355,1052⟩) (.leaf ⟨3852,-589,-2560,6315,1024⟩)) (.branch (.leaf ⟨3839,-574,-2506,6391,1065⟩) (.leaf ⟨3844,-576,-2524,6354,1042⟩) (.leaf ⟨3840,-565,-2507,6351,1031⟩) (.leaf ⟨3844,-567,-2525,6313,1006⟩)) (.branch (.leaf ⟨3848,-578,-2543,6314,1016⟩) (.leaf ⟨3853,-580,-2561,6269,984⟩) (.leaf ⟨3849,-569,-2544,6269,975⟩) (.leaf ⟨3853,-571,-2562,6223,942⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023300 : BoxCovered ⟨⟨-3712,-3680⟩,⟨1472,1488⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3849,-713,-2561,6693,1335⟩) (.leaf ⟨3854,-716,-2580,6673,1331⟩) (.leaf ⟨3850,-704,-2563,6670,1320⟩) (.leaf ⟨3854,-707,-2582,6649,1314⟩)) (.branch (.leaf ⟨3858,-719,-2599,6652,1325⟩) (.leaf ⟨3862,-722,-2618,6628,1316⟩) (.leaf ⟨3859,-710,-2601,6625,1305⟩) (.leaf ⟨3863,-713,-2620,6600,1295⟩)) (.branch (.leaf ⟨3850,-694,-2564,6647,1303⟩) (.leaf ⟨3855,-697,-2583,6623,1295⟩) (.leaf ⟨3851,-685,-2566,6621,1285⟩) (.leaf ⟨3855,-688,-2585,6597,1275⟩)) (.branch (.leaf ⟨3859,-700,-2602,6599,1285⟩) (.leaf ⟨3864,-703,-2621,6570,1271⟩) (.leaf ⟨3860,-691,-2604,6569,1262⟩) (.leaf ⟨3864,-694,-2623,6540,1247⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023301 : BoxCovered ⟨⟨-3680,-3648⟩,⟨1472,1488⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3867,-726,-2637,6601,1304⟩) (.leaf ⟨3871,-729,-2656,6573,1290⟩) (.leaf ⟨3867,-716,-2639,6572,1281⟩) (.leaf ⟨3872,-719,-2658,6540,1263⟩)) (.branch (.leaf ⟨3876,-732,-2676,6540,1271⟩) (.leaf ⟨3880,-735,-2695,6505,1249⟩) (.leaf ⟨3876,-722,-2677,6506,1243⟩) (.leaf ⟨3881,-725,-2697,6467,1217⟩)) (.branch (.leaf ⟨3868,-706,-2640,6540,1255⟩) (.leaf ⟨3872,-709,-2660,6507,1236⟩) (.leaf ⟨3869,-697,-2642,6506,1227⟩) (.leaf ⟨3873,-700,-2661,6470,1205⟩)) (.branch (.leaf ⟨3877,-712,-2679,6469,1211⟩) (.leaf ⟨3881,-716,-2699,6429,1184⟩) (.leaf ⟨3878,-703,-2681,6429,1178⟩) (.leaf ⟨3882,-706,-2700,6386,1147⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023302 : BoxCovered ⟨⟨-3712,-3680⟩,⟨1488,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3852,-676,-2567,6594,1264⟩) (.leaf ⟨3856,-679,-2586,6568,1253⟩) (.leaf ⟨3852,-666,-2569,6566,1243⟩) (.leaf ⟨3856,-669,-2587,6538,1230⟩)) (.branch (.leaf ⟨3860,-681,-2605,6539,1239⟩) (.leaf ⟨3865,-684,-2624,6506,1220⟩) (.leaf ⟨3861,-672,-2606,6506,1212⟩) (.leaf ⟨3865,-675,-2625,6472,1192⟩)) (.branch (.leaf ⟨3853,-657,-2570,6536,1219⟩) (.leaf ⟨3857,-660,-2589,6506,1203⟩) (.leaf ⟨3853,-648,-2571,6505,1194⟩) (.leaf ⟨3858,-650,-2590,6471,1175⟩)) (.branch (.leaf ⟨3861,-662,-2608,6472,1184⟩) (.leaf ⟨3866,-665,-2627,6434,1160⟩) (.leaf ⟨3862,-653,-2609,6435,1153⟩) (.leaf ⟨3867,-656,-2628,6394,1125⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023303 : BoxCovered ⟨⟨-3680,-3648⟩,⟨1488,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3869,-687,-2643,6471,1199⟩) (.leaf ⟨3874,-690,-2663,6431,1172⟩) (.leaf ⟨3870,-678,-2645,6433,1166⟩) (.leaf ⟨3874,-680,-2664,6392,1138⟩)) (.branch (.leaf ⟨3878,-693,-2682,6389,1143⟩) (.leaf ⟨3882,-696,-2702,6343,1109⟩) (.leaf ⟨3879,-683,-2683,6345,1103⟩) (.leaf ⟨3883,-686,-2703,6296,1066⟩)) (.branch (.leaf ⟨3870,-668,-2646,6394,1132⟩) (.leaf ⟨3875,-671,-2665,6348,1099⟩) (.leaf ⟨3871,-658,-2647,6351,1095⟩) (.leaf ⟨3875,-661,-2667,6304,1060⟩)) (.branch (.leaf ⟨3879,-673,-2685,6300,1063⟩) (.leaf ⟨3884,-676,-2704,6245,1020⟩) (.leaf ⟨3880,-664,-2686,6251,1018⟩) (.leaf ⟨3884,-666,-2706,6194,973⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023310 : BoxCovered ⟨⟨-3648,-3616⟩,⟨1472,1488⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3884,-738,-2715,6467,1224⟩) (.leaf ⟨3889,-742,-2735,6423,1193⟩) (.leaf ⟨3885,-729,-2717,6426,1189⟩) (.leaf ⟨3890,-732,-2737,6380,1155⟩)) (.branch (.leaf ⟨3893,-745,-2755,6377,1159⟩) (.leaf ⟨3898,-748,-2775,6326,1119⟩) (.leaf ⟨3894,-735,-2757,6330,1117⟩) (.leaf ⟨3898,-738,-2777,6277,1074⟩)) (.branch (.leaf ⟨3886,-719,-2718,6383,1151⟩) (.leaf ⟨3890,-722,-2738,6335,1114⟩) (.leaf ⟨3886,-709,-2720,6339,1112⟩) (.leaf ⟨3891,-712,-2740,6286,1070⟩)) (.branch (.leaf ⟨3895,-725,-2758,6280,1071⟩) (.leaf ⟨3899,-728,-2779,6223,1024⟩) (.leaf ⟨3895,-715,-2760,6230,1024⟩) (.leaf ⟨3899,2466,-1282,6169,973⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023311 : BoxCovered ⟨⟨-3616,-3584⟩,⟨1472,1488⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3902,-751,-2796,6271,1074⟩) (.leaf ⟨3907,-755,-2816,6209,1023⟩) (.leaf ⟨3903,-741,-2797,6216,1024⟩) (.leaf ⟨3906,2471,-1285,6155,972⟩)) (.branch (.leaf ⟨3910,2474,-1286,6147,969⟩) (.leaf ⟨3912,2532,-1256,6081,912⟩) (.leaf ⟨3908,2528,-1255,6090,916⟩) (.leaf ⟨3910,2584,-1225,6021,854⟩)) (.branch (.leaf ⟨3903,-731,-2799,6161,972⟩) (.leaf ⟨3905,2525,-1254,6098,917⟩) (.leaf ⟨3901,2521,-1253,6107,920⟩) (.leaf ⟨3903,2575,-1225,6040,862⟩)) (.branch (.leaf ⟨3907,2580,-1225,6029,857⟩) (.leaf ⟨3909,2633,-1196,5956,791⟩) (.leaf ⟨3905,2628,-1196,5968,797⟩) (.leaf ⟨3907,2679,-1168,5891,727⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023312 : BoxCovered ⟨⟨-3648,-3616⟩,⟨1488,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3887,-699,-2721,6291,1068⟩) (.leaf ⟨3891,-702,-2741,6236,1024⟩) (.leaf ⟨3888,-689,-2723,6240,1021⟩) (.leaf ⟨3892,-692,-2743,6181,973⟩)) (.branch (.leaf ⟨3895,2463,-1281,6176,974⟩) (.leaf ⟨3897,2517,-1253,6115,923⟩) (.leaf ⟨3894,2513,-1252,6122,923⟩) (.leaf ⟨3896,2565,-1224,6057,868⟩)) (.branch (.leaf ⟨3888,-679,-2724,6188,973⟩) (.leaf ⟨3890,2508,-1251,6130,925⟩) (.leaf ⟨3886,2504,-1249,6137,926⟩) (.leaf ⟨3888,2554,-1223,6076,874⟩)) (.branch (.leaf ⟨3892,2560,-1223,6067,871⟩) (.leaf ⟨3894,2609,-1196,5999,812⟩) (.leaf ⟨3890,2603,-1196,6009,816⟩) (.leaf ⟨3892,2651,-1170,5938,753⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023313 : BoxCovered ⟨⟨-3616,-3584⟩,⟨1488,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3899,2570,-1224,6050,866⟩) (.leaf ⟨3901,2622,-1196,5979,803⟩) (.leaf ⟨3898,2616,-1196,5988,807⟩) (.leaf ⟨3899,2665,-1169,5916,742⟩)) (.branch (.leaf ⟨3903,2672,-1168,5904,735⟩) (.leaf ⟨3905,2721,-1141,5823,660⟩) (.leaf ⟨3901,2713,-1142,5837,669⟩) (.leaf ⟨3903,2760,-1115,5752,589⟩)) (.branch (.leaf ⟨3896,2658,-1170,5926,747⟩) (.leaf ⟨3898,2705,-1143,5848,675⟩) (.leaf ⟨3894,2697,-1144,5862,683⟩) (.leaf ⟨3895,3160,-949,5782,610⟩)) (.branch (.leaf ⟨3899,2751,-1117,5767,600⟩) (.leaf ⟨3901,2796,-1090,5679,516⟩) (.leaf ⟨3897,2786,-1092,5695,528⟩) (.leaf ⟨3898,3192,-919,5605,442⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023320 : BoxCovered ⟨⟨-3712,-3680⟩,⟨1504,1520⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3854,-638,-2573,6471,1166⟩) (.leaf ⟨3858,-641,-2591,6436,1145⟩) (.leaf ⟨3854,-629,-2574,6436,1137⟩) (.leaf ⟨3859,-631,-2593,6397,1112⟩)) (.branch (.leaf ⟨3863,-643,-2610,6396,1119⟩) (.leaf ⟨3867,-646,-2629,6354,1090⟩) (.leaf ⟨3863,-634,-2612,6356,1084⟩) (.leaf ⟨3868,-636,-2631,6309,1050⟩)) (.branch (.leaf ⟨3855,-620,-2575,6397,1104⟩) (.leaf ⟨3859,-622,-2594,6357,1077⟩) (.leaf ⟨3855,-610,-2576,6358,1070⟩) (.leaf ⟨3860,-613,-2595,6313,1039⟩)) (.branch (.leaf ⟨3864,-624,-2613,6311,1045⟩) (.leaf ⟨3868,-627,-2632,6263,1009⟩) (.leaf ⟨3864,-615,-2614,6266,1004⟩) (.leaf ⟨3868,2435,-1269,6215,965⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023321 : BoxCovered ⟨⟨-3680,-3648⟩,⟨1504,1520⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3872,-649,-2649,6306,1054⟩) (.leaf ⟨3876,-651,-2668,6255,1016⟩) (.leaf ⟨3872,-639,-2650,6260,1012⟩) (.leaf ⟨3876,2444,-1273,6206,970⟩)) (.branch (.leaf ⟨3880,-654,-2688,6200,972⟩) (.leaf ⟨3882,2499,-1248,6145,927⟩) (.leaf ⟨3878,2494,-1247,6151,927⟩) (.leaf ⟨3880,2542,-1222,6093,878⟩)) (.branch (.leaf ⟨3872,2439,-1271,6211,968⟩) (.leaf ⟨3874,2488,-1246,6158,926⟩) (.leaf ⟨3871,2482,-1244,6161,922⟩) (.leaf ⟨3873,2529,-1220,6105,877⟩)) (.branch (.leaf ⟨3877,2536,-1221,6098,877⟩) (.leaf ⟨3879,2582,-1196,6036,824⟩) (.leaf ⟨3875,2574,-1195,6044,826⟩) (.leaf ⟨3877,2619,-1171,5979,770⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023322 : BoxCovered ⟨⟨-3712,-3680⟩,⟨1520,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3856,-601,-2578,6314,1032⟩) (.leaf ⟨3860,-603,-2596,6269,999⟩) (.leaf ⟨3857,-592,-2579,6268,991⟩) (.leaf ⟨3861,-594,-2597,6219,954⟩)) (.branch (.leaf ⟨3865,-605,-2615,6217,959⟩) (.leaf ⟨3867,2476,-1243,6166,920⟩) (.leaf ⟨3863,2470,-1242,6170,917⟩) (.leaf ⟨3865,2515,-1218,6117,875⟩)) (.branch (.leaf ⟨3857,-582,-2580,6221,949⟩) (.leaf ⟨3859,2463,-1240,6174,913⟩) (.leaf ⟨3855,2456,-1238,6176,908⟩) (.leaf ⟨3857,2499,-1216,6126,869⟩)) (.branch (.leaf ⟨3861,2507,-1217,6122,873⟩) (.leaf ⟨3863,2550,-1194,6066,827⟩) (.leaf ⟨3859,2541,-1194,6071,826⟩) (.leaf ⟨3861,2582,-1171,6012,777⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023323 : BoxCovered ⟨⟨-3680,-3648⟩,⟨1520,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3869,2522,-1219,6112,876⟩) (.leaf ⟨3871,2566,-1195,6052,827⟩) (.leaf ⟨3867,2558,-1195,6059,828⟩) (.leaf ⟨3869,2601,-1171,5997,775⟩)) (.branch (.leaf ⟨3873,2610,-1171,5988,773⟩) (.leaf ⟨3874,3025,-995,5922,715⟩) (.leaf ⟨3870,3002,-1000,5932,719⟩) (.leaf ⟨3872,3018,-987,5860,655⟩)) (.branch (.leaf ⟨3865,2592,-1171,6005,776⟩) (.leaf ⟨3866,2978,-1006,5942,722⟩) (.leaf ⟨3862,2955,-1011,5951,725⟩) (.leaf ⟨3864,2972,-998,5882,664⟩)) (.branch (.leaf ⟨3868,2995,-992,5871,660⟩) (.leaf ⟨3870,2710,-1104,5796,592⟩) (.leaf ⟨3866,2988,-984,5808,598⟩) (.leaf ⟨3868,2735,-1083,5729,525⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023330 : BoxCovered ⟨⟨-3648,-3616⟩,⟨1504,1520⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3884,2548,-1222,6084,876⟩) (.leaf ⟨3886,2596,-1196,6020,820⟩) (.leaf ⟨3882,2589,-1196,6029,824⟩) (.leaf ⟨3884,2635,-1171,5961,764⟩)) (.branch (.leaf ⟨3888,2643,-1170,5950,759⟩) (.leaf ⟨3890,2689,-1145,5875,691⟩) (.leaf ⟨3886,2680,-1146,5887,698⟩) (.leaf ⟨3888,2723,-1121,5808,626⟩)) (.branch (.leaf ⟨3880,2627,-1171,5971,768⟩) (.leaf ⟨3882,2671,-1146,5899,704⟩) (.leaf ⟨3878,2662,-1147,5911,710⟩) (.leaf ⟨3880,2704,-1123,5835,642⟩)) (.branch (.leaf ⟨3884,2714,-1122,5822,634⟩) (.leaf ⟨3885,3105,-954,5742,560⟩) (.leaf ⟨3882,2744,-1099,5754,567⟩) (.leaf ⟨3883,3098,-946,5671,489⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023331 : BoxCovered ⟨⟨-3616,-3584⟩,⟨1504,1520⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3892,2733,-1119,5794,617⟩) (.leaf ⟨3893,3152,-941,5711,539⟩) (.leaf ⟨3889,3129,-948,5727,550⟩) (.leaf ⟨3891,2806,-1071,5638,465⟩)) (.branch (.leaf ⟨3895,2817,-1069,5620,453⟩) (.leaf ⟨3896,3185,-911,5527,363⟩) (.leaf ⟨3892,3161,-918,5546,377⟩) (.leaf ⟨3894,3177,-903,5446,280⟩)) (.branch (.leaf ⟨3887,3122,-940,5655,478⟩) (.leaf ⟨3889,2834,-1050,5561,388⟩) (.leaf ⟨3885,3114,-931,5580,402⟩) (.leaf ⟨3886,3130,-917,5486,311⟩)) (.branch (.leaf ⟨3890,3154,-910,5466,296⟩) (.leaf ⟨3892,3170,-895,5362,194⟩) (.leaf ⟨3888,3146,-902,5383,211⟩) (.leaf ⟨3889,3162,-887,5279,108⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023332 : BoxCovered ⟨⟨-3648,-3616⟩,⟨1520,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3876,2693,-1124,5848,649⟩) (.leaf ⟨3878,2733,-1101,5769,576⟩) (.leaf ⟨3874,2722,-1102,5782,584⟩) (.leaf ⟨3875,3051,-958,5702,510⟩)) (.branch (.leaf ⟨3879,3075,-952,5687,500⟩) (.leaf ⟨3881,3091,-938,5597,415⟩) (.leaf ⟨3877,3067,-944,5614,427⟩) (.leaf ⟨3879,3084,-930,5521,338⟩)) (.branch (.leaf ⟨3872,2748,-1081,5714,517⟩) (.leaf ⟨3873,3044,-950,5631,439⟩) (.leaf ⟨3869,3021,-956,5647,449⟩) (.leaf ⟨3871,3037,-942,5557,364⟩)) (.branch (.leaf ⟨3875,3060,-936,5539,351⟩) (.leaf ⟨3876,3076,-922,5445,260⟩) (.leaf ⟨3873,3053,-928,5461,272⟩) (.leaf ⟨3874,3069,-914,5364,177⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023333 : BoxCovered ⟨⟨-3616,-3584⟩,⟨1520,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3883,2845,-1032,5502,323⟩) (.leaf ⟨3884,3123,-909,5404,228⟩) (.leaf ⟨3880,3100,-915,5425,245⟩) (.leaf ⟨3882,3116,-901,5321,142⟩)) (.branch (.leaf ⟨3886,3139,-894,5298,124⟩) (.leaf ⟨3887,3155,-879,5190,17⟩) (.leaf ⟨3884,3132,-886,5211,34⟩) (.leaf ⟨3885,3147,-871,5100,-78⟩)) (.branch (.leaf ⟨3878,3092,-907,5342,160⟩) (.leaf ⟨3880,3108,-893,5234,53⟩) (.leaf ⟨3876,3085,-899,5257,72⟩) (.leaf ⟨3877,3101,-885,5149,-35⟩)) (.branch (.leaf ⟨3881,3124,-878,5125,-56⟩) (.leaf ⟨3883,3140,-863,5007,-175⟩) (.leaf ⟨3879,3117,-870,5033,-152⟩) (.leaf ⟨3881,3132,-856,4912,-275⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030230 : BoxCovered ⟨⟨-3520,-3488⟩,⟨1376,1392⟩⟩ :=
  ⟨(.branch (.leaf ⟨3958,-1056,-3011,6714,1537⟩) (.branch (.leaf ⟨3949,-1070,-3043,6692,1530⟩) (.leaf ⟨3953,-1075,-3066,6652,1501⟩) (.leaf ⟨3949,-1058,-3046,6652,1496⟩) (.leaf ⟨3954,-1064,-3068,6609,1463⟩)) (.branch (.leaf ⟨3941,-1037,-3004,6690,1517⟩) (.leaf ⟨3945,-1042,-3026,6652,1491⟩) (.leaf ⟨3942,-1025,-3007,6651,1484⟩) (.leaf ⟨3946,-1031,-3029,6610,1454⟩)) (.branch (.leaf ⟨3950,-1047,-3048,6609,1458⟩) (.leaf ⟨3954,-1053,-3071,6564,1423⟩) (.leaf ⟨3951,-1036,-3051,6564,1418⟩) (.leaf ⟨3955,-1041,-3074,6515,1378⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030231 : BoxCovered ⟨⟨-3488,-3456⟩,⟨1376,1392⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3957,-1081,-3088,6609,1468⟩) (.leaf ⟨3962,-1086,-3111,6560,1428⟩) (.leaf ⟨3958,-1069,-3091,6562,1426⟩) (.leaf ⟨3962,-1075,-3114,6510,1383⟩)) (.branch (.leaf ⟨3966,-1092,-3134,6507,1385⟩) (.leaf ⟨3971,-1098,-3157,6449,1334⟩) (.leaf ⟨3967,-1080,-3137,6453,1334⟩) (.leaf ⟨3971,-1086,-3160,6392,1280⟩)) (.branch (.leaf ⟨3959,-1058,-3094,6512,1380⟩) (.leaf ⟨3963,-1063,-3117,6457,1334⟩) (.leaf ⟨3959,-1047,-3096,6461,1333⟩) (.leaf ⟨3964,-1052,-3119,6401,1281⟩)) (.branch (.leaf ⟨3968,-1069,-3140,6396,1280⟩) (.leaf ⟨3972,-1074,-3163,6331,1221⟩) (.leaf ⟨3968,-1057,-3142,6337,1224⟩) (.leaf ⟨3972,2170,-1453,6268,1161⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030232 : BoxCovered ⟨⟨-3520,-3488⟩,⟨1392,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3942,-1014,-3009,6611,1449⟩) (.leaf ⟨3947,-1020,-3031,6566,1415⟩) (.leaf ⟨3943,-1003,-3012,6567,1411⟩) (.leaf ⟨3947,-1008,-3034,6520,1374⟩)) (.branch (.leaf ⟨3951,-1025,-3054,6518,1376⟩) (.leaf ⟨3956,-1030,-3076,6464,1331⟩) (.leaf ⟨3952,-1013,-3056,6467,1330⟩) (.leaf ⟨3956,-1019,-3079,6411,1282⟩)) (.branch (.leaf ⟨3944,-992,-3014,6521,1369⟩) (.leaf ⟨3948,-997,-3036,6470,1328⟩) (.leaf ⟨3944,-981,-3017,6474,1327⟩) (.leaf ⟨3949,-986,-3039,6418,1280⟩)) (.branch (.leaf ⟨3953,-1002,-3059,6414,1280⟩) (.leaf ⟨3957,-1007,-3081,6353,1228⟩) (.leaf ⟨3953,-991,-3061,6359,1229⟩) (.leaf ⟨3958,-996,-3084,6293,1170⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030233 : BoxCovered ⟨⟨-3488,-3456⟩,⟨1392,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3960,-1035,-3099,6406,1282⟩) (.leaf ⟨3964,-1040,-3122,6343,1226⟩) (.leaf ⟨3961,-1024,-3102,6348,1226⟩) (.leaf ⟨3965,-1029,-3124,6281,1166⟩)) (.branch (.leaf ⟨3969,-1046,-3145,6274,1163⟩) (.leaf ⟨3971,2254,-1411,6204,1098⟩) (.leaf ⟨3968,2256,-1411,6210,1102⟩) (.leaf ⟨3970,2335,-1370,6136,1033⟩)) (.branch (.leaf ⟨3961,-1012,-3104,6288,1169⟩) (.leaf ⟨3965,2259,-1410,6217,1105⟩) (.leaf ⟨3962,-1001,-3107,6223,1107⟩) (.leaf ⟨3964,2338,-1370,6152,1041⟩)) (.branch (.leaf ⟨3967,2337,-1370,6144,1037⟩) (.leaf ⟨3969,2413,-1329,6066,963⟩) (.leaf ⟨3966,2414,-1330,6075,969⟩) (.leaf ⟨3968,2489,-1290,5993,890⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030300 : BoxCovered ⟨⟨-3456,-3424⟩,⟨1344,1360⟩⟩ :=
  ⟨(.branch (.leaf ⟨3987,-1194,-3170,6725,1588⟩) (.leaf ⟨3996,-1207,-3217,6632,1514⟩) (.leaf ⟨3989,-1171,-3176,6634,1507⟩) (.branch (.leaf ⟨3980,-1186,-3210,6600,1486⟩) (.leaf ⟨3984,-1192,-3234,6546,1439⟩) (.leaf ⟨3980,-1174,-3213,6549,1439⟩) (.leaf ⟨3985,-1180,-3237,6490,1386⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030301 : BoxCovered ⟨⟨-3424,-3392⟩,⟨1344,1360⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3987,-1223,-3251,6597,1490⟩) (.leaf ⟨3991,-1229,-3275,6540,1440⟩) (.leaf ⟨3988,-1211,-3254,6543,1439⟩) (.leaf ⟨3992,-1217,-3279,6482,1385⟩)) (.branch (.leaf ⟨3995,1777,-1632,6479,1385⟩) (.leaf ⟨3997,1868,-1587,6415,1326⟩) (.leaf ⟨3994,1872,-1587,6420,1328⟩) (.leaf ⟨3997,1962,-1541,6350,1264⟩)) (.branch (.leaf ⟨3988,-1199,-3258,6487,1387⟩) (.leaf ⟨3991,1877,-1587,6424,1330⟩) (.leaf ⟨3989,-1187,-3261,6427,1329⟩) (.leaf ⟨3991,1970,-1542,6361,1269⟩)) (.branch (.leaf ⟨3994,1966,-1542,6356,1267⟩) (.leaf ⟨3996,2054,-1496,6284,1199⟩) (.leaf ⟨3993,2058,-1497,6291,1203⟩) (.leaf ⟨3996,2145,-1451,6213,1129⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030302 : BoxCovered ⟨⟨-3456,-3424⟩,⟨1360,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3972,-1150,-3169,6604,1482⟩) (.leaf ⟨3977,-1156,-3192,6551,1437⟩) (.leaf ⟨3973,-1138,-3172,6554,1435⟩) (.leaf ⟨3977,-1144,-3195,6498,1387⟩)) (.branch (.leaf ⟨3981,-1162,-3216,6494,1387⟩) (.leaf ⟨3985,-1168,-3240,6432,1332⟩) (.leaf ⟨3982,-1150,-3219,6436,1332⟩) (.leaf ⟨3985,1978,-1541,6371,1274⟩)) (.branch (.leaf ⟨3974,-1127,-3175,6500,1386⟩) (.leaf ⟨3978,-1133,-3198,6441,1334⟩) (.leaf ⟨3974,-1115,-3178,6446,1335⟩) (.leaf ⟨3979,-1121,-3201,6381,1276⟩)) (.branch (.leaf ⟨3982,-1138,-3222,6376,1275⟩) (.leaf ⟨3985,2069,-1497,6308,1212⟩) (.leaf ⟨3982,2073,-1497,6313,1214⟩) (.leaf ⟨3984,2157,-1453,6242,1148⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030303 : BoxCovered ⟨⟨-3424,-3392⟩,⟨1360,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3988,1974,-1542,6367,1272⟩) (.leaf ⟨3990,2061,-1497,6297,1207⟩) (.leaf ⟨3988,2065,-1497,6302,1209⟩) (.leaf ⟨3990,2151,-1453,6228,1140⟩)) (.branch (.leaf ⟨3993,2148,-1452,6221,1134⟩) (.leaf ⟨3995,2234,-1407,6140,1057⟩) (.leaf ⟨3992,2236,-1408,6149,1064⟩) (.leaf ⟨3994,2320,-1363,6065,982⟩)) (.branch (.leaf ⟨3987,2154,-1453,6235,1144⟩) (.leaf ⟨3989,2239,-1409,6158,1070⟩) (.leaf ⟨3986,2241,-1410,6166,1076⟩) (.leaf ⟨3988,2324,-1366,6084,997⟩)) (.branch (.leaf ⟨3991,2322,-1364,6075,990⟩) (.leaf ⟨3993,2405,-1320,5986,903⟩) (.leaf ⟨3990,2406,-1322,5997,912⟩) (.leaf ⟨3992,2486,-1278,5904,820⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030310 : BoxCovered ⟨⟨-3392,-3360⟩,⟨1344,1360⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4000,1958,-1540,6344,1260⟩) (.leaf ⟨4002,2048,-1494,6270,1189⟩) (.leaf ⟨3999,2051,-1495,6277,1194⟩) (.leaf ⟨4001,2139,-1449,6198,1118⟩)) (.branch (.leaf ⟨4004,2137,-1447,6190,1111⟩) (.leaf ⟨4006,2225,-1400,6104,1027⟩) (.leaf ⟨4003,2227,-1402,6114,1036⟩) (.leaf ⟨4005,2313,-1355,6024,947⟩)) (.branch (.leaf ⟨3998,2142,-1450,6207,1125⟩) (.leaf ⟨4000,2229,-1404,6124,1044⟩) (.leaf ⟨3998,2232,-1405,6131,1050⟩) (.leaf ⟨4000,2317,-1359,6044,964⟩)) (.branch (.leaf ⟨4002,2315,-1357,6035,957⟩) (.leaf ⟨4004,2400,-1311,5941,863⟩) (.leaf ⟨4001,2401,-1313,5953,874⟩) (.leaf ⟨4003,2484,-1267,5854,776⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030311 : BoxCovered ⟨⟨-3360,-3328⟩,⟨1344,1360⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4008,2312,-1352,6013,937⟩) (.leaf ⟨4010,2397,-1305,5915,839⟩) (.leaf ⟨4007,2399,-1308,5928,852⟩) (.leaf ⟨4009,2482,-1261,5827,749⟩)) (.branch (.leaf ⟨4012,2482,-1258,5812,735⟩) (.leaf ⟨4013,2565,-1211,5706,628⟩) (.leaf ⟨4011,2565,-1215,5719,641⟩) (.leaf ⟨4012,2645,-1168,5609,528⟩)) (.branch (.leaf ⟨4006,2483,-1264,5841,763⟩) (.leaf ⟨4008,2565,-1218,5735,656⟩) (.leaf ⟨4005,2565,-1222,5750,670⟩) (.leaf ⟨4007,2645,-1176,5639,559⟩)) (.branch (.leaf ⟨4009,2645,-1172,5625,545⟩) (.leaf ⟨4011,2723,-1127,5508,426⟩) (.leaf ⟨4008,2722,-1131,5526,443⟩) (.leaf ⟨4010,2798,-1087,5405,320⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030312 : BoxCovered ⟨⟨-3392,-3360⟩,⟨1360,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3997,2319,-1361,6055,973⟩) (.leaf ⟨3999,2402,-1316,5963,883⟩) (.leaf ⟨3996,2403,-1318,5975,893⟩) (.leaf ⟨3998,2485,-1273,5879,798⟩)) (.branch (.leaf ⟨4000,2484,-1270,5868,788⟩) (.leaf ⟨4002,2565,-1225,5765,685⟩) (.leaf ⟨3999,2565,-1228,5779,698⟩) (.leaf ⟨4001,2644,-1183,5672,590⟩)) (.branch (.leaf ⟨3995,2486,-1275,5891,809⟩) (.leaf ⟨3997,2565,-1231,5791,709⟩) (.leaf ⟨3994,2565,-1234,5805,721⟩) (.leaf ⟨3995,2642,-1190,5702,619⟩)) (.branch (.leaf ⟨3998,2643,-1187,5687,605⟩) (.leaf ⟨4000,2719,-1143,5575,492⟩) (.leaf ⟨3997,2718,-1147,5592,508⟩) (.leaf ⟨3998,2791,-1104,5479,393⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030313 : BoxCovered ⟨⟨-3360,-3328⟩,⟨1360,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4004,2644,-1180,5656,575⟩) (.leaf ⟨4005,2721,-1135,5544,461⟩) (.leaf ⟨4003,2720,-1139,5558,475⟩) (.leaf ⟨4004,2795,-1096,5442,357⟩)) (.branch (.leaf ⟨4007,2797,-1091,5424,339⟩) (.leaf ⟨4008,2870,-1047,5301,213⟩) (.leaf ⟨4005,2868,-1052,5321,233⟩) (.leaf ⟨4007,2939,-1010,5192,101⟩)) (.branch (.leaf ⟨4001,2793,-1100,5461,375⟩) (.leaf ⟨4003,2865,-1057,5338,250⟩) (.leaf ⟨4000,2863,-1062,5357,269⟩) (.leaf ⟨4001,2932,-1020,5233,143⟩)) (.leaf ⟨4016,3002,-976,17,-5018⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030320 : BoxCovered ⟨⟨-3456,-3424⟩,⟨1376,1392⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3975,-1103,-3181,6386,1278⟩) (.leaf ⟨3979,-1109,-3204,6319,1217⟩) (.leaf ⟨3976,-1091,-3183,6324,1218⟩) (.leaf ⟨3978,2164,-1453,6256,1155⟩)) (.branch (.leaf ⟨3981,2161,-1454,6249,1152⟩) (.leaf ⟨3983,2244,-1410,6174,1081⟩) (.leaf ⟨3980,2246,-1411,6182,1086⟩) (.leaf ⟨3982,2328,-1368,6103,1011⟩)) (.branch (.leaf ⟨3975,2167,-1453,6262,1158⟩) (.leaf ⟨3977,2249,-1411,6189,1091⟩) (.leaf ⟨3974,2251,-1411,6197,1095⟩) (.leaf ⟨3976,2331,-1369,6120,1023⟩)) (.branch (.leaf ⟨3979,2330,-1368,6112,1017⟩) (.leaf ⟨3981,2409,-1326,6028,937⟩) (.leaf ⟨3978,2410,-1327,6038,944⟩) (.leaf ⟨3980,2488,-1285,5950,859⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030321 : BoxCovered ⟨⟨-3424,-3392⟩,⟨1376,1392⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3985,2326,-1367,6094,1004⟩) (.leaf ⟨3987,2407,-1323,6008,921⟩) (.leaf ⟨3984,2408,-1325,6018,929⟩) (.leaf ⟨3986,2487,-1282,5928,840⟩)) (.branch (.leaf ⟨3989,2487,-1280,5916,830⟩) (.leaf ⟨3991,2565,-1236,5818,734⟩) (.leaf ⟨3988,2565,-1239,5831,745⟩) (.leaf ⟨3989,2640,-1196,5732,646⟩)) (.branch (.leaf ⟨3983,2487,-1283,5939,850⟩) (.leaf ⟨3985,2564,-1241,5844,756⟩) (.leaf ⟨3982,2564,-1243,5857,767⟩) (.leaf ⟨3984,2638,-1202,5758,669⟩)) (.branch (.leaf ⟨3987,2640,-1199,5744,656⟩) (.leaf ⟨3988,2713,-1157,5640,553⟩) (.leaf ⟨3985,2711,-1160,5656,567⟩) (.leaf ⟨3987,2782,-1119,5545,455⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030322 : BoxCovered ⟨⟨-3456,-3424⟩,⟨1392,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3973,2333,-1369,6128,1028⟩) (.leaf ⟨3975,2411,-1328,6048,951⟩) (.leaf ⟨3972,2412,-1329,6057,957⟩) (.leaf ⟨3974,2488,-1288,5972,876⟩)) (.branch (.leaf ⟨3977,2488,-1287,5961,867⟩) (.leaf ⟨3979,2564,-1245,5869,777⟩) (.leaf ⟨3976,2563,-1247,5881,787⟩) (.leaf ⟨3977,2636,-1206,5787,695⟩)) (.branch (.leaf ⟨3971,2489,-1289,5982,883⟩) (.leaf ⟨3973,2562,-1249,5893,797⟩) (.leaf ⟨3970,2562,-1250,5905,805⟩) (.leaf ⟨3971,2633,-1211,5814,716⟩)) (.branch (.leaf ⟨3974,2635,-1209,5801,706⟩) (.leaf ⟨3976,2705,-1169,5700,606⟩) (.leaf ⟨3973,2703,-1171,5714,618⟩) (.leaf ⟨3975,2771,-1132,5610,514⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030323 : BoxCovered ⟨⟨-3424,-3392⟩,⟨1392,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3981,2637,-1204,5772,681⟩) (.leaf ⟨3982,2709,-1163,5671,580⟩) (.leaf ⟨3979,2707,-1166,5686,593⟩) (.leaf ⟨3981,2777,-1126,5578,486⟩)) (.branch (.leaf ⟨3984,2780,-1123,5562,471⟩) (.leaf ⟨3985,2848,-1083,5450,358⟩) (.leaf ⟨3982,2845,-1086,5467,374⟩) (.leaf ⟨3984,2911,-1047,5349,254⟩)) (.branch (.leaf ⟨3978,2774,-1129,5594,500⟩) (.leaf ⟨3979,2841,-1090,5485,390⟩) (.leaf ⟨3976,2838,-1094,5502,406⟩) (.leaf ⟨3978,2902,-1056,5386,289⟩)) (.branch (.leaf ⟨3981,2906,-1052,5367,272⟩) (.leaf ⟨3982,2969,-1014,5248,150⟩) (.leaf ⟨3979,2964,-1018,5267,169⟩) (.leaf ⟨3980,3025,-981,5144,43⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032000 : BoxCovered ⟨⟨-3584,-3552⟩,⟨1408,1424⟩⟩ :=
  ⟨(.branch (.leaf ⟨3928,-930,-2858,6699,1472⟩) (.branch (.leaf ⟨3919,-942,-2889,6681,1472⟩) (.leaf ⟨3923,-946,-2910,6648,1451⟩) (.leaf ⟨3919,-931,-2891,6647,1444⟩) (.leaf ⟨3924,-936,-2912,6610,1419⟩)) (.branch (.leaf ⟨3911,-912,-2851,6679,1456⟩) (.leaf ⟨3915,-916,-2872,6647,1437⟩) (.leaf ⟨3912,-901,-2854,6645,1429⟩) (.leaf ⟨3916,-906,-2875,6611,1407⟩)) (.branch (.leaf ⟨3920,-921,-2893,6611,1413⟩) (.leaf ⟨3924,-925,-2915,6572,1386⟩) (.leaf ⟨3921,-910,-2896,6572,1380⟩) (.leaf ⟨3925,-914,-2917,6530,1350⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032001 : BoxCovered ⟨⟨-3552,-3520⟩,⟨1408,1424⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3927,-951,-2932,6611,1426⟩) (.leaf ⟨3932,-956,-2953,6570,1396⟩) (.leaf ⟨3928,-940,-2934,6571,1392⟩) (.leaf ⟨3933,-945,-2956,6526,1358⟩)) (.branch (.leaf ⟨3936,-961,-2975,6525,1363⟩) (.leaf ⟨3941,-965,-2997,6476,1323⟩) (.leaf ⟨3937,-950,-2977,6479,1321⟩) (.leaf ⟨3941,-954,-2999,6426,1278⟩)) (.branch (.leaf ⟨3929,-930,-2936,6528,1354⟩) (.leaf ⟨3933,-934,-2958,6481,1318⟩) (.leaf ⟨3929,-919,-2938,6484,1315⟩) (.leaf ⟨3934,-923,-2960,6433,1274⟩)) (.branch (.leaf ⟨3938,-939,-2980,6429,1275⟩) (.leaf ⟨3942,-943,-3002,6373,1229⟩) (.leaf ⟨3938,-928,-2982,6378,1228⟩) (.leaf ⟨3943,-932,-3004,6317,1176⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032002 : BoxCovered ⟨⟨-3584,-3552⟩,⟨1424,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3912,-891,-2856,6611,1400⟩) (.leaf ⟨3917,-895,-2877,6572,1374⟩) (.leaf ⟨3913,-880,-2858,6573,1369⟩) (.leaf ⟨3917,-884,-2879,6533,1341⟩)) (.branch (.leaf ⟨3921,-899,-2898,6531,1345⟩) (.leaf ⟨3926,-904,-2919,6485,1310⟩) (.leaf ⟨3922,-889,-2900,6488,1307⟩) (.leaf ⟨3926,-893,-2921,6440,1269⟩)) (.branch (.leaf ⟨3914,-870,-2860,6533,1335⟩) (.leaf ⟨3918,-874,-2881,6490,1303⟩) (.leaf ⟨3914,-859,-2862,6492,1299⟩) (.leaf ⟨3919,-863,-2883,6445,1263⟩)) (.branch (.leaf ⟨3922,-878,-2902,6443,1267⟩) (.leaf ⟨3927,-882,-2923,6390,1224⟩) (.leaf ⟨3923,-867,-2904,6394,1223⟩) (.leaf ⟨3928,-872,-2926,6338,1176⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032003 : BoxCovered ⟨⟨-3552,-3520⟩,⟨1424,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3930,-908,-2941,6436,1272⟩) (.leaf ⟨3934,-912,-2962,6383,1228⟩) (.leaf ⟨3931,-897,-2943,6386,1225⟩) (.leaf ⟨3935,-902,-2965,6328,1177⟩)) (.branch (.leaf ⟨3939,-917,-2984,6323,1177⟩) (.leaf ⟨3943,-921,-3006,6259,1121⟩) (.leaf ⟨3940,-906,-2986,6264,1121⟩) (.leaf ⟨3944,-910,-3008,6197,1061⟩)) (.branch (.leaf ⟨3931,-886,-2945,6334,1177⟩) (.leaf ⟨3936,-891,-2967,6271,1123⟩) (.leaf ⟨3932,-876,-2947,6278,1124⟩) (.leaf ⟨3936,-880,-2969,6213,1067⟩)) (.branch (.leaf ⟨3940,-895,-2988,6205,1064⟩) (.leaf ⟨3943,2419,-1329,6135,1001⟩) (.leaf ⟨3940,2419,-1328,6142,1004⟩) (.leaf ⟨3942,2486,-1292,6070,938⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032010 : BoxCovered ⟨⟨-3520,-3488⟩,⟨1408,1424⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3945,-970,-3019,6422,1279⟩) (.leaf ⟨3949,-975,-3041,6364,1230⟩) (.leaf ⟨3946,-959,-3021,6368,1228⟩) (.leaf ⟨3950,-964,-3044,6306,1175⟩)) (.branch (.leaf ⟨3954,-980,-3064,6300,1173⟩) (.leaf ⟨3958,-985,-3086,6231,1111⟩) (.leaf ⟨3954,-968,-3066,6239,1114⟩) (.leaf ⟨3957,2342,-1369,6168,1050⟩)) (.branch (.leaf ⟨3946,-948,-3024,6312,1176⟩) (.leaf ⟨3951,-953,-3046,6245,1116⟩) (.leaf ⟨3947,-937,-3026,6252,1119⟩) (.leaf ⟨3951,-941,-3048,6182,1055⟩)) (.branch (.leaf ⟨3954,2343,-1368,6175,1053⟩) (.leaf ⟨3956,2417,-1330,6102,985⟩) (.leaf ⟨3953,2417,-1330,6110,990⟩) (.leaf ⟨3955,2488,-1292,6033,918⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032011 : BoxCovered ⟨⟨-3488,-3456⟩,⟨1408,1424⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3960,2340,-1369,6161,1047⟩) (.leaf ⟨3963,2415,-1330,6084,974⟩) (.leaf ⟨3959,2416,-1330,6094,981⟩) (.leaf ⟨3961,2489,-1291,6014,906⟩)) (.branch (.leaf ⟨3965,2489,-1291,6003,897⟩) (.leaf ⟨3966,2561,-1251,5918,816⟩) (.leaf ⟨3963,2560,-1253,5929,824⟩) (.leaf ⟨3965,2630,-1214,5839,736⟩)) (.branch (.leaf ⟨3958,2489,-1292,6024,912⟩) (.leaf ⟨3960,2559,-1254,5940,832⟩) (.leaf ⟨3957,2558,-1255,5951,839⟩) (.leaf ⟨3959,2627,-1217,5863,754⟩)) (.branch (.leaf ⟨3962,2628,-1216,5851,746⟩) (.leaf ⟨3964,2696,-1178,5756,653⟩) (.leaf ⟨3960,2693,-1180,5771,666⟩) (.leaf ⟨3962,2758,-1143,5672,568⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032012 : BoxCovered ⟨⟨-3520,-3488⟩,⟨1424,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3948,-926,-3028,6189,1057⟩) (.leaf ⟨3950,2418,-1330,6118,993⟩) (.leaf ⟨3946,2418,-1329,6128,998⟩) (.leaf ⟨3948,2488,-1293,6053,930⟩)) (.branch (.leaf ⟨3952,2488,-1293,6042,923⟩) (.leaf ⟨3954,2557,-1255,5961,846⟩) (.leaf ⟨3950,2556,-1256,5973,855⟩) (.leaf ⟨3952,2622,-1220,5888,773⟩)) (.branch (.leaf ⟨3945,2487,-1293,6062,934⟩) (.leaf ⟨3947,2554,-1257,5983,861⟩) (.leaf ⟨3944,2553,-1257,5993,867⟩) (.leaf ⟨3945,2618,-1222,5912,791⟩)) (.branch (.leaf ⟨3949,2620,-1221,5899,781⟩) (.leaf ⟨3951,2684,-1185,5810,695⟩) (.leaf ⟨3947,2681,-1187,5824,706⟩) (.leaf ⟨3949,2743,-1152,5731,615⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032013 : BoxCovered ⟨⟨-3488,-3456⟩,⟨1424,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3955,2625,-1219,5877,765⟩) (.leaf ⟨3957,2690,-1182,5784,676⟩) (.leaf ⟨3954,2687,-1184,5797,686⟩) (.leaf ⟨3955,2751,-1148,5703,594⟩)) (.branch (.leaf ⟨3959,2755,-1145,5687,580⟩) (.leaf ⟨3960,2817,-1109,5586,480⟩) (.leaf ⟨3957,2813,-1112,5601,493⟩) (.leaf ⟨3959,2872,-1077,5494,386⟩)) (.branch (.leaf ⟨3952,2747,-1150,5717,605⟩) (.leaf ⟨3954,2808,-1115,5616,506⟩) (.leaf ⟨3951,2803,-1117,5631,518⟩) (.leaf ⟨3952,2861,-1083,5529,417⟩)) (.branch (.leaf ⟨3955,2867,-1080,5513,403⟩) (.leaf ⟨3957,2924,-1046,5401,291⟩) (.leaf ⟨3954,2918,-1050,5419,306⟩) (.leaf ⟨3955,2972,-1017,5306,193⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032020 : BoxCovered ⟨⟨-3584,-3552⟩,⟨1440,1456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3915,-849,-2864,6448,1260⟩) (.leaf ⟨3919,-853,-2885,6399,1221⟩) (.leaf ⟨3915,-838,-2866,6402,1219⟩) (.leaf ⟨3920,-842,-2887,6348,1174⟩)) (.branch (.leaf ⟨3924,-857,-2906,6343,1175⟩) (.leaf ⟨3928,-861,-2928,6284,1125⟩) (.leaf ⟨3924,-846,-2908,6290,1126⟩) (.leaf ⟨3929,-850,-2930,6226,1070⟩)) (.branch (.leaf ⟨3916,-828,-2868,6353,1173⟩) (.leaf ⟨3921,-832,-2889,6295,1125⟩) (.leaf ⟨3917,-817,-2870,6301,1125⟩) (.leaf ⟨3921,-821,-2891,6240,1074⟩)) (.branch (.leaf ⟨3925,-835,-2910,6233,1072⟩) (.leaf ⟨3929,2419,-1325,6166,1013⟩) (.leaf ⟨3926,-825,-2912,6173,1015⟩) (.leaf ⟨3928,2482,-1291,6106,955⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032021 : BoxCovered ⟨⟨-3552,-3520⟩,⟨1440,1456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3933,-865,-2949,6218,1068⟩) (.leaf ⟨3936,2419,-1327,6151,1008⟩) (.leaf ⟨3933,-854,-2951,6158,1010⟩) (.leaf ⟨3935,2485,-1292,6088,948⟩)) (.branch (.leaf ⟨3938,2486,-1292,6080,944⟩) (.leaf ⟨3940,2551,-1257,6004,874⟩) (.leaf ⟨3937,2549,-1257,6014,879⟩) (.leaf ⟨3939,2612,-1223,5934,804⟩)) (.branch (.leaf ⟨3931,2484,-1291,6098,953⟩) (.leaf ⟨3933,2547,-1258,6025,886⟩) (.leaf ⟨3930,2545,-1257,6034,890⟩) (.leaf ⟨3932,2606,-1224,5956,818⟩)) (.branch (.leaf ⟨3935,2610,-1224,5946,813⟩) (.leaf ⟨3937,2670,-1190,5862,733⟩) (.leaf ⟨3934,2666,-1191,5874,741⟩) (.leaf ⟨3935,2725,-1159,5788,659⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032022 : BoxCovered ⟨⟨-3584,-3552⟩,⟨1456,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3918,-807,-2872,6245,1073⟩) (.leaf ⟨3922,-810,-2893,6181,1017⟩) (.leaf ⟨3918,-796,-2873,6189,1020⟩) (.leaf ⟨3921,2479,-1289,6122,962⟩)) (.branch (.leaf ⟨3924,2481,-1290,6115,960⟩) (.leaf ⟨3926,2543,-1257,6044,896⟩) (.leaf ⟨3923,2540,-1257,6053,899⟩) (.leaf ⟨3925,2600,-1225,5978,831⟩)) (.branch (.leaf ⟨3917,2478,-1288,6131,965⟩) (.leaf ⟨3919,2538,-1257,6063,904⟩) (.leaf ⟨3916,2535,-1256,6071,907⟩) (.leaf ⟨3918,2592,-1225,5999,842⟩)) (.branch (.leaf ⟨3921,2596,-1225,5990,838⟩) (.leaf ⟨3923,2653,-1194,5911,765⟩) (.leaf ⟨3920,2649,-1195,5922,771⟩) (.leaf ⟨3921,2703,-1164,5841,696⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032023 : BoxCovered ⟨⟨-3552,-3520⟩,⟨1456,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3928,2603,-1225,5968,826⟩) (.leaf ⟨3930,2662,-1192,5887,750⟩) (.leaf ⟨3927,2658,-1193,5898,757⟩) (.leaf ⟨3928,2714,-1162,5815,678⟩)) (.branch (.leaf ⟨3932,2720,-1160,5800,667⟩) (.leaf ⟨3934,2776,-1128,5708,579⟩) (.leaf ⟨3930,2769,-1130,5724,591⟩) (.leaf ⟨3932,2823,-1099,5628,498⟩)) (.branch (.leaf ⟨3925,2709,-1163,5827,686⟩) (.leaf ⟨3927,2763,-1132,5738,601⟩) (.leaf ⟨3923,2757,-1134,5753,612⟩) (.leaf ⟨3925,2809,-1104,5660,522⟩)) (.branch (.leaf ⟨3928,2816,-1102,5645,511⟩) (.leaf ⟨3930,2867,-1071,5545,413⟩) (.leaf ⟨3926,2859,-1074,5564,428⟩) (.leaf ⟨3928,2907,-1045,5459,326⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032030 : BoxCovered ⟨⟨-3520,-3488⟩,⟨1440,1456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3942,2615,-1223,5923,798⟩) (.leaf ⟨3944,2678,-1188,5836,715⟩) (.leaf ⟨3940,2674,-1189,5851,725⟩) (.leaf ⟨3942,2734,-1156,5760,638⟩)) (.branch (.leaf ⟨3946,2739,-1154,5744,626⟩) (.leaf ⟨3947,2798,-1120,5649,532⟩) (.leaf ⟨3944,2793,-1122,5663,544⟩) (.leaf ⟨3945,2849,-1089,5564,446⟩)) (.branch (.leaf ⟨3939,2729,-1157,5773,647⟩) (.leaf ⟨3940,2787,-1124,5680,558⟩) (.leaf ⟨3937,2781,-1126,5694,568⟩) (.leaf ⟨3939,2836,-1094,5595,471⟩)) (.branch (.leaf ⟨3942,2843,-1092,5580,459⟩) (.leaf ⟨3944,2897,-1060,5474,354⟩) (.leaf ⟨3940,2890,-1063,5493,370⟩) (.leaf ⟨3942,2941,-1032,5383,261⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032031 : BoxCovered ⟨⟨-3488,-3456⟩,⟨1440,1456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3949,2855,-1086,5545,430⟩) (.leaf ⟨3950,2911,-1053,5439,324⟩) (.leaf ⟨3947,2904,-1056,5457,339⟩) (.leaf ⟨3948,2957,-1024,5347,229⟩)) (.branch (.leaf ⟨3952,2965,-1020,5325,210⟩) (.leaf ⟨3953,3017,-988,5209,92⟩) (.leaf ⟨3950,3009,-993,5229,110⟩) (.leaf ⟨3951,3058,-961,5108,-12⟩)) (.branch (.leaf ⟨3945,2950,-1028,5365,245⟩) (.leaf ⟨3946,3518,-794,5251,131⟩) (.leaf ⟨3943,2991,-1001,5271,148⟩) (.leaf ⟨3944,3510,-787,5153,29⟩)) (.branch (.leaf ⟨3948,3049,-966,5129,7⟩) (.leaf ⟨3949,3096,-936,5006,-118⟩) (.leaf ⟨3945,3525,-769,5031,-95⟩) (.leaf ⟨3947,3130,-912,4901,-227⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032032 : BoxCovered ⟨⟨-3520,-3488⟩,⟨1456,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3935,2830,-1097,5613,486⟩) (.leaf ⟨3937,2882,-1066,5510,384⟩) (.leaf ⟨3933,2875,-1069,5529,400⟩) (.leaf ⟨3935,2925,-1038,5422,294⟩)) (.branch (.leaf ⟨3938,2933,-1035,5404,279⟩) (.leaf ⟨3939,3470,-813,5293,168⟩) (.leaf ⟨3936,2973,-1009,5312,184⟩) (.leaf ⟨3937,3462,-805,5197,69⟩)) (.branch (.leaf ⟨3931,2916,-1042,5442,311⟩) (.leaf ⟨3933,2964,-1012,5331,200⟩) (.leaf ⟨3929,2954,-1016,5352,219⟩) (.leaf ⟨3930,3414,-823,5240,107⟩)) (.branch (.leaf ⟨3934,3010,-984,5217,87⟩) (.leaf ⟨3935,3453,-798,5099,-33⟩) (.leaf ⟨3932,3043,-960,5120,-14⟩) (.leaf ⟨3933,3445,-790,4999,-137⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032033 : BoxCovered ⟨⟨-3488,-3456⟩,⟨1456,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3941,3030,-975,5174,48⟩) (.leaf ⟨3942,3501,-779,5053,-75⟩) (.leaf ⟨3939,3065,-950,5075,-55⟩) (.leaf ⟨3940,3492,-771,4950,-182⟩)) (.leaf ⟨3958,3156,-892,439,-4793⟩) (.leaf ⟨3951,3472,-769,481,-4763⟩) (.leaf ⟨3954,3208,-850,460,-4804⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032100 : BoxCovered ⟨⟨-3456,-3424⟩,⟨1408,1424⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3968,2632,-1212,5826,726⟩) (.leaf ⟨3970,2701,-1174,5728,630⟩) (.leaf ⟨3967,2698,-1176,5742,642⟩) (.leaf ⟨3968,2765,-1138,5643,543⟩)) (.branch (.leaf ⟨3971,2768,-1135,5628,530⟩) (.leaf ⟨3973,2834,-1097,5519,421⟩) (.leaf ⟨3970,2830,-1100,5535,436⟩) (.leaf ⟨3971,2893,-1063,5425,324⟩)) (.branch (.leaf ⟨3965,2762,-1141,5658,556⟩) (.leaf ⟨3967,2826,-1103,5551,450⟩) (.leaf ⟨3964,2822,-1107,5567,464⟩) (.leaf ⟨3965,2883,-1070,5460,356⟩)) (.branch (.leaf ⟨3968,2888,-1067,5442,340⟩) (.leaf ⟨3970,2948,-1031,5325,222⟩) (.leaf ⟨3967,2943,-1035,5344,239⟩) (.leaf ⟨3968,3000,-1000,5226,120⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032101 : BoxCovered ⟨⟨-3424,-3392⟩,⟨1408,1424⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3975,2898,-1059,5404,305⟩) (.leaf ⟨3976,2959,-1022,5287,187⟩) (.leaf ⟨3973,2954,-1027,5306,205⟩) (.leaf ⟨3974,3013,-991,5185,82⟩)) (.branch (.leaf ⟨3977,3019,-986,5165,63⟩) (.leaf ⟨3979,3077,-950,5035,-70⟩) (.leaf ⟨3976,3070,-955,5057,-49⟩) (.leaf ⟨3977,3125,-920,4927,-182⟩)) (.branch (.leaf ⟨3971,3007,-995,5206,101⟩) (.leaf ⟨3972,3063,-960,5081,-26⟩) (.leaf ⟨3969,3056,-965,5103,-6⟩) (.leaf ⟨3971,3109,-931,4972,-139⟩)) (.leaf ⟨3987,3165,-895,245,-4906⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032102 : BoxCovered ⟨⟨-3456,-3424⟩,⟨1424,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3962,2878,-1074,5477,371⟩) (.leaf ⟨3963,2937,-1039,5365,259⟩) (.leaf ⟨3960,2930,-1042,5383,275⟩) (.leaf ⟨3962,2987,-1008,5265,156⟩)) (.branch (.leaf ⟨3965,2993,-1004,5245,138⟩) (.leaf ⟨3966,3048,-970,5124,14⟩) (.leaf ⟨3963,3041,-975,5145,33⟩) (.leaf ⟨3964,3093,-942,5019,-94⟩)) (.branch (.leaf ⟨3958,2980,-1012,5287,176⟩) (.leaf ⟨3960,3033,-979,5165,52⟩) (.leaf ⟨3956,3025,-984,5188,74⟩) (.leaf ⟨3958,3076,-952,5063,-54⟩)) (.branch (.leaf ⟨3961,3085,-947,5041,-74⟩) (.leaf ⟨3962,3135,-915,4913,-205⟩) (.leaf ⟨3959,3125,-920,4935,-184⟩) (.leaf ⟨3960,3172,-889,4804,-318⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032103 : BoxCovered ⟨⟨-3424,-3392⟩,⟨1424,1440⟩⟩ :=
  ⟨(.branch (.leaf ⟨3981,3148,-907,290,-4874⟩) (.leaf ⟨3983,3244,-843,267,-4917⟩) (.leaf ⟨3977,3223,-856,311,-4885⟩) (.leaf ⟨3979,3309,-797,289,-4928⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032200 : BoxCovered ⟨⟨-3584,-3552⟩,⟨1472,1488⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3914,2588,-1225,6010,848⟩) (.leaf ⟨3916,2644,-1195,5934,779⟩) (.leaf ⟨3912,2639,-1196,5946,786⟩) (.leaf ⟨3914,2692,-1166,5867,712⟩)) (.branch (.leaf ⟨3918,2698,-1165,5853,703⟩) (.leaf ⟨3919,2750,-1135,5769,624⟩) (.leaf ⟨3916,2743,-1137,5781,632⟩) (.leaf ⟨3918,2793,-1108,5691,545⟩)) (.branch (.leaf ⟨3911,2685,-1167,5878,719⟩) (.leaf ⟨3912,2736,-1138,5796,643⟩) (.leaf ⟨3909,2729,-1140,5809,650⟩) (.leaf ⟨3910,2777,-1112,5723,570⟩)) (.branch (.leaf ⟨3914,2785,-1110,5707,558⟩) (.leaf ⟨3915,3295,-897,5615,469⟩) (.leaf ⟨3912,2824,-1084,5630,480⟩) (.leaf ⟨3913,3287,-889,5534,387⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032201 : BoxCovered ⟨⟨-3552,-3520⟩,⟨1472,1488⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3921,2801,-1106,5677,535⟩) (.leaf ⟨3923,2850,-1077,5579,441⟩) (.leaf ⟨3919,2842,-1079,5597,455⟩) (.leaf ⟨3921,2889,-1051,5496,356⟩)) (.branch (.leaf ⟨3924,2898,-1048,5479,342⟩) (.leaf ⟨3925,3375,-849,5374,238⟩) (.leaf ⟨3922,2934,-1023,5392,253⟩) (.leaf ⟨3923,3367,-841,5283,144⟩)) (.branch (.leaf ⟨3917,2879,-1054,5515,372⟩) (.leaf ⟨3918,3327,-865,5413,271⟩) (.leaf ⟨3915,2913,-1030,5431,285⟩) (.leaf ⟨3916,3319,-857,5324,180⟩)) (.branch (.leaf ⟨3920,2967,-999,5302,160⟩) (.leaf ⟨3921,3358,-833,5189,47⟩) (.leaf ⟨3918,2997,-977,5210,65⟩) (.leaf ⟨3919,3350,-825,5094,-52⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032202 : BoxCovered ⟨⟨-3584,-3552⟩,⟨1488,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3907,2769,-1113,5737,578⟩) (.leaf ⟨3908,2815,-1086,5648,494⟩) (.leaf ⟨3904,3224,-920,5665,506⟩) (.leaf ⟨3906,2849,-1062,5569,414⟩)) (.branch (.leaf ⟨3910,2860,-1059,5551,399⟩) (.leaf ⟨3911,3279,-881,5451,302⟩) (.leaf ⟨3907,3256,-889,5471,318⟩) (.leaf ⟨3909,3272,-873,5365,214⟩)) (.branch (.leaf ⟨3902,3216,-912,5587,428⟩) (.leaf ⟨3904,2881,-1039,5488,332⟩) (.leaf ⟨3900,3208,-904,5508,347⟩) (.leaf ⟨3901,3224,-889,5407,249⟩)) (.branch (.leaf ⟨3905,3248,-881,5386,232⟩) (.leaf ⟨3907,2960,-989,5276,122⟩) (.leaf ⟨3903,3240,-873,5299,142⟩) (.leaf ⟨3904,3256,-858,5188,31⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032203 : BoxCovered ⟨⟨-3552,-3520⟩,⟨1488,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3912,3295,-866,5346,198⟩) (.leaf ⟨3914,3311,-850,5233,85⟩) (.leaf ⟨3910,3287,-858,5256,106⟩) (.leaf ⟨3912,3303,-842,5140,-12⟩)) (.branch (.leaf ⟨3915,3327,-834,5118,-30⟩) (.leaf ⟨3917,3342,-817,4995,-155⟩) (.leaf ⟨3913,3319,-826,5021,-131⟩) (.leaf ⟨3914,3334,-810,4899,-256⟩)) (.branch (.leaf ⟨3908,3280,-850,5164,10⟩) (.leaf ⟨3909,3295,-834,5047,-108⟩) (.leaf ⟨3906,3272,-842,5070,-89⟩) (.leaf ⟨3907,3287,-826,4949,-210⟩)) (.leaf ⟨3927,3094,-896,623,-4690⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201010 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1536,1552⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3823,-548,-2436,6441,1069⟩) (.leaf ⟨3827,-550,-2454,6413,1056⟩) (.leaf ⟨3823,-539,-2437,6407,1041⟩) (.leaf ⟨3828,-541,-2455,6375,1024⟩)) (.branch (.leaf ⟨3832,-552,-2472,6381,1039⟩) (.leaf ⟨3836,-554,-2490,6347,1019⟩) (.leaf ⟨3832,-543,-2473,6343,1006⟩) (.leaf ⟨3837,-545,-2491,6305,982⟩)) (.branch (.leaf ⟨3824,-530,-2438,6368,1009⟩) (.leaf ⟨3828,-532,-2456,6337,991⟩) (.leaf ⟨3824,-521,-2439,6329,975⟩) (.leaf ⟨3829,-523,-2457,6294,954⟩)) (.branch (.leaf ⟨3833,-534,-2474,6300,968⟩) (.leaf ⟨3837,-536,-2492,6261,943⟩) (.leaf ⟨3833,-525,-2475,6256,930⟩) (.leaf ⟨3836,2386,-1252,6218,905⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201011 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1536,1552⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3841,-556,-2508,6308,994⟩) (.leaf ⟨3845,-558,-2526,6267,966⟩) (.leaf ⟨3841,-546,-2509,6265,955⟩) (.leaf ⟨3844,2400,-1257,6224,927⟩)) (.branch (.leaf ⟨3848,2406,-1259,6225,936⟩) (.leaf ⟨3851,2449,-1237,6178,902⟩) (.leaf ⟨3847,2442,-1235,6178,894⟩) (.leaf ⟨3849,2483,-1214,6131,859⟩)) (.branch (.leaf ⟨3840,2393,-1255,6221,917⟩) (.leaf ⟨3842,2434,-1234,6180,888⟩) (.leaf ⟨3838,2426,-1232,6177,877⟩) (.leaf ⟨3840,2466,-1211,6133,846⟩)) (.branch (.leaf ⟨3845,2475,-1213,6132,852⟩) (.leaf ⟨3847,2514,-1191,6082,814⟩) (.leaf ⟨3842,2829,-1056,6085,809⟩) (.leaf ⟨3844,2846,-1043,6033,768⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201012 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1552,1568⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3825,-512,-2440,6286,938⟩) (.leaf ⟨3829,-514,-2458,6250,915⟩) (.leaf ⟨3826,-504,-2441,1074,-4253⟩) (.leaf ⟨3828,2370,-1248,1063,-4268⟩)) (.branch (.leaf ⟨3832,2378,-1250,6213,891⟩) (.leaf ⟨3834,2418,-1230,6174,866⟩) (.leaf ⟨3830,2409,-1228,6169,852⟩) (.leaf ⟨3832,2447,-1209,6128,824⟩)) (.branch (.leaf ⟨3824,2362,-1246,1082,-4259⟩) (.leaf ⟨3826,2400,-1227,1071,-4274⟩) (.leaf ⟨3822,2391,-1225,1089,-4264⟩) (.leaf ⟨3824,2427,-1206,1078,-4279⟩)) (.branch (.leaf ⟨3828,2437,-1207,1060,-4289⟩) (.leaf ⟨3830,2474,-1188,1049,-4304⟩) (.leaf ⟨3826,2463,-1187,1068,-4294⟩) (.leaf ⟨3828,2498,-1168,1057,-4310⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201013 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1552,1568⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3836,2457,-1210,6131,836⟩) (.leaf ⟨3838,2494,-1190,6085,801⟩) (.leaf ⟨3834,2484,-1189,6083,791⟩) (.leaf ⟨3836,2520,-1169,6034,754⟩)) (.branch (.leaf ⟨3840,2823,-1047,6034,762⟩) (.leaf ⟨3842,2839,-1035,5979,718⟩) (.leaf ⟨3838,2556,-1150,5981,712⟩) (.leaf ⟨3840,2590,-1130,5923,664⟩)) (.branch (.leaf ⟨3832,2509,-1169,1038,-4320⟩) (.leaf ⟨3834,2544,-1150,5981,704⟩) (.leaf ⟨3830,2532,-1150,1046,-4325⟩) (.leaf ⟨3832,2565,-1131,5925,651⟩)) (.branch (.leaf ⟨3836,2577,-1131,5925,659⟩) (.leaf ⟨3838,2610,-1112,5864,608⟩) (.leaf ⟨3833,2804,-1022,5870,606⟩) (.leaf ⟨3835,2821,-1010,5806,552⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201030 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1568,1584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3819,2698,-1086,1097,-4269⟩) (.leaf ⟨3821,2715,-1074,1086,-4284⟩) (.leaf ⟨3817,2692,-1077,1104,-4275⟩) (.leaf ⟨3819,2709,-1066,1093,-4290⟩)) (.branch (.leaf ⟨3824,2486,-1168,1075,-4300⟩) (.leaf ⟨3825,2748,-1050,5978,686⟩) (.leaf ⟨3821,2726,-1054,1083,-4305⟩) (.leaf ⟨3823,2742,-1042,1072,-4320⟩)) (.branch (.leaf ⟨3815,2462,-1166,1112,-4280⟩) (.leaf ⟨3817,2703,-1057,1101,-4295⟩) (.leaf ⟨3813,2481,-1148,1119,-4285⟩) (.leaf ⟨3815,2511,-1131,1108,-4300⟩)) (.branch (.leaf ⟨3819,2720,-1046,1090,-4310⟩) (.leaf ⟨3821,2736,-1034,1080,-4325⟩) (.leaf ⟨3817,2541,-1114,1098,-4316⟩) (.leaf ⟨3819,2570,-1098,1087,-4331⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201031 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1568,1584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3827,2765,-1038,5926,645⟩) (.leaf ⟨3829,2781,-1026,5870,599⟩) (.leaf ⟨3825,2759,-1030,5868,590⟩) (.leaf ⟨3827,2775,-1018,5809,540⟩)) (.branch (.leaf ⟨3831,2798,-1014,5809,547⟩) (.leaf ⟨3833,2814,-1002,5743,490⟩) (.leaf ⟨3829,2792,-1006,5746,485⟩) (.leaf ⟨3831,2808,-993,5677,425⟩)) (.branch (.leaf ⟨3823,2753,-1022,5808,531⟩) (.leaf ⟨3825,2769,-1010,5746,479⟩) (.leaf ⟨3821,2598,-1081,5745,470⟩) (.leaf ⟨3823,2625,-1064,5680,414⟩)) (.branch (.leaf ⟨3827,2786,-998,5680,421⟩) (.leaf ⟨3829,2802,-985,5608,356⟩) (.leaf ⟨3824,2779,-990,5615,356⟩) (.leaf ⟨3826,2796,-977,5540,289⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201032 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1584,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3810,2675,-1052,1126,-4291⟩) (.leaf ⟨3813,2526,-1115,1116,-4306⟩) (.leaf ⟨3808,2669,-1044,1134,-4296⟩) (.leaf ⟨3810,2686,-1033,1123,-4311⟩)) (.branch (.leaf ⟨3814,2708,-1029,5801,509⟩) (.leaf ⟨3817,2582,-1082,5741,458⟩) (.leaf ⟨3812,2702,-1021,5737,447⟩) (.leaf ⟨3814,2719,-1009,5678,397⟩)) (.branch (.leaf ⟨3806,2664,-1036,1141,-4301⟩) (.leaf ⟨3808,2680,-1024,5728,430⟩) (.leaf ⟨3804,2658,-1028,1149,-4306⟩) (.leaf ⟨3806,2674,-1016,5662,365⟩)) (.branch (.leaf ⟨3810,2696,-1013,5671,382⟩) (.leaf ⟨3812,2713,-1001,5610,329⟩) (.leaf ⟨3808,2691,-1005,5603,314⟩) (.leaf ⟨3810,2707,-993,5539,259⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201033 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1584,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3818,2741,-1006,5682,409⟩) (.leaf ⟨3820,2757,-994,5616,350⟩) (.leaf ⟨3816,2735,-997,5614,341⟩) (.leaf ⟨3818,2751,-985,5545,280⟩)) (.branch (.leaf ⟨3822,2773,-981,5544,286⟩) (.leaf ⟨3824,2790,-969,5467,215⟩) (.leaf ⟨3820,2767,-973,5470,212⟩) (.leaf ⟨3822,2783,-961,5391,137⟩)) (.branch (.leaf ⟨3814,2729,-989,5543,271⟩) (.leaf ⟨3816,2745,-977,5472,206⟩) (.leaf ⟨3812,2723,-981,5470,197⟩) (.leaf ⟨3814,2739,-969,5396,129⟩)) (.branch (.leaf ⟨3818,2761,-965,5395,134⟩) (.leaf ⟨3820,2777,-953,5312,57⟩) (.leaf ⟨3816,2679,-993,5316,54⟩) (.leaf ⟨3818,2702,-978,5231,-27⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201100 : BoxCovered ⟨⟨-3712,-3680⟩,⟨1536,1552⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3853,2491,-1215,6129,865⟩) (.leaf ⟨3855,2533,-1193,6076,823⟩) (.leaf ⟨3851,2523,-1192,6080,819⟩) (.leaf ⟨3853,2563,-1171,6024,774⟩)) (.branch (.leaf ⟨3857,2573,-1171,6018,776⟩) (.leaf ⟨3858,2932,-1016,5959,726⟩) (.leaf ⟨3854,2909,-1021,5966,726⟩) (.leaf ⟨3856,2925,-1008,5900,670⟩)) (.branch (.leaf ⟨3848,2869,-1039,6030,773⟩) (.leaf ⟨3850,2885,-1026,5972,725⟩) (.leaf ⟨3846,2862,-1030,5976,722⟩) (.leaf ⟨3848,2879,-1017,5914,670⟩)) (.branch (.leaf ⟨3852,2902,-1013,5908,671⟩) (.leaf ⟨3854,2919,-1000,5839,611⟩) (.leaf ⟨3850,2895,-1004,5848,612⟩) (.leaf ⟨3852,2683,-1089,5776,549⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201101 : BoxCovered ⟨⟨-3680,-3648⟩,⟨1536,1552⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3860,2948,-1003,5892,668⟩) (.leaf ⟨3862,2965,-989,5819,603⟩) (.leaf ⟨3858,2942,-995,5830,608⟩) (.leaf ⟨3860,2710,-1086,5754,539⟩)) (.branch (.leaf ⟨3864,2722,-1085,5742,533⟩) (.leaf ⟨3865,2998,-962,5662,459⟩) (.leaf ⟨3861,2974,-968,5676,468⟩) (.leaf ⟨3863,2991,-954,5590,387⟩)) (.branch (.leaf ⟨3856,2697,-1088,5766,545⟩) (.leaf ⟨3857,2951,-973,5690,476⟩) (.leaf ⟨3853,2928,-978,5702,482⟩) (.leaf ⟨3855,2945,-965,5620,406⟩)) (.branch (.leaf ⟨3859,2968,-959,5605,397⟩) (.leaf ⟨3861,2984,-946,5515,312⟩) (.leaf ⟨3857,2961,-951,5532,323⟩) (.leaf ⟨3859,2977,-938,5439,233⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201102 : BoxCovered ⟨⟨-3712,-3680⟩,⟨1552,1568⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3844,2856,-1022,5919,668⟩) (.leaf ⟨3846,2637,-1110,5855,613⟩) (.leaf ⟨3842,2624,-1111,5860,611⟩) (.leaf ⟨3843,2866,-1001,5796,555⟩)) (.branch (.leaf ⟨3848,2670,-1090,5785,551⟩) (.leaf ⟨3849,2905,-983,5713,487⟩) (.leaf ⟨3845,2882,-988,5723,490⟩) (.leaf ⟨3847,2899,-975,5645,419⟩)) (.branch (.leaf ⟨3839,2843,-1005,5802,555⟩) (.leaf ⟨3841,2860,-993,5731,492⟩) (.leaf ⟨3837,2837,-997,5738,492⟩) (.leaf ⟨3839,2853,-985,5664,426⟩)) (.branch (.leaf ⟨3843,2876,-980,5655,423⟩) (.leaf ⟨3845,2892,-967,5574,348⟩) (.leaf ⟨3841,2870,-972,5585,353⟩) (.leaf ⟨3843,2886,-959,5501,274⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201103 : BoxCovered ⟨⟨-3680,-3648⟩,⟨1552,1568⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3851,2922,-970,5633,413⟩) (.leaf ⟨3853,2938,-957,5547,333⟩) (.leaf ⟨3849,2915,-962,5561,341⟩) (.leaf ⟨3851,2931,-949,5472,257⟩)) (.branch (.leaf ⟨3855,2954,-943,5456,246⟩) (.leaf ⟨3856,2970,-930,5363,156⟩) (.leaf ⟨3852,2947,-935,5381,169⟩) (.leaf ⟨3854,2963,-922,5281,72⟩)) (.branch (.leaf ⟨3847,2908,-954,5487,266⟩) (.leaf ⟨3849,2788,-1001,5395,178⟩) (.leaf ⟨3844,2902,-946,5414,192⟩) (.leaf ⟨3846,2918,-933,5318,100⟩)) (.branch (.leaf ⟨3850,2941,-927,5300,87⟩) (.leaf ⟨3852,2957,-914,5197,-15⟩) (.leaf ⟨3848,2934,-919,5217,1⟩) (.leaf ⟨3850,2950,-906,5111,-105⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201120 : BoxCovered ⟨⟨-3712,-3680⟩,⟨1568,1584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3835,2831,-989,5671,426⟩) (.leaf ⟨3837,2847,-976,5595,356⟩) (.leaf ⟨3833,2824,-981,5602,357⟩) (.leaf ⟨3835,2712,-1026,5523,284⟩)) (.branch (.leaf ⟨3839,2863,-964,5512,280⟩) (.leaf ⟨3840,2879,-951,5428,201⟩) (.leaf ⟨3836,2857,-956,5441,208⟩) (.leaf ⟨3838,2873,-943,5350,121⟩)) (.branch (.leaf ⟨3830,2818,-973,5534,289⟩) (.leaf ⟨3832,2834,-960,5452,212⟩) (.leaf ⟨3828,2812,-965,5460,215⟩) (.leaf ⟨3830,2828,-952,5375,134⟩)) (.branch (.leaf ⟨3834,2850,-948,5364,129⟩) (.leaf ⟨3836,2866,-935,5270,38⟩) (.leaf ⟨3832,2844,-940,5284,47⟩) (.leaf ⟨3834,2860,-927,5187,-48⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201121 : BoxCovered ⟨⟨-3680,-3648⟩,⟨1568,1584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3842,2895,-938,5335,111⟩) (.leaf ⟨3844,2911,-925,5236,15⟩) (.leaf ⟨3840,2889,-930,5254,28⟩) (.leaf ⟨3842,2905,-917,5152,-73⟩)) (.branch (.leaf ⟨3846,2927,-911,5132,-88⟩) (.leaf ⟨3848,2854,-938,5023,-197⟩) (.leaf ⟨3844,2836,-942,5045,-179⟩) (.leaf ⟨3845,2936,-890,4937,-287⟩)) (.branch (.leaf ⟨3838,2882,-922,5171,-59⟩) (.leaf ⟨3840,2817,-946,5066,-163⟩) (.leaf ⟨3836,2798,-950,5085,-148⟩) (.leaf ⟨3838,2821,-934,4978,-256⟩)) (.leaf ⟨3859,2918,-885,965,-4510⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201122 : BoxCovered ⟨⟨-3712,-3680⟩,⟨1584,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3826,2806,-957,5384,137⟩) (.leaf ⟨3828,2822,-944,5296,53⟩) (.leaf ⟨3824,2799,-949,5305,56⟩) (.leaf ⟨3826,2815,-936,5214,-32⟩)) (.branch (.leaf ⟨3830,2838,-932,5202,-38⟩) (.leaf ⟨3832,2780,-953,5102,-136⟩) (.leaf ⟨3828,2761,-957,5117,-126⟩) (.leaf ⟨3829,2847,-911,5020,-222⟩)) (.branch (.leaf ⟨3822,2720,-975,5224,-28⟩) (.leaf ⟨3824,2742,-960,5130,-119⟩) (.leaf ⟨3819,2787,-933,5145,-110⟩) (.leaf ⟨3821,2803,-920,5049,-204⟩)) (.leaf ⟨3844,2775,-932,1038,-4466⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201123 : BoxCovered ⟨⟨-3680,-3648⟩,⟨1584,1600⟩⟩ :=
  ⟨(.branch (.leaf ⟨3851,2874,-895,1001,-4488⟩) (.leaf ⟨3855,2855,-893,981,-4520⟩) (.leaf ⟨3847,2861,-880,1018,-4498⟩) (.leaf ⟨3850,2892,-854,998,-4530⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201210 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1600,1616⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3802,2544,-1070,1156,-4312⟩) (.leaf ⟨3804,2568,-1055,5592,296⟩) (.leaf ⟨3799,2647,-1011,5583,279⟩) (.leaf ⟨3801,2663,-1000,5525,229⟩)) (.branch (.leaf ⟨3806,2592,-1040,5531,243⟩) (.leaf ⟨3808,2616,-1025,5465,185⟩) (.leaf ⟨3803,2679,-988,5461,173⟩) (.leaf ⟨3805,2695,-977,5393,112⟩)) (.branch (.outside) (.leaf ⟨3799,2657,-992,5450,154⟩) (.outside) (.leaf ⟨3797,2652,-984,5373,77⟩)) (.branch (.leaf ⟨3801,2673,-980,5385,96⟩) (.leaf ⟨3803,2689,-969,5314,32⟩) (.leaf ⟨3799,2668,-972,5306,16⟩) (.leaf ⟨3801,2684,-961,5233,-52⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201211 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1600,1616⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3810,2639,-1011,5394,120⟩) (.leaf ⟨3812,2661,-996,5317,49⟩) (.leaf ⟨3807,2711,-965,5320,44⟩) (.leaf ⟨3809,2727,-953,5241,-30⟩)) (.branch (.leaf ⟨3813,2749,-949,5240,-24⟩) (.leaf ⟨3815,2765,-937,5152,-108⟩) (.leaf ⟨3811,2743,-941,5157,-110⟩) (.leaf ⟨3813,2759,-929,5067,-197⟩)) (.branch (.leaf ⟨3805,2705,-957,5239,-39⟩) (.leaf ⟨3807,2721,-945,5158,-116⟩) (.leaf ⟨3803,2699,-949,5156,-125⟩) (.leaf ⟨3805,2715,-937,5073,-204⟩)) (.leaf ⟨3828,2697,-946,1109,-4423⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201212 : BoxCovered ⟨⟨-3776,-3744⟩,⟨1616,1632⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3795,2587,-1005,5294,-4⟩) (.outside) (.leaf ⟨3793,2589,-994,5212,-88⟩)) (.branch (.leaf ⟨3797,2608,-991,5224,-68⟩) (.leaf ⟨3799,2628,-978,5150,-138⟩) (.leaf ⟨3795,2609,-980,5140,-155⟩) (.leaf ⟨3797,2629,-967,5064,-227⟩)) (.branch (.outside) (.leaf ⟨3790,2635,-960,5132,-171⟩) (.outside) (.outside)) (.branch (.leaf ⟨3793,2609,-970,5054,-244⟩) (.leaf ⟨3794,2666,-937,4981,-314⟩) (.leaf ⟨3790,2645,-941,4971,-331⟩) (.leaf ⟨3792,2661,-929,4892,-408⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201213 : BoxCovered ⟨⟨-3744,-3712⟩,⟨1616,1632⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3801,2648,-964,5070,-214⟩) (.leaf ⟨3803,2668,-950,4986,-296⟩) (.leaf ⟨3799,2648,-954,4983,-305⟩) (.leaf ⟨3801,2667,-940,4896,-390⟩)) (.leaf ⟨3823,2730,-908,1125,-4433⟩) (.leaf ⟨3815,2687,-916,1160,-4412⟩) (.leaf ⟨3819,2693,-905,1140,-4443⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201230 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1216,1248⟩⟩ :=
  ⟨(.branch (.leaf ⟨3995,-874,-2687,7406,1999⟩) (.leaf ⟨4008,-714,-2651,7401,2054⟩) (.leaf ⟨3996,-684,-2630,7353,1990⟩) (.leaf ⟨4008,-493,-2578,7339,2036⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201231 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1216,1248⟩⟩ :=
  ⟨(.branch (.leaf ⟨4019,-516,-2590,7385,2098⟩) (.leaf ⟨4029,-280,-2503,7352,2121⟩) (.branch (.leaf ⟨3999,-388,-2544,7342,2073⟩) (.leaf ⟨4005,-268,-2500,7325,2085⟩) (.leaf ⟨3999,-257,-2496,7304,2056⟩) (.leaf ⟨4005,-128,-2447,7283,2062⟩)) (.branch (.leaf ⟨4011,-137,-2449,7302,2089⟩) (.leaf ⟨4017,3,-2391,7272,2085⟩) (.leaf ⟨4011,11,-2391,7254,2061⟩) (.leaf ⟨4019,160,-2328,7216,2047⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201232 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1248,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3971,-1472,-3081,7316,1971⟩) (.leaf ⟨3980,-1489,-3127,7309,1994⟩) (.leaf ⟨3972,-1449,-3089,7287,1963⟩) (.leaf ⟨3981,-1466,-3135,7277,1982⟩)) (.branch (.leaf ⟨3987,-364,-2531,7298,2013⟩) (.leaf ⟨3993,-246,-2491,7283,2027⟩) (.leaf ⟨3988,-232,-2484,7262,1998⟩) (.leaf ⟨3994,-106,-2439,7243,2007⟩)) (.branch (.leaf ⟨3974,-1426,-3097,7256,1952⟩) (.leaf ⟨3982,-1443,-3144,7242,1968⟩) (.leaf ⟨3975,-1403,-3105,7222,1939⟩) (.leaf ⟨3982,-77,-2424,7205,1951⟩)) (.branch (.leaf ⟨3988,-92,-2432,7224,1979⟩) (.leaf ⟨3995,43,-2382,7200,1983⟩) (.leaf ⟨3989,56,-2376,7182,1956⟩) (.leaf ⟨3997,200,-2320,7151,1953⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201233 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1248,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4000,-118,-2444,7263,2035⟩) (.leaf ⟨4006,20,-2390,7236,2035⟩) (.leaf ⟨4001,31,-2387,7218,2009⟩) (.leaf ⟨4008,177,-2327,7184,2002⟩)) (.branch (.leaf ⟨4013,168,-2329,7201,2025⟩) (.leaf ⟨4021,324,-2260,7155,2002⟩) (.leaf ⟨4015,333,-2261,7141,1983⟩) (.leaf ⟨4022,497,-2188,7087,1950⟩)) (.branch (.leaf ⟨4003,188,-2325,7167,1977⟩) (.leaf ⟨4010,342,-2260,7127,1962⟩) (.leaf ⟨4005,353,-2258,7112,1939⟩) (.leaf ⟨4012,515,-2188,7063,1914⟩)) (.branch (.leaf ⟨4017,505,-2189,7075,1933⟩) (.leaf ⟨4024,677,-2111,7011,1888⟩) (.leaf ⟨4019,686,-2112,7002,1874⟩) (.leaf ⟨4025,863,-2029,6928,1817⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201310 : BoxCovered ⟨⟨-3200,-3136⟩,⟨1152,1184⟩⟩ :=
  ⟨(.branch (.leaf ⟨4074,-9,-2304,7424,2255⟩) (.leaf ⟨4085,308,-2138,7267,2117⟩) (.leaf ⟨4077,303,-2174,7253,2113⟩) (.branch (.leaf ⟨4073,473,-2076,7173,2038⟩) (.leaf ⟨4078,648,-1982,7059,1926⟩) (.leaf ⟨4074,647,-2000,7061,1935⟩) (.leaf ⟨4079,827,-1902,6932,1805⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201311 : BoxCovered ⟨⟨-3136,-3072⟩,⟨1152,1184⟩⟩ :=
  ⟨(.branch (.leaf ⟨4095,650,-1953,7037,1891⟩) (.branch (.leaf ⟨4090,828,-1843,6907,1750⟩) (.leaf ⟨4094,1009,-1740,6739,1574⟩) (.leaf ⟨4090,1010,-1761,6756,1603⟩) (.leaf ⟨4094,1194,-1655,6572,1410⟩)) (.branch (.leaf ⟨4083,827,-1883,6924,1789⟩) (.leaf ⟨4087,1011,-1781,6769,1628⟩) (.leaf ⟨4083,1011,-1800,6782,1651⟩) (.leaf ⟨4087,1198,-1695,6611,1472⟩)) (.branch (.leaf ⟨4091,1196,-1675,6591,1441⟩) (.leaf ⟨4095,1383,-1567,6390,1230⟩) (.leaf ⟨4091,1386,-1587,6416,1267⟩) (.leaf ⟨4095,1574,-1476,6198,1039⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201312 : BoxCovered ⟨⟨-3200,-3136⟩,⟨1184,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4065,470,-2110,7165,2039⟩) (.leaf ⟨4070,646,-2017,7061,1941⟩) (.leaf ⟨4066,646,-2033,7060,1944⟩) (.leaf ⟨4071,827,-1936,6942,1829⟩)) (.branch (.leaf ⟨4075,827,-1920,6938,1818⟩) (.leaf ⟨4079,1012,-1818,6794,1672⟩) (.leaf ⟨4076,1012,-1836,6803,1688⟩) (.leaf ⟨4080,1201,-1731,6643,1524⟩)) (.branch (.leaf ⟨4067,827,-1952,6945,1837⟩) (.leaf ⟨4072,1013,-1852,6811,1704⟩) (.leaf ⟨4067,1014,-1867,6820,1718⟩) (.leaf ⟨4072,1204,-1763,6670,1567⟩)) (.branch (.leaf ⟨4076,1202,-1748,6657,1546⟩) (.leaf ⟨4080,1393,-1640,6480,1363⟩) (.leaf ⟨4076,1396,-1657,6499,1390⟩) (.leaf ⟨4080,1588,-1548,6305,1188⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201313 : BoxCovered ⟨⟨-3136,-3072⟩,⟨1184,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4084,1199,-1713,6626,1498⟩) (.leaf ⟨4088,1389,-1605,6437,1300⟩) (.leaf ⟨4084,1391,-1623,6460,1333⟩) (.leaf ⟨4088,1582,-1513,6253,1117⟩)) (.branch (.leaf ⟨4091,1578,-1495,6228,1080⟩) (.leaf ⟨4094,1767,-1384,5996,838⟩) (.leaf ⟨4091,1771,-1402,6027,880⟩) (.leaf ⟨4094,1959,-1290,5778,622⟩)) (.branch (.leaf ⟨4084,1585,-1531,6280,1154⟩) (.leaf ⟨4087,1776,-1420,6059,923⟩) (.leaf ⟨4084,1780,-1437,6087,961⟩) (.leaf ⟨4087,1970,-1325,5849,714⟩)) (.branch (.leaf ⟨4091,1964,-1308,5813,668⟩) (.leaf ⟨4093,2150,-1196,5552,399⟩) (.leaf ⟨4090,2156,-1213,5591,447⟩) (.leaf ⟨4093,2337,-1102,5313,162⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201320 : BoxCovered ⟨⟨-3328,-3264⟩,⟨1216,1248⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4022,-151,-2447,7342,2141⟩) (.leaf ⟨4027,-8,-2385,7308,2131⟩) (.leaf ⟨4022,-3,-2389,7290,2109⟩) (.leaf ⟨4029,148,-2322,7248,2089⟩)) (.branch (.leaf ⟨4034,144,-2317,7264,2109⟩) (.leaf ⟨4041,304,-2241,7207,2071⟩) (.leaf ⟨4036,308,-2248,7195,2056⟩) (.leaf ⟨4042,475,-2168,7128,2007⟩)) (.branch (.leaf ⟨4024,153,-2326,7232,2069⟩) (.leaf ⟨4031,312,-2254,7182,2039⟩) (.leaf ⟨4026,318,-2258,7168,2021⟩) (.leaf ⟨4032,484,-2181,7109,1981⟩)) (.branch (.leaf ⟨4037,479,-2176,7119,1995⟩) (.leaf ⟨4043,654,-2091,7042,1932⟩) (.leaf ⟨4039,658,-2098,7034,1923⟩) (.leaf ⟨4045,838,-2009,6944,1845⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201321 : BoxCovered ⟨⟨-3264,-3200⟩,⟨1216,1248⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4047,473,-2160,7137,2017⟩) (.leaf ⟨4053,648,-2072,7051,1942⟩) (.leaf ⟨4048,650,-2082,7047,1938⟩) (.leaf ⟨4054,832,-1990,6948,1848⟩)) (.branch (.leaf ⟨4058,830,-1979,6949,1847⟩) (.leaf ⟨4063,1016,-1880,6826,1728⟩) (.leaf ⟨4059,1018,-1893,6830,1736⟩) (.leaf ⟨4064,1208,-1791,6692,1599⟩)) (.branch (.leaf ⟨4049,835,-2000,6947,1848⟩) (.leaf ⟨4055,1021,-1904,6834,1741⟩) (.leaf ⟨4050,1024,-1914,6837,1746⟩) (.leaf ⟨4055,1214,-1815,6709,1623⟩)) (.branch (.leaf ⟨4060,1211,-1804,6700,1611⟩) (.leaf ⟨4064,1404,-1700,6547,1457⟩) (.leaf ⟨4060,1407,-1712,6560,1474⟩) (.leaf ⟨4064,1601,-1605,6389,1300⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201322 : BoxCovered ⟨⟨-3328,-3264⟩,⟨1248,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4027,490,-2185,7098,1966⟩) (.leaf ⟨4034,663,-2104,7027,1913⟩) (.leaf ⟨4029,669,-2108,7020,1901⟩) (.leaf ⟨4035,848,-2022,6938,1835⟩)) (.branch (.leaf ⟨4040,843,-2016,6941,1841⟩) (.leaf ⟨4045,1028,-1923,6839,1748⟩) (.leaf ⟨4041,1033,-1930,6838,1747⟩) (.leaf ⟨4046,1223,-1834,6721,1637⟩)) (.branch (.leaf ⟨4030,855,-2026,6933,1827⟩) (.leaf ⟨4036,1039,-1936,6838,1745⟩) (.leaf ⟨4031,1046,-1941,6837,1741⟩) (.leaf ⟨4037,1234,-1847,6728,1642⟩)) (.branch (.leaf ⟨4042,1228,-1841,6724,1640⟩) (.leaf ⟨4047,1420,-1741,6591,1512⟩) (.leaf ⟨4042,1425,-1749,6600,1521⟩) (.leaf ⟨4047,1618,-1647,6451,1374⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201323 : BoxCovered ⟨⟨-3264,-3200⟩,⟨1248,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4051,1218,-1825,6715,1630⟩) (.leaf ⟨4056,1411,-1723,6571,1488⟩) (.leaf ⟨4051,1415,-1733,6583,1502⟩) (.leaf ⟨4056,1609,-1628,6422,1341⟩)) (.branch (.leaf ⟨4060,1605,-1617,6406,1322⟩) (.leaf ⟨4064,1799,-1510,6218,1129⟩) (.leaf ⟨4060,1803,-1522,6240,1155⟩) (.leaf ⟨4064,1994,-1413,6033,943⟩)) (.branch (.leaf ⟨4051,1613,-1638,6438,1360⟩) (.leaf ⟨4056,1807,-1533,6259,1179⟩) (.leaf ⟨4051,1811,-1543,6280,1202⟩) (.leaf ⟨4055,2002,-1436,6086,1005⟩)) (.branch (.leaf ⟨4060,1998,-1425,6059,974⟩) (.leaf ⟨4063,2187,-1317,5838,746⟩) (.leaf ⟨4059,2191,-1329,5867,781⟩) (.leaf ⟨4062,2374,-1223,5629,535⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201330 : BoxCovered ⟨⟨-3200,-3136⟩,⟨1216,1248⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4068,1206,-1778,6682,1584⟩) (.leaf ⟨4072,1398,-1672,6517,1415⟩) (.leaf ⟨4068,1401,-1686,6533,1437⟩) (.leaf ⟨4073,1595,-1578,6348,1247⟩)) (.branch (.leaf ⟨4076,1591,-1563,6329,1220⟩) (.leaf ⟨4080,1784,-1453,6117,1000⟩) (.leaf ⟨4076,1788,-1468,6144,1036⟩) (.leaf ⟨4080,1979,-1357,5915,798⟩)) (.branch (.leaf ⟨4069,1598,-1592,6369,1274⟩) (.leaf ⟨4072,1791,-1483,6171,1069⟩) (.leaf ⟨4068,1795,-1497,6195,1101⟩) (.leaf ⟨4072,1987,-1387,5977,875⟩)) (.branch (.leaf ⟨4076,1983,-1372,5947,838⟩) (.leaf ⟨4079,2171,-1262,5703,586⟩) (.leaf ⟨4075,2175,-1277,5739,629⟩) (.leaf ⟨4078,2359,-1167,5480,362⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201331 : BoxCovered ⟨⟨-3136,-3072⟩,⟨1216,1248⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4083,1974,-1341,5884,758⟩) (.leaf ⟨4086,2161,-1230,5630,496⟩) (.leaf ⟨4083,2166,-1246,5666,540⟩) (.leaf ⟨4086,2349,-1136,5397,264⟩)) (.branch (.leaf ⟨4089,2344,-1119,5357,215⟩) (.leaf ⟨4092,2520,-1010,5066,-80⟩) (.leaf ⟨4088,2527,-1026,5113,-26⟩) (.leaf ⟨4090,2697,-919,4814,-327⟩)) (.branch (.leaf ⟨4082,2355,-1151,5439,314⟩) (.leaf ⟨4084,2532,-1043,5159,28⟩) (.leaf ⟨4081,2537,-1058,5201,77⟩) (.leaf ⟨4083,2709,-952,4909,-220⟩)) (.branch (.leaf ⟨4087,2703,-936,4860,-274⟩) (.leaf ⟨4089,2867,-832,4552,-583⟩) (.leaf ⟨4085,2873,-848,4603,-527⟩) (.leaf ⟨4087,3028,-748,4287,-840⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201332 : BoxCovered ⟨⟨-3200,-3136⟩,⟨1248,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4068,1991,-1401,6006,911⟩) (.leaf ⟨4071,2179,-1291,5773,670⟩) (.leaf ⟨4067,2183,-1304,5806,709⟩) (.leaf ⟨4070,2367,-1196,5557,452⟩)) (.branch (.leaf ⟨4074,2364,-1182,5519,408⟩) (.leaf ⟨4077,2542,-1074,5245,127⟩) (.leaf ⟨4073,2546,-1089,5287,176⟩) (.leaf ⟨4075,2717,-983,5003,-114⟩)) (.branch (.leaf ⟨4066,2371,-1210,5594,495⟩) (.leaf ⟨4069,2549,-1103,5329,223⟩) (.leaf ⟨4065,2552,-1117,5369,268⟩) (.leaf ⟨4067,2723,-1013,5093,-14⟩)) (.branch (.leaf ⟨4072,2721,-998,5045,-66⟩) (.leaf ⟨4074,2884,-896,4749,-366⟩) (.leaf ⟨4070,2886,-911,4797,-314⟩) (.leaf ⟨4072,3041,-813,4492,-622⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201333 : BoxCovered ⟨⟨-3136,-3072⟩,⟨1248,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4079,2713,-968,4956,-166⟩) (.leaf ⟨4081,2877,-864,4654,-471⟩) (.leaf ⟨4078,2881,-880,4700,-420⟩) (.leaf ⟨4079,3037,-781,4392,-728⟩)) (.branch (.leaf ⟨4083,3033,-764,4340,-784⟩) (.leaf ⟨4085,3180,-667,4019,-1100⟩) (.leaf ⟨4081,3183,-684,4073,-1044⟩) (.leaf ⟨4083,3321,-592,3749,-1361⟩)) (.branch (.leaf ⟨4076,3039,-797,4440,-676⟩) (.leaf ⟨4077,3186,-701,4126,-988⟩) (.leaf ⟨4073,3187,-718,4180,-933⟩) (.leaf ⟨4075,3324,-627,3858,-1250⟩)) (.branch (.leaf ⟨4079,3323,-609,3804,-1305⟩) (.leaf ⟨4080,3451,-521,3483,-1618⟩) (.leaf ⟨4076,3452,-539,3538,-1564⟩) (.leaf ⟨4077,3570,-456,3219,-1874⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202120 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1344,1376⟩⟩ :=
  ⟨(.branch (.leaf ⟨3820,-922,-2246,7072,1273⟩) (.leaf ⟨3837,-942,-2313,7074,1329⟩) (.leaf ⟨3822,-889,-2255,7043,1273⟩) (.leaf ⟨3839,-908,-2322,7043,1329⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202121 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1344,1376⟩⟩ :=
  ⟨(.branch (.leaf ⟨3853,-962,-2381,7075,1385⟩) (.leaf ⟨3870,-982,-2452,7075,1443⟩) (.branch (.leaf ⟨3818,-931,-2371,7052,1372⟩) (.leaf ⟨3827,-940,-2406,7052,1400⟩) (.leaf ⟨3819,-913,-2376,7036,1372⟩) (.leaf ⟨3828,-923,-2411,7036,1400⟩)) (.branch (.leaf ⟨3835,-950,-2442,7051,1429⟩) (.leaf ⟨3844,-960,-2478,7050,1457⟩) (.leaf ⟨3836,-932,-2447,7034,1428⟩) (.leaf ⟨3845,-942,-2483,7033,1456⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202122 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1376,1408⟩⟩ :=
  ⟨(.branch (.leaf ⟨3824,-856,-2264,7014,1273⟩) (.branch (.leaf ⟨3803,-878,-2312,7022,1315⟩) (.leaf ⟨3812,-887,-2346,7021,1343⟩) (.leaf ⟨3805,-861,-2317,7006,1315⟩) (.leaf ⟨3813,-870,-2351,7005,1342⟩)) (.branch (.leaf ⟨3789,-827,-2254,6993,1259⟩) (.leaf ⟨3797,-836,-2287,6992,1287⟩) (.leaf ⟨3790,-811,-2258,6978,1259⟩) (.leaf ⟨3798,-819,-2291,6977,1286⟩)) (.branch (.leaf ⟨3806,-844,-2321,6991,1314⟩) (.leaf ⟨3814,-853,-2355,6989,1341⟩) (.leaf ⟨3807,-827,-2325,6975,1313⟩) (.leaf ⟨3815,-835,-2359,6973,1340⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202123 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1376,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3820,-896,-2381,7020,1371⟩) (.leaf ⟨3829,-905,-2416,7019,1399⟩) (.leaf ⟨3822,-879,-2385,7004,1370⟩) (.leaf ⟨3830,-888,-2420,7002,1397⟩)) (.branch (.leaf ⟨3837,-914,-2451,7017,1426⟩) (.leaf ⟨3846,-924,-2488,7015,1454⟩) (.leaf ⟨3839,-897,-2456,7000,1424⟩) (.leaf ⟨3847,-906,-2492,6996,1451⟩)) (.branch (.leaf ⟨3823,-861,-2390,6987,1369⟩) (.leaf ⟨3831,-870,-2425,6985,1396⟩) (.leaf ⟨3824,-844,-2394,6970,1367⟩) (.leaf ⟨3832,-852,-2429,6967,1393⟩)) (.branch (.leaf ⟨3840,-879,-2461,6981,1422⟩) (.leaf ⟨3848,-887,-2497,6977,1448⟩) (.leaf ⟨3841,-861,-2465,6963,1419⟩) (.leaf ⟨3849,-869,-2501,6957,1443⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202130 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1344,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3850,-1007,-2504,7084,1487⟩) (.leaf ⟨3858,-1018,-2541,7083,1516⟩) (.leaf ⟨3851,-989,-2509,7067,1486⟩) (.leaf ⟨3859,-999,-2546,7065,1514⟩)) (.branch (.leaf ⟨3867,-1029,-2579,7082,1544⟩) (.leaf ⟨3875,-1040,-2617,7080,1572⟩) (.leaf ⟨3868,-1010,-2584,7063,1542⟩) (.leaf ⟨3876,-1020,-2622,7060,1569⟩)) (.branch (.leaf ⟨3852,-970,-2514,7049,1485⟩) (.leaf ⟨3861,-980,-2552,7046,1512⟩) (.leaf ⟨3853,-952,-2519,7030,1483⟩) (.leaf ⟨3862,-962,-2557,7027,1510⟩)) (.branch (.leaf ⟨3869,-991,-2589,7043,1539⟩) (.leaf ⟨3878,-1001,-2628,7039,1565⟩) (.leaf ⟨3870,-972,-2594,7023,1536⟩) (.leaf ⟨3879,-982,-2633,7017,1560⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202131 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1344,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3884,-1051,-2656,7077,1599⟩) (.leaf ⟨3892,-1062,-2695,7072,1625⟩) (.leaf ⟨3885,-1031,-2661,7055,1595⟩) (.leaf ⟨3894,-1042,-2701,7049,1619⟩)) (.branch (.leaf ⟨3901,-1073,-2735,7066,1649⟩) (.leaf ⟨3910,-1085,-2776,7057,1671⟩) (.leaf ⟨3902,-1053,-2741,7040,1642⟩) (.leaf ⟨3911,-1064,-2781,7029,1661⟩)) (.branch (.leaf ⟨3886,-1012,-2667,7032,1590⟩) (.leaf ⟨3895,-1022,-2706,7024,1612⟩) (.leaf ⟨3887,-992,-2672,7009,1583⟩) (.leaf ⟨3896,-1002,-2711,6998,1603⟩)) (.branch (.leaf ⟨3903,-1033,-2746,7013,1632⟩) (.leaf ⟨3912,-1044,-2787,6999,1649⟩) (.leaf ⟨3905,-1013,-2751,6984,1620⟩) (.leaf ⟨3913,-1023,-2792,6967,1634⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202132 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1376,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3854,-933,-2524,7012,1480⟩) (.leaf ⟨3863,-943,-2562,7007,1506⟩) (.leaf ⟨3855,-915,-2529,6992,1477⟩) (.leaf ⟨3864,-924,-2566,6986,1501⟩)) (.branch (.leaf ⟨3872,-953,-2599,7001,1531⟩) (.leaf ⟨3880,-963,-2638,6993,1554⟩) (.leaf ⟨3873,-934,-2604,6978,1524⟩) (.leaf ⟨3881,-943,-2643,6968,1546⟩)) (.branch (.leaf ⟨3857,-896,-2534,6971,1472⟩) (.leaf ⟨3865,-905,-2571,6964,1496⟩) (.leaf ⟨3858,-878,-2538,6950,1467⟩) (.leaf ⟨3866,-887,-2575,6940,1488⟩)) (.branch (.leaf ⟨3874,-915,-2609,6954,1517⟩) (.leaf ⟨3882,-924,-2647,6942,1536⟩) (.leaf ⟨3875,-895,-2613,6928,1507⟩) (.leaf ⟨3883,-904,-2652,6914,1524⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202133 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1376,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3889,-972,-2677,6983,1574⟩) (.leaf ⟨3897,-982,-2716,6970,1592⟩) (.leaf ⟨3890,-953,-2682,6956,1564⟩) (.leaf ⟨3899,-963,-2721,6940,1579⟩)) (.branch (.leaf ⟨3906,-993,-2757,6953,1606⟩) (.leaf ⟨3914,-1003,-2797,6932,1616⟩) (.leaf ⟨3907,-972,-2762,6919,1589⟩) (.leaf ⟨3916,-982,-2802,6894,1593⟩)) (.branch (.leaf ⟨3891,-933,-2686,6926,1551⟩) (.leaf ⟨3900,-943,-2726,6907,1562⟩) (.leaf ⟨3892,-913,-2691,6895,1536⟩) (.leaf ⟨3901,-923,-2731,6871,1542⟩)) (.branch (.leaf ⟨3908,-952,-2766,6882,1568⟩) (.leaf ⟨3917,-962,-2807,6851,1567⟩) (.leaf ⟨3910,-932,-2771,6841,1543⟩) (.leaf ⟨3918,-941,-2812,6805,1536⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202300 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1408,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3791,-795,-2262,6963,1257⟩) (.leaf ⟨3799,-802,-2295,6961,1285⟩) (.leaf ⟨3792,-778,-2266,6947,1256⟩) (.leaf ⟨3800,-786,-2299,6945,1283⟩)) (.branch (.leaf ⟨3808,-810,-2329,6959,1311⟩) (.leaf ⟨3816,-818,-2363,6956,1338⟩) (.leaf ⟨3809,-793,-2333,6942,1309⟩) (.leaf ⟨3817,-801,-2367,6939,1336⟩)) (.branch (.leaf ⟨3793,-762,-2270,6931,1254⟩) (.leaf ⟨3801,-769,-2303,6929,1281⟩) (.leaf ⟨3794,-745,-2273,6915,1252⟩) (.leaf ⟨3802,-752,-2307,6911,1278⟩)) (.branch (.leaf ⟨3810,-776,-2337,6925,1307⟩) (.leaf ⟨3818,-784,-2371,6921,1332⟩) (.leaf ⟨3811,-759,-2340,6907,1303⟩) (.leaf ⟨3819,-766,-2375,6902,1328⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202301 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1408,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3825,-826,-2398,6953,1364⟩) (.leaf ⟨3833,-834,-2433,6949,1390⟩) (.leaf ⟨3826,-809,-2402,6935,1361⟩) (.leaf ⟨3834,-817,-2437,6929,1386⟩)) (.branch (.leaf ⟨3842,-843,-2469,6943,1415⟩) (.leaf ⟨3850,-851,-2505,6936,1438⟩) (.leaf ⟨3843,-825,-2473,6922,1409⟩) (.leaf ⟨3852,-833,-2510,6913,1431⟩)) (.branch (.leaf ⟨3827,-791,-2406,6916,1357⟩) (.leaf ⟨3835,-799,-2441,6909,1381⟩) (.leaf ⟨3828,-774,-2410,6896,1352⟩) (.leaf ⟨3836,-781,-2445,6888,1375⟩)) (.branch (.leaf ⟨3844,-806,-2477,6900,1403⟩) (.leaf ⟨3852,-814,-2513,6890,1423⟩) (.leaf ⟨3845,-788,-2481,6877,1395⟩) (.leaf ⟨3854,-796,-2517,6864,1413⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202302 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1440,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3795,-729,-2277,6898,1249⟩) (.leaf ⟨3803,-735,-2310,6894,1274⟩) (.leaf ⟨3796,-712,-2280,6880,1245⟩) (.leaf ⟨3804,-719,-2313,6875,1270⟩)) (.branch (.leaf ⟨3812,-742,-2344,6889,1299⟩) (.leaf ⟨3820,-749,-2378,6883,1323⟩) (.leaf ⟨3813,-725,-2347,6869,1294⟩) (.leaf ⟨3821,-732,-2382,6862,1317⟩)) (.branch (.leaf ⟨3797,-695,-2283,6861,1240⟩) (.leaf ⟨3805,-702,-2317,6855,1264⟩) (.leaf ⟨3798,-679,-2286,6841,1234⟩) (.leaf ⟨3806,-685,-2320,6834,1258⟩)) (.branch (.leaf ⟨3814,-708,-2351,6848,1287⟩) (.leaf ⟨3822,-714,-2385,6839,1309⟩) (.leaf ⟨3815,-691,-2354,6826,1279⟩) (.leaf ⟨3823,-697,-2388,6815,1300⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202303 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1440,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3829,-756,-2413,6875,1346⟩) (.leaf ⟨3838,-763,-2449,6864,1367⟩) (.leaf ⟨3830,-739,-2417,6852,1338⟩) (.leaf ⟨3838,-745,-2452,6840,1357⟩)) (.branch (.leaf ⟨3846,-770,-2484,6852,1385⟩) (.leaf ⟨3855,-777,-2521,6836,1401⟩) (.leaf ⟨3847,-752,-2488,6825,1373⟩) (.leaf ⟨3856,-759,-2525,6807,1386⟩)) (.branch (.leaf ⟨3831,-721,-2420,6828,1329⟩) (.leaf ⟨3840,-727,-2455,6813,1345⟩) (.leaf ⟨3832,-703,-2423,6802,1317⟩) (.leaf ⟨3841,-710,-2459,6784,1331⟩)) (.branch (.leaf ⟨3848,-734,-2491,6796,1359⟩) (.leaf ⟨3857,-741,-2528,6774,1368⟩) (.leaf ⟨3849,-716,-2495,6764,1342⟩) (.leaf ⟨3858,-722,-2531,6737,1346⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202310 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1408,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3859,-859,-2542,6927,1460⟩) (.leaf ⟨3868,-868,-2580,6915,1479⟩) (.leaf ⟨3860,-841,-2546,6902,1451⟩) (.leaf ⟨3869,-849,-2584,6888,1468⟩)) (.branch (.leaf ⟨3876,-876,-2618,6901,1496⟩) (.leaf ⟨3885,-885,-2656,6883,1509⟩) (.leaf ⟨3877,-857,-2622,6871,1482⟩) (.leaf ⟨3886,-865,-2661,6849,1491⟩)) (.branch (.leaf ⟨3861,-822,-2550,6876,1441⟩) (.leaf ⟨3870,-830,-2588,6859,1455⟩) (.leaf ⟨3862,-803,-2554,6848,1428⟩) (.leaf ⟨3871,-811,-2592,6828,1439⟩)) (.branch (.leaf ⟨3878,-838,-2626,6838,1465⟩) (.leaf ⟨3887,-846,-2665,6812,1470⟩) (.leaf ⟨3880,-819,-2630,6802,1444⟩) (.leaf ⟨3888,-826,-2669,6771,1444⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202311 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1408,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3893,-894,-2696,6860,1517⟩) (.leaf ⟨3902,-903,-2735,6831,1519⟩) (.leaf ⟨3895,-874,-2700,6822,1494⟩) (.leaf ⟨3903,-882,-2740,6788,1491⟩)) (.branch (.leaf ⟨3911,-911,-2776,6796,1513⟩) (.leaf ⟨3919,-920,-2817,6753,1499⟩) (.leaf ⟨3912,-891,-2780,6746,1478⟩) (.leaf ⟨3921,-900,-2821,6694,1454⟩)) (.branch (.leaf ⟨3896,-854,-2704,6779,1467⟩) (.leaf ⟨3904,-862,-2744,6740,1457⟩) (.leaf ⟨3897,-834,-2708,6733,1435⟩) (.branch (.leaf ⟨3887,-845,-2737,6723,1444⟩) (.leaf ⟨3892,-849,-2757,6698,1434⟩) (.leaf ⟨3888,-835,-2739,6696,1424⟩) (.leaf ⟨3892,-839,-2759,6670,1413⟩))) (.branch (.leaf ⟨3913,-871,-2784,6690,1436⟩) (.branch (.leaf ⟨3904,-882,-2814,6675,1438⟩) (.leaf ⟨3908,-886,-2835,6644,1421⟩) (.leaf ⟨3904,-872,-2816,6643,1414⟩) (.leaf ⟨3909,-876,-2837,6609,1393⟩)) (.branch (.leaf ⟨3896,-853,-2777,6672,1421⟩) (.leaf ⟨3900,-857,-2798,6643,1406⟩) (.leaf ⟨3897,-843,-2779,6641,1397⟩) (.leaf ⟨3901,-847,-2800,6609,1379⟩)) (.branch (.leaf ⟨3905,-862,-2818,6609,1386⟩) (.leaf ⟨3909,-866,-2839,6574,1363⟩) (.leaf ⟨3905,-851,-2820,6574,1357⟩) (.leaf ⟨3910,-855,-2841,6535,1329⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202312 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1440,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3863,-785,-2558,6817,1413⟩) (.leaf ⟨3872,-792,-2596,6793,1420⟩) (.leaf ⟨3865,-766,-2562,6783,1394⟩) (.leaf ⟨3873,-773,-2599,6755,1396⟩)) (.branch (.leaf ⟨3881,-799,-2634,6763,1420⟩) (.leaf ⟨3889,-807,-2673,6726,1414⟩) (.leaf ⟨3882,-780,-2637,6719,1391⟩) (.branch (.leaf ⟨3872,-790,-2666,6711,1402⟩) (.leaf ⟨3876,-794,-2685,6689,1395⟩) (.leaf ⟨3873,-781,-2667,6686,1384⟩) (.leaf ⟨3877,-784,-2687,6663,1375⟩))) (.branch (.leaf ⟨3866,-747,-2565,6746,1371⟩) (.leaf ⟨3874,-754,-2603,6713,1369⟩) (.branch (.leaf ⟨3848,-732,-2558,6734,1362⟩) (.leaf ⟨3852,-735,-2577,6718,1362⟩) (.leaf ⟨3849,-722,-2560,6714,1349⟩) (.leaf ⟨3853,-726,-2579,6696,1347⟩)) (.branch (.leaf ⟨3857,-738,-2596,6699,1358⟩) (.leaf ⟨3861,-742,-2615,6679,1353⟩) (.leaf ⟨3857,-729,-2597,6676,1343⟩) (.leaf ⟨3862,-732,-2616,6654,1335⟩))) (.branch (.branch (.leaf ⟨3865,-764,-2631,6705,1380⟩) (.leaf ⟨3869,-768,-2650,6684,1374⟩) (.leaf ⟨3865,-754,-2632,6682,1364⟩) (.leaf ⟨3870,-758,-2652,6658,1355⟩)) (.branch (.leaf ⟨3873,-771,-2669,6661,1366⟩) (.leaf ⟨3878,-775,-2689,6634,1354⟩) (.leaf ⟨3874,-761,-2671,6633,1345⟩) (.leaf ⟨3878,-765,-2690,6605,1331⟩)) (.branch (.leaf ⟨3866,-745,-2634,6656,1345⟩) (.leaf ⟨3870,-748,-2653,6631,1335⟩) (.leaf ⟨3866,-735,-2636,6630,1326⟩) (.leaf ⟨3871,-739,-2655,6602,1313⟩)) (.branch (.leaf ⟨3875,-752,-2673,6603,1322⟩) (.leaf ⟨3879,-755,-2692,6573,1306⟩) (.leaf ⟨3875,-742,-2674,6573,1298⟩) (.leaf ⟨3879,-745,-2694,6541,1279⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202313 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02023130 box02023131 box02023132 box02023133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202320 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1472,1504⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3807,-668,-2323,6812,1249⟩) (.outside) (.leaf ⟨3808,-651,-2326,6787,1239⟩)) (.branch (.leaf ⟨3816,-674,-2357,6802,1269⟩) (.leaf ⟨3824,-680,-2391,6789,1288⟩) (.leaf ⟨3817,-657,-2360,6775,1257⟩) (.leaf ⟨3825,-662,-2394,6760,1274⟩)) (.branch (.outside) (.leaf ⟨3809,-634,-2328,6761,1226⟩) (.outside) (.leaf ⟨3810,-617,-2331,6731,1211⟩)) (.branch (.leaf ⟨3818,-640,-2362,6746,1243⟩) (.leaf ⟨3827,-645,-2397,6728,1256⟩) (.leaf ⟨3819,-623,-2365,6714,1225⟩) (.branch (.leaf ⟨3809,-631,-2390,6718,1247⟩) (.leaf ⟨3813,-633,-2407,6707,1253⟩) (.leaf ⟨3809,-622,-2391,6701,1238⟩) (.leaf ⟨3814,-625,-2409,6689,1241⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202321 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023210 box02023211 box02023212 box02023213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202322 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1504,1536⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.branch (.outside) (.leaf ⟨3797,-606,-2341,6712,1209⟩) (.outside) (.leaf ⟨3797,-598,-2342,6695,1200⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3801,-608,-2358,6703,1216⟩) (.leaf ⟨3805,-611,-2375,6694,1222⟩) (.leaf ⟨3802,-600,-2359,6685,1205⟩) (.leaf ⟨3806,-602,-2376,6675,1210⟩)) (.branch (.leaf ⟨3810,-613,-2393,6682,1226⟩) (.leaf ⟨3814,-616,-2410,6670,1230⟩) (.leaf ⟨3810,-605,-2394,6663,1214⟩) (.leaf ⟨3815,-607,-2411,6649,1216⟩)) (.branch (.leaf ⟨3802,-591,-2361,6667,1194⟩) (.leaf ⟨3807,-594,-2378,6655,1197⟩) (.leaf ⟨3803,-583,-2362,6647,1181⟩) (.leaf ⟨3807,-585,-2379,6635,1184⟩)) (.branch (.leaf ⟨3811,-596,-2395,6642,1200⟩) (.leaf ⟨3815,-598,-2412,6628,1202⟩) (.leaf ⟨3811,-587,-2396,6621,1186⟩) (.leaf ⟨3816,-590,-2414,6605,1185⟩))) (.outside) (.branch (.branch (.leaf ⟨3803,-574,-2363,6627,1167⟩) (.leaf ⟨3807,-576,-2380,6613,1170⟩) (.leaf ⟨3804,-566,-2364,6604,1152⟩) (.leaf ⟨3808,-568,-2381,6590,1153⟩)) (.branch (.leaf ⟨3812,-579,-2397,6598,1169⟩) (.leaf ⟨3816,-581,-2415,6581,1168⟩) (.leaf ⟨3812,-570,-2398,6574,1152⟩) (.leaf ⟨3817,-572,-2416,6555,1148⟩)) (.branch (.leaf ⟨3804,-557,-2365,6581,1135⟩) (.leaf ⟨3808,-559,-2382,6565,1135⟩) (.outside) (.leaf ⟨3809,-551,-2383,6538,1115⟩)) (.branch (.leaf ⟨3813,-561,-2399,6547,1132⟩) (.leaf ⟨3817,-563,-2417,6528,1128⟩) (.leaf ⟨3814,-553,-2400,6519,1110⟩) (.leaf ⟨3818,-555,-2418,6498,1105⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202323 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023230 box02023231 box02023232 box02023233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202330 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023300 box02023301 box02023302 box02023303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202331 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02023310 box02023311 box02023312 box02023313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202332 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023320 box02023321 box02023322 box02023323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202333 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1504,1536⟩⟩ :=
  covered_branch box02023330 box02023331 box02023332 box02023333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203000 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1280,1312⟩⟩ :=
  ⟨(.branch (.leaf ⟨3944,-1258,-2789,7223,1743⟩) (.branch (.leaf ⟨3925,-1290,-2848,7235,1790⟩) (.leaf ⟨3934,-1305,-2891,7233,1818⟩) (.leaf ⟨3927,-1269,-2855,7212,1787⟩) (.leaf ⟨3935,-1283,-2898,7209,1814⟩)) (.branch (.leaf ⟨3911,-1220,-2779,7194,1727⟩) (.leaf ⟨3919,-1234,-2820,7192,1756⟩) (.leaf ⟨3912,-1200,-2786,7172,1725⟩) (.leaf ⟨3920,-1213,-2827,7169,1752⟩)) (.branch (.leaf ⟨3928,-1248,-2862,7188,1783⟩) (.leaf ⟨3936,-1262,-2905,7183,1808⟩) (.leaf ⟨3929,-1227,-2869,7163,1777⟩) (.leaf ⟨3938,-1240,-2912,7156,1800⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203001 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1280,1312⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3942,-1319,-2934,7229,1845⟩) (.leaf ⟨3951,-1334,-2978,7223,1870⟩) (.leaf ⟨3944,-1298,-2941,7203,1839⟩) (.leaf ⟨3952,-1312,-2985,7195,1861⟩)) (.branch (.leaf ⟨3959,-1350,-3022,7215,1892⟩) (.leaf ⟨3968,-1365,-3067,7202,1909⟩) (.leaf ⟨3961,-1327,-3030,7183,1880⟩) (.leaf ⟨3969,-1342,-3075,7167,1894⟩)) (.branch (.leaf ⟨3945,-1276,-2948,7175,1831⟩) (.leaf ⟨3953,-1290,-2992,7164,1850⟩) (.leaf ⟨3946,-1254,-2955,7145,1820⟩) (.leaf ⟨3955,-1268,-2999,7131,1836⟩)) (.branch (.leaf ⟨3962,-1305,-3037,7149,1865⟩) (.leaf ⟨3971,-1319,-3082,7129,1874⟩) (.leaf ⟨3963,-1282,-3044,7112,1847⟩) (.leaf ⟨3972,-1296,-3090,7087,1851⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203002 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1312,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3913,-1179,-2792,7149,1721⟩) (.leaf ⟨3922,-1192,-2834,7144,1746⟩) (.leaf ⟨3915,-1159,-2799,7125,1716⟩) (.leaf ⟨3923,-1171,-2840,7118,1739⟩)) (.branch (.leaf ⟨3930,-1205,-2876,7137,1770⟩) (.leaf ⟨3939,-1219,-2919,7127,1790⟩) (.leaf ⟨3932,-1184,-2882,7109,1760⟩) (.leaf ⟨3940,-1197,-2925,7096,1778⟩)) (.branch (.leaf ⟨3916,-1138,-2805,7100,1709⟩) (.leaf ⟨3924,-1150,-2846,7091,1731⟩) (.leaf ⟨3917,-1117,-2811,7074,1701⟩) (.leaf ⟨3926,-1129,-2853,7062,1719⟩)) (.branch (.leaf ⟨3933,-1163,-2889,7078,1749⟩) (.leaf ⟨3941,-1175,-2932,7062,1763⟩) (.leaf ⟨3934,-1141,-2895,7046,1734⟩) (.leaf ⟨3943,-1154,-2938,7025,1744⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203003 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1312,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3947,-1232,-2962,7113,1807⟩) (.leaf ⟨3956,-1246,-3006,7095,1819⟩) (.leaf ⟨3949,-1210,-2969,7078,1791⟩) (.leaf ⟨3957,-1224,-3013,7056,1798⟩)) (.branch (.leaf ⟨3965,-1260,-3051,7071,1824⟩) (.leaf ⟨3973,-1273,-3097,7041,1822⟩) (.leaf ⟨3966,-1237,-3058,7027,1797⟩) (.leaf ⟨3975,-1251,-3104,6990,1788⟩)) (.branch (.leaf ⟨3950,-1188,-2975,7040,1771⟩) (.leaf ⟨3959,-1201,-3020,7013,1772⟩) (.leaf ⟨3951,-1166,-2982,6999,1747⟩) (.leaf ⟨3960,-1179,-3026,6965,1742⟩)) (.branch (.leaf ⟨3967,-1214,-3065,6978,1765⟩) (.leaf ⟨3976,-1228,-3110,6933,1747⟩) (.leaf ⟨3969,-1192,-3071,6923,1726⟩) (.leaf ⟨3977,-1205,-3117,6871,1699⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203010 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1280,1312⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3976,-1380,-3113,7186,1922⟩) (.leaf ⟨3984,72,-2368,7163,1929⟩) (.leaf ⟨3978,-1357,-3121,7146,1901⟩) (.leaf ⟨3986,-1372,-3167,7118,1902⟩)) (.branch (.leaf ⟨3991,214,-2314,7135,1928⟩) (.leaf ⟨3999,366,-2254,7098,1917⟩) (.leaf ⟨3994,380,-2248,7083,1894⟩) (.leaf ⟨4001,539,-2183,7039,1874⟩)) (.branch (.leaf ⟨3979,-1334,-3128,7102,1877⟩) (.leaf ⟨3988,-1349,-3175,7068,1870⟩) (.leaf ⟨3981,-1311,-3136,7054,1846⟩) (.leaf ⟨3989,-1325,-3182,7014,1832⟩)) (.branch (.leaf ⟨3996,-1364,-3223,7026,1853⟩) (.leaf ⟨4003,720,-2107,6973,1824⟩) (.leaf ⟨3997,734,-2102,6963,1805⟩) (.leaf ⟨4004,906,-2027,6900,1765⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203011 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1280,1312⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4006,527,-2186,7051,1895⟩) (.leaf ⟨4013,696,-2112,6993,1859⟩) (.leaf ⟨4008,707,-2110,6983,1842⟩) (.leaf ⟨4015,882,-2031,6915,1793⟩)) (.branch (.leaf ⟨4020,872,-2031,6921,1806⟩) (.leaf ⟨4026,1054,-1944,6835,1735⟩) (.leaf ⟨4021,1063,-1946,6832,1727⟩) (.leaf ⟨4027,1249,-1855,6732,1641⟩)) (.branch (.leaf ⟨4010,893,-2030,6907,1779⟩) (.leaf ⟨4016,1073,-1946,6828,1718⟩) (.leaf ⟨4011,1084,-1946,6824,1707⟩) (.leaf ⟨4017,1268,-1859,6732,1632⟩)) (.branch (.leaf ⟨4022,1258,-1858,6732,1637⟩) (.leaf ⟨4027,1446,-1764,6619,1535⟩) (.leaf ⟨4022,1455,-1767,6623,1535⟩) (.leaf ⟨4028,1643,-1671,6493,1414⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203012 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1312,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3982,-1288,-3143,7002,1810⟩) (.leaf ⟨3991,-1302,-3190,6953,1786⟩) (.leaf ⟨3983,-1264,-3150,6943,1767⟩) (.leaf ⟨3992,-1278,-3197,6885,1733⟩)) (.branch (.leaf ⟨3999,-1316,-3237,6892,1749⟩) (.leaf ⟨4005,1097,-1944,6820,1697⟩) (.leaf ⟨4000,-1292,-3244,6814,1683⟩) (.leaf ⟨4006,1290,-1857,6730,1617⟩)) (.branch (.leaf ⟨3985,-1241,-3157,6878,1716⟩) (.leaf ⟨3993,-1254,-3204,6810,1671⟩) (.leaf ⟨3986,-1218,-3163,6805,1657⟩) (.leaf ⟨3995,-1231,-3210,6725,1597⟩)) (.branch (.leaf ⟨4001,1303,-1854,6727,1608⟩) (.leaf ⟨4007,1485,-1768,6630,1526⟩) (.leaf ⟨4001,1497,-1766,6632,1521⟩) (.leaf ⟨4007,1679,-1678,6521,1424⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203013 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1312,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4012,1278,-1858,6731,1625⟩) (.leaf ⟨4017,1464,-1769,6627,1534⟩) (.leaf ⟨4012,1474,-1769,6629,1531⟩) (.leaf ⟨4018,1660,-1677,6508,1422⟩)) (.branch (.leaf ⟨4023,1651,-1675,6501,1419⟩) (.leaf ⟨4028,1839,-1577,6356,1280⟩) (.leaf ⟨4022,1846,-1581,6370,1291⟩) (.leaf ⟨4027,2031,-1484,6208,1133⟩)) (.branch (.leaf ⟨4012,1669,-1678,6516,1425⟩) (.leaf ⟨4017,1853,-1584,6381,1299⟩) (.branch (.leaf ⟨4000,1768,-1632,6473,1384⟩) (.leaf ⟨4003,1859,-1586,6405,1321⟩) (.leaf ⟨4000,1864,-1586,6410,1324⟩) (.leaf ⟨4002,1954,-1540,6340,1258⟩)) (.branch (.leaf ⟨4005,1951,-1539,6333,1253⟩) (.leaf ⟨4007,2041,-1491,6256,1179⟩) (.leaf ⟨4005,2044,-1493,6262,1183⟩) (.leaf ⟨4007,2134,-1445,6181,1104⟩))) (.branch (.leaf ⟨4022,2037,-1488,6224,1147⟩) (.branch (.leaf ⟨4015,2126,-1438,6154,1080⟩) (.leaf ⟨4017,2216,-1389,6063,989⟩) (.leaf ⟨4014,2218,-1392,6074,1000⟩) (.leaf ⟨4016,2306,-1344,5979,904⟩)) (.branch (.leaf ⟨4009,2131,-1443,6174,1098⟩) (.leaf ⟨4011,2220,-1395,6085,1010⟩) (.leaf ⟨4009,2222,-1397,6094,1018⟩) (.leaf ⟨4011,2310,-1350,6001,926⟩)) (.branch (.leaf ⟨4013,2308,-1347,5991,916⟩) (.leaf ⟨4015,2395,-1299,5891,816⟩) (.leaf ⟨4013,2396,-1302,5902,827⟩) (.leaf ⟨4014,2481,-1254,5800,723⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203020 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1344,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3918,-1097,-2817,7045,1690⟩) (.leaf ⟨3927,-1108,-2859,7030,1706⟩) (.leaf ⟨3919,-1076,-2822,7015,1677⟩) (.leaf ⟨3928,-1087,-2864,6996,1689⟩)) (.branch (.leaf ⟨3935,-1120,-2901,7010,1716⟩) (.leaf ⟨3944,-1132,-2944,6985,1721⟩) (.leaf ⟨3937,-1099,-2907,6971,1695⟩) (.leaf ⟨3945,-1110,-2950,6941,1694⟩)) (.branch (.leaf ⟨3921,-1055,-2828,6981,1661⟩) (.leaf ⟨3929,-1066,-2870,6958,1669⟩) (.leaf ⟨3922,-1034,-2834,6945,1642⟩) (.leaf ⟨3931,-1045,-2876,6917,1644⟩)) (.branch (.leaf ⟨3938,-1077,-2913,6929,1669⟩) (.leaf ⟨3947,-1089,-2956,6892,1660⟩) (.leaf ⟨3939,-1056,-2918,6882,1638⟩) (.leaf ⟨3948,-1067,-2961,6838,1622⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203021 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1344,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3953,-1144,-2988,6953,1718⟩) (.leaf ⟨3961,-1157,-3032,6913,1705⟩) (.leaf ⟨3954,-1122,-2994,6903,1683⟩) (.leaf ⟨3963,-1134,-3038,6854,1662⟩)) (.branch (.leaf ⟨3970,-1169,-3077,6863,1681⟩) (.leaf ⟨3979,-1181,-3123,6800,1642⟩) (.leaf ⟨3971,-1146,-3084,6795,1627⟩) (.leaf ⟨3980,-1158,-3129,6722,1577⟩)) (.branch (.leaf ⟨3955,-1100,-3000,6847,1642⟩) (.leaf ⟨3964,-1112,-3044,6790,1611⟩) (.leaf ⟨3957,-1078,-3005,6783,1593⟩) (.leaf ⟨3965,-1089,-3050,6717,1551⟩)) (.branch (.leaf ⟨3973,-1123,-3090,6720,1564⟩) (.leaf ⟨3981,-1135,-3135,6636,1501⟩) (.leaf ⟨3974,-1101,-3095,6636,1491⟩) (.branch (.leaf ⟨3965,-1115,-3128,6606,1475⟩) (.leaf ⟨3969,-1121,-3151,6556,1434⟩) (.leaf ⟨3965,-1103,-3131,6559,1432⟩) (.leaf ⟨3970,-1109,-3154,6504,1385⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203022 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1376,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3923,-1013,-2839,6905,1619⟩) (.leaf ⟨3932,-1024,-2881,6872,1614⟩) (.leaf ⟨3924,-992,-2844,6862,1591⟩) (.leaf ⟨3933,-1003,-2886,6821,1580⟩)) (.branch (.leaf ⟨3941,-1034,-2924,6829,1601⟩) (.leaf ⟨3949,-1045,-2967,6778,1576⟩) (.leaf ⟨3942,-1013,-2929,6771,1557⟩) (.leaf ⟨3950,-1023,-2972,6711,1522⟩)) (.branch (.leaf ⟨3926,-971,-2849,6813,1558⟩) (.leaf ⟨3934,-981,-2891,6765,1538⟩) (.leaf ⟨3927,-951,-2854,6759,1518⟩) (.leaf ⟨3936,-960,-2896,6702,1489⟩)) (.branch (.leaf ⟨3943,-991,-2934,6707,1506⟩) (.branch (.leaf ⟨3934,-1004,-2965,6687,1502⟩) (.leaf ⟨3938,-1009,-2987,6651,1478⟩) (.leaf ⟨3934,-993,-2968,6650,1472⟩) (.leaf ⟨3939,-998,-2990,6610,1443⟩)) (.branch (.leaf ⟨3926,-973,-2927,6685,1488⟩) (.leaf ⟨3931,-978,-2948,6649,1464⟩) (.leaf ⟨3927,-962,-2929,6649,1458⟩) (.leaf ⟨3931,-967,-2951,6611,1432⟩)) (.branch (.leaf ⟨3935,-982,-2970,6611,1438⟩) (.leaf ⟨3939,-987,-2992,6569,1407⟩) (.leaf ⟨3936,-971,-2973,6569,1401⟩) (.leaf ⟨3940,-976,-2995,6523,1366⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203023 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1376,1408⟩⟩ :=
  covered_branch box02030230 box02030231 box02030232 box02030233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203030 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1344,1376⟩⟩ :=
  covered_branch box02030300 box02030301 box02030302 box02030303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203031 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1344,1376⟩⟩ :=
  covered_branch box02030310 box02030311 box02030312 box02030313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203032 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1376,1408⟩⟩ :=
  covered_branch box02030320 box02030321 box02030322 box02030323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203033 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1376,1408⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3992,2641,-1193,5717,633⟩) (.leaf ⟨3994,2716,-1150,5608,523⟩) (.leaf ⟨3991,2715,-1154,5624,538⟩) (.leaf ⟨3993,2787,-1112,5511,424⟩)) (.branch (.leaf ⟨3996,2789,-1108,5494,407⟩) (.leaf ⟨3997,2860,-1066,5376,288⟩) (.leaf ⟨3994,2857,-1070,5395,306⟩) (.leaf ⟨3995,2926,-1030,5274,182⟩)) (.branch (.leaf ⟨3990,2785,-1116,5528,440⟩) (.leaf ⟨3991,2854,-1075,5414,324⟩) (.leaf ⟨3988,2851,-1079,5432,341⟩) (.leaf ⟨3990,2918,-1039,5311,218⟩)) (.branch (.leaf ⟨3993,2922,-1034,5291,199⟩) (.leaf ⟨3994,2988,-994,5166,71⟩) (.leaf ⟨3991,2984,-999,5187,92⟩) (.leaf ⟨3992,3047,-961,5058,-40⟩))) (.branch (.branch (.leaf ⟨3998,2929,-1025,5254,163⟩) (.leaf ⟨4000,2996,-984,5123,30⟩) (.leaf ⟨3997,2992,-989,5145,51⟩) (.leaf ⟨3998,3056,-950,5014,-83⟩)) (.leaf ⟨4013,3121,-908,40,-5030⟩) (.leaf ⟨4007,3110,-920,87,-4995⟩) (.leaf ⟨4009,3226,-845,64,-5042⟩)) (.branch (.branch (.leaf ⟨3987,2915,-1043,5330,236⟩) (.leaf ⟨3988,2979,-1004,5207,112⟩) (.leaf ⟨3985,2974,-1009,5228,131⟩) (.leaf ⟨3986,3036,-971,5102,3⟩)) (.leaf ⟨4002,3099,-931,133,-4961⟩) (.branch (.leaf ⟨3983,3031,-976,5123,23⟩) (.leaf ⟨3985,3090,-939,4991,-112⟩) (.leaf ⟨3982,3083,-945,5013,-91⟩) (.leaf ⟨3983,3139,-909,4880,-226⟩)) (.leaf ⟨3998,3198,-871,156,-4972⟩)) (.branch (.leaf ⟨4004,3212,-858,110,-5007⟩) (.leaf ⟨4006,3317,-789,87,-5053⟩) (.leaf ⟨4000,3300,-803,133,-5018⟩) (.leaf ⟨4002,3395,-737,111,-5064⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203100 : BoxCovered ⟨⟨-3328,-3264⟩,⟨1280,1312⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4032,1241,-1852,6730,1642⟩) (.leaf ⟨4037,1431,-1755,6608,1528⟩) (.leaf ⟨4032,1438,-1760,6614,1532⟩) (.leaf ⟨4037,1630,-1661,6475,1399⟩)) (.branch (.leaf ⟨4042,1624,-1655,6464,1388⟩) (.leaf ⟨4047,1816,-1552,6297,1221⟩) (.leaf ⟨4042,1821,-1560,6314,1240⟩) (.leaf ⟨4046,2011,-1456,6131,1056⟩)) (.branch (.leaf ⟨4033,1636,-1667,6484,1407⟩) (.leaf ⟨4037,1826,-1567,6330,1256⟩) (.leaf ⟨4032,1832,-1573,6345,1270⟩) (.leaf ⟨4037,2020,-1472,6171,1098⟩)) (.branch (.leaf ⟨4042,2015,-1464,6151,1077⟩) (.leaf ⟨4045,2201,-1361,5953,876⟩) (.leaf ⟨4041,2205,-1370,5977,901⟩) (.leaf ⟨4044,2385,-1267,5761,681⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203101 : BoxCovered ⟨⟨-3264,-3200⟩,⟨1280,1312⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4051,2006,-1447,6108,1030⟩) (.leaf ⟨4054,2194,-1341,5898,816⟩) (.leaf ⟨4050,2198,-1351,5925,846⟩) (.leaf ⟨4053,2380,-1246,5698,613⟩)) (.branch (.leaf ⟨4058,2377,-1235,5663,574⟩) (.leaf ⟨4061,2555,-1130,5408,312⟩) (.leaf ⟨4056,2557,-1143,5448,357⟩) (.leaf ⟨4059,2727,-1040,5179,80⟩)) (.branch (.leaf ⟨4049,2383,-1257,5729,647⟩) (.leaf ⟨4052,2559,-1155,5485,396⟩) (.leaf ⟨4047,2560,-1166,5522,437⟩) (.leaf ⟨4050,2728,-1066,5262,171⟩)) (.branch (.leaf ⟨4055,2728,-1054,5220,125⟩) (.leaf ⟨4057,2889,-955,4939,-161⟩) (.leaf ⟨4053,2888,-968,4983,-114⟩) (.leaf ⟨4055,3040,-874,4691,-411⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203102 : BoxCovered ⟨⟨-3328,-3264⟩,⟨1312,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4032,2025,-1478,6190,1117⟩) (.leaf ⟨4036,2209,-1378,6001,927⟩) (.leaf ⟨4031,2213,-1385,6024,950⟩) (.leaf ⟨4035,2391,-1285,5817,741⟩)) (.branch (.leaf ⟨4040,2388,-1277,5788,711⟩) (.leaf ⟨4043,2562,-1177,5555,473⟩) (.leaf ⟨4038,2563,-1187,5590,509⟩) (.leaf ⟨4041,2728,-1089,5340,254⟩)) (.branch (.branch (.leaf ⟨4019,2305,-1340,5966,892⟩) (.leaf ⟨4020,2392,-1291,5865,790⟩) (.leaf ⟨4018,2394,-1295,5877,802⟩) (.leaf ⟨4020,2479,-1247,5770,693⟩)) (.leaf ⟨4033,2564,-1196,5623,543⟩) (.branch (.leaf ⟨4017,2480,-1250,5785,708⟩) (.leaf ⟨4019,2564,-1203,5673,595⟩) (.leaf ⟨4016,2564,-1207,5690,611⟩) (.leaf ⟨4017,2646,-1160,5576,496⟩)) (.leaf ⟨4031,2726,-1110,5416,332⟩)) (.branch (.leaf ⟨4036,2727,-1100,5379,294⟩) (.leaf ⟨4039,2883,-1007,5114,24⟩) (.leaf ⟨4034,2880,-1018,5156,67⟩) (.leaf ⟨4036,3026,-929,4881,-214⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203103 : BoxCovered ⟨⟨-3264,-3200⟩,⟨1312,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4046,2728,-1078,5300,212⟩) (.leaf ⟨4048,2887,-982,5029,-65⟩) (.leaf ⟨4043,2885,-994,5074,-19⟩) (.leaf ⟨4046,3035,-902,4787,-311⟩)) (.branch (.leaf ⟨4050,3038,-888,4741,-359⟩) (.leaf ⟨4052,3179,-798,4439,-664⟩) (.leaf ⟨4048,3175,-813,4488,-614⟩) (.leaf ⟨4050,3306,-727,4179,-925⟩)) (.branch (.leaf ⟨4041,3031,-915,4835,-262⟩) (.leaf ⟨4043,3169,-828,4540,-561⟩) (.leaf ⟨4038,3163,-842,4590,-510⟩) (.leaf ⟨4040,3291,-759,4287,-817⟩)) (.branch (.leaf ⟨4045,3299,-743,4234,-870⟩) (.leaf ⟨4047,3419,-662,3920,-1186⟩) (.leaf ⟨4042,3410,-679,3976,-1131⟩) (.leaf ⟨4043,3520,-603,3663,-1444⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203110 : BoxCovered ⟨⟨-3200,-3136⟩,⟨1280,1312⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4063,2725,-1027,5136,34⟩) (.leaf ⟨4066,2888,-926,4845,-263⟩) (.leaf ⟨4061,2889,-941,4894,-210⟩) (.leaf ⟨4063,3042,-844,4595,-512⟩)) (.branch (.leaf ⟨4068,3042,-829,4542,-568⟩) (.leaf ⟨4069,3187,-734,4232,-878⟩) (.leaf ⟨4065,3187,-751,4284,-824⟩) (.leaf ⟨4067,3322,-661,3966,-1141⟩)) (.branch (.leaf ⟨4059,3041,-859,4643,-461⟩) (.leaf ⟨4061,3185,-767,4336,-771⟩) (.leaf ⟨4057,3183,-782,4386,-719⟩) (.leaf ⟨4058,3316,-695,4075,-1030⟩)) (.branch (.leaf ⟨4063,3320,-678,4019,-1087⟩) (.leaf ⟨4064,3445,-593,3702,-1401⟩) (.leaf ⟨4060,3440,-610,3756,-1348⟩) (.leaf ⟨4061,3555,-530,3438,-1661⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203111 : BoxCovered ⟨⟨-3136,-3072⟩,⟨1280,1312⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4071,3324,-644,3912,-1195⟩) (.leaf ⟨4072,3451,-557,3593,-1509⟩) (.leaf ⟨4068,3448,-575,3647,-1455⟩) (.leaf ⟨4070,3565,-493,3325,-1771⟩)) (.branch (.leaf ⟨4074,3568,-474,3270,-1824⟩) (.leaf ⟨4075,3677,-395,2955,-2129⟩) (.leaf ⟨4071,3673,-415,3009,-2077⟩) (.leaf ⟨4072,3773,-340,2700,-2376⟩)) (.branch (.leaf ⟨4066,3561,-512,3380,-1717⟩) (.leaf ⟨4067,3668,-434,3064,-2025⟩) (.leaf ⟨4063,3661,-454,3119,-1974⟩) (.leaf ⟨4064,3759,-381,2809,-2276⟩)) (.branch (.leaf ⟨4068,3767,-360,2754,-2326⟩) (.leaf ⟨4069,3858,-290,2453,-2617⟩) (.leaf ⟨4065,3849,-311,2507,-2569⟩) (.leaf ⟨4066,3931,-245,2215,-2851⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203112 : BoxCovered ⟨⟨-3200,-3136⟩,⟨1312,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4054,3311,-711,4128,-977⟩) (.leaf ⟨4056,3434,-628,3810,-1294⟩) (.leaf ⟨4051,3427,-645,3867,-1238⟩) (.leaf ⟨4053,3540,-567,3547,-1555⟩)) (.branch (.leaf ⟨4057,3548,-549,3493,-1608⟩) (.leaf ⟨4058,3653,-473,3178,-1918⟩) (.leaf ⟨4054,3643,-492,3232,-1866⟩) (.leaf ⟨4055,3739,-421,2921,-2172⟩)) (.branch (.leaf ⟨4048,3530,-585,3605,-1499⟩) (.leaf ⟨4049,3633,-512,3291,-1811⟩) (.leaf ⟨4045,3621,-531,3345,-1759⟩) (.leaf ⟨4046,3713,-461,3034,-2067⟩)) (.branch (.leaf ⟨4051,3727,-441,2976,-2121⟩) (.leaf ⟨4052,3813,-374,2672,-2419⟩) (.leaf ⟨4047,3798,-395,2730,-2367⟩) (.leaf ⟨4048,3876,-332,2434,-2658⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203113 : BoxCovered ⟨⟨-3136,-3072⟩,⟨1312,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4059,3750,-401,2867,-2222⟩) (.leaf ⟨4060,3838,-332,2564,-2517⟩) (.leaf ⟨4056,3826,-353,2618,-2469⟩) (.leaf ⟨4057,3907,-288,2324,-2755⟩)) (.branch (.leaf ⟨4061,3920,-266,2271,-2802⟩) (.leaf ⟨4062,3994,-203,1991,-3073⟩) (.leaf ⟨4058,3980,-226,2042,-3029⟩) (.leaf ⟨4059,4047,-167,1774,-3290⟩)) (.branch (.leaf ⟨4053,3892,-310,2377,-2708⟩) (.leaf ⟨4054,3964,-249,2094,-2984⟩) (.leaf ⟨4049,3947,-272,2150,-2936⟩) (.leaf ⟨4050,4012,-214,1879,-3202⟩)) (.leaf ⟨4073,4082,-145,1543,-3522⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203120 : BoxCovered ⟨⟨-3328,-3264⟩,⟨1344,1376⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4015,2646,-1164,5591,511⟩) (.leaf ⟨4016,2725,-1118,5474,391⟩) (.leaf ⟨4014,2724,-1122,5490,407⟩) (.leaf ⟨4015,2801,-1077,5368,283⟩)) (.leaf ⟨4029,2877,-1029,5197,109⟩) (.branch (.leaf ⟨4012,2800,-1082,5388,303⟩) (.leaf ⟨4014,2874,-1037,5260,172⟩) (.leaf ⟨4011,2872,-1042,5280,193⟩) (.leaf ⟨4012,2944,-999,5151,61⟩)) (.leaf ⟨4026,3015,-953,4971,-122⟩)) (.branch (.leaf ⟨4031,3021,-941,4927,-167⟩) (.leaf ⟨4033,3156,-856,4640,-460⟩) (.leaf ⟨4028,3149,-870,4688,-411⟩) (.leaf ⟨4030,3273,-789,4392,-712⟩)) (.branch (.leaf ⟨4021,3009,-965,-31,-5054⟩) (.leaf ⟨4023,3140,-883,4736,-363⟩) (.leaf ⟨4018,3131,-895,-7,-5066⟩) (.leaf ⟨4020,3251,-818,4493,-612⟩)) (.branch (.leaf ⟨4025,3263,-804,4443,-661⟩) (.leaf ⟨4027,3376,-728,4139,-969⟩) (.leaf ⟨4022,3363,-744,4193,-917⟩) (.leaf ⟨4024,3466,-673,3884,-1229⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203121 : BoxCovered ⟨⟨-3264,-3200⟩,⟨1344,1376⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4035,3283,-774,4340,-764⟩) (.leaf ⟨4037,3400,-696,4031,-1076⟩) (.leaf ⟨4032,3388,-712,4085,-1022⟩) (.leaf ⟨4034,3495,-638,3773,-1337⟩)) (.branch (.leaf ⟨4039,3508,-621,3716,-1392⟩) (.leaf ⟨4040,3607,-549,3403,-1704⟩) (.leaf ⟨4035,3593,-568,3461,-1650⟩) (.leaf ⟨4037,3683,-501,3147,-1962⟩)) (.branch (.leaf ⟨4029,3481,-656,3829,-1283⟩) (.leaf ⟨4030,3577,-587,3519,-1595⟩) (.leaf ⟨4025,3560,-605,3576,-1541⟩) (.leaf ⟨4027,3647,-540,3264,-1854⟩)) (.branch (.leaf ⟨4032,3665,-521,3206,-1908⟩) (.leaf ⟨4033,3746,-458,2900,-2212⟩) (.leaf ⟨4028,3726,-478,2958,-2159⟩) (.leaf ⟨4029,4166,-293,2660,-2456⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203122 : BoxCovered ⟨⟨-3328,-3264⟩,⟨1376,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4015,3239,-832,17,-5077⟩) (.leaf ⟨4017,3349,-759,4245,-866⟩) (.leaf ⟨4012,3334,-774,41,-5089⟩) (.leaf ⟨4013,3432,-706,3997,-1121⟩)) (.branch (.leaf ⟨4019,3450,-689,3939,-1176⟩) (.leaf ⟨4020,3542,-623,3632,-1487⟩) (.leaf ⟨4015,3523,-641,3689,-1433⟩) (.leaf ⟨4017,3607,-578,3379,-1746⟩)) (.branch (.leaf ⟨4008,3414,-722,4051,-1069⟩) (.leaf ⟨4010,3503,-658,3745,-1380⟩) (.leaf ⟨4004,3482,-675,3804,-1324⟩) (.leaf ⟨4006,3562,-615,3497,-1636⟩)) (.branch (.leaf ⟨4011,3585,-597,3440,-1689⟩) (.leaf ⟨4013,3659,-538,3133,-1999⟩) (.leaf ⟨4007,3959,-442,3194,-1943⟩) (.leaf ⟨4009,3702,-503,2893,-2247⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203123 : BoxCovered ⟨⟨-3264,-3200⟩,⟨1376,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4022,3627,-559,3321,-1800⟩) (.leaf ⟨4023,3705,-499,3017,-2106⟩) (.leaf ⟨4018,3683,-519,3075,-2052⟩) (.leaf ⟨4019,4076,-349,2776,-2352⟩)) (.branch (.leaf ⟨4024,4121,-322,2718,-2404⟩) (.leaf ⟨4026,3841,-384,2426,-2695⟩) (.leaf ⟨4021,3816,-406,2484,-2645⟩) (.leaf ⟨4022,3874,-353,2205,-2923⟩)) (.branch (.leaf ⟨4014,3728,-482,2834,-2300⟩) (.leaf ⟨4015,4056,-337,2544,-2591⟩) (.leaf ⟨4010,3763,-450,2602,-2540⟩) (.leaf ⟨4011,4036,-324,2322,-2823⟩)) (.branch (.leaf ⟨4017,3847,-376,2262,-2875⟩) (.leaf ⟨4018,3900,-325,1996,-3142⟩) (.leaf ⟨4013,3870,-349,2052,-3095⟩) (.leaf ⟨4014,4086,-245,1800,-3351⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203200 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032000 box02032001 box02032002 box02032003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203201 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032010 box02032011 box02032012 box02032013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203202 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02032020 box02032021 box02032022 box02032023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203203 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1440,1472⟩⟩ :=
  covered_branch box02032030 box02032031 box02032032 box02032033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203210 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1408,1440⟩⟩ :=
  covered_branch box02032100 box02032101 box02032102 box02032103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203211 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1408,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3993,3182,-883,201,-4939⟩) (.leaf ⟨3995,3282,-817,178,-4984⟩) (.leaf ⟨3989,3264,-830,223,-4950⟩) (.leaf ⟨3991,3354,-768,201,-4995⟩)) (.branch (.leaf ⟨3997,3375,-753,156,-5029⟩) (.leaf ⟨3999,3460,-692,3859,-1272⟩) (.leaf ⟨3993,3437,-708,179,-5040⟩) (.leaf ⟨3994,3840,-531,3617,-1523⟩)) (.branch (.leaf ⟨3985,3332,-782,245,-4961⟩) (.leaf ⟨3987,3413,-724,223,-5006⟩) (.leaf ⟨3981,3388,-740,267,-4972⟩) (.leaf ⟨3983,3460,-685,3733,-1415⟩)) (.branch (.leaf ⟨3989,3487,-668,3674,-1471⟩) (.leaf ⟨3990,3821,-517,3374,-1777⟩) (.leaf ⟨3985,3527,-633,3432,-1724⟩) (.leaf ⟨3986,3803,-504,3136,-2027⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203212 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1440,1472⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3954,3581,-757,5087,-31⟩) (.leaf ⟨3955,3596,-739,4961,-159⟩) (.leaf ⟨3952,3573,-750,4984,-139⟩) (.leaf ⟨3953,3588,-732,4854,-271⟩)) (.leaf ⟨3971,3202,-868,354,-4854⟩) (.leaf ⟨3964,3179,-880,397,-4823⟩) (.leaf ⟨3967,3260,-824,375,-4865⟩)) (.branch (.leaf ⟨3973,3285,-811,332,-4896⟩) (.leaf ⟨3975,3362,-755,311,-4939⟩) (.leaf ⟨3969,3335,-770,354,-4907⟩) (.leaf ⟨3971,3404,-718,332,-4950⟩)) (.branch (.leaf ⟨3960,3549,-715,418,-4834⟩) (.leaf ⟨3962,3579,-680,396,-4875⟩) (.leaf ⟨3956,3279,-798,438,-4845⟩) (.leaf ⟨3958,3561,-665,417,-4886⟩)) (.branch (.leaf ⟨3964,3608,-644,375,-4917⟩) (.leaf ⟨3966,3636,-609,354,-4960⟩) (.leaf ⟨3960,3590,-630,396,-4928⟩) (.leaf ⟨3962,3619,-595,3383,-1800⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203213 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1440,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3977,3433,-702,289,-4983⟩) (.leaf ⟨3979,3497,-650,3493,-1667⟩) (.leaf ⟨3973,3467,-668,3554,-1611⟩) (.leaf ⟨3975,3525,-619,3256,-1917⟩)) (.branch (.leaf ⟨3980,3757,-527,3197,-1970⟩) (.leaf ⟨3982,3784,-490,2904,-2271⟩) (.leaf ⟨3976,3738,-514,2966,-2216⟩) (.leaf ⟨3978,3765,-477,2680,-2509⟩)) (.branch (.leaf ⟨3968,3665,-573,3321,-1857⟩) (.leaf ⟨3970,3692,-536,3028,-2159⟩) (.leaf ⟨3964,3647,-559,3091,-2102⟩) (.leaf ⟨3966,3674,-523,2805,-2398⟩)) (.branch (.leaf ⟨3972,3720,-500,2742,-2454⟩) (.leaf ⟨3974,3747,-463,2466,-2739⟩) (.leaf ⟨3968,3702,-486,2528,-2685⟩) (.leaf ⟨3970,3643,-481,2263,-2960⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203220 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1472,1504⟩⟩ :=
  covered_branch box02032200 box02032201 box02032202 box02032203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203221 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1472,1504⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3927,2989,-992,5260,124⟩) (.leaf ⟨3928,3406,-816,5145,8⟩) (.leaf ⟨3925,3020,-969,5166,26⟩) (.leaf ⟨3926,3398,-808,5047,-94⟩)) (.branch (.leaf ⟨3929,3421,-799,5024,-114⟩) (.leaf ⟨3931,3437,-782,4896,-245⟩) (.leaf ⟨3927,3413,-791,4923,-220⟩) (.leaf ⟨3928,3428,-775,4795,-351⟩)) (.branch (.leaf ⟨3922,3374,-817,5072,-72⟩) (.leaf ⟨3924,3389,-800,4946,-199⟩) (.leaf ⟨3920,3366,-809,4973,-175⟩) (.leaf ⟨3922,3381,-793,4844,-306⟩)) (.leaf ⟨3940,3408,-772,542,-4745⟩)) (.branch (.leaf ⟨3947,3455,-753,501,-4774⟩) (.leaf ⟨3949,3485,-719,480,-4814⟩) (.leaf ⟨3943,3220,-825,521,-4785⟩) (.leaf ⟨3945,3468,-705,500,-4825⟩)) (.branch (.leaf ⟨3934,3124,-885,583,-4717⟩) (.leaf ⟨3936,3392,-757,562,-4756⟩) (.leaf ⟨3929,3345,-774,602,-4728⟩) (.leaf ⟨3932,3215,-806,581,-4767⟩)) (.branch (.leaf ⟨3939,3248,-793,541,-4795⟩) (.leaf ⟨3941,3304,-748,520,-4835⟩) (.leaf ⟨3934,3405,-709,561,-4806⟩) (.leaf ⟨3937,3319,-721,540,-4846⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203222 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1504,1536⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3898,3201,-896,5425,263⟩) (.leaf ⟨3899,3217,-881,5321,160⟩) (.leaf ⟨3895,3193,-888,5343,179⟩) (.leaf ⟨3897,3209,-873,5233,69⟩)) (.branch (.leaf ⟨3901,3232,-865,5209,49⟩) (.leaf ⟨3902,3248,-850,5095,-66⟩) (.leaf ⟨3899,3225,-857,5117,-47⟩) (.leaf ⟨3900,3240,-842,4999,-166⟩)) (.branch (.leaf ⟨3893,3186,-880,5256,89⟩) (.leaf ⟨3895,3201,-865,5142,-26⟩) (.leaf ⟨3891,3178,-872,5166,-4⟩) (.leaf ⟨3893,3194,-857,5048,-123⟩)) (.branch (.leaf ⟨3896,3217,-850,5026,-142⟩) (.leaf ⟨3898,3233,-834,4902,-268⟩) (.leaf ⟨3894,3209,-842,4929,-243⟩) (.leaf ⟨3896,3225,-826,4803,-373⟩))) (.branch (.leaf ⟨3920,3064,-906,663,-4663⟩) (.leaf ⟨3922,3298,-791,642,-4700⟩) (.leaf ⟨3915,3252,-807,682,-4673⟩) (.leaf ⟨3918,3283,-776,661,-4711⟩)) (.branch (.branch (.leaf ⟨3889,3171,-864,5074,-100⟩) (.leaf ⟨3890,3186,-849,4957,-219⟩) (.leaf ⟨3887,3163,-856,4980,-199⟩) (.leaf ⟨3888,3179,-841,4860,-321⟩)) (.leaf ⟨3908,3206,-822,721,-4647⟩) (.leaf ⟨3901,3160,-837,760,-4621⟩) (.leaf ⟨3904,3076,-856,739,-4657⟩)) (.branch (.leaf ⟨3911,3237,-792,700,-4684⟩) (.leaf ⟨3914,3161,-805,680,-4721⟩) (.leaf ⟨3907,3124,-818,719,-4694⟩) (.leaf ⟨3909,3251,-745,699,-4731⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203223 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1504,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3925,3329,-759,621,-4738⟩) (.leaf ⟨3927,3359,-727,601,-4777⟩) (.leaf ⟨3921,3198,-791,640,-4749⟩) (.leaf ⟨3923,3343,-712,620,-4787⟩)) (.branch (.leaf ⟨3930,3389,-694,580,-4816⟩) (.leaf ⟨3932,3418,-661,560,-4856⟩) (.leaf ⟨3926,3290,-713,600,-4826⟩) (.leaf ⟨3928,3401,-646,3196,-2045⟩)) (.branch (.leaf ⟨3916,3297,-729,660,-4759⟩) (.leaf ⟨3919,3251,-728,639,-4797⟩) (.leaf ⟨3912,3281,-714,679,-4769⟩) (.leaf ⟨3915,3253,-706,659,-4807⟩)) (.branch (.leaf ⟨3921,3356,-665,3265,-1982⟩) (.leaf ⟨3924,3331,-654,2983,-2279⟩) (.leaf ⟨3917,3340,-650,3053,-2215⟩) (.leaf ⟨3920,3328,-634,2779,-2506⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203230 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1472,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3952,3313,-764,459,-4855⟩) (.leaf ⟨3954,3371,-718,438,-4896⟩) (.leaf ⟨3947,3498,-671,479,-4865⟩) (.leaf ⟨3950,3391,-689,459,-4907⟩)) (.branch (.leaf ⟨3956,3573,-616,3446,-1743⟩) (.leaf ⟨3958,3601,-580,3154,-2045⟩) (.leaf ⟨3952,3439,-646,3217,-1988⟩) (.leaf ⟨3954,3485,-604,2931,-2285⟩)) (.branch (.leaf ⟨3943,3480,-656,500,-4876⟩) (.leaf ⟨3945,3509,-622,3284,-1926⟩) (.leaf ⟨3939,3366,-680,3348,-1868⟩) (.leaf ⟨3941,3492,-608,3062,-2166⟩)) (.branch (.leaf ⟨3948,3447,-622,2995,-2228⟩) (.leaf ⟨3950,3489,-582,2717,-2518⟩) (.leaf ⟨3943,3520,-573,2784,-2458⟩) (.leaf ⟨3946,3489,-562,2512,-2743⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203231 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1472,1504⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3960,3629,-545,2868,-2342⟩) (.leaf ⟨3962,3656,-509,2590,-2630⟩) (.leaf ⟨3956,3527,-563,2653,-2574⟩) (.leaf ⟨3958,3567,-522,2387,-2853⟩)) (.branch (.leaf ⟨3964,3683,-473,2324,-2906⟩) (.leaf ⟨3966,3643,-461,2072,-3170⟩) (.leaf ⟨3960,3604,-482,2133,-3118⟩) (.leaf ⟨3962,3640,-443,1895,-3369⟩)) (.branch (.leaf ⟨3952,3528,-542,2449,-2798⟩) (.leaf ⟨3954,3565,-503,2194,-3065⟩) (.leaf ⟨3948,3525,-523,2257,-3012⟩) (.leaf ⟨3950,3560,-485,2015,-3267⟩)) (.branch (.leaf ⟨3956,3600,-464,1955,-3319⟩) (.leaf ⟨3958,3633,-425,1731,-3556⟩) (.leaf ⟨3952,3593,-447,1789,-3508⟩) (.leaf ⟨3954,3624,-409,1580,-3732⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203232 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1504,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3935,3371,-658,3127,-2108⟩) (.leaf ⟨3937,3411,-619,2849,-2400⟩) (.leaf ⟨3931,3371,-637,2914,-2342⟩) (.leaf ⟨3933,3409,-599,2644,-2626⟩)) (.branch (.leaf ⟨3939,3503,-559,2579,-2684⟩) (.leaf ⟨3942,3485,-543,2319,-2958⟩) (.leaf ⟨3935,3486,-545,2386,-2900⟩) (.leaf ⟨3938,3478,-525,2138,-3162⟩)) (.branch (.leaf ⟨3926,3413,-599,2712,-2565⟩) (.leaf ⟨3929,3404,-581,2450,-2843⟩) (.leaf ⟨3922,3397,-585,2518,-2783⟩) (.leaf ⟨3925,3396,-563,2268,-3051⟩)) (.branch (.leaf ⟨3931,3437,-544,2204,-3106⟩) (.leaf ⟨3933,3496,-497,1973,-3354⟩) (.leaf ⟨3927,3428,-528,2035,-3301⟩) (.leaf ⟨3929,3479,-484,1817,-3536⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203233 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1504,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3944,3519,-505,2076,-3215⟩) (.leaf ⟨3946,3552,-468,1849,-3458⟩) (.leaf ⟨3940,3511,-488,1909,-3408⟩) (.leaf ⟨3942,3542,-452,1696,-3637⟩)) (.branch (.leaf ⟨3948,3583,-430,1638,-3685⟩) (.leaf ⟨3950,3614,-393,1444,-3897⟩) (.leaf ⟨3944,3572,-415,1500,-3851⟩) (.leaf ⟨3946,3601,-378,1321,-4049⟩)) (.branch (.leaf ⟨3936,3501,-472,1755,-3588⟩) (.leaf ⟨3938,3531,-436,1557,-3805⟩) (.leaf ⟨3932,3489,-457,1615,-3757⟩) (.leaf ⟨3934,3518,-421,1432,-3960⟩)) (.branch (.leaf ⟨3940,3560,-400,1376,-4005⟩) (.leaf ⟨3942,3588,-364,1212,-4190⟩) (.leaf ⟨3936,3546,-385,1266,-4148⟩) (.leaf ⟨3938,3574,-350,1117,-4320⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203300 : BoxCovered ⟨⟨-3328,-3264⟩,⟨1408,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4000,3538,-633,3557,-1580⟩) (.leaf ⟨4002,3609,-577,3252,-1890⟩) (.leaf ⟨3996,3583,-596,3313,-1833⟩) (.leaf ⟨3998,3647,-543,3012,-2139⟩)) (.branch (.leaf ⟨4003,3940,-429,2954,-2192⟩) (.leaf ⟨4005,3734,-471,2660,-2489⟩) (.leaf ⟨3999,3921,-416,2721,-2434⟩) (.leaf ⟨4001,3759,-442,2437,-2723⟩)) (.branch (.leaf ⟨3992,3848,-479,3074,-2083⟩) (.leaf ⟨3994,3675,-513,2780,-2382⟩) (.leaf ⟨3988,3644,-533,2842,-2327⟩) (.leaf ⟨3990,3695,-485,2556,-2618⟩)) (.branch (.leaf ⟨3995,3901,-403,2498,-2669⟩) (.leaf ⟨3997,3776,-417,2225,-2947⟩) (.leaf ⟨3991,3882,-390,2285,-2896⟩) (.leaf ⟨3993,3787,-394,2025,-3162⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203301 : BoxCovered ⟨⟨-3264,-3200⟩,⟨1408,1440⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4006,3992,-351,2380,-2773⟩) (.leaf ⟨4008,3840,-372,2109,-3047⟩) (.leaf ⟨4002,3972,-338,2168,-2996⟩) (.leaf ⟨4004,3854,-347,1910,-3259⟩)) (.branch (.leaf ⟨4009,3886,-324,1855,-3305⟩) (.leaf ⟨4010,4066,-232,1617,-3548⟩) (.leaf ⟨4005,4022,-260,1671,-3504⟩) (.leaf ⟨4007,3936,-256,1445,-3737⟩)) (.branch (.leaf ⟨3998,3952,-326,1969,-3210⟩) (.leaf ⟨4000,3863,-325,1725,-3460⟩) (.leaf ⟨3994,3933,-313,1782,-3412⟩) (.leaf ⟨3996,3866,-305,1554,-3649⟩)) (.leaf ⟨4024,3920,-250,43,-5469⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203302 : BoxCovered ⟨⟨-3328,-3264⟩,⟨1440,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3984,3662,-506,2618,-2564⟩) (.leaf ⟨3986,3709,-461,2343,-2846⟩) (.leaf ⟨3980,3674,-482,2404,-2793⟩) (.leaf ⟨3982,3716,-438,2142,-3063⟩)) (.branch (.leaf ⟨3987,3863,-377,2084,-3112⟩) (.leaf ⟨3989,3792,-372,1838,-3366⟩) (.leaf ⟨3983,3844,-364,1896,-3318⟩) (.leaf ⟨3985,3793,-353,1664,-3559⟩)) (.branch (.leaf ⟨3976,3680,-460,2202,-3012⟩) (.leaf ⟨3978,3719,-418,1953,-3271⟩) (.leaf ⟨3972,3681,-440,2012,-3220⟩) (.leaf ⟨3974,3717,-399,1777,-3467⟩)) (.branch (.leaf ⟨3979,3825,-351,1722,-3512⟩) (.leaf ⟨3981,3790,-335,1505,-3741⟩) (.leaf ⟨3975,3806,-339,1561,-3695⟩) (.leaf ⟨3977,3832,-301,1359,-3910⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203303 : BoxCovered ⟨⟨-3264,-3200⟩,⟨1440,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3991,3830,-329,1608,-3606⟩) (.leaf ⟨3992,3866,-287,1396,-3828⟩) (.leaf ⟨3987,3828,-311,1449,-3785⟩) (.leaf ⟨3988,3919,-250,1254,-3994⟩)) (.leaf ⟨4016,3912,-215,1010,-4247⟩) (.leaf ⟨4006,3835,-265,181,-5404⟩) (.leaf ⟨4009,3893,-185,805,-4515⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220100 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1536,1568⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.outside) (.leaf ⟨3810,-542,-2384,6510,1093⟩) (.outside) (.leaf ⟨3810,-533,-2385,6480,1070⟩)) (.branch (.leaf ⟨3814,-544,-2401,6490,1088⟩) (.leaf ⟨3818,-546,-2419,6467,1081⟩) (.leaf ⟨3814,-535,-2402,6459,1063⟩) (.leaf ⟨3819,-537,-2420,6433,1053⟩)) (.branch (.outside) (.leaf ⟨3811,-525,-2386,6448,1044⟩) (.outside) (.leaf ⟨3811,-516,-2387,6414,1017⟩)) (.branch (.leaf ⟨3815,-527,-2403,6424,1035⟩) (.leaf ⟨3819,-528,-2421,6399,1024⟩) (.leaf ⟨3816,-518,-2404,6388,1005⟩) (.leaf ⟨3820,-520,-2422,6360,992⟩))) (.outside) (.branch (.outside) (.branch (.leaf ⟨3816,-509,-2405,6350,974⟩) (.leaf ⟨3821,-511,-2422,6319,956⟩) (.leaf ⟨3817,-500,-2406,6309,938⟩) (.leaf ⟨3821,-502,-2423,6277,920⟩)) (.outside) (.branch (.leaf ⟨3817,-492,-2407,6267,901⟩) (.leaf ⟨3821,2323,-1265,6233,881⟩) (.leaf ⟨3817,2316,-1262,1111,-4234⟩) (.leaf ⟨3819,2354,-1243,1100,-4249⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220101 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1536,1568⟩⟩ :=
  covered_branch box02201010 box02201011 box02201012 box02201013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220102 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1568,1600⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3817,2382,-1223,1107,-4255⟩) (.outside) (.leaf ⟨3815,2407,-1203,1115,-4260⟩)) (.outside) (.branch (.outside) (.leaf ⟨3813,2429,-1184,1122,-4265⟩) (.outside) (.leaf ⟨3811,2449,-1166,1130,-4271⟩))) (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3809,2467,-1148,1137,-4276⟩) (.outside) (.outside)) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220103 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1568,1600⟩⟩ :=
  covered_branch box02201030 box02201031 box02201032 box02201033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220110 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1536,1568⟩⟩ :=
  covered_branch box02201100 box02201101 box02201102 box02201103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220111 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1536,1568⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3867,3014,-948,5574,376⟩) (.leaf ⟨3869,3030,-934,5480,286⟩) (.leaf ⟨3865,3007,-940,5498,300⟩) (.leaf ⟨3866,3023,-926,5404,209⟩)) (.branch (.leaf ⟨3870,3046,-920,5384,194⟩) (.leaf ⟨3872,3062,-906,5280,91⟩) (.leaf ⟨3868,3039,-912,5302,109⟩) (.leaf ⟨3870,3055,-898,5194,2⟩)) (.branch (.leaf ⟨3863,3000,-932,5420,220⟩) (.leaf ⟨3864,3016,-918,5323,125⟩) (.leaf ⟨3860,2993,-924,5343,141⟩) (.leaf ⟨3862,3009,-910,5239,39⟩)) (.branch (.leaf ⟨3866,3032,-904,5217,21⟩) (.leaf ⟨3868,3048,-890,5106,-90⟩) (.leaf ⟨3864,3025,-896,5130,-70⟩) (.leaf ⟨3865,3041,-882,5019,-181⟩))) (.branch (.branch (.leaf ⟨3874,3078,-891,5170,-18⟩) (.leaf ⟨3875,3094,-877,5059,-129⟩) (.leaf ⟨3871,3071,-884,5084,-108⟩) (.leaf ⟨3873,3086,-869,4966,-226⟩)) (.leaf ⟨3894,2989,-905,798,-4596⟩) (.leaf ⟨3886,3068,-865,836,-4571⟩) (.leaf ⟨3889,3099,-836,816,-4606⟩)) (.branch (.branch (.leaf ⟨3858,2986,-916,5261,56⟩) (.leaf ⟨3860,3002,-902,5153,-50⟩) (.leaf ⟨3856,2979,-908,5176,-32⟩) (.leaf ⟨3858,2995,-894,5065,-143⟩)) (.leaf ⟨3879,2918,-923,874,-4547⟩) (.leaf ⟨3871,2977,-889,911,-4523⟩) (.leaf ⟨3874,3008,-862,891,-4557⟩)) (.branch (.leaf ⟨3882,3054,-849,854,-4581⟩) (.leaf ⟨3885,3084,-820,833,-4616⟩) (.leaf ⟨3878,2972,-864,871,-4591⟩) (.leaf ⟨3881,3014,-830,851,-4626⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220112 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1568,1600⟩⟩ :=
  covered_branch box02201120 box02201121 box02201122 box02201123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220113 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1568,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3867,2890,-907,928,-4534⟩) (.leaf ⟨3870,2994,-846,908,-4567⟩) (.leaf ⟨3863,2894,-884,945,-4544⟩) (.leaf ⟨3866,2934,-852,925,-4577⟩)) (.branch (.leaf ⟨3873,3025,-818,888,-4601⟩) (.leaf ⟨3876,3056,-790,868,-4636⟩) (.leaf ⟨3869,2972,-821,905,-4611⟩) (.leaf ⟨3872,3009,-790,886,-4646⟩)) (.branch (.leaf ⟨3858,2936,-843,962,-4554⟩) (.leaf ⟨3861,2967,-815,942,-4587⟩) (.leaf ⟨3854,2891,-843,978,-4563⟩) (.leaf ⟨3857,2927,-813,959,-4597⟩)) (.branch (.leaf ⟨3865,2968,-802,922,-4621⟩) (.leaf ⟨3868,3003,-771,903,-4656⟩) (.leaf ⟨3860,2983,-773,940,-4631⟩) (.leaf ⟨3863,3013,-745,921,-4665⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220120 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1600,1632⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220121 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1600,1632⟩⟩ :=
  covered_branch box02201210 box02201211 box02201212 box02201213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220122 : BoxCovered ⟨⟨-3840,-3776⟩,⟨1632,1664⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220123 : BoxCovered ⟨⟨-3776,-3712⟩,⟨1632,1664⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3807,2644,-923,1194,-4392⟩) (.outside) (.leaf ⟨3803,2612,-919,1209,-4402⟩)) (.branch (.leaf ⟨3811,2652,-912,1175,-4422⟩) (.leaf ⟨3815,2687,-887,1155,-4452⟩) (.leaf ⟨3807,2647,-894,1190,-4432⟩) (.leaf ⟨3810,2694,-862,1171,-4462⟩)) (.branch (.outside) (.leaf ⟨3799,2606,-901,1224,-4411⟩) (.outside) (.leaf ⟨3794,2610,-877,1239,-4421⟩)) (.branch (.leaf ⟨3802,2652,-870,1205,-4441⟩) (.leaf ⟨3806,2672,-852,1186,-4471⟩) (.leaf ⟨3798,2631,-860,1220,-4451⟩) (.leaf ⟨3802,2663,-836,1201,-4481⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220130 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1600,1632⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3836,2736,-939,1074,-4444⟩) (.leaf ⟨3839,2817,-890,1054,-4476⟩) (.leaf ⟨3831,2773,-899,1089,-4454⟩) (.leaf ⟨3835,2773,-890,1069,-4485⟩)) (.branch (.leaf ⟨3843,2813,-881,1034,-4508⟩) (.leaf ⟨3846,2879,-838,1014,-4540⟩) (.leaf ⟨3838,2835,-849,1050,-4517⟩) (.leaf ⟨3842,2844,-834,1031,-4550⟩)) (.branch (.leaf ⟨3827,2733,-898,1105,-4464⟩) (.leaf ⟨3831,2768,-871,1085,-4495⟩) (.leaf ⟨3823,2728,-879,1120,-4474⟩) (.leaf ⟨3826,2779,-844,1101,-4505⟩)) (.branch (.leaf ⟨3834,2803,-844,1066,-4527⟩) (.leaf ⟨3838,2837,-816,1047,-4559⟩) (.leaf ⟨3830,2795,-826,1082,-4537⟩) (.leaf ⟨3833,2840,-793,1063,-4569⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220131 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1600,1632⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3849,2909,-812,995,-4573⟩) (.leaf ⟨3853,2920,-795,976,-4606⟩) (.leaf ⟨3845,2896,-797,1011,-4583⟩) (.leaf ⟨3849,2911,-777,992,-4616⟩)) (.branch (.leaf ⟨3856,2953,-766,957,-4640⟩) (.leaf ⟨3859,2999,-730,938,-4674⟩) (.leaf ⟨3852,2944,-749,974,-4650⟩) (.leaf ⟨3855,2975,-720,2978,-2409⟩)) (.branch (.leaf ⟨3841,2870,-789,1028,-4592⟩) (.leaf ⟨3844,2913,-755,1009,-4625⟩) (.leaf ⟨3837,2860,-772,1044,-4602⟩) (.leaf ⟨3840,2891,-745,1026,-4635⟩)) (.branch (.leaf ⟨3848,2933,-733,3048,-2345⟩) (.leaf ⟨3851,2964,-704,2802,-2616⟩) (.leaf ⟨3843,2928,-714,2876,-2548⟩) (.leaf ⟨3847,2952,-689,2635,-2815⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220132 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1632,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3818,2737,-853,1136,-4483⟩) (.leaf ⟨3822,2754,-835,1117,-4514⟩) (.leaf ⟨3814,2713,-844,1152,-4493⟩) (.leaf ⟨3818,2745,-819,1133,-4524⟩)) (.branch (.leaf ⟨3826,2786,-809,1098,-4546⟩) (.leaf ⟨3829,2818,-783,1079,-4578⟩) (.leaf ⟨3821,2785,-789,1114,-4556⟩) (.leaf ⟨3825,2808,-767,1095,-4588⟩)) (.branch (.leaf ⟨3810,2704,-827,1167,-4502⟩) (.leaf ⟨3814,2735,-802,1148,-4533⟩) (.leaf ⟨3806,2694,-811,1182,-4511⟩) (.leaf ⟨3809,2730,-784,1164,-4543⟩)) (.branch (.leaf ⟨3817,2766,-777,1130,-4565⟩) (.leaf ⟨3821,2797,-751,3067,-2376⟩) (.leaf ⟨3813,2755,-761,1146,-4574⟩) (.leaf ⟨3817,2785,-736,2898,-2578⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220133 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1632,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3833,2849,-756,1061,-4611⟩) (.leaf ⟨3836,2880,-729,2943,-2486⟩) (.leaf ⟨3828,2838,-740,3010,-2425⟩) (.leaf ⟨3832,2868,-714,2775,-2687⟩)) (.branch (.leaf ⟨3839,2910,-702,2708,-2748⟩) (.leaf ⟨3843,2940,-674,2479,-3004⟩) (.leaf ⟨3835,2898,-687,2551,-2939⟩) (.leaf ⟨3839,2927,-659,2334,-3184⟩)) (.branch (.leaf ⟨3824,2827,-725,2842,-2627⟩) (.leaf ⟨3828,2856,-699,2617,-2879⟩) (.leaf ⟨3820,2815,-710,2683,-2820⟩) (.leaf ⟨3824,2844,-684,2470,-3062⟩)) (.branch (.leaf ⟨3831,2885,-672,2405,-3120⟩) (.leaf ⟨3834,2914,-645,2203,-3350⟩) (.leaf ⟨3827,2873,-657,2269,-3291⟩) (.leaf ⟨3830,2901,-630,2080,-3509⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220310 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1664,1696⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3802,2684,-796,1198,-4521⟩) (.leaf ⟨3805,2714,-771,1180,-4552⟩) (.leaf ⟨3797,2673,-780,1213,-4530⟩) (.leaf ⟨3801,2703,-756,2991,-2503⟩)) (.branch (.leaf ⟨3809,2744,-746,2950,-2534⟩) (.leaf ⟨3812,2774,-721,2742,-2768⟩) (.leaf ⟨3805,2733,-731,2789,-2730⟩) (.leaf ⟨3808,2762,-706,2592,-2955⟩)) (.branch (.leaf ⟨3793,2663,-765,3019,-2486⟩) (.leaf ⟨3797,2692,-741,2829,-2700⟩) (.leaf ⟨3789,2651,-750,2857,-2684⟩) (.leaf ⟨3793,2680,-726,2677,-2889⟩)) (.branch (.leaf ⟨3801,2721,-717,2638,-2918⟩) (.leaf ⟨3804,2750,-692,2452,-3131⟩) (.leaf ⟨3797,2709,-702,2497,-3096⟩) (.leaf ⟨3800,2738,-677,2323,-3298⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220311 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1664,1696⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3816,2803,-695,2534,-3005⟩) (.leaf ⟨3819,2832,-669,2336,-3232⟩) (.leaf ⟨3812,2791,-681,2395,-3180⟩) (.leaf ⟨3815,2819,-655,2209,-3395⟩)) (.branch (.leaf ⟨3823,2860,-643,2145,-3452⟩) (.leaf ⟨3826,2888,-616,1968,-3657⟩) (.leaf ⟨3819,2847,-629,2031,-3602⟩) (.leaf ⟨3822,2875,-602,1868,-3795⟩)) (.branch (.leaf ⟨3808,2778,-666,2267,-3345⟩) (.leaf ⟨3811,2806,-641,2094,-3547⟩) (.leaf ⟨3804,2766,-652,2151,-3500⟩) (.leaf ⟨3807,2794,-627,1990,-3690⟩)) (.branch (.leaf ⟨3815,2834,-615,1929,-3742⟩) (.leaf ⟨3818,2862,-588,1778,-3922⟩) (.leaf ⟨3811,2822,-601,1837,-3872⟩) (.leaf ⟨3814,2849,-574,1698,-4040⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220312 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1696,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3785,2640,-736,2705,-2874⟩) (.leaf ⟨3789,2669,-712,2536,-3069⟩) (.leaf ⟨3781,2629,-721,2562,-3055⟩) (.leaf ⟨3785,2657,-698,2404,-3238⟩)) (.branch (.leaf ⟨3792,2697,-688,2370,-3261⟩) (.leaf ⟨3796,2726,-663,2204,-3455⟩) (.leaf ⟨3788,2686,-674,2250,-3419⟩) (.leaf ⟨3792,2714,-649,2096,-3602⟩)) (.branch (.leaf ⟨3777,2618,-707,2431,-3225⟩) (.leaf ⟨3781,2646,-683,2284,-3398⟩) (.leaf ⟨3773,2606,-693,2310,-3386⟩) (.leaf ⟨3777,2634,-669,2174,-3548⟩)) (.branch (.leaf ⟨3784,2674,-660,2141,-3568⟩) (.leaf ⟨3788,2701,-635,1999,-3738⟩) (.leaf ⟨3780,2662,-646,2042,-3706⟩) (.leaf ⟨3784,2689,-622,1911,-3864⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220313 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1696,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3800,2754,-638,2044,-3644⟩) (.leaf ⟨3803,2781,-613,1896,-3821⟩) (.leaf ⟨3796,2741,-624,1949,-3778⟩) (.leaf ⟨3799,2769,-599,1812,-3943⟩)) (.branch (.leaf ⟨3807,2809,-587,1755,-3991⟩) (.leaf ⟨3810,2836,-561,1628,-4147⟩) (.leaf ⟨3803,2796,-573,1683,-4101⟩) (.leaf ⟨3806,2823,-547,1568,-4245⟩)) (.branch (.leaf ⟨3792,2729,-611,1863,-3902⟩) (.leaf ⟨3795,2756,-586,1738,-4055⟩) (.leaf ⟨3788,2717,-597,1787,-4016⟩) (.leaf ⟨3791,2743,-572,1673,-4157⟩)) (.branch (.leaf ⟨3799,2783,-560,1620,-4201⟩) (.leaf ⟨3802,2810,-534,1516,-4334⟩) (.leaf ⟨3795,2770,-547,1567,-4292⟩) (.leaf ⟨3798,2797,-521,1472,-4414⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220330 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3769,2595,-679,2200,-3536⟩) (.leaf ⟨3773,2623,-656,2074,-3686⟩) (.leaf ⟨3765,2584,-665,2100,-3675⟩) (.leaf ⟨3769,2611,-642,1985,-3815⟩)) (.branch (.leaf ⟨3776,2650,-632,1953,-3833⟩) (.leaf ⟨3780,2677,-608,1834,-3979⟩) (.leaf ⟨3772,2638,-618,1874,-3951⟩) (.leaf ⟨3776,2665,-594,1766,-4086⟩)) (.branch (.leaf ⟨3761,2572,-651,2011,-3804⟩) (.leaf ⟨3765,2599,-628,1906,-3933⟩) (.leaf ⟨3757,2561,-638,1931,-3923⟩) (.leaf ⟨3761,2588,-615,1836,-4042⟩)) (.branch (.leaf ⟨3768,2626,-605,1805,-4058⟩) (.leaf ⟨3772,2653,-581,1706,-4182⟩) (.leaf ⟨3765,2615,-591,1743,-4159⟩) (.leaf ⟨3768,2641,-568,1655,-4270⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220331 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3784,2704,-583,1721,-4120⟩) (.leaf ⟨3787,2731,-559,1617,-4251⟩) (.leaf ⟨3780,2692,-570,1663,-4215⟩) (.leaf ⟨3784,2719,-545,1568,-4337⟩)) (.branch (.leaf ⟨3791,2758,-533,1521,-4374⟩) (.leaf ⟨3794,2784,-508,1437,-4486⟩) (.leaf ⟨3787,2745,-520,1483,-4448⟩) (.leaf ⟨3791,2771,-495,1407,-4551⟩)) (.branch (.leaf ⟨3776,2680,-557,1614,-4301⟩) (.leaf ⟨3780,2706,-532,1528,-4412⟩) (.leaf ⟨3772,2668,-544,1572,-4379⟩) (.leaf ⟨3776,2694,-519,1496,-4480⟩)) (.leaf ⟨3817,2739,-488,1255,-4813⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220332 : BoxCovered ⟨⟨-3712,-3648⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3753,2550,-624,1861,-4031⟩) (.leaf ⟨3757,2576,-601,1775,-4140⟩) (.outside) (.leaf ⟨3753,2565,-588,1722,-4230⟩)) (.branch (.leaf ⟨3761,2603,-578,1691,-4247⟩) (.leaf ⟨3764,2629,-555,1612,-4349⟩) (.leaf ⟨3757,2591,-565,1647,-4327⟩) (.leaf ⟨3761,2618,-542,1576,-4422⟩)) (.branch (.outside) (.leaf ⟨3749,2554,-575,1678,-4310⟩) (.outside) (.leaf ⟨3745,2542,-562,1641,-4382⟩)) (.branch (.leaf ⟨3753,2580,-552,1610,-4399⟩) (.leaf ⟨3757,2606,-529,1547,-4484⟩) (.leaf ⟨3749,2568,-539,1581,-4462⟩) (.leaf ⟨3753,2594,-516,1525,-4540⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220333 : BoxCovered ⟨⟨-3648,-3584⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3768,2655,-531,1538,-4448⟩) (.leaf ⟨3772,2681,-506,1470,-4541⟩) (.leaf ⟨3764,2643,-518,1510,-4510⟩) (.leaf ⟨3768,2669,-493,1451,-4594⟩)) (.leaf ⟨3809,2714,-462,1365,-4706⟩) (.leaf ⟨3795,2638,-486,1437,-4650⟩) (.leaf ⟨3801,2689,-437,1362,-4770⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221000 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1536,1568⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3897,3039,-867,778,-4631⟩) (.leaf ⟨3899,3175,-792,757,-4667⟩) (.leaf ⟨3892,3130,-806,796,-4642⟩) (.leaf ⟨3895,3160,-776,775,-4677⟩)) (.branch (.leaf ⟨3902,3206,-761,737,-4704⟩) (.leaf ⟨3905,3236,-730,717,-4741⟩) (.leaf ⟨3898,3190,-746,756,-4714⟩) (.leaf ⟨3901,3172,-736,736,-4751⟩)) (.branch (.leaf ⟨3888,3053,-819,813,-4652⟩) (.leaf ⟨3891,3093,-784,793,-4687⟩) (.leaf ⟨3884,3053,-797,831,-4661⟩) (.leaf ⟨3887,3091,-764,811,-4697⟩)) (.branch (.leaf ⟨3894,3132,-751,774,-4724⟩) (.leaf ⟨3897,3169,-717,754,-4761⟩) (.leaf ⟨3889,3160,-717,792,-4733⟩) (.leaf ⟨3892,3190,-686,3063,-2247⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221001 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1536,1568⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3908,3213,-722,697,-4779⟩) (.leaf ⟨3910,3295,-668,3123,-2151⟩) (.leaf ⟨3904,3210,-702,716,-4788⟩) (.leaf ⟨3906,3279,-653,2919,-2378⟩)) (.branch (.leaf ⟨3913,3287,-651,2849,-2443⟩) (.leaf ⟨3916,3321,-616,2584,-2725⟩) (.leaf ⟨3909,3279,-633,2654,-2662⟩) (.leaf ⟨3911,3336,-589,2403,-2931⟩)) (.branch (.leaf ⟨3899,3234,-670,2991,-2313⟩) (.leaf ⟨3902,3238,-650,2725,-2598⟩) (.leaf ⟨3895,3196,-666,2796,-2533⟩) (.leaf ⟨3898,3228,-633,2540,-2810⟩)) (.branch (.leaf ⟨3905,3270,-616,2470,-2872⟩) (.leaf ⟨3907,3320,-575,2231,-3131⟩) (.leaf ⟨3901,3260,-600,2297,-3073⟩) (.leaf ⟨3903,3290,-567,2072,-3319⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221002 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1568,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3879,3086,-761,849,-4671⟩) (.leaf ⟨3882,3116,-732,829,-4707⟩) (.leaf ⟨3875,3044,-758,866,-4681⟩) (.leaf ⟨3878,3079,-727,847,-4716⟩)) (.branch (.leaf ⟨3885,3145,-702,3135,-2180⟩) (.leaf ⟨3888,3154,-681,2868,-2467⟩) (.leaf ⟨3881,3112,-696,2941,-2400⟩) (.leaf ⟨3884,3144,-664,2683,-2680⟩)) (.branch (.leaf ⟨3871,3037,-741,884,-4690⟩) (.leaf ⟨3874,3070,-710,3014,-2333⟩) (.leaf ⟨3867,3028,-723,3087,-2266⟩) (.leaf ⟨3870,3059,-693,2829,-2547⟩)) (.branch (.leaf ⟨3877,3102,-679,2756,-2614⟩) (.leaf ⟨3880,3133,-648,2509,-2884⟩) (.leaf ⟨3873,3090,-663,2581,-2818⟩) (.leaf ⟨3876,3121,-633,2346,-3078⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221003 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1568,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3891,3186,-649,2611,-2745⟩) (.leaf ⟨3894,3217,-617,2367,-3011⟩) (.leaf ⟨3887,3175,-633,2437,-2948⟩) (.leaf ⟨3890,3206,-601,2205,-3202⟩)) (.branch (.leaf ⟨3896,3260,-579,2139,-3260⟩) (.leaf ⟨3899,3278,-552,1925,-3496⟩) (.leaf ⟨3892,3235,-569,1991,-3439⟩) (.leaf ⟨3895,3264,-537,1791,-3662⟩)) (.branch (.leaf ⟨3883,3163,-617,2275,-3141⟩) (.leaf ⟨3886,3193,-586,2056,-3383⟩) (.leaf ⟨3879,3150,-602,2125,-3323⟩) (.leaf ⟨3881,3180,-571,1922,-3550⟩)) (.branch (.leaf ⟨3888,3222,-554,1856,-3607⟩) (.leaf ⟨3891,3251,-522,1670,-3816⟩) (.leaf ⟨3884,3208,-540,1733,-3763⟩) (.leaf ⟨3887,3236,-508,1561,-3959⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221010 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1536,1568⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3918,3354,-581,2335,-2992⟩) (.leaf ⟨3921,3386,-547,2098,-3247⟩) (.leaf ⟨3914,3344,-565,2164,-3190⟩) (.leaf ⟨3916,3391,-524,1943,-3430⟩)) (.branch (.leaf ⟨3923,3417,-512,1878,-3485⟩) (.leaf ⟨3925,3447,-477,1676,-3707⟩) (.leaf ⟨3919,3405,-496,1736,-3657⟩) (.leaf ⟨3921,3434,-462,1548,-3866⟩)) (.branch (.leaf ⟨3910,3333,-549,2006,-3376⟩) (.leaf ⟨3912,3375,-510,1798,-3604⟩) (.leaf ⟨3906,3320,-534,1860,-3552⟩) (.leaf ⟨3908,3349,-501,1667,-3766⟩)) (.branch (.leaf ⟨3915,3392,-481,1606,-3818⟩) (.leaf ⟨3917,3420,-447,1433,-4013⟩) (.leaf ⟨3911,3378,-467,1490,-3967⟩) (.leaf ⟨3913,3405,-433,1331,-4149⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221011 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1536,1568⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3928,3476,-442,1488,-3914⟩) (.leaf ⟨3930,3504,-407,1320,-4104⟩) (.leaf ⟨3924,3462,-427,1375,-4060⟩) (.leaf ⟨3926,3490,-392,1221,-4237⟩)) (.leaf ⟨3959,3538,-347,517,-5211⟩) (.branch (.leaf ⟨3920,3448,-413,1275,-4195⟩) (.leaf ⟨3922,3475,-379,1135,-4359⟩) (.leaf ⟨3916,3433,-399,1187,-4318⟩) (.leaf ⟨3918,3459,-365,1061,-4471⟩)) (.leaf ⟨3951,3507,-320,904,-4657⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221012 : BoxCovered ⟨⟨-3456,-3392⟩,⟨1568,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3902,3307,-519,1728,-3716⟩) (.leaf ⟨3904,3335,-486,1549,-3917⟩) (.leaf ⟨3898,3293,-504,1608,-3868⟩) (.leaf ⟨3900,3321,-472,1444,-4057⟩)) (.branch (.leaf ⟨3907,3363,-453,1386,-4104⟩) (.leaf ⟨3909,3390,-419,1241,-4274⟩) (.leaf ⟨3903,3348,-439,1295,-4231⟩) (.leaf ⟨3905,3375,-406,1164,-4389⟩)) (.branch (.leaf ⟨3894,3279,-490,1501,-4009⟩) (.leaf ⟨3896,3306,-458,1351,-4185⟩) (.leaf ⟨3890,3264,-476,1407,-4139⟩) (.leaf ⟨3892,3291,-444,1270,-4303⟩)) (.leaf ⟨3927,3339,-402,708,-5092⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221013 : BoxCovered ⟨⟨-3392,-3328⟩,⟨1568,1600⟩⟩ :=
  ⟨(.branch (.leaf ⟨3939,3423,-362,998,-4582⟩) (.leaf ⟨3943,3474,-294,822,-4823⟩) (.leaf ⟨3931,3391,-336,911,-4752⟩) (.leaf ⟨3935,3441,-269,777,-4957⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221020 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1600,1632⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3862,3028,-702,2906,-2476⟩) (.leaf ⟨3865,3057,-673,2657,-2749⟩) (.leaf ⟨3858,3006,-691,2730,-2682⟩) (.leaf ⟨3861,3036,-662,2492,-2945⟩)) (.branch (.leaf ⟨3869,3078,-648,2417,-3014⟩) (.leaf ⟨3872,3108,-618,2194,-3261⟩) (.leaf ⟨3864,3066,-632,2267,-3196⟩) (.leaf ⟨3867,3095,-603,2057,-3431⟩)) (.branch (.leaf ⟨3854,2994,-676,2564,-2880⟩) (.leaf ⟨3857,3024,-647,2338,-3132⟩) (.leaf ⟨3850,2982,-661,2409,-3068⟩) (.leaf ⟨3853,3011,-632,2195,-3308⟩)) (.branch (.leaf ⟨3860,3053,-618,2126,-3370⟩) (.leaf ⟨3863,3082,-588,1929,-3593⟩) (.leaf ⟨3856,3039,-603,1996,-3534⟩) (.leaf ⟨3859,3068,-574,1813,-3744⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221021 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1600,1632⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3874,3142,-585,1989,-3491⟩) (.leaf ⟨3877,3166,-556,1797,-3708⟩) (.leaf ⟨3870,3124,-573,1862,-3651⟩) (.leaf ⟨3873,3152,-542,1685,-3854⟩)) (.branch (.leaf ⟨3880,3194,-525,1622,-3908⟩) (.leaf ⟨3883,3222,-494,1465,-4091⟩) (.leaf ⟨3876,3180,-511,1524,-4041⟩) (.leaf ⟨3879,3207,-480,1380,-4212⟩)) (.branch (.leaf ⟨3866,3110,-558,1749,-3800⟩) (.leaf ⟨3869,3138,-528,1585,-3990⟩) (.leaf ⟨3862,3096,-544,1646,-3937⟩) (.leaf ⟨3865,3123,-514,1496,-4115⟩)) (.branch (.leaf ⟨3872,3165,-498,1438,-4164⟩) (.leaf ⟨3875,3192,-467,1307,-4323⟩) (.leaf ⟨3868,3150,-484,1362,-4277⟩) (.leaf ⟨3871,3177,-453,1244,-4423⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221022 : BoxCovered ⟨⟨-3584,-3520⟩,⟨1632,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3846,2969,-646,2265,-3246⟩) (.leaf ⟨3849,2998,-618,2064,-3474⟩) (.leaf ⟨3842,2956,-631,2132,-3413⟩) (.leaf ⟨3845,2984,-603,1945,-3629⟩)) (.branch (.leaf ⟨3852,3026,-589,1879,-3687⟩) (.leaf ⟨3855,3054,-560,1709,-3884⟩) (.leaf ⟨3848,3012,-575,1773,-3828⟩) (.leaf ⟨3851,3040,-546,1617,-4012⟩)) (.branch (.leaf ⟨3838,2943,-617,2011,-3570⟩) (.leaf ⟨3841,2971,-589,1837,-3772⟩) (.leaf ⟨3834,2929,-603,1902,-3716⟩) (.leaf ⟨3837,2957,-575,1741,-3906⟩)) (.branch (.leaf ⟨3844,2998,-561,1678,-3959⟩) (.leaf ⟨3847,3026,-532,1535,-4131⟩) (.leaf ⟨3840,2985,-547,1595,-4080⟩) (.leaf ⟨3843,3012,-518,1464,-4239⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221023 : BoxCovered ⟨⟨-3520,-3456⟩,⟨1632,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3858,3081,-530,1556,-4064⟩) (.leaf ⟨3861,3109,-501,1419,-4229⟩) (.leaf ⟨3854,3067,-517,1476,-4181⟩) (.leaf ⟨3857,3094,-487,1352,-4334⟩)) (.leaf ⟨3894,3142,-449,889,-4983⟩) (.branch (.leaf ⟨3850,3053,-503,1408,-4287⟩) (.leaf ⟨3853,3080,-474,1295,-4429⟩) (.leaf ⟨3846,3039,-490,1349,-4384⟩) (.leaf ⟨3849,3065,-460,1248,-4514⟩)) (.leaf ⟨3886,3112,-422,1120,-4675⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box003220 : BoxCovered ⟨⟨-3072,-2944⟩,⟨896,960⟩⟩ :=
  ⟨(.branch (.leaf ⟨4130,-1870,-2533,8713,2815⟩) (.leaf ⟨4140,-1641,-2379,8784,2973⟩) (.branch (.leaf ⟨4100,-1769,-2575,8603,2798⟩) (.leaf ⟨4108,-1649,-2499,8637,2878⟩) (.leaf ⟨4102,-1657,-2574,8540,2810⟩) (.leaf ⟨4109,-1526,-2493,8565,2881⟩)) (.branch (.leaf ⟨4114,-1519,-2415,8660,2945⟩) (.leaf ⟨4120,-1379,-2324,8665,2988⟩) (.leaf ⟨4115,-1384,-2403,8575,2933⟩) (.leaf ⟨4121,-1231,-2306,8562,2954⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box003221 : BoxCovered ⟨⟨-2944,-2816⟩,⟨896,960⟩⟩ :=
  ⟨(.branch (.leaf ⟨4147,-1379,-2201,8793,3050⟩) (.leaf ⟨4151,-1080,-1998,8675,2949⟩) (.branch (.leaf ⟨4125,-1229,-2226,8644,2995⟩) (.leaf ⟨4130,-1067,-2120,8587,2951⟩) (.leaf ⟨4126,-1065,-2200,8517,2931⟩) (.leaf ⟨4130,-886,-2086,8429,2848⟩)) (.branch (.leaf ⟨4134,-893,-2007,8483,2843⟩) (.leaf ⟨4138,-708,-1888,0,0⟩) (.leaf ⟨4134,-695,-1964,8287,2693⟩) (.leaf ⟨4138,-492,-1835,8084,2460⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box003222 : BoxCovered ⟨⟨-3072,-2944⟩,⟨960,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4103,-1535,-2565,8472,2815⟩) (.leaf ⟨4110,-1392,-2479,8486,2874⟩) (.leaf ⟨4104,-1402,-2550,8399,2812⟩) (.leaf ⟨4110,-1246,-2456,8399,2856⟩)) (.branch (.leaf ⟨4116,-1237,-2383,8480,2908⟩) (.leaf ⟨4121,-1068,-2277,8446,2902⟩) (.leaf ⟨4116,-1075,-2352,8374,2865⟩) (.leaf ⟨4122,-888,-2238,8312,2825⟩)) (.branch (.leaf ⟨4105,-1257,-2525,8318,2799⟩) (.leaf ⟨4111,-1084,-2424,8300,2821⟩) (.leaf ⟨4105,-1096,-2491,8227,2772⟩) (.leaf ⟨4111,-905,-2381,8188,2767⟩)) (.branch (.leaf ⟨4117,-895,-2311,8251,2800⟩) (.leaf ⟨4122,-690,-2187,8159,2721⟩) (.leaf ⟨4117,-697,-2258,8110,2710⟩) (.leaf ⟨4121,-470,-2123,7982,2585⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box003223 : BoxCovered ⟨⟨-2944,-2816⟩,⟨960,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4126,-885,-2163,8372,2841⟩) (.leaf ⟨4130,-688,-2040,8248,2713⟩) (.leaf ⟨4126,-687,-2115,8205,2723⟩) (.leaf ⟨4130,-470,-1981,8040,2544⟩)) (.branch (.leaf ⟨4134,-478,-1908,8064,2507⟩) (.leaf ⟨4137,-256,-1769,7815,2222⟩) (.leaf ⟨4133,-240,-1839,7810,2285⟩) (.leaf ⟨4136,0,-1688,7512,1947⟩)) (.branch (.leaf ⟨4126,-468,-2053,8012,2569⟩) (.leaf ⟨4129,-231,-1908,7802,2338⟩) (.leaf ⟨4125,-227,-1977,7791,2380⟩) (.leaf ⟨4129,31,-1820,7529,2089⟩)) (.branch (.leaf ⟨4133,19,-1754,7521,2021⟩) (.leaf ⟨4138,278,-1592,7166,1628⟩) (.leaf ⟨4134,300,-1654,7192,1716⟩) (.leaf ⟨4139,576,-1481,6783,1273⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020030 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3795,-1306,-2094,7402,1231⟩) (.leaf ⟨3811,-1337,-2157,7414,1285⟩) (.leaf ⟨3797,-1275,-2110,7375,1237⟩) (.leaf ⟨3813,-1305,-2173,7387,1291⟩)) (.branch (.leaf ⟨3827,-1370,-2222,7427,1341⟩) (.leaf ⟨3843,-1403,-2289,7440,1398⟩) (.leaf ⟨3829,-1337,-2238,7399,1347⟩) (.leaf ⟨3845,-1369,-2305,7411,1404⟩)) (.branch (.leaf ⟨3799,-1243,-2125,7349,1242⟩) (.leaf ⟨3815,-1273,-2188,7359,1296⟩) (.leaf ⟨3801,-1212,-2139,7322,1247⟩) (.leaf ⟨3818,-1241,-2203,7331,1302⟩)) (.branch (.leaf ⟨3831,-1303,-2254,7370,1353⟩) (.leaf ⟨3848,-1335,-2321,7382,1411⟩) (.leaf ⟨3834,-1270,-2269,7341,1358⟩) (.leaf ⟨3850,-1300,-2337,7352,1416⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020031 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3859,-1437,-2358,7454,1457⟩) (.leaf ⟨3875,-1472,-2429,7469,1517⟩) (.leaf ⟨3861,-1402,-2375,7424,1464⟩) (.leaf ⟨3878,-1436,-2446,7438,1525⟩)) (.branch (.leaf ⟨3892,-1508,-2502,7484,1580⟩) (.leaf ⟨3908,-1545,-2578,7500,1644⟩) (.leaf ⟨3894,-1470,-2520,7452,1587⟩) (.leaf ⟨3910,-1506,-2596,7467,1652⟩)) (.branch (.leaf ⟨3864,-1366,-2391,7394,1470⟩) (.leaf ⟨3880,-1399,-2463,7407,1531⟩) (.leaf ⟨3866,-1331,-2407,7363,1476⟩) (.leaf ⟨3883,-1363,-2480,7375,1537⟩)) (.branch (.leaf ⟨3896,-1433,-2537,7420,1594⟩) (.leaf ⟨3913,-1467,-2614,7433,1659⟩) (.leaf ⟨3899,-1395,-2554,7387,1601⟩) (.leaf ⟨3915,-1428,-2631,7400,1665⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020032 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3804,-1180,-2153,7294,1251⟩) (.leaf ⟨3820,-1208,-2217,7303,1306⟩) (.leaf ⟨3806,-1149,-2166,7267,1255⟩) (.leaf ⟨3822,-1175,-2231,7275,1311⟩)) (.branch (.leaf ⟨3836,-1236,-2283,7313,1363⟩) (.leaf ⟨3852,-1265,-2352,7323,1422⟩) (.leaf ⟨3838,-1203,-2298,7284,1368⟩) (.leaf ⟨3854,-1231,-2366,7293,1426⟩)) (.branch (.leaf ⟨3808,-1117,-2179,7240,1259⟩) (.leaf ⟨3824,-1142,-2244,7247,1315⟩) (.leaf ⟨3810,-1085,-2191,7212,1262⟩) (.leaf ⟨3826,-1109,-2257,7218,1318⟩)) (.branch (.leaf ⟨3840,-1169,-2311,7255,1372⟩) (.leaf ⟨3857,-1196,-2380,7263,1431⟩) (.leaf ⟨3843,-1135,-2324,7225,1376⟩) (.leaf ⟨3859,-1160,-2394,7232,1434⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020033 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3868,-1295,-2422,7333,1481⟩) (.leaf ⟨3885,-1326,-2495,7344,1543⟩) (.leaf ⟨3871,-1259,-2437,7302,1486⟩) (.leaf ⟨3887,-1289,-2510,7312,1548⟩)) (.branch (.leaf ⟨3901,-1357,-2570,7355,1606⟩) (.leaf ⟨3918,-1389,-2648,7366,1671⟩) (.leaf ⟨3904,-1319,-2586,7321,1611⟩) (.leaf ⟨3920,-1350,-2664,7331,1676⟩)) (.branch (.leaf ⟨3873,-1223,-2452,7271,1491⟩) (.leaf ⟨3889,-1251,-2525,7279,1553⟩) (.leaf ⟨3875,-1187,-2465,7240,1495⟩) (.leaf ⟨3892,-1214,-2539,7247,1556⟩)) (.branch (.leaf ⟨3906,-1280,-2601,7288,1616⟩) (.leaf ⟨3923,-1310,-2679,7296,1680⟩) (.leaf ⟨3908,-1242,-2615,7254,1619⟩) (.leaf ⟨3925,-1270,-2694,7260,1682⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1024,1088⟩⟩ :=
  ⟨(.branch (.leaf ⟨3970,-1878,-2525,7776,1666⟩) (.leaf ⟨4001,-1945,-2665,7828,1801⟩) (.leaf ⟨3976,-1819,-2580,7710,1690⟩) (.branch (.leaf ⟨3941,-1909,-2688,7763,1785⟩) (.leaf ⟨3958,-1958,-2770,7788,1856⟩) (.leaf ⟨3944,-1868,-2711,7728,1797⟩) (.leaf ⟨3960,-1916,-2794,7752,1868⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1024,1088⟩⟩ :=
  ⟨(.branch (.leaf ⟨4030,-1978,-2786,7883,1944⟩) (.branch (.leaf ⟨3999,-2001,-2847,7947,2050⟩) (.leaf ⟨4013,-1976,-2877,7978,2129⟩) (.leaf ⟨4001,-1931,-2858,7908,2065⟩) (.leaf ⟨4016,-1898,-2884,7937,2144⟩)) (.branch (.leaf ⟨3973,-1886,-2782,7814,1928⟩) (.leaf ⟨3989,-1880,-2830,7841,2002⟩) (.leaf ⟨3976,-1822,-2795,7777,1941⟩) (.leaf ⟨3991,-1808,-2839,7802,2015⟩)) (.branch (.leaf ⟨4004,-1856,-2866,7868,2079⟩) (.leaf ⟨4018,-1814,-2887,7895,2158⟩) (.leaf ⟨4006,-1776,-2870,7828,2092⟩) (.leaf ⟨4020,-1724,-2886,7853,2170⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1088,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3914,-1739,-2575,7650,1673⟩) (.leaf ⟨3930,-1783,-2653,7671,1740⟩) (.leaf ⟨3917,-1700,-2596,7617,1683⟩) (.leaf ⟨3933,-1743,-2675,7637,1750⟩)) (.branch (.leaf ⟨3946,-1827,-2734,7693,1809⟩) (.leaf ⟨3963,-1873,-2818,7716,1880⟩) (.leaf ⟨3949,-1786,-2757,7658,1820⟩) (.leaf ⟨3965,-1695,-2765,7679,1891⟩)) (.branch (.leaf ⟨3919,-1661,-2617,7583,1693⟩) (.leaf ⟨3935,-1702,-2696,7602,1760⟩) (.leaf ⟨3922,-1622,-2637,7550,1702⟩) (.leaf ⟨3938,-1662,-2717,7568,1770⟩)) (.branch (.leaf ⟨3952,-1745,-2778,7622,1830⟩) (.leaf ⟨3968,-1788,-2863,7642,1901⟩) (.leaf ⟨3954,-1703,-2799,7586,1839⟩) (.leaf ⟨3970,-1548,-2775,7605,1910⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020103 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1088,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3978,-1754,-2805,7739,1953⟩) (.leaf ⟨3994,-1731,-2844,7763,2027⟩) (.leaf ⟨3981,-1680,-2811,7701,1964⟩) (.leaf ⟨3996,-1648,-2845,7723,2039⟩)) (.branch (.leaf ⟨4008,-1689,-2870,7787,2104⟩) (.leaf ⟨4022,-1627,-2879,7810,2181⟩) (.leaf ⟨4010,-1595,-2864,7745,2114⟩) (.leaf ⟨4024,-1519,-2867,7766,2191⟩)) (.branch (.leaf ⟨3983,-1600,-2813,7663,1974⟩) (.leaf ⟨3998,-1556,-2841,7683,2048⟩) (.leaf ⟨3986,-1513,-2810,7623,1983⟩) (.leaf ⟨4000,-1456,-2831,7641,2057⟩)) (.branch (.leaf ⟨4012,-1491,-2853,7702,2123⟩) (.leaf ⟨4026,-1401,-2847,7720,2198⟩) (.leaf ⟨4014,-1375,-2835,7658,2130⟩) (.leaf ⟨4027,-1268,-2819,7671,2202⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020110 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1024,1088⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4027,-1932,-2892,8009,2209⟩) (.leaf ⟨4040,-1868,-2891,8041,2291⟩) (.leaf ⟨4029,-1845,-2895,7967,2224⟩) (.leaf ⟨4042,-1773,-2888,7996,2306⟩)) (.branch (.leaf ⟨4052,-1786,-2873,8072,2374⟩) (.leaf ⟨4063,-1686,-2840,8102,2457⟩) (.leaf ⟨4054,-1681,-2865,8024,2387⟩) (.leaf ⟨4065,-1570,-2825,8050,2468⟩)) (.branch (.leaf ⟨4031,-1752,-2892,7923,2237⟩) (.leaf ⟨4044,-1670,-2880,7950,2318⟩) (.leaf ⟨4033,-1652,-2885,7878,2249⟩) (.leaf ⟨4045,-1557,-2866,7902,2328⟩)) (.branch (.leaf ⟨4055,-1567,-2851,7974,2398⟩) (.leaf ⟨4066,-1443,-2804,7995,2474⟩) (.leaf ⟨4057,-1441,-2829,7922,2404⟩) (.leaf ⟨4067,-1302,-2774,7936,2475⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020111 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1024,1088⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4073,-1569,-2790,8128,2538⟩) (.leaf ⟨4083,-1433,-2726,8149,2612⟩) (.leaf ⟨4075,-1440,-2769,8071,2543⟩) (.leaf ⟨4084,-1290,-2697,8083,2609⟩)) (.branch (.leaf ⟨4091,-1280,-2646,8160,2675⟩) (.leaf ⟨4099,-1108,-2553,8154,2717⟩) (.leaf ⟨4092,-1120,-2609,8082,2659⟩) (.leaf ⟨4099,-930,-2506,8059,2681⟩)) (.branch (.leaf ⟨4076,-1298,-2740,8009,2543⟩) (.leaf ⟨4084,-1131,-2659,8011,2598⟩) (.leaf ⟨4076,-1140,-2700,7941,2534⟩) (.leaf ⟨4085,-954,-2609,7929,2574⟩)) (.branch (.leaf ⟨4092,-943,-2561,7994,2629⟩) (.leaf ⟨4099,-731,-2447,7950,2625⟩) (.leaf ⟨4092,-744,-2500,7894,2582⟩) (.leaf ⟨4098,-509,-2373,7823,2545⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020112 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1088,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4035,-1542,-2871,7832,2259⟩) (.leaf ⟨4047,-1434,-2844,7852,2335⟩) (.leaf ⟨4036,-1420,-2850,7784,2266⟩) (.leaf ⟨4048,-1296,-2815,7799,2338⟩)) (.branch (.leaf ⟨4058,-1302,-2799,7866,2407⟩) (.leaf ⟨4068,-1145,-2734,7873,2469⟩) (.leaf ⟨4059,-1147,-2759,7806,2403⟩) (.leaf ⟨4068,-970,-2683,7802,2454⟩)) (.branch (.leaf ⟨4038,-1285,-2821,7734,2270⟩) (.leaf ⟨4049,-1143,-2775,7742,2336⟩) (.leaf ⟨4039,-1134,-2783,7680,2269⟩) (.leaf ⟨4050,-970,-2725,7680,2326⟩)) (.branch (.leaf ⟨4059,-972,-2708,7740,2391⟩) (.leaf ⟨4068,-772,-2620,7722,2426⟩) (.leaf ⟨4059,-775,-2645,7666,2368⟩) (.leaf ⟨4068,-549,-2542,7630,2383⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020113 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1088,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4077,-964,-2650,7865,2515⟩) (.leaf ⟨4085,-756,-2547,7836,2534⟩) (.leaf ⟨4077,-766,-2587,7779,2482⟩) (.leaf ⟨4084,-533,-2470,7729,2475⟩)) (.branch (.leaf ⟨4092,-521,-2425,7776,2513⟩) (.leaf ⟨4097,-261,-2284,7674,2435⟩) (.leaf ⟨4091,-272,-2333,7639,2416⟩) (.leaf ⟨4096,15,-2177,7497,2290⟩)) (.branch (.leaf ⟨4076,-542,-2509,7680,2431⟩) (.leaf ⟨4083,-282,-2377,7602,2391⟩) (.leaf ⟨4075,-291,-2416,7563,2358⟩) (.leaf ⟨4082,-2,-2267,7452,2275⟩)) (.branch (.leaf ⟨4089,6,-2225,7476,2287⟩) (.leaf ⟨4099,320,-2052,7282,2098⟩) (.leaf ⟨4092,314,-2098,7277,2113⟩) (.leaf ⟨4101,653,-1910,7027,1859⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020120 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3924,-1582,-2656,7516,1710⟩) (.leaf ⟨3941,-1621,-2737,7533,1778⟩) (.leaf ⟨3927,-1543,-2675,7482,1718⟩) (.leaf ⟨3943,-1580,-2756,7497,1786⟩)) (.branch (.leaf ⟨3957,-1661,-2820,7550,1848⟩) (.leaf ⟨3973,-1701,-2906,7567,1919⟩) (.leaf ⟨3960,-1618,-2840,7513,1856⟩) (.leaf ⟨3975,-1369,-2766,7528,1926⟩)) (.branch (.leaf ⟨3929,-1503,-2693,7447,1725⟩) (.leaf ⟨3946,-1539,-2775,7461,1793⟩) (.leaf ⟨3932,-1462,-2711,7412,1732⟩) (.leaf ⟨3948,-1497,-2793,7425,1799⟩)) (.branch (.leaf ⟨3962,-1576,-2859,7475,1862⟩) (.leaf ⟨3977,-1263,-2753,7488,1932⟩) (.leaf ⟨3964,-1216,-2713,7436,1867⟩) (.leaf ⟨3979,-1141,-2731,7447,1935⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020121 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3988,-1415,-2802,7583,1991⟩) (.leaf ⟨4002,-1343,-2814,7599,2063⟩) (.leaf ⟨3990,-1305,-2786,7542,1997⟩) (.leaf ⟨4004,-1216,-2789,7554,2067⟩)) (.branch (.leaf ⟨4016,-1245,-2808,7611,2134⟩) (.leaf ⟨4028,-1119,-2782,7620,2202⟩) (.leaf ⟨4017,-1098,-2772,7562,2134⟩) (.leaf ⟨4029,-949,-2733,7564,2196⟩)) (.branch (.leaf ⟨3992,-1181,-2763,7499,2001⟩) (.leaf ⟨4006,-1071,-2755,7507,2068⟩) (.leaf ⟨3994,-1039,-2731,7454,2002⟩) (.leaf ⟨4007,-905,-2709,7456,2064⟩)) (.branch (.leaf ⟨4018,-930,-2725,7509,2130⟩) (.leaf ⟨4030,-755,-2672,7502,2182⟩) (.leaf ⟨4019,-738,-2665,7451,2118⟩) (.leaf ⟨4030,-534,-2596,7432,2158⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020122 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3934,-1422,-2728,7377,1737⟩) (.leaf ⟨3951,-1456,-2810,7387,1804⟩) (.leaf ⟨3937,-1381,-2744,7340,1741⟩) (.leaf ⟨3953,-1414,-2827,7349,1807⟩)) (.branch (.leaf ⟨3967,-1490,-2895,7396,1871⟩) (.leaf ⟨3981,-1001,-2700,7403,1936⟩) (.leaf ⟨3969,-958,-2664,7355,1872⟩) (.leaf ⟨3983,-838,-2658,7357,1934⟩)) (.branch (.leaf ⟨3939,-1340,-2760,7303,1744⟩) (.leaf ⟨3956,-1372,-2843,7308,1808⟩) (.leaf ⟨3942,-1299,-2775,7264,1745⟩) (.leaf ⟨3957,-749,-2586,7266,1806⟩)) (.branch (.leaf ⟨3970,-796,-2624,7310,1869⟩) (.leaf ⟨3984,-648,-2604,7307,1926⟩) (.leaf ⟨3971,-607,-2571,7262,1863⟩) (.branch (.leaf ⟨3957,-1394,-3007,7272,1908⟩) (.leaf ⟨3965,-1410,-3052,7265,1932⟩) (.leaf ⟨3958,-1372,-3014,7244,1901⟩) (.leaf ⟨3967,-1388,-3059,7235,1922⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020123 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201230 box0201231 box0201232 box0201233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020130 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4040,-962,-2733,7621,2261⟩) (.leaf ⟨4050,-774,-2662,7610,2307⟩) (.leaf ⟨4040,-768,-2671,7555,2245⟩) (.leaf ⟨4050,-551,-2584,7530,2275⟩)) (.branch (.leaf ⟨4059,-552,-2567,7580,2331⟩) (.leaf ⟨4067,-297,-2447,7522,2319⟩) (.leaf ⟨4058,-300,-2472,7480,2275⟩) (.leaf ⟨4066,-14,-2335,7394,2228⟩)) (.branch (.leaf ⟨4040,-545,-2594,7481,2218⟩) (.leaf ⟨4049,-298,-2489,7437,2226⟩) (.leaf ⟨4039,-292,-2500,7395,2175⟩) (.branch (.leaf ⟨4032,-159,-2439,7382,2190⟩) (.leaf ⟨4038,-14,-2373,7343,2174⟩) (.leaf ⟨4033,-11,-2380,7326,2153⟩) (.leaf ⟨4039,141,-2310,7279,2127⟩))) (.branch (.leaf ⟨4057,-15,-2359,7361,2195⟩) (.branch (.leaf ⟨4053,139,-2278,7321,2173⟩) (.leaf ⟨4059,301,-2197,7251,2116⟩) (.leaf ⟨4055,301,-2210,7241,2107⟩) (.leaf ⟨4060,470,-2124,7160,2037⟩)) (.branch (.leaf ⟨4044,139,-2301,7293,2144⟩) (.leaf ⟨4050,301,-2222,7231,2097⟩) (.leaf ⟨4045,302,-2233,7220,2085⟩) (.leaf ⟨4051,471,-2149,7146,2026⟩)) (.branch (.leaf ⟨4056,470,-2138,7153,2032⟩) (.leaf ⟨4062,646,-2047,7058,1946⟩) (.leaf ⟨4057,647,-2060,7056,1946⟩) (.leaf ⟨4062,828,-1966,6948,1844⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020131 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1152,1216⟩⟩ :=
  covered_branch box0201310 box0201311 box0201312 box0201313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020132 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201320 box0201321 box0201322 box0201323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020133 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1216,1280⟩⟩ :=
  covered_branch box0201330 box0201331 box0201332 box0201333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020210 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3812,-1052,-2203,7184,1265⟩) (.leaf ⟨3828,-1076,-2269,7190,1321⟩) (.leaf ⟨3814,-1020,-2215,7157,1268⟩) (.leaf ⟨3831,-1043,-2281,7161,1324⟩)) (.branch (.leaf ⟨3845,-1100,-2337,7196,1379⟩) (.leaf ⟨3861,-1125,-2406,7202,1438⟩) (.leaf ⟨3847,-1066,-2349,7166,1381⟩) (.leaf ⟨3864,-1090,-2419,7171,1440⟩)) (.branch (.leaf ⟨3816,-988,-2226,7129,1270⟩) (.leaf ⟨3833,-1009,-2292,7132,1326⟩) (.leaf ⟨3818,-955,-2236,7100,1272⟩) (.leaf ⟨3835,-976,-2303,7103,1328⟩)) (.branch (.leaf ⟨3849,-1031,-2360,7136,1384⟩) (.leaf ⟨3866,-1054,-2430,7140,1442⟩) (.leaf ⟨3851,-997,-2371,7106,1385⟩) (.leaf ⟨3868,-1018,-2442,7108,1443⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020211 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3878,-1150,-2478,7208,1498⟩) (.leaf ⟨3894,-1176,-2552,7214,1559⟩) (.leaf ⟨3880,-1114,-2491,7176,1500⟩) (.leaf ⟨3897,-1139,-2565,7180,1561⟩)) (.branch (.leaf ⟨3911,-1203,-2629,7219,1621⟩) (.leaf ⟨3928,-1230,-2708,7222,1682⟩) (.leaf ⟨3913,-1164,-2642,7182,1621⟩) (.leaf ⟨3930,-1190,-2721,7183,1681⟩)) (.branch (.leaf ⟨3882,-1077,-2503,7143,1501⟩) (.leaf ⟨3899,-1101,-2578,7145,1561⟩) (.leaf ⟨3884,-1040,-2514,7109,1501⟩) (.branch (.leaf ⟨3865,-1067,-2568,7119,1546⟩) (.leaf ⟨3873,-1078,-2606,7118,1576⟩) (.leaf ⟨3866,-1048,-2573,7101,1546⟩) (.leaf ⟨3874,-1059,-2611,7100,1574⟩))) (.branch (.leaf ⟨3916,-1125,-2655,7144,1619⟩) (.branch (.leaf ⟨3896,-1154,-2711,7155,1665⟩) (.leaf ⟨3905,-1166,-2751,7153,1694⟩) (.leaf ⟨3897,-1134,-2717,7134,1663⟩) (.leaf ⟨3906,-1146,-2758,7130,1690⟩)) (.branch (.leaf ⟨3882,-1090,-2644,7117,1604⟩) (.leaf ⟨3890,-1102,-2683,7115,1632⟩) (.leaf ⟨3883,-1070,-2650,7097,1602⟩) (.leaf ⟨3891,-1082,-2689,7094,1629⟩)) (.branch (.leaf ⟨3899,-1114,-2723,7112,1660⟩) (.leaf ⟨3907,-1126,-2764,7107,1685⟩) (.leaf ⟨3900,-1094,-2729,7089,1655⟩) (.leaf ⟨3908,-1105,-2770,7083,1679⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020212 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0202120 box0202121 box0202122 box0202123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020213 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0202130 box0202131 box0202132 box0202133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020230 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0202300 box0202301 box0202302 box0202303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020231 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0202310 box0202311 box0202312 box0202313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020232 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0202320 box0202321 box0202322 box0202323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020233 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0202330 box0202331 box0202332 box0202333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020300 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203000 box0203001 box0203002 box0203003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020301 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203010 box0203011 box0203012 box0203013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020302 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203020 box0203021 box0203022 box0203023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020303 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203030 box0203031 box0203032 box0203033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203100 box0203101 box0203102 box0203103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1280,1344⟩⟩ :=
  covered_branch box0203110 box0203111 box0203112 box0203113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1344,1408⟩⟩ :=
  covered_branch box0203120 box0203121 box0203122 box0203123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020313 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4041,3699,-481,3093,-2013⟩) (.leaf ⟨4043,3782,-416,2784,-2318⟩) (.leaf ⟨4038,3765,-437,2842,-2265⟩) (.leaf ⟨4039,3840,-376,2545,-2559⟩)) (.branch (.leaf ⟨4044,3859,-354,2488,-2610⟩) (.leaf ⟨4045,3929,-295,2202,-2891⟩) (.leaf ⟨4040,3909,-317,2259,-2842⟩) (.leaf ⟨4041,3972,-261,1985,-3112⟩)) (.branch (.leaf ⟨4034,3820,-398,2603,-2507⟩) (.leaf ⟨4035,4235,-224,2315,-2792⟩) (.leaf ⟨4031,3865,-362,2369,-2745⟩) (.leaf ⟨4032,3926,-307,2093,-3020⟩)) (.branch (.leaf ⟨4037,3949,-284,2037,-3067⟩) (.leaf ⟨4038,4006,-230,1777,-3326⟩) (.leaf ⟨4033,3981,-254,1831,-3281⟩) (.leaf ⟨4034,4032,-203,1585,-3528⟩))) (.branch (.branch (.leaf ⟨4046,3993,-237,1930,-3159⟩) (.leaf ⟨4047,4052,-182,1673,-3413⟩) (.leaf ⟨4042,4029,-206,1726,-3369⟩) (.leaf ⟨4043,4083,-153,1483,-3611⟩)) (.leaf ⟨4066,4144,-89,1185,-3899⟩) (.leaf ⟨4058,4093,-140,1281,-3824⟩) (.leaf ⟨4059,4178,-42,884,-4234⟩)) (.branch (.branch (.leaf ⟨4027,3901,-330,2149,-2972⟩) (.leaf ⟨4028,3955,-278,1886,-3235⟩) (.leaf ⟨4023,3928,-302,1941,-3189⟩) (.leaf ⟨4024,4174,-188,1691,-3440⟩)) (.leaf ⟨4050,4038,-191,-196,-5628⟩) (.branch (.leaf ⟨4019,4130,-217,1745,-3396⟩) (.leaf ⟨4020,4154,-176,1510,-3635⟩) (.leaf ⟨4015,4110,-205,1563,-3592⟩) (.leaf ⟨4017,4003,-206,1341,-3820⟩)) (.leaf ⟨4042,4057,-148,1071,-4090⟩)) (.branch (.leaf ⟨4051,4120,-96,976,-4164⟩) (.leaf ⟨4053,4192,-4,639,-4527⟩) (.leaf ⟨4044,4127,-58,728,-4461⟩) (.leaf ⟨4046,4189,30,450,-4779⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020320 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203200 box0203201 box0203202 box0203203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020321 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203210 box0203211 box0203212 box0203213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020322 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0203220 box0203221 box0203222 box0203223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020323 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1472,1536⟩⟩ :=
  covered_branch box0203230 box0203231 box0203232 box0203233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020330 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1408,1472⟩⟩ :=
  covered_branch box0203300 box0203301 box0203302 box0203303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020331 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4033,3990,-199,-47,-5556⟩) (.leaf ⟨4035,4058,-112,819,-4392⟩) (.leaf ⟨4026,3987,-164,913,-4321⟩) (.leaf ⟨4028,4047,-80,623,-4651⟩)) (.branch (.leaf ⟨4037,4119,-26,536,-4716⟩) (.leaf ⟨4040,4175,60,313,-4993⟩) (.leaf ⟨4030,4102,4,396,-4933⟩) (.leaf ⟨4034,4153,87,222,-5174⟩)) (.branch (.leaf ⟨4019,3971,-133,713,-4585⟩) (.leaf ⟨4021,4026,-51,480,-4871⟩) (.leaf ⟨4011,3948,-105,566,-4807⟩) (.leaf ⟨4014,3999,-25,384,-5055⟩)) (.branch (.leaf ⟨4024,4077,30,302,-5115⟩) (.leaf ⟨4027,4124,112,171,-5323⟩) (.leaf ⟨4017,4047,55,249,-5266⟩) (.leaf ⟨4021,4093,135,152,-5448⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020332 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3968,3679,-421,1836,-3418⟩) (.leaf ⟨3970,3713,-381,1615,-3651⟩) (.leaf ⟨3964,3673,-403,1673,-3604⟩) (.leaf ⟨3966,3705,-364,1468,-3824⟩)) (.branch (.leaf ⟨3972,3745,-341,1412,-3868⟩) (.leaf ⟨3973,3813,-288,1228,-4069⟩) (.leaf ⟨3968,3736,-325,1280,-4028⟩) (.leaf ⟨3969,3794,-276,1111,-4215⟩)) (.branch (.leaf ⟨3960,3665,-387,1524,-3779⟩) (.leaf ⟨3962,3695,-348,1334,-3985⟩) (.leaf ⟨3956,3655,-371,1389,-3941⟩) (.leaf ⟨3958,3684,-333,1214,-4135⟩)) (.leaf ⟨3988,3733,-283,312,-5343⟩)) (.branch (.leaf ⟨3999,3814,-235,900,-4443⟩) (.leaf ⟨4001,3868,-157,654,-4740⟩) (.leaf ⟨3991,3787,-207,744,-4673⟩) (.leaf ⟨3994,3838,-131,550,-4930⟩)) (.branch (.leaf ⟨3978,3650,-330,393,-5267⟩) (.leaf ⟨3981,3705,-256,836,-4603⟩) (.leaf ⟨3970,3622,-302,930,-4530⟩) (.leaf ⟨3973,3674,-229,723,-4797⟩)) (.branch (.leaf ⟨3984,3756,-181,636,-4865⟩) (.leaf ⟨3987,3806,-106,488,-5085⟩) (.leaf ⟨3976,3723,-156,570,-5022⟩) (.leaf ⟨3979,3771,-82,460,-5211⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020333 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4004,3919,-79,466,-4993⟩) (.leaf ⟨4006,3967,0,328,-5206⟩) (.leaf ⟨3997,3887,-54,408,-5147⟩) (.leaf ⟨4000,3934,24,306,-5332⟩)) (.branch (.leaf ⟨4011,4014,79,229,-5391⟩) (.leaf ⟨4015,4058,158,157,-5551⟩) (.leaf ⟨4004,3979,101,233,-5493⟩) (.leaf ⟨4008,4022,180,180,-5636⟩)) (.branch (.leaf ⟨3989,3853,-30,383,-5272⟩) (.leaf ⟨3993,3899,47,309,-5434⟩) (.leaf ⟨3982,3818,-7,384,-5374⟩) (.leaf ⟨3987,3862,69,330,-5517⟩)) (.branch (.leaf ⟨3998,3943,124,255,-5577⟩) (.leaf ⟨4002,3985,201,214,-5708⟩) (.leaf ⟨3991,3906,145,289,-5647⟩) (.leaf ⟨3996,3948,222,256,-5769⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021000 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1024,1088⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4105,-917,-2446,8124,2727⟩) (.leaf ⟨4111,-707,-2325,8059,2690⟩) (.leaf ⟨4105,-718,-2388,8006,2661⟩) (.leaf ⟨4111,-486,-2255,7908,2583⟩)) (.branch (.leaf ⟨4116,-476,-2191,7947,2589⟩) (.leaf ⟨4120,-228,-2043,7776,2412⟩) (.leaf ⟨4115,-232,-2108,7756,2434⟩) (.leaf ⟨4120,40,-1948,7536,2198⟩)) (.branch (.leaf ⟨4105,-497,-2316,7867,2568⟩) (.leaf ⟨4110,-240,-2170,7732,2444⟩) (.leaf ⟨4104,-250,-2229,7705,2444⟩) (.leaf ⟨4109,32,-2069,7526,2265⟩)) (.branch (.leaf ⟨4114,37,-2010,7534,2238⟩) (.leaf ⟨4122,332,-1836,7254,1935⟩) (.leaf ⟨4117,333,-1894,7268,1991⟩) (.leaf ⟨4123,648,-1707,6932,1628⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021001 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1024,1088⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4124,38,-1885,7536,2150⟩) (.leaf ⟨4130,316,-1715,7216,1797⟩) (.leaf ⟨4126,327,-1776,7237,1871⟩) (.leaf ⟨4132,624,-1595,6860,1460⟩)) (.branch (.leaf ⟨4136,603,-1538,6821,1368⟩) (.leaf ⟨4141,894,-1355,6359,880⟩) (.leaf ⟨4137,926,-1407,6411,983⟩) (.leaf ⟨4142,1227,-1216,5900,458⟩)) (.branch (.leaf ⟨4128,639,-1651,6897,1547⟩) (.leaf ⟨4134,952,-1459,6461,1081⟩) (.leaf ⟨4130,972,-1511,6512,1178⟩) (.leaf ⟨4135,1296,-1309,6022,667⟩)) (.branch (.leaf ⟨4138,1265,-1262,5962,564⟩) (.leaf ⟨4142,1571,-1065,5411,11⟩) (.leaf ⟨4139,1615,-1106,5476,115⟩) (.leaf ⟨4143,1922,-905,4888,-459⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021002 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1088,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4103,24,-2125,7513,2283⟩) (.leaf ⟨4111,331,-1950,7279,2038⟩) (.leaf ⟨4105,326,-2003,7283,2074⟩) (.leaf ⟨4113,655,-1814,6989,1762⟩)) (.branch (.leaf ⟨4119,653,-1761,6961,1698⟩) (.leaf ⟨4125,986,-1562,6563,1272⟩) (.leaf ⟨4120,996,-1612,6610,1358⟩) (.leaf ⟨4126,1342,-1403,6150,873⟩)) (.branch (.leaf ⟨4107,655,-1863,7011,1816⟩) (.leaf ⟨4115,1003,-1661,6653,1436⟩) (.leaf ⟨4109,1007,-1707,6693,1506⟩) (.leaf ⟨4116,1369,-1494,6271,1061⟩)) (.branch (.leaf ⟨4121,1357,-1449,6213,970⟩) (.leaf ⟨4127,1708,-1233,5694,434⟩) (.leaf ⟨4122,1729,-1275,5768,539⟩) (.leaf ⟨4127,2077,-1057,5200,-35⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021003 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1088,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4131,1322,-1357,6085,771⟩) (.leaf ⟨4135,1652,-1149,5548,222⟩) (.leaf ⟨4131,1683,-1191,5621,329⟩) (.leaf ⟨4135,2012,-980,5039,-250⟩)) (.branch (.leaf ⟨4139,1970,-942,4962,-356⟩) (.leaf ⟨4142,2271,-741,4352,-939⟩) (.leaf ⟨4139,2324,-774,4424,-843⟩) (.leaf ⟨4141,2612,-577,3804,-1425⟩)) (.branch (.leaf ⟨4131,2048,-1018,5119,-143⟩) (.leaf ⟨4135,2369,-808,4504,-741⟩) (.leaf ⟨4131,2408,-843,4588,-637⟩) (.leaf ⟨4134,2714,-639,3956,-1240⟩)) (.branch (.leaf ⟨4138,2667,-607,3875,-1336⟩) (.leaf ⟨4140,2938,-417,3254,-1910⟩) (.leaf ⟨4136,2993,-445,3327,-1826⟩) (.leaf ⟨4137,3242,-264,2723,-2381⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021020 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4098,1192,-1634,6550,1374⟩) (.leaf ⟨4101,1376,-1526,6340,1152⟩) (.leaf ⟨4098,1380,-1547,6366,1192⟩) (.leaf ⟨4101,1565,-1437,6139,954⟩)) (.leaf ⟨4117,1745,-1316,5840,640⟩) (.branch (.leaf ⟨4098,1570,-1457,6169,997⟩) (.leaf ⟨4101,1755,-1346,5927,744⟩) (.leaf ⟨4098,1761,-1365,5960,791⟩) (.leaf ⟨4101,1946,-1254,5702,523⟩)) (.leaf ⟨4117,2122,-1133,5367,180⟩)) (.branch (.leaf ⟨4122,2102,-1095,5284,74⟩) (.leaf ⟨4126,2441,-879,4678,-528⟩) (.leaf ⟨4121,2468,-914,4769,-418⟩) (.leaf ⟨4125,2788,-705,4134,-1036⟩)) (.branch (.branch (.leaf ⟨4097,1953,-1272,5742,575⟩) (.leaf ⟨4100,2135,-1161,5470,295⟩) (.leaf ⟨4097,2143,-1179,5510,346⟩) (.leaf ⟨4099,2322,-1068,5228,58⟩)) (.branch (.leaf ⟨4102,2313,-1050,5184,5⟩) (.leaf ⟨4104,2485,-941,4884,-296⟩) (.leaf ⟨4101,2495,-959,4930,-241⟩) (.leaf ⟨4103,2662,-852,4621,-547⟩)) (.branch (.leaf ⟨4096,2330,-1085,5270,111⟩) (.leaf ⟨4098,2505,-976,4976,-186⟩) (.leaf ⟨4095,2513,-993,5021,-133⟩) (.leaf ⟨4097,2682,-886,4717,-438⟩)) (.branch (.leaf ⟨4100,2673,-869,4669,-492⟩) (.leaf ⟨4102,2833,-764,4353,-803⟩) (.leaf ⟨4099,2844,-781,4402,-748⟩) (.leaf ⟨4100,2997,-680,4085,-1059⟩))) (.branch (.leaf ⟨4120,2816,-739,4228,-929⟩) (.leaf ⟨4122,3111,-540,3587,-1543⟩) (.leaf ⟨4117,3137,-574,3683,-1442⟩) (.leaf ⟨4119,3403,-388,3045,-2046⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021021 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4129,2754,-671,4045,-1137⟩) (.leaf ⟨4132,3039,-475,3407,-1738⟩) (.leaf ⟨4127,3079,-507,3495,-1642⟩) (.leaf ⟨4129,3338,-323,2868,-2225⟩)) (.branch (.leaf ⟨4133,3294,-293,2792,-2305⟩) (.leaf ⟨4135,3519,-123,2207,-2839⟩) (.leaf ⟨4130,3566,-153,2277,-2769⟩) (.leaf ⟨4131,3764,4,1731,-3269⟩)) (.branch (.leaf ⟨4124,3374,-355,2954,-2137⟩) (.leaf ⟨4126,3605,-184,2350,-2696⟩) (.leaf ⟨4121,3635,-218,2432,-2617⟩) (.leaf ⟨4122,3836,-62,1866,-3142⟩)) (.branch (.leaf ⟨4127,3805,-28,1793,-3209⟩) (.leaf ⟨4129,3977,117,1288,-3677⟩) (.leaf ⟨4124,4008,82,1350,-3622⟩) (.leaf ⟨4126,4155,215,895,-4051⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021022 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4094,2690,-903,4764,-383⟩) (.leaf ⟨4095,2852,-798,4455,-691⟩) (.leaf ⟨4092,2860,-815,4503,-636⟩) (.leaf ⟨4094,3015,-714,4184,-951⟩)) (.branch (.leaf ⟨4097,3007,-697,4134,-1005⟩) (.leaf ⟨4099,3153,-599,3810,-1319⟩) (.leaf ⟨4095,3162,-616,3864,-1262⟩) (.leaf ⟨4097,3299,-522,3539,-1576⟩)) (.branch (.leaf ⟨4090,3022,-731,4238,-893⟩) (.leaf ⟨4092,3169,-633,3914,-1209⟩) (.leaf ⟨4088,3175,-650,3969,-1153⟩) (.leaf ⟨4090,3313,-557,3644,-1468⟩)) (.branch (.leaf ⟨4093,3307,-539,3593,-1521⟩) (.leaf ⟨4094,3436,-450,3273,-1828⟩) (.leaf ⟨4091,3442,-467,3323,-1777⟩) (.leaf ⟨4092,3562,-382,3006,-2080⟩))) (.branch (.leaf ⟨4114,3424,-423,3139,-1951⟩) (.leaf ⟨4116,3657,-254,2519,-2533⟩) (.leaf ⟨4110,3672,-290,2614,-2444⟩) (.leaf ⟨4111,3871,-137,2031,-2992⟩)) (.branch (.branch (.leaf ⟨4086,3318,-574,3698,-1413⟩) (.leaf ⟨4087,3447,-485,3377,-1723⟩) (.leaf ⟨4084,3450,-503,3428,-1672⟩) (.leaf ⟨4085,3569,-418,3110,-1979⟩)) (.branch (.leaf ⟨4089,3567,-400,3056,-2031⟩) (.leaf ⟨4089,3678,-318,2748,-2325⟩) (.leaf ⟨4086,3680,-337,2797,-2278⟩) (.leaf ⟨4087,3783,-260,2492,-2568⟩)) (.branch (.leaf ⟨4081,3570,-437,3164,-1926⟩) (.leaf ⟨4082,3681,-357,2850,-2228⟩) (.leaf ⟨4079,3680,-376,2901,-2180⟩) (.leaf ⟨4079,3781,-300,2597,-2471⟩)) (.leaf ⟨4099,3876,-217,2216,-2826⟩)) (.branch (.leaf ⟨4105,3878,-176,2122,-2911⟩) (.leaf ⟨4106,4046,-37,1582,-3422⟩) (.leaf ⟨4100,4042,-80,1669,-3348⟩) (.leaf ⟨4102,4183,46,1179,-3818⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021023 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4117,3858,-98,1944,-3070⟩) (.leaf ⟨4118,4030,44,1422,-3559⟩) (.leaf ⟨4112,4042,4,1500,-3492⟩) (.leaf ⟨4115,4187,134,1024,-3945⟩)) (.branch (.leaf ⟨4121,4176,176,955,-4001⟩) (.leaf ⟨4123,4301,298,554,-4391⟩) (.leaf ⟨4117,4311,255,615,-4343⟩) (.leaf ⟨4119,4416,369,270,-4694⟩)) (.branch (.leaf ⟨4108,4189,91,1100,-3882⟩) (.leaf ⟨4111,4311,210,681,-4292⟩) (.leaf ⟨4104,4302,163,755,-4235⟩) (.leaf ⟨4106,4403,273,396,-4600⟩)) (.branch (.leaf ⟨4113,4415,322,330,-4650⟩) (.leaf ⟨4114,4503,429,41,-4960⟩) (.leaf ⟨4108,4491,379,101,-4918⟩) (.leaf ⟨4110,4566,480,-138,-5195⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021200 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4076,3778,-320,2647,-2425⟩) (.leaf ⟨4077,3871,-248,2348,-2711⟩) (.leaf ⟨4073,3865,-269,2401,-2664⟩) (.leaf ⟨4074,3949,-201,2112,-2941⟩)) (.leaf ⟨4093,4031,-125,1762,-3268⟩) (.leaf ⟨4086,4012,-169,1859,-3186⟩) (.leaf ⟨4088,4146,-49,1354,-3677⟩)) (.branch (.leaf ⟨4094,4168,-1,1267,-3747⟩) (.leaf ⟨4097,4285,114,833,-4174⟩) (.leaf ⟨4090,4259,64,914,-4111⟩) (.leaf ⟨4092,4356,171,542,-4491⟩)) (.branch (.leaf ⟨4080,4117,-97,1448,-3599⟩) (.leaf ⟨4082,4227,13,1002,-4043⟩) (.leaf ⟨4074,4188,-38,1092,-3972⟩) (.leaf ⟨4076,4279,65,706,-4368⟩)) (.branch (.leaf ⟨4084,4321,118,623,-4431⟩) (.leaf ⟨4087,4402,218,309,-4769⟩) (.leaf ⟨4079,4358,163,386,-4713⟩) (.leaf ⟨4081,4426,258,130,-5009⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021201 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4099,4384,223,467,-4547⟩) (.leaf ⟨4101,4469,326,166,-4871⟩) (.leaf ⟨4094,4439,273,236,-4822⟩) (.leaf ⟨4096,4511,371,-11,-5108⟩)) (.branch (.leaf ⟨4103,4543,426,-77,-5153⟩) (.leaf ⟨4105,4607,523,-269,-5398⟩) (.leaf ⟨4098,4575,467,-206,-5356⟩) (.leaf ⟨4100,4631,560,-358,-5572⟩)) (.branch (.leaf ⟨4089,4472,315,57,-5060⟩) (.leaf ⟨4091,4534,409,-140,-5312⟩) (.leaf ⟨4084,4487,351,-71,-5265⟩) (.leaf ⟨4086,4542,442,-226,-5486⟩)) (.branch (.leaf ⟨4093,4590,502,-293,-5530⟩) (.leaf ⟨4095,4640,593,-411,-5722⟩) (.leaf ⟨4088,4591,532,-344,-5679⟩) (.leaf ⟨4090,4637,622,-434,-5851⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021202 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4068,4231,11,793,-4303⟩) (.leaf ⟨4070,4307,107,468,-4653⟩) (.leaf ⟨4062,4252,52,552,-4592⟩) (.leaf ⟨4065,4317,143,284,-4900⟩)) (.branch (.leaf ⟨4073,4374,201,206,-4955⟩) (.leaf ⟨4076,4434,292,1,-5216⟩) (.leaf ⟨4067,4375,233,76,-5163⟩) (.leaf ⟨4070,4428,322,-84,-5390⟩)) (.branch (.leaf ⟨4056,4255,86,366,-4841⟩) (.leaf ⟨4059,4312,175,152,-5109⟩) (.leaf ⟨4050,4245,117,231,-5053⟩) (.leaf ⟨4053,4297,203,66,-5286⟩)) (.branch (.leaf ⟨4062,4365,262,-10,-5339⟩) (.leaf ⟨4064,4413,349,-132,-5537⟩) (.leaf ⟨4056,4345,288,-58,-5487⟩) (.leaf ⟨4059,4390,374,-149,-5662⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021203 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4078,4488,382,-156,-5439⟩) (.leaf ⟨4081,4537,471,-275,-5634⟩) (.leaf ⟨4073,4477,410,-204,-5587⟩) (.leaf ⟨4075,4522,497,-295,-5760⟩)) (.branch (.leaf ⟨4083,4582,560,-366,-5806⟩) (.leaf ⟨4085,4624,648,-435,-5962⟩) (.leaf ⟨4078,4564,584,-364,-5916⟩) (.leaf ⟨4080,4604,671,-418,-6059⟩)) (.branch (.leaf ⟨4067,4458,435,-223,-5712⟩) (.leaf ⟨4070,4500,521,-292,-5868⟩) (.leaf ⟨4061,4433,459,-218,-5819⟩) (.leaf ⟨4064,4473,544,-272,-5962⟩)) (.branch (.leaf ⟨4072,4540,608,-345,-6011⟩) (.leaf ⟨4075,4579,694,-388,-6146⟩) (.leaf ⟨4067,4512,629,-314,-6096⟩) (.leaf ⟨4070,4549,715,-349,-6224⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021220 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4043,4226,144,143,-5230⟩) (.leaf ⟨4047,4274,228,17,-5434⟩) (.leaf ⟨4037,4200,169,94,-5380⟩) (.leaf ⟨4041,4246,252,0,-5558⟩)) (.branch (.leaf ⟨4050,4319,313,-75,-5611⟩) (.leaf ⟨4053,4362,397,-144,-5768⟩) (.leaf ⟨4044,4289,335,-69,-5716⟩) (.leaf ⟨4047,4330,418,-122,-5859⟩)) (.branch (.leaf ⟨4031,4170,193,76,-5504⟩) (.leaf ⟨4034,4213,275,6,-5662⟩) (.leaf ⟨4025,4136,216,82,-5607⟩) (.leaf ⟨4028,4179,297,29,-5750⟩)) (.branch (.leaf ⟨4038,4255,357,-47,-5805⟩) (.leaf ⟨4041,4295,439,-88,-5938⟩) (.leaf ⟨4032,4219,378,-12,-5882⟩) (.leaf ⟨4035,4259,460,-46,-6007⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021221 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4056,4403,481,-197,-5911⟩) (.leaf ⟨4059,4442,565,-239,-6044⟩) (.leaf ⟨4050,4369,502,-164,-5992⟩) (.leaf ⟨4053,4407,585,-198,-6118⟩)) (.branch (.leaf ⟨4062,4479,650,-274,-6172⟩) (.leaf ⟨4064,4515,734,-303,-6295⟩) (.leaf ⟨4056,4444,669,-227,-6241⟩) (.leaf ⟨4059,4480,754,-251,-6361⟩)) (.branch (.leaf ⟨4045,4334,522,-122,-6064⟩) (.leaf ⟨4048,4371,605,-150,-6185⟩) (.leaf ⟨4039,4297,542,-74,-6128⟩) (.leaf ⟨4042,4334,624,-98,-6247⟩)) (.leaf ⟨4093,4406,740,-157,-6405⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021222 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4019,4101,237,105,-5694⟩) (.leaf ⟨4022,4142,318,64,-5825⟩) (.leaf ⟨4012,4064,259,139,-5767⟩) (.leaf ⟨4016,4105,338,106,-5891⟩)) (.branch (.leaf ⟨4026,4182,398,30,-5950⟩) (.leaf ⟨4030,4221,479,2,-6070⟩) (.leaf ⟨4020,4144,418,78,-6011⟩) (.leaf ⟨4024,4182,499,54,-6127⟩)) (.branch (.leaf ⟨4006,4027,279,181,-5831⟩) (.leaf ⟨4010,4067,358,154,-5949⟩) (.leaf ⟨4000,3989,300,228,-5886⟩) (.leaf ⟨4004,4028,378,205,-6001⟩)) (.branch (.leaf ⟨4014,4106,438,130,-6065⟩) (.leaf ⟨4018,4143,518,109,-6179⟩) (.leaf ⟨4009,4067,457,184,-6114⟩) (.leaf ⟨4013,4104,536,167,-6227⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021223 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.leaf ⟨4076,4257,611,-3,-6284⟩) (.leaf ⟨4083,4328,776,-35,-6515⟩) (.leaf ⟨4066,4179,648,116,-6383⟩) (.leaf ⟨4074,4248,811,95,-6612⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022010 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0220100 box0220101 box0220102 box0220103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022011 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0220110 box0220111 box0220112 box0220113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022012 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0220120 box0220121 box0220122 box0220123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022013 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0220130 box0220131 box0220132 box0220133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022030 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3794,2622,-844,1235,-4460⟩) (.leaf ⟨3798,2653,-820,1216,-4490⟩) (.leaf ⟨3790,2613,-828,1250,-4469⟩) (.leaf ⟨3794,2643,-804,1231,-4499⟩)) (.outside) (.branch (.leaf ⟨3786,2603,-812,1265,-4479⟩) (.leaf ⟨3789,2633,-789,1246,-4509⟩) (.leaf ⟨3781,2592,-797,1280,-4488⟩) (.leaf ⟨3785,2622,-774,3033,-2485⟩))) (.outside) (.branch (.outside) (.branch (.leaf ⟨3777,2582,-782,3033,-2501⟩) (.leaf ⟨3781,2611,-759,2871,-2684⟩) (.outside) (.leaf ⟨3777,2600,-744,2719,-2874⟩)) (.outside) (.branch (.outside) (.leaf ⟨3773,2589,-730,2577,-3055⟩) (.outside) (.leaf ⟨3769,2578,-716,2446,-3226⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022031 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1664,1728⟩⟩ :=
  covered_branch box0220310 box0220311 box0220312 box0220313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022032 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3765,2567,-702,2325,-3387⟩) (.outside) (.outside)) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022033 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1728,1792⟩⟩ :=
  covered_branch box0220330 box0220331 box0220332 box0220333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0221000 box0221001 box0221002 box0221003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1536,1600⟩⟩ :=
  covered_branch box0221010 box0221011 box0221012 box0221013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1600,1664⟩⟩ :=
  covered_branch box0221020 box0221021 box0221022 box0221023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022103 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3886,3249,-463,1324,-4259⟩) (.leaf ⟨3888,3276,-431,1200,-4410⟩) (.leaf ⟨3882,3234,-449,1252,-4368⟩) (.leaf ⟨3884,3260,-417,1141,-4508⟩)) (.leaf ⟨3919,3307,-376,1001,-4680⟩) (.leaf ⟨3907,3224,-413,819,-5044⟩) (.leaf ⟨3911,3276,-350,944,-4820⟩)) (.branch (.leaf ⟨3923,3359,-311,860,-4889⟩) (.leaf ⟨3928,3408,-244,762,-5063⟩) (.leaf ⟨3916,3326,-285,839,-4998⟩) (.leaf ⟨3920,3375,-220,769,-5144⟩)) (.branch (.leaf ⟨3899,3194,-387,1030,-4749⟩) (.leaf ⟨3904,3245,-325,917,-4932⟩) (.leaf ⟨3891,3163,-362,997,-4864⟩) (.leaf ⟨3896,3213,-300,915,-5017⟩)) (.branch (.leaf ⟨3908,3294,-261,842,-5081⟩) (.leaf ⟨3913,3343,-196,791,-5207⟩) (.leaf ⟨3901,3262,-236,861,-5144⟩) (.leaf ⟨3905,3310,-172,823,-5253⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022110 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3962,3590,-276,812,-4728⟩) (.leaf ⟨3965,3641,-204,652,-4957⟩) (.leaf ⟨3954,3558,-250,737,-4891⟩) (.leaf ⟨3958,3607,-179,617,-5087⟩)) (.branch (.leaf ⟨3969,3689,-131,538,-5150⟩) (.leaf ⟨3972,3736,-58,459,-5313⟩) (.leaf ⟨3961,3655,-108,535,-5252⟩) (.leaf ⟨3965,3701,-35,478,-5395⟩)) (.branch (.leaf ⟨3947,3524,-225,696,-5023⟩) (.leaf ⟨3950,3573,-155,610,-5190⟩) (.leaf ⟨3939,3490,-201,686,-5127⟩) (.leaf ⟨3943,3538,-131,624,-5271⟩)) (.branch (.leaf ⟨3954,3619,-84,551,-5333⟩) (.leaf ⟨3958,3665,-12,508,-5460⟩) (.leaf ⟨3947,3584,-61,580,-5397⟩) (.leaf ⟨3951,3629,10,546,-5513⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022111 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3976,3782,16,404,-5457⟩) (.leaf ⟨3980,3826,91,362,-5586⟩) (.leaf ⟨3969,3746,38,436,-5523⟩) (.leaf ⟨3974,3789,113,403,-5643⟩)) (.branch (.leaf ⟨3985,3869,167,330,-5706⟩) (.leaf ⟨3990,3910,243,302,-5822⟩) (.leaf ⟨3979,3831,188,375,-5757⟩) (.leaf ⟨3984,3873,263,352,-5868⟩)) (.branch (.leaf ⟨3963,3709,61,475,-5578⟩) (.leaf ⟨3968,3752,134,448,-5690⟩) (.leaf ⟨3956,3673,82,519,-5622⟩) (.leaf ⟨3961,3716,155,495,-5729⟩)) (.branch (.leaf ⟨3973,3794,209,424,-5799⟩) (.leaf ⟨3977,3835,284,403,-5907⟩) (.leaf ⟨3966,3757,229,474,-5835⟩) (.leaf ⟨3971,3798,304,456,-5940⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022112 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3932,3457,-177,696,-5208⟩) (.leaf ⟨3936,3504,-108,651,-5333⟩) (.leaf ⟨3924,3423,-153,721,-5270⟩) (.leaf ⟨3928,3470,-85,686,-5382⟩)) (.branch (.leaf ⟨3940,3550,-38,617,-5447⟩) (.leaf ⟨3944,3594,32,589,-5555⟩) (.leaf ⟨3932,3515,-16,658,-5487⟩) (.leaf ⟨3938,3559,54,633,-5589⟩)) (.branch (.leaf ⟨3917,3390,-129,755,-5317⟩) (.leaf ⟨3921,3436,-62,726,-5420⟩) (.leaf ⟨3910,3357,-106,793,-5354⟩) (.leaf ⟨3914,3402,-40,767,-5449⟩)) (.branch (.leaf ⟨3925,3480,6,701,-5518⟩) (.leaf ⟨3931,3524,76,679,-5616⟩) (.leaf ⟨3919,3446,28,745,-5543⟩) (.leaf ⟨3925,3489,97,725,-5637⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022113 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3950,3637,104,565,-5659⟩) (.leaf ⟨3955,3679,176,544,-5762⟩) (.leaf ⟨3943,3602,125,612,-5689⟩) (.leaf ⟨3949,3643,197,593,-5789⟩)) (.branch (.leaf ⟨3960,3720,249,525,-5865⟩) (.leaf ⟨3965,3760,324,509,-5969⟩) (.leaf ⟨3954,3684,270,576,-5890⟩) (.leaf ⟨3959,3723,343,562,-5992⟩)) (.branch (.leaf ⟨3937,3566,146,659,-5713⟩) (.leaf ⟨3943,3607,217,642,-5811⟩) (.leaf ⟨3931,3531,167,707,-5732⟩) (.leaf ⟨3937,3572,238,691,-5828⟩)) (.branch (.leaf ⟨3948,3647,289,627,-5910⟩) (.leaf ⟨3954,3687,362,614,-6010⟩) (.leaf ⟨3942,3611,309,678,-5926⟩) (.leaf ⟨3948,3650,382,667,-6025⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022120 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3830,2916,-589,1803,-3851⟩) (.leaf ⟨3833,2944,-561,1655,-4028⟩) (.leaf ⟨3826,2903,-575,1716,-3976⟩) (.leaf ⟨3829,2930,-548,1580,-4141⟩)) (.branch (.leaf ⟨3836,2971,-533,1522,-4190⟩) (.leaf ⟨3839,2998,-505,1403,-4338⟩) (.leaf ⟨3832,2957,-520,1459,-4291⟩) (.leaf ⟨3835,2984,-492,1352,-4427⟩)) (.branch (.leaf ⟨3822,2889,-561,1638,-4091⟩) (.leaf ⟨3825,2916,-534,1514,-4244⟩) (.leaf ⟨3818,2876,-548,1571,-4196⟩) (.leaf ⟨3821,2903,-521,1458,-4337⟩)) (.branch (.leaf ⟨3828,2943,-506,1405,-4383⟩) (.leaf ⟨3831,2970,-478,1309,-4508⟩) (.leaf ⟨3824,2929,-493,1360,-4465⟩) (.leaf ⟨3827,2956,-465,1274,-4580⟩))) (.branch (.leaf ⟨3873,3030,-455,994,-4941⟩) (.leaf ⟨3878,3082,-397,1080,-4795⟩) (.leaf ⟨3865,3002,-429,1164,-4724⟩) (.leaf ⟨3871,3053,-371,1065,-4887⟩)) (.branch (.branch (.leaf ⟨3814,2863,-534,1513,-4292⟩) (.leaf ⟨3817,2889,-507,1411,-4422⟩) (.leaf ⟨3810,2849,-521,1463,-4378⟩) (.leaf ⟨3813,2876,-494,1372,-4498⟩)) (.leaf ⟨3852,2922,-460,1095,-4901⟩) (.leaf ⟨3838,2843,-488,1159,-4848⟩) (.leaf ⟨3844,2894,-434,1223,-4752⟩)) (.branch (.leaf ⟨3857,2973,-404,1143,-4820⟩) (.leaf ⟨3863,3024,-346,1071,-4955⟩) (.leaf ⟨3850,2945,-378,1142,-4893⟩) (.leaf ⟨3855,2995,-321,1090,-5005⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022121 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3884,3133,-336,989,-4952⟩) (.leaf ⟨3888,3182,-275,930,-5081⟩) (.leaf ⟨3876,3103,-312,1000,-5018⟩) (.leaf ⟨3881,3151,-251,956,-5128⟩)) (.branch (.leaf ⟨3893,3231,-212,890,-5190⟩) (.leaf ⟨3898,3278,-148,859,-5288⟩) (.leaf ⟨3886,3199,-189,924,-5225⟩) (.leaf ⟨3891,3246,-125,897,-5315⟩)) (.branch (.leaf ⟨3868,3073,-287,1023,-5066⟩) (.leaf ⟨3873,3121,-227,989,-5162⟩) (.leaf ⟨3861,3043,-263,1053,-5101⟩) (.leaf ⟨3866,3091,-203,1024,-5188⟩)) (.branch (.leaf ⟨3878,3168,-165,961,-5250⟩) (.leaf ⟨3883,3214,-103,937,-5336⟩) (.leaf ⟨3871,3137,-142,999,-5270⟩) (.leaf ⟨3876,3182,-80,976,-5352⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022122 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3830,2816,-462,1305,-4684⟩) (.leaf ⟨3836,2867,-408,1216,-4829⟩) (.leaf ⟨3823,2790,-436,1290,-4767⟩) (.leaf ⟨3829,2840,-383,1224,-4886⟩)) (.branch (.leaf ⟨3842,2917,-353,1157,-4945⟩) (.leaf ⟨3848,2966,-297,1117,-5041⟩) (.leaf ⟨3834,2889,-329,1180,-4983⟩) (.leaf ⟨3840,2937,-273,1148,-5067⟩)) (.branch (.leaf ⟨3815,2764,-411,1293,-4827⟩) (.leaf ⟨3821,2813,-359,1244,-4926⟩) (.leaf ⟨3807,2738,-387,1309,-4870⟩) (.leaf ⟨3814,2787,-334,1270,-4954⟩)) (.branch (.leaf ⟨3827,2862,-305,1209,-5010⟩) (.leaf ⟨3833,2909,-249,1181,-5087⟩) (.leaf ⟨3819,2834,-281,1241,-5030⟩) (.leaf ⟨3825,2881,-226,1215,-5103⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022123 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3853,3014,-239,1086,-5127⟩) (.leaf ⟨3859,3061,-180,1060,-5207⟩) (.leaf ⟨3846,2985,-216,1121,-5146⟩) (.leaf ⟨3851,3031,-157,1097,-5223⟩)) (.branch (.leaf ⟨3864,3106,-119,1037,-5286⟩) (.leaf ⟨3869,3151,-58,1016,-5366⟩) (.leaf ⟨3856,3076,-97,1075,-5300⟩) (.leaf ⟨3862,3120,-36,1055,-5377⟩)) (.branch (.leaf ⟨3838,2956,-192,1156,-5162⟩) (.leaf ⟨3844,3001,-134,1134,-5236⟩) (.leaf ⟨3831,2927,-170,1192,-5175⟩) (.leaf ⟨3837,2972,-112,1170,-5248⟩)) (.branch (.leaf ⟨3849,3046,-75,1113,-5311⟩) (.leaf ⟨3854,3089,-14,1093,-5388⟩) (.leaf ⟨3842,3016,-53,1150,-5322⟩) (.leaf ⟨3848,3059,7,1132,-5397⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022130 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3902,3324,-83,833,-5381⟩) (.leaf ⟨3907,3368,-17,810,-5472⟩) (.leaf ⟨3895,3291,-61,874,-5403⟩) (.leaf ⟨3900,3335,5,852,-5491⟩)) (.branch (.leaf ⟨3913,3412,50,789,-5563⟩) (.leaf ⟨3919,3455,118,771,-5655⟩) (.leaf ⟨3906,3378,71,833,-5579⟩) (.leaf ⟨3912,3420,139,816,-5669⟩)) (.branch (.leaf ⟨3888,3259,-39,915,-5420⟩) (.leaf ⟨3893,3302,26,895,-5506⟩) (.leaf ⟨3881,3226,-17,956,-5434⟩) (.leaf ⟨3887,3270,48,937,-5518⟩)) (.branch (.leaf ⟨3900,3345,93,877,-5592⟩) (.leaf ⟨3906,3386,160,861,-5680⟩) (.leaf ⟨3894,3312,113,920,-5603⟩) (.leaf ⟨3900,3353,180,905,-5689⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022131 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3925,3496,187,754,-5747⟩) (.leaf ⟨3930,3536,258,740,-5842⟩) (.leaf ⟨3918,3461,208,801,-5760⟩) (.leaf ⟨3924,3501,277,788,-5853⟩)) (.branch (.leaf ⟨3936,3575,329,728,-5938⟩) (.leaf ⟨3942,3614,401,718,-6036⟩) (.leaf ⟨3930,3540,348,777,-5948⟩) (.leaf ⟨3936,3578,419,768,-6045⟩)) (.branch (.leaf ⟨3912,3427,228,847,-5770⟩) (.leaf ⟨3918,3466,297,835,-5862⟩) (.leaf ⟨3906,3393,248,892,-5778⟩) (.leaf ⟨3913,3432,316,881,-5868⟩)) (.branch (.leaf ⟨3924,3505,367,825,-5955⟩) (.leaf ⟨3930,3542,438,818,-6051⟩) (.leaf ⟨3919,3469,386,873,-5961⟩) (.leaf ⟨3924,3506,456,867,-6056⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022132 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3874,3195,5,996,-5446⟩) (.leaf ⟨3881,3237,69,978,-5528⟩) (.leaf ⟨3867,3163,26,1036,-5457⟩) (.leaf ⟨3874,3205,90,1019,-5537⟩)) (.branch (.leaf ⟨3887,3279,134,962,-5612⟩) (.leaf ⟨3894,3319,200,949,-5697⟩) (.leaf ⟨3881,3246,154,1005,-5620⟩) (.leaf ⟨3888,3286,220,992,-5704⟩)) (.branch (.leaf ⟨3861,3132,48,1076,-5466⟩) (.leaf ⟨3868,3173,111,1060,-5546⟩) (.leaf ⟨3855,3101,68,1115,-5474⟩) (.leaf ⟨3862,3142,131,1100,-5553⟩)) (.branch (.leaf ⟨3875,3214,175,1046,-5627⟩) (.leaf ⟨3882,3253,240,1034,-5710⟩) (.leaf ⟨3869,3182,194,1087,-5634⟩) (.leaf ⟨3876,3220,259,1076,-5716⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022133 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3900,3359,267,937,-5785⟩) (.leaf ⟨3907,3397,335,927,-5874⟩) (.leaf ⟨3894,3325,287,981,-5791⟩) (.leaf ⟨3901,3363,354,972,-5879⟩)) (.branch (.leaf ⟨3913,3435,404,919,-5965⟩) (.leaf ⟨3919,3471,474,914,-6059⟩) (.leaf ⟨3907,3400,423,966,-5969⟩) (.leaf ⟨3913,3436,492,962,-6061⟩)) (.branch (.leaf ⟨3889,3292,306,1024,-5796⟩) (.leaf ⟨3895,3329,373,1016,-5883⟩) (.leaf ⟨3883,3258,325,1067,-5800⟩) (.leaf ⟨3889,3295,391,1060,-5886⟩)) (.leaf ⟨3954,3366,484,1032,-6018⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022300 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3800,2712,-362,1332,-4900⟩) (.leaf ⟨3806,2760,-311,1300,-4976⟩) (.leaf ⟨3792,2687,-338,1359,-4923⟩) (.leaf ⟨3798,2734,-287,1331,-4992⟩)) (.branch (.leaf ⟨3812,2807,-257,1273,-5047⟩) (.leaf ⟨3818,2854,-203,1249,-5117⟩) (.leaf ⟨3805,2781,-234,1306,-5061⟩) (.leaf ⟨3811,2826,-180,1283,-5129⟩)) (.branch (.leaf ⟨3785,2662,-315,1388,-4940⟩) (.leaf ⟨3791,2708,-264,1363,-5007⟩) (.leaf ⟨3777,2637,-291,1419,-4955⟩) (.leaf ⟨3784,2683,-241,1394,-5019⟩)) (.branch (.leaf ⟨3797,2754,-212,1339,-5073⟩) (.leaf ⟨3803,2799,-158,1317,-5140⟩) (.leaf ⟨3790,2728,-189,1372,-5084⟩) (.leaf ⟨3796,2772,-136,1350,-5151⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022301 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3824,2899,-147,1227,-5187⟩) (.leaf ⟨3829,2943,-90,1206,-5259⟩) (.leaf ⟨3817,2871,-125,1262,-5198⟩) (.leaf ⟨3822,2914,-68,1242,-5269⟩)) (.branch (.leaf ⟨3835,2986,-31,1187,-5332⟩) (.leaf ⟨3841,3029,28,1170,-5406⟩) (.leaf ⟨3828,2957,-10,1224,-5341⟩) (.leaf ⟨3835,2999,49,1207,-5414⟩)) (.branch (.leaf ⟨3809,2843,-103,1296,-5208⟩) (.leaf ⟨3815,2886,-47,1277,-5278⟩) (.leaf ⟨3802,2815,-81,1331,-5218⟩) (.leaf ⟨3808,2857,-26,1312,-5287⟩)) (.branch (.leaf ⟨3821,2928,11,1260,-5349⟩) (.leaf ⟨3829,2969,69,1244,-5422⟩) (.leaf ⟨3815,2899,31,1296,-5357⟩) (.leaf ⟨3823,2939,90,1281,-5429⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022302 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3770,2612,-268,1449,-4968⟩) (.leaf ⟨3776,2657,-218,1426,-5031⟩) (.leaf ⟨3763,2588,-246,1480,-4980⟩) (.leaf ⟨3769,2632,-196,1457,-5042⟩)) (.branch (.leaf ⟨3783,2702,-167,1404,-5095⟩) (.leaf ⟨3789,2745,-114,1384,-5161⟩) (.leaf ⟨3776,2676,-145,1436,-5106⟩) (.leaf ⟨3782,2718,-93,1416,-5170⟩)) (.branch (.leaf ⟨3755,2563,-224,1510,-4992⟩) (.leaf ⟨3762,2607,-174,1488,-5053⟩) (.leaf ⟨3748,2539,-202,1540,-5003⟩) (.leaf ⟨3755,2582,-153,1519,-5064⟩)) (.branch (.leaf ⟨3769,2650,-124,1468,-5116⟩) (.leaf ⟨3775,2692,-72,1449,-5180⟩) (.leaf ⟨3761,2624,-103,1499,-5126⟩) (.leaf ⟨3768,2666,-51,1481,-5189⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022303 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3795,2788,-60,1365,-5227⟩) (.leaf ⟨3801,2829,-5,1347,-5296⟩) (.leaf ⟨3788,2760,-39,1398,-5236⟩) (.leaf ⟨3795,2801,16,1381,-5304⟩)) (.branch (.leaf ⟨3809,2870,52,1331,-5365⟩) (.leaf ⟨3817,2910,109,1317,-5436⟩) (.leaf ⟨3803,2842,72,1366,-5373⟩) (.leaf ⟨3811,2881,129,1352,-5443⟩)) (.branch (.leaf ⟨3781,2733,-19,1431,-5245⟩) (.leaf ⟨3789,2774,36,1415,-5312⟩) (.leaf ⟨3774,2706,2,1464,-5253⟩) (.leaf ⟨3783,2746,56,1449,-5319⟩)) (.branch (.leaf ⟨3797,2813,92,1401,-5380⟩) (.leaf ⟨3805,2852,148,1388,-5449⟩) (.leaf ⟨3791,2785,111,1435,-5386⟩) (.leaf ⟨3799,2823,167,1423,-5455⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3849,3070,89,1154,-5482⟩) (.leaf ⟨3856,3110,151,1140,-5560⟩) (.leaf ⟨3842,3039,109,1192,-5490⟩) (.leaf ⟨3850,3079,171,1179,-5566⟩)) (.branch (.leaf ⟨3863,3150,214,1127,-5640⟩) (.leaf ⟨3870,3188,278,1117,-5721⟩) (.leaf ⟨3857,3118,233,1167,-5645⟩) (.leaf ⟨3864,3156,297,1158,-5725⟩)) (.branch (.leaf ⟨3836,3009,129,1230,-5496⟩) (.leaf ⟨3844,3048,190,1217,-5572⟩) (.leaf ⟨3830,2979,149,1267,-5503⟩) (.leaf ⟨3838,3018,209,1256,-5578⟩)) (.branch (.leaf ⟨3851,3087,252,1207,-5650⟩) (.leaf ⟨3858,3124,315,1198,-5729⟩) (.leaf ⟨3845,3055,271,1246,-5655⟩) (.leaf ⟨3852,3092,334,1238,-5733⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3877,3225,343,1109,-5804⟩) (.leaf ⟨3883,3262,409,1103,-5889⟩) (.leaf ⟨3871,3193,362,1151,-5807⟩) (.leaf ⟨3878,3229,427,1146,-5891⟩)) (.leaf ⟨3944,3298,519,1121,-6019⟩) (.branch (.leaf ⟨3865,3160,380,1192,-5810⟩) (.leaf ⟨3872,3196,445,1188,-5893⟩) (.leaf ⟨3860,3128,397,1233,-5812⟩) (.leaf ⟨3866,3163,462,1229,-5894⟩)) (.leaf ⟨3934,3231,553,1207,-6019⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3824,2949,168,1304,-5509⟩) (.leaf ⟨3832,2987,228,1293,-5583⟩) (.leaf ⟨3819,2919,188,1340,-5515⟩) (.leaf ⟨3826,2957,247,1330,-5588⟩)) (.branch (.leaf ⟨3839,3024,290,1284,-5659⟩) (.leaf ⟨3847,3061,352,1277,-5736⟩) (.leaf ⟨3834,2994,308,1322,-5662⟩) (.leaf ⟨3841,3029,370,1316,-5739⟩)) (.branch (.leaf ⟨3813,2890,206,1376,-5520⟩) (.leaf ⟨3820,2927,266,1367,-5592⟩) (.leaf ⟨3807,2861,225,1412,-5525⟩) (.leaf ⟨3815,2897,284,1403,-5596⟩)) (.branch (.leaf ⟨3828,2963,326,1360,-5666⟩) (.leaf ⟨3835,2998,387,1354,-5741⟩) (.leaf ⟨3822,2933,344,1397,-5669⟩) (.leaf ⟨3830,2968,404,1392,-5743⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022313 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.leaf ⟨3910,3097,456,1291,-5855⟩) (.leaf ⟨3924,3164,586,1291,-6017⟩) (.leaf ⟨3900,3034,489,1370,-5856⟩) (.leaf ⟨3915,3099,618,1373,-6014⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022320 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3741,2515,-180,1570,-5014⟩) (.leaf ⟨3748,2557,-132,1550,-5074⟩) (.leaf ⟨3734,2491,-159,1600,-5024⟩) (.leaf ⟨3741,2533,-111,1580,-5083⟩)) (.branch (.leaf ⟨3754,2599,-82,1531,-5135⟩) (.leaf ⟨3761,2640,-31,1513,-5198⟩) (.leaf ⟨3747,2574,-62,1561,-5144⟩) (.leaf ⟨3754,2614,-11,1544,-5206⟩)) (.branch (.leaf ⟨3727,2468,-138,1629,-5034⟩) (.leaf ⟨3734,2509,-91,1610,-5093⟩) (.leaf ⟨3720,2444,-118,1658,-5044⟩) (.leaf ⟨3727,2484,-70,1639,-5102⟩)) (.branch (.leaf ⟨3741,2549,-41,1592,-5153⟩) (.leaf ⟨3747,2588,9,1575,-5214⟩) (.leaf ⟨3734,2524,-22,1622,-5161⟩) (.leaf ⟨3742,2563,28,1606,-5222⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022321 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3768,2680,22,1497,-5261⟩) (.leaf ⟨3777,2719,75,1482,-5326⟩) (.leaf ⟨3762,2653,41,1529,-5269⟩) (.leaf ⟨3771,2692,95,1514,-5333⟩)) (.branch (.leaf ⟨3785,2757,130,1468,-5393⟩) (.leaf ⟨3793,2795,186,1457,-5461⟩) (.leaf ⟨3779,2730,149,1502,-5399⟩) (.leaf ⟨3787,2767,205,1491,-5466⟩)) (.branch (.leaf ⟨3756,2627,61,1560,-5276⟩) (.leaf ⟨3765,2665,113,1547,-5340⟩) (.leaf ⟨3750,2601,80,1592,-5283⟩) (.leaf ⟨3759,2639,132,1579,-5346⟩)) (.branch (.leaf ⟨3773,2702,168,1535,-5405⟩) (.leaf ⟨3782,2739,223,1524,-5471⟩) (.leaf ⟨3767,2675,186,1567,-5410⟩) (.leaf ⟨3776,2711,241,1557,-5475⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022322 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3713,2421,-98,1686,-5053⟩) (.leaf ⟨3720,2460,-51,1668,-5111⟩) (.leaf ⟨3706,2398,-78,1715,-5062⟩) (.leaf ⟨3713,2437,-31,1697,-5119⟩)) (.branch (.leaf ⟨3727,2499,-2,1652,-5169⟩) (.leaf ⟨3736,2538,48,1636,-5229⟩) (.leaf ⟨3721,2475,17,1681,-5177⟩) (.leaf ⟨3730,2513,66,1666,-5236⟩)) (.branch (.leaf ⟨3699,2375,-58,1743,-5071⟩) (.leaf ⟨3706,2413,-12,1726,-5128⟩) (.leaf ⟨3693,2352,-39,1771,-5080⟩) (.leaf ⟨3700,2390,7,1754,-5136⟩)) (.branch (.leaf ⟨3715,2451,36,1710,-5185⟩) (.leaf ⟨3724,2488,85,1696,-5243⟩) (.leaf ⟨3709,2427,54,1739,-5192⟩) (.leaf ⟨3718,2463,103,1725,-5250⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022323 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3744,2575,98,1622,-5290⟩) (.leaf ⟨3753,2612,151,1610,-5352⟩) (.leaf ⟨3739,2550,117,1653,-5296⟩) (.leaf ⟨3748,2586,169,1641,-5358⟩)) (.branch (.leaf ⟨3762,2648,204,1599,-5415⟩) (.leaf ⟨3770,2683,258,1590,-5480⟩) (.leaf ⟨3756,2621,221,1631,-5420⟩) (.leaf ⟨3765,2656,276,1622,-5484⟩)) (.branch (.leaf ⟨3733,2524,135,1683,-5303⟩) (.leaf ⟨3742,2560,186,1672,-5363⟩) (.leaf ⟨3728,2499,153,1713,-5309⟩) (.leaf ⟨3736,2534,204,1702,-5368⟩)) (.branch (.leaf ⟨3751,2595,239,1662,-5425⟩) (.leaf ⟨3759,2629,293,1654,-5487⟩) (.leaf ⟨3745,2568,256,1693,-5429⟩) (.leaf ⟨3754,2602,309,1685,-5491⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00220 : BoxCovered ⟨⟨-4096,-3840⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.leaf ⟨3814,-1634,-1340,7791,753⟩) (.leaf ⟨3869,-1813,-1510,7882,902⟩) (.branch (.outside) (.leaf ⟨3727,-1614,-1445,7757,820⟩) (.outside) (.leaf ⟨3732,-1570,-1486,7718,839⟩)) (.branch (.leaf ⟨3756,-1699,-1534,7799,898⟩) (.leaf ⟨3785,-1790,-1628,7845,980⟩) (.leaf ⟨3761,-1653,-1577,7758,919⟩) (.leaf ⟨3790,-1740,-1674,7802,1004⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00221 : BoxCovered ⟨⟨-3840,-3584⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3803,-1987,-1627,7985,1012⟩) (.leaf ⟨3833,-2095,-1728,8046,1100⟩) (.leaf ⟨3809,-1937,-1679,7941,1041⟩) (.leaf ⟨3839,-2042,-1783,8000,1132⟩)) (.branch (.leaf ⟨3863,-2210,-1837,8113,1194⟩) (.leaf ⟨3893,-2331,-1952,8185,1295⟩) (.leaf ⟨3869,-2153,-1895,8063,1228⟩) (.leaf ⟨3899,-2271,-2014,8132,1332⟩)) (.branch (.leaf ⟨3815,-1886,-1729,7896,1068⟩) (.leaf ⟨3844,-1987,-1836,7952,1161⟩) (.leaf ⟨3820,-1833,-1777,7851,1094⟩) (.leaf ⟨3850,-1931,-1888,7903,1190⟩)) (.branch (.leaf ⟨3875,-2095,-1951,8013,1261⟩) (.leaf ⟨3905,-2208,-2073,8078,1367⟩) (.leaf ⟨3880,-2035,-2005,7961,1291⟩) (.leaf ⟨3911,-2144,-2131,8023,1400⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00222 : BoxCovered ⟨⟨-4096,-3840⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3737,-1525,-1525,7679,858⟩) (.outside) (.leaf ⟨3742,-1480,-1564,7639,875⟩)) (.branch (.leaf ⟨3766,-1605,-1619,7717,939⟩) (.leaf ⟨3796,-1690,-1718,7758,1026⟩) (.leaf ⟨3771,-1556,-1659,7674,959⟩) (.leaf ⟨3801,-1638,-1761,7713,1047⟩)) (.branch (.outside) (.leaf ⟨3747,-1433,-1600,7598,891⟩) (.outside) (.leaf ⟨3752,-1385,-1635,7556,906⟩)) (.branch (.leaf ⟨3777,-1507,-1698,7631,976⟩) (.leaf ⟨3807,-1585,-1802,7667,1067⟩) (.leaf ⟨3782,-1456,-1735,7586,993⟩) (.leaf ⟨3812,-1531,-1841,7620,1085⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00223 : BoxCovered ⟨⟨-3840,-3584⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3826,-1779,-1824,7804,1118⟩) (.leaf ⟨3856,-1874,-1937,7853,1216⟩) (.leaf ⟨3831,-1724,-1869,7756,1141⟩) (.leaf ⟨3861,-1815,-1985,7802,1241⟩)) (.branch (.leaf ⟨3886,-1973,-2058,7908,1320⟩) (.leaf ⟨3916,-2078,-2186,7966,1431⟩) (.leaf ⟨3892,-1911,-2108,7853,1348⟩) (.leaf ⟨3922,-2012,-2239,7908,1461⟩)) (.branch (.leaf ⟨3836,-1667,-1913,7707,1163⟩) (.leaf ⟨3867,-1754,-2031,7750,1265⟩) (.leaf ⟨3842,-1609,-1954,7657,1183⟩) (.leaf ⟨3872,-1693,-2074,7697,1287⟩)) (.branch (.leaf ⟨3897,-1846,-2156,7798,1373⟩) (.leaf ⟨3928,-1944,-2290,7849,1489⟩) (.leaf ⟨3903,-1781,-2202,7741,1397⟩) (.leaf ⟨3933,-1870,-2338,7789,1515⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00230 : BoxCovered ⟨⟨-3584,-3328⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3924,-2460,-2075,8263,1402⟩) (.leaf ⟨3955,-2589,-2204,8348,1517⟩) (.leaf ⟨3929,-2393,-2140,8207,1442⟩) (.leaf ⟨3960,-2519,-2272,8288,1560⟩)) (.branch (.leaf ⟨3986,-2714,-2333,8439,1639⟩) (.leaf ⟨4015,-2811,-2448,8537,1771⟩) (.leaf ⟨3991,-2637,-2404,8374,1686⟩) (.leaf ⟨4020,-2726,-2521,8468,1820⟩)) (.branch (.leaf ⟨3935,-2327,-2202,8149,1480⟩) (.leaf ⟨3966,-2447,-2338,8226,1600⟩) (.leaf ⟨3941,-2258,-2263,8090,1516⟩) (.leaf ⟨3972,-2372,-2401,8163,1639⟩)) (.branch (.leaf ⟨3997,-2557,-2472,8308,1729⟩) (.leaf ⟨4025,-2637,-2589,8397,1868⟩) (.leaf ⟨4002,-2474,-2536,8241,1771⟩) (.leaf ⟨4031,-2542,-2653,8325,1912⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00231 : BoxCovered ⟨⟨-3328,-3072⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4041,-2853,-2527,8642,1912⟩) (.leaf ⟨4064,-2825,-2549,8755,2063⟩) (.leaf ⟨4046,-2759,-2600,8568,1965⟩) (.leaf ⟨4069,-2724,-2622,8675,2120⟩)) (.branch (.leaf ⟨4083,-2743,-2514,8875,2225⟩) (.leaf ⟨4100,-2632,-2438,9004,2399⟩) (.leaf ⟨4089,-2634,-2588,8790,2286⟩) (.leaf ⟨4105,-2513,-2511,8912,2464⟩)) (.branch (.leaf ⟨4052,-2660,-2667,8492,2015⟩) (.leaf ⟨4075,-2615,-2688,8594,2174⟩) (.leaf ⟨4057,-2553,-2728,8415,2063⟩) (.leaf ⟨4080,-2496,-2746,8511,2225⟩)) (.branch (.leaf ⟨4094,-2515,-2652,8703,2343⟩) (.leaf ⟨4110,-2381,-2573,8818,2525⟩) (.leaf ⟨4099,-2384,-2707,8613,2397⟩) (.leaf ⟨4114,-2234,-2623,8720,2581⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00232 : BoxCovered ⟨⟨-3584,-3328⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3947,-2187,-2321,8030,1550⟩) (.leaf ⟨3978,-2294,-2461,8098,1676⟩) (.leaf ⟨3953,-2119,-2379,7968,1582⟩) (.leaf ⟨3984,-2232,-2528,8033,1710⟩)) (.branch (.leaf ⟨4008,-2387,-2597,8172,1810⟩) (.leaf ⟨4037,-2442,-2711,8251,1954⟩) (.leaf ⟨4014,-2295,-2653,8102,1848⟩) (.leaf ⟨4042,-2335,-2763,8176,1994⟩)) (.branch (.leaf ⟨3959,-2046,-2433,7905,1612⟩) (.leaf ⟨3990,-2129,-2571,7966,1743⟩) (.leaf ⟨3964,-1960,-2479,7841,1640⟩) (.leaf ⟨3995,-2040,-2620,7897,1773⟩)) (.branch (.leaf ⟨4020,-2197,-2704,8030,1882⟩) (.leaf ⟨4048,-2220,-2808,8100,2031⟩) (.leaf ⟨4025,-2092,-2749,7957,1914⟩) (.leaf ⟨4052,-2094,-2844,8022,2065⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00233 : BoxCovered ⟨⟨-3328,-3072⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4063,-2438,-2782,8336,2108⟩) (.leaf ⟨4085,-2366,-2794,8426,2273⟩) (.leaf ⟨4068,-2314,-2827,8255,2150⟩) (.leaf ⟨4089,-2224,-2831,8339,2317⟩)) (.branch (.leaf ⟨4103,-2239,-2749,8521,2448⟩) (.leaf ⟨4118,-2070,-2659,8619,2631⟩) (.leaf ⟨4107,-2077,-2778,8427,2493⟩) (.leaf ⟨4121,-1884,-2677,8512,2673⟩)) (.branch (.leaf ⟨4072,-2178,-2862,8173,2190⟩) (.leaf ⟨4093,-2067,-2856,8250,2358⟩) (.branch (.leaf ⟨4023,-2088,-2875,8093,2176⟩) (.leaf ⟨4036,-2040,-2883,8128,2258⟩) (.leaf ⟨4025,-2012,-2886,8051,2193⟩) (.leaf ⟨4038,-1957,-2889,8085,2275⟩)) (.branch (.leaf ⟨4048,-1975,-2874,8164,2343⟩) (.leaf ⟨4060,-1892,-2850,8200,2428⟩) (.leaf ⟨4050,-1884,-2876,8119,2359⟩) (.leaf ⟨4062,-1793,-2848,8152,2444⟩))) (.branch (.branch (.leaf ⟨4067,-1989,-2810,8334,2480⟩) (.leaf ⟨4077,-1893,-2765,8374,2568⟩) (.leaf ⟨4069,-1895,-2813,8285,2498⟩) (.leaf ⟨4079,-1792,-2765,8321,2585⟩)) (.branch (.leaf ⟨4087,-1785,-2709,8412,2656⟩) (.leaf ⟨4095,-1666,-2642,8446,2740⟩) (.leaf ⟨4088,-1675,-2704,8355,2669⟩) (.leaf ⟨4096,-1545,-2632,8382,2747⟩)) (.branch (.leaf ⟨4071,-1795,-2811,8235,2514⟩) (.leaf ⟨4080,-1682,-2759,8267,2599⟩) (.leaf ⟨4072,-1686,-2804,8183,2528⟩) (.leaf ⟨4082,-1563,-2746,8210,2608⟩)) (.branch (.leaf ⟨4089,-1555,-2693,8294,2678⟩) (.leaf ⟨4097,-1413,-2615,8313,2747⟩) (.leaf ⟨4090,-1424,-2674,8230,2680⟩) (.leaf ⟨4098,-1268,-2589,8238,2738⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4114,-2509,-2337,9141,2586⟩) (.leaf ⟨4127,-2381,-2220,9285,2785⟩) (.leaf ⟨4119,-2375,-2407,9041,2654⟩) (.leaf ⟨4131,-2228,-2284,9174,2853⟩)) (.branch (.leaf ⟨4137,-2249,-2092,9432,2990⟩) (.leaf ⟨4145,-2110,-1956,9567,3183⟩) (.leaf ⟨4140,-2072,-2149,9302,3050⟩) (.leaf ⟨4148,-1903,-2003,9404,3213⟩)) (.branch (.leaf ⟨4123,-2226,-2464,8937,2716⟩) (.leaf ⟨4134,-2057,-2335,9056,2912⟩) (.leaf ⟨4127,-2059,-2507,8829,2771⟩) (.leaf ⟨4138,-1864,-2368,8928,2955⟩)) (.branch (.leaf ⟨4143,-1872,-2189,9159,3089⟩) (.leaf ⟨4150,-1668,-2029,9211,3198⟩) (.leaf ⟨4146,-1645,-2208,8994,3095⟩) (.leaf ⟨4151,-1398,-2030,8975,3119⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4151,-1960,-1815,0,0⟩) (.leaf ⟨4156,-1798,-1667,0,0⟩) (.leaf ⟨4154,-1718,-1848,9434,3276⟩) (.leaf ⟨4158,-1515,-1684,0,0⟩)) (.branch (.leaf ⟨4160,-1622,-1513,0,0⟩) (.leaf ⟨4162,-1437,-1355,0,0⟩) (.leaf ⟨4161,-1294,-1511,0,0⟩) (.leaf ⟨4163,-1064,-1332,0,0⟩)) (.branch (.leaf ⟨4155,-1441,-1857,9155,3153⟩) (.leaf ⟨4159,-1190,-1671,8924,2866⟩) (.leaf ⟨4156,-1119,-1834,8801,2927⟩) (.leaf ⟨4158,-812,-1622,8421,2465⟩)) (.branch (.leaf ⟨4161,-918,-1474,0,0⟩) (.leaf ⟨4162,-640,-1270,0,0⟩) (.leaf ⟨4159,-486,-1396,0,0⟩) (.leaf ⟨4159,-160,-1163,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨896,1024⟩⟩ :=
  covered_branch box003220 box003221 box003222 box003223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4154,-741,-1773,8357,2580⟩) (.leaf ⟨4156,-371,-1528,7808,1939⟩) (.leaf ⟨4151,-293,-1665,7800,2098⟩) (.leaf ⟨4154,139,-1382,7073,1290⟩)) (.branch (.leaf ⟨4156,10,-1269,0,0⟩) (.leaf ⟨4161,378,-1008,0,0⟩) (.leaf ⟨4161,569,-1091,6159,347⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.branch (.leaf ⟨4151,231,-1501,7107,1472⟩) (.leaf ⟨4159,719,-1182,6188,513⟩) (.branch (.leaf ⟨4142,542,-1425,6747,1176⟩) (.leaf ⟨4146,807,-1254,6272,682⟩) (.leaf ⟨4144,854,-1304,6312,779⟩) (.leaf ⟨4147,1128,-1126,5799,259⟩)) (.leaf ⟨4163,0,0,5185,-354⟩)) (.branch (.leaf ⟨4163,0,0,5157,-492⟩) (.leaf ⟨4163,0,0,4133,-1445⟩) (.leaf ⟨4163,0,0,4095,-1372⟩) (.leaf ⟨4163,0,0,3065,-2303⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02000 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3787,-1404,-1771,7541,1008⟩) (.leaf ⟨3817,-1475,-1879,7572,1102⟩) (.leaf ⟨3792,-1351,-1805,7495,1022⟩) (.leaf ⟨3822,-1419,-1914,7523,1118⟩)) (.outside) (.branch (.leaf ⟨3796,-1297,-1837,7448,1035⟩) (.leaf ⟨3826,-1361,-1948,7474,1132⟩) (.leaf ⟨3801,-1243,-1867,7401,1046⟩) (.leaf ⟨3831,-1304,-1981,7423,1144⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02001 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3847,-1551,-1994,7606,1202⟩) (.leaf ⟨3878,-1630,-2116,7643,1307⟩) (.leaf ⟨3852,-1491,-2031,7554,1219⟩) (.leaf ⟨3883,-1567,-2156,7588,1326⟩)) (.branch (.leaf ⟨3908,-1714,-2247,7684,1420⟩) (.leaf ⟨3939,-1797,-2383,7728,1539⟩) (.leaf ⟨3913,-1643,-2288,7626,1440⟩) (.leaf ⟨3945,-1730,-2430,7666,1561⟩)) (.branch (.leaf ⟨3857,-1430,-2067,7502,1234⟩) (.leaf ⟨3888,-1502,-2194,7533,1343⟩) (.leaf ⟨3862,-1368,-2101,7448,1248⟩) (.leaf ⟨3893,-1436,-2230,7476,1358⟩)) (.branch (.leaf ⟨3919,-1577,-2329,7567,1459⟩) (.leaf ⟨3950,-1640,-2466,7604,1581⟩) (.branch (.leaf ⟨3854,-1507,-2322,7514,1442⟩) (.leaf ⟨3871,-1544,-2392,7530,1502⟩) (.leaf ⟨3857,-1472,-2340,7484,1449⟩) (.leaf ⟨3873,-1508,-2411,7499,1510⟩)) (.branch (.leaf ⟨3887,-1582,-2465,7547,1563⟩) (.leaf ⟨3903,-1621,-2540,7565,1627⟩) (.leaf ⟨3889,-1545,-2484,7516,1572⟩) (.leaf ⟨3905,-1583,-2559,7532,1636⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02002 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3805,-1186,-1896,7353,1056⟩) (.branch (.leaf ⟨3763,-1245,-1974,7380,1127⟩) (.leaf ⟨3779,-1275,-2033,7391,1178⟩) (.leaf ⟨3766,-1216,-1989,7355,1132⟩) (.leaf ⟨3781,-1245,-2048,7365,1184⟩)) (.branch (.outside) (.leaf ⟨3752,-1159,-1945,7321,1087⟩) (.outside) (.leaf ⟨3754,-1130,-1958,7296,1091⟩)) (.branch (.leaf ⟨3767,-1186,-2003,7329,1137⟩) (.leaf ⟨3784,-1215,-2063,7339,1189⟩) (.leaf ⟨3770,-1157,-2017,7304,1141⟩) (.leaf ⟨3786,-1184,-2077,7312,1193⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3756,-1102,-1971,7271,1095⟩) (.outside) (.leaf ⟨3758,-1073,-1984,7246,1098⟩)) (.branch (.leaf ⟨3772,-1127,-2030,7278,1145⟩) (.leaf ⟨3788,-1153,-2090,7286,1198⟩) (.leaf ⟨3774,-1097,-2043,7252,1149⟩) (.leaf ⟨3790,-1123,-2103,7259,1201⟩)) (.outside) (.branch (.leaf ⟨3776,-1067,-2055,7226,1152⟩) (.leaf ⟨3792,-1092,-2116,7233,1205⟩) (.leaf ⟨3778,-1037,-2067,7200,1155⟩) (.leaf ⟨3794,-1061,-2128,7206,1208⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02003 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020030 box020031 box020032 box020033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1024,1152⟩⟩ :=
  covered_branch box020100 box020101 box020102 box020103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1024,1152⟩⟩ :=
  covered_branch box020110 box020111 box020112 box020113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020120 box020121 box020122 box020123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1152,1280⟩⟩ :=
  covered_branch box020130 box020131 box020132 box020133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02020 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3780,-1007,-2078,7174,1158⟩) (.leaf ⟨3796,-1029,-2140,7179,1211⟩) (.leaf ⟨3782,-976,-2089,7148,1160⟩) (.leaf ⟨3798,-998,-2151,7152,1213⟩)) (.outside) (.branch (.leaf ⟨3784,-946,-2099,7122,1162⟩) (.leaf ⟨3800,-966,-2162,7125,1215⟩) (.leaf ⟨3786,-915,-2109,7095,1163⟩) (.leaf ⟨3802,-935,-2172,7098,1217⟩))) (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3804,-903,-2181,7070,1218⟩) (.outside) (.leaf ⟨3806,-871,-2191,7042,1218⟩)) (.outside) (.branch (.outside) (.leaf ⟨3808,-839,-2199,7014,1218⟩) (.outside) (.branch (.outside) (.leaf ⟨3780,-819,-2222,6993,1232⟩) (.outside) (.leaf ⟨3781,-803,-2226,6979,1231⟩))))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02021 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020210 box020211 box020212 box020213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02022 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3782,-787,-2230,6964,1230⟩) (.outside) (.leaf ⟨3783,-771,-2233,6949,1229⟩)) (.outside) (.branch (.outside) (.leaf ⟨3784,-754,-2237,6933,1228⟩) (.outside) (.outside))) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020230 box020231 box020232 box020233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020300 box020301 box020302 box020303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02031 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1280,1408⟩⟩ :=
  covered_branch box020310 box020311 box020312 box020313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020320 box020321 box020322 box020323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02033 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1408,1536⟩⟩ :=
  covered_branch box020330 box020331 box020332 box020333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1024,1152⟩⟩ :=
  covered_branch box021000 box021001 box021002 box021003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02101 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4145,1181,-1170,5845,356⟩) (.leaf ⟨4148,1461,-985,5296,-186⟩) (.leaf ⟨4145,1520,-1024,5350,-89⟩) (.leaf ⟨4148,1801,-836,4772,-645⟩)) (.leaf ⟨4163,0,0,4117,-1264⟩) (.branch (.leaf ⟨4146,1865,-870,4824,-556⟩) (.leaf ⟨4148,2142,-680,4231,-1114⟩) (.leaf ⟨4145,2210,-710,4288,-1029⟩) (.leaf ⟨4148,2478,-523,3681,-1589⟩)) (.branch (.leaf ⟨4150,2397,-499,3640,-1656⟩) (.leaf ⟨4152,2628,-327,3068,-2172⟩) (.leaf ⟨4149,2720,-345,3099,-2117⟩) (.leaf ⟨4151,2938,-178,2541,-2617⟩))) (.branch (.leaf ⟨4163,0,0,3015,-2261⟩) (.leaf ⟨4163,0,0,2041,-3135⟩) (.leaf ⟨4163,0,0,1983,-3119⟩) (.leaf ⟨4163,0,0,1123,-3906⟩)) (.branch (.branch (.leaf ⟨4145,2549,-549,3736,-1511⟩) (.leaf ⟨4146,2802,-366,3141,-2055⟩) (.leaf ⟨4143,2875,-390,3193,-1986⟩) (.leaf ⟨4145,3110,-215,2607,-2515⟩)) (.branch (.leaf ⟨4148,3029,-195,2569,-2569⟩) (.leaf ⟨4149,3230,-35,2040,-3044⟩) (.leaf ⟨4146,3318,-52,2064,-3004⟩) (.leaf ⟨4148,3499,100,1563,-3456⟩)) (.branch (.leaf ⟨4141,3181,-238,2661,-2451⟩) (.leaf ⟨4142,3395,-73,2104,-2954⟩) (.leaf ⟨4139,3462,-96,2149,-2901⟩) (.leaf ⟨4140,3654,59,1627,-3376⟩)) (.branch (.leaf ⟨4144,3583,81,1590,-3419⟩) (.leaf ⟨4146,3744,224,1129,-3841⟩) (.leaf ⟨4142,3820,203,1154,-3809⟩) (.leaf ⟨4144,3962,337,737,-4199⟩))) (.branch (.leaf ⟨4163,0,0,1069,-3905⟩) (.leaf ⟨4163,0,0,362,-4587⟩) (.leaf ⟨4163,0,0,326,-4589⟩) (.leaf ⟨4163,0,0,-211,-5161⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1152,1280⟩⟩ :=
  covered_branch box021020 box021021 box021022 box021023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02103 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4136,3714,33,1673,-3327⟩) (.leaf ⟨4138,3883,178,1188,-3772⟩) (.leaf ⟨4134,3936,149,1232,-3728⟩) (.leaf ⟨4136,4082,283,796,-4138⟩)) (.branch (.leaf ⟨4140,4028,312,762,-4171⟩) (.leaf ⟨4142,4152,437,394,-4528⟩) (.leaf ⟨4138,4207,408,420,-4503⟩) (.leaf ⟨4139,4314,526,103,-4825⟩)) (.branch (.leaf ⟨4131,4124,251,842,-4097⟩) (.leaf ⟨4133,4250,375,457,-4470⟩) (.leaf ⟨4128,4281,338,502,-4433⟩) (.leaf ⟨4130,4388,455,170,-4770⟩)) (.branch (.leaf ⟨4135,4357,492,132,-4800⟩) (.leaf ⟨4136,4448,603,-137,-5091⟩) (.leaf ⟨4131,4480,565,-103,-5065⟩) (.leaf ⟨4133,4557,670,-329,-5327⟩))) (.branch (.leaf ⟨4163,0,0,-218,-5154⟩) (.leaf ⟨4163,0,0,-595,-5623⟩) (.leaf ⟨4163,0,0,-566,-5602⟩) (.leaf ⟨4163,0,0,-811,-5987⟩)) (.branch (.branch (.leaf ⟨4124,4408,414,218,-4733⟩) (.leaf ⟨4126,4499,523,-62,-5035⟩) (.leaf ⟨4120,4507,477,-13,-4999⟩) (.leaf ⟨4122,4584,581,-245,-5268⟩)) (.branch (.leaf ⟨4127,4577,627,-289,-5299⟩) (.leaf ⟨4129,4643,728,-473,-5533⟩) (.leaf ⟨4124,4651,681,-431,-5505⟩) (.leaf ⟨4125,4708,778,-577,-5714⟩)) (.branch (.leaf ⟨4116,4580,532,-194,-5234⟩) (.leaf ⟨4118,4646,631,-382,-5473⟩) (.leaf ⟨4112,4632,578,-328,-5437⟩) (.leaf ⟨4113,4689,674,-476,-5649⟩)) (.branch (.leaf ⟨4119,4704,727,-529,-5683⟩) (.leaf ⟨4121,4755,822,-645,-5872⟩) (.leaf ⟨4115,4740,768,-593,-5838⟩) (.leaf ⟨4117,4785,860,-684,-6009⟩))) (.branch (.leaf ⟨4161,4755,898,-745,-5945⟩) (.leaf ⟨4163,0,0,-899,-6271⟩) (.leaf ⟨4155,4832,979,-801,-6207⟩) (.leaf ⟨4158,4894,1159,-896,-6495⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1280,1408⟩⟩ :=
  covered_branch box021200 box021201 box021202 box021203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02121 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4107,4664,618,-419,-5612⟩) (.leaf ⟨4109,4715,711,-536,-5802⟩) (.leaf ⟨4102,4681,653,-475,-5763⟩) (.leaf ⟨4104,4727,744,-565,-5934⟩)) (.leaf ⟨4145,4786,864,-683,-6132⟩) (.branch (.leaf ⟨4097,4685,683,-501,-5893⟩) (.leaf ⟨4099,4727,773,-571,-6050⟩) (.leaf ⟨4092,4679,710,-504,-6007⟩) (.leaf ⟨4094,4718,799,-559,-6151⟩)) (.leaf ⟨4137,4778,919,-646,-6328⟩)) (.branch (.leaf ⟨4148,4856,1043,-778,-6415⟩) (.leaf ⟨4152,4912,1220,-838,-6681⟩) (.leaf ⟨4141,4842,1095,-707,-6589⟩) (.leaf ⟨4145,4896,1272,-745,-6844⟩)) (.branch (.branch (.leaf ⟨4087,4664,735,-490,-6106⟩) (.leaf ⟨4090,4701,823,-533,-6242⟩) (.leaf ⟨4082,4642,758,-462,-6195⟩) (.leaf ⟨4085,4677,845,-497,-6325⟩)) (.leaf ⟨4129,4741,965,-566,-6491⟩) (.leaf ⟨4117,4617,833,-418,-6388⟩) (.leaf ⟨4121,4683,1006,-461,-6633⟩)) (.branch (.leaf ⟨4134,4802,1140,-607,-6741⟩) (.leaf ⟨4138,4855,1316,-630,-6991⟩) (.leaf ⟨4126,4744,1180,-487,-6877⟩) (.leaf ⟨4131,4798,1355,-498,-7126⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02122 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1408,1536⟩⟩ :=
  covered_branch box021220 box021221 box021222 box021223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02123 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4108,4549,872,-310,-6521⟩) (.leaf ⟨4113,4614,1043,-339,-6761⟩) (.leaf ⟨4099,4474,908,-187,-6641⟩) (.leaf ⟨4105,4538,1078,-205,-6878⟩)) (.branch (.leaf ⟨4118,4675,1216,-354,-7004⟩) (.leaf ⟨4124,4730,1391,-354,-7251⟩) (.leaf ⟨4110,4599,1250,-210,-7121⟩) (.leaf ⟨4116,4654,1425,-200,-7369⟩)) (.branch (.leaf ⟨4090,4395,942,-55,-6749⟩) (.leaf ⟨4096,4459,1111,-63,-6986⟩) (.leaf ⟨4080,4314,976,85,-6846⟩) (.leaf ⟨4088,4377,1144,87,-7084⟩)) (.branch (.leaf ⟨4102,4519,1283,-57,-7229⟩) (.leaf ⟨4109,4575,1456,-36,-7478⟩) (.leaf ⟨4094,4437,1314,104,-7328⟩) (.leaf ⟨4101,4492,1487,136,-7578⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02200 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1536,1664⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02201 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022010 box022011 box022012 box022013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02202 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1664,1792⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02203 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022030 box022031 box022032 box022033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02210 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022100 box022101 box022102 box022103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02211 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1536,1664⟩⟩ :=
  covered_branch box022110 box022111 box022112 box022113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02212 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022120 box022121 box022122 box022123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02213 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1664,1792⟩⟩ :=
  covered_branch box022130 box022131 box022132 box022133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02220 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1792,1920⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02221 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1792,1920⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.branch (.outside) (.leaf ⟨3741,2531,-549,1611,-4445⟩) (.outside) (.outside)) (.branch (.leaf ⟨3745,2557,-526,1558,-4518⟩) (.leaf ⟨3749,2582,-503,1508,-4588⟩) (.leaf ⟨3741,2545,-513,1540,-4567⟩) (.leaf ⟨3745,2571,-490,1497,-4630⟩)) (.outside) (.leaf ⟨3773,2541,-483,1493,-4673⟩)) (.branch (.leaf ⟨3787,2614,-461,1430,-4718⟩) (.leaf ⟨3794,2664,-412,1373,-4816⟩) (.leaf ⟨3779,2590,-436,1436,-4766⟩) (.leaf ⟨3786,2639,-388,1392,-4849⟩)) (.branch (.outside) (.leaf ⟨3765,2518,-458,1497,-4721⟩) (.outside) (.leaf ⟨3757,2495,-434,1511,-4755⟩)) (.branch (.leaf ⟨3772,2567,-412,1453,-4800⟩) (.leaf ⟨3778,2615,-364,1417,-4872⟩) (.leaf ⟨3764,2543,-388,1475,-4825⟩) (.leaf ⟨3771,2590,-340,1445,-4891⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3750,2473,-410,1532,-4780⟩) (.outside) (.outside)) (.branch (.leaf ⟨3757,2520,-364,1501,-4843⟩) (.leaf ⟨3763,2566,-317,1474,-4906⟩) (.leaf ⟨3749,2497,-341,1529,-4859⟩) (.leaf ⟨3756,2543,-294,1504,-4919⟩)) (.outside) (.branch (.leaf ⟨3742,2474,-318,1557,-4872⟩) (.leaf ⟨3749,2519,-272,1533,-4932⟩) (.leaf ⟨3735,2451,-295,1586,-4885⟩) (.leaf ⟨3741,2495,-249,1562,-4943⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02222 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1920,2048⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02223 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3727,2428,-273,1615,-4897⟩) (.leaf ⟨3734,2472,-227,1592,-4955⟩) (.outside) (.leaf ⟨3727,2449,-206,1621,-4966⟩)) (.outside) (.branch (.outside) (.leaf ⟨3720,2426,-185,1649,-4976⟩) (.outside) (.leaf ⟨3713,2403,-164,1678,-4987⟩))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02230 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1792,1920⟩⟩ :=
  covered_branch box022300 box022301 box022302 box022303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02231 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1792,1920⟩⟩ :=
  covered_branch box022310 box022311 box022312 box022313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02232 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1920,2048⟩⟩ :=
  covered_branch box022320 box022321 box022322 box022323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02233 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3801,2832,243,1447,-5530⟩) (.leaf ⟨3809,2868,302,1439,-5600⟩) (.leaf ⟨3795,2803,261,1482,-5534⟩) (.leaf ⟨3803,2838,319,1474,-5603⟩)) (.branch (.leaf ⟨3817,2903,361,1433,-5672⟩) (.leaf ⟨3825,2937,421,1429,-5745⟩) (.leaf ⟨3811,2873,378,1469,-5674⟩) (.leaf ⟨3819,2907,438,1466,-5746⟩)) (.branch (.leaf ⟨3790,2775,279,1516,-5538⟩) (.leaf ⟨3798,2809,337,1509,-5606⟩) (.leaf ⟨3784,2746,297,1550,-5542⟩) (.leaf ⟨3792,2780,354,1543,-5609⟩)) (.branch (.leaf ⟨3806,2843,395,1504,-5676⟩) (.leaf ⟨3814,2876,455,1502,-5747⟩) (.leaf ⟨3800,2814,412,1539,-5678⟩) (.leaf ⟨3808,2847,471,1537,-5748⟩))) (.branch (.leaf ⟨3891,2971,522,1446,-5856⟩) (.leaf ⟨3906,3034,649,1452,-6009⟩) (.leaf ⟨3881,2909,554,1520,-5855⟩) (.leaf ⟨3897,2970,679,1528,-6003⟩)) (.branch (.branch (.leaf ⟨3779,2718,314,1583,-5545⟩) (.leaf ⟨3787,2752,370,1577,-5612⟩) (.leaf ⟨3773,2690,331,1616,-5548⟩) (.leaf ⟨3782,2723,387,1611,-5614⟩)) (.leaf ⟨3856,2786,465,1590,-5714⟩) (.branch (.leaf ⟨3768,2662,347,1648,-5551⟩) (.leaf ⟨3776,2695,403,1643,-5616⟩) (.leaf ⟨3763,2635,364,1680,-5553⟩) (.leaf ⟨3771,2667,419,1676,-5617⟩)) (.leaf ⟨3847,2728,497,1657,-5715⟩)) (.branch (.leaf ⟨3872,2848,585,1591,-5853⟩) (.leaf ⟨3887,2907,708,1602,-5996⟩) (.leaf ⟨3863,2788,614,1661,-5849⟩) (.leaf ⟨3879,2845,736,1673,-5988⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02300 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1536,1664⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3994,3951,320,279,-5935⟩) (.leaf ⟨3999,3990,398,258,-6047⟩) (.leaf ⟨3988,3913,340,331,-5978⟩) (.leaf ⟨3993,3951,417,314,-6088⟩)) (.branch (.leaf ⟨4003,4028,476,241,-6158⟩) (.leaf ⟨4007,4065,555,225,-6270⟩) (.leaf ⟨3997,3989,495,298,-6198⟩) (.leaf ⟨4001,4026,573,286,-6308⟩)) (.branch (.leaf ⟨3982,3875,360,385,-6015⟩) (.leaf ⟨3987,3913,436,370,-6123⟩) (.leaf ⟨3976,3837,379,440,-6047⟩) (.leaf ⟨3981,3875,455,427,-6154⟩)) (.leaf ⟨4038,3950,562,383,-6309⟩)) (.branch (.leaf ⟨4056,4099,684,241,-6466⟩) (.leaf ⟨4064,4168,845,230,-6696⟩) (.leaf ⟨4046,4020,718,370,-6532⟩) (.leaf ⟨4055,4087,878,368,-6762⟩)) (.branch (.branch (.leaf ⟨3970,3799,398,495,-6073⟩) (.leaf ⟨3975,3837,474,484,-6180⟩) (.leaf ⟨3965,3762,417,550,-6095⟩) (.leaf ⟨3970,3799,492,540,-6201⟩)) (.leaf ⟨4028,3872,598,502,-6357⟩) (.branch (.leaf ⟨3959,3725,436,604,-6113⟩) (.leaf ⟨3964,3762,511,596,-6217⟩) (.leaf ⟨3953,3688,455,658,-6126⟩) (.leaf ⟨3958,3724,529,651,-6230⟩)) (.leaf ⟨4017,3796,633,619,-6386⟩)) (.branch (.leaf ⟨4037,3942,753,497,-6579⟩) (.leaf ⟨4045,4008,911,504,-6809⟩) (.leaf ⟨4027,3864,786,622,-6606⟩) (.leaf ⟨4036,3929,942,637,-6835⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02301 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1536,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4072,4233,1009,230,-6930⟩) (.leaf ⟨4079,4295,1175,243,-7170⟩) (.leaf ⟨4063,4151,1040,378,-6998⟩) (.leaf ⟨4071,4212,1205,401,-7240⟩)) (.branch (.leaf ⟨4087,4353,1344,270,-7416⟩) (.leaf ⟨4094,4408,1516,314,-7668⟩) (.leaf ⟨4079,4270,1373,440,-7489⟩) (.leaf ⟨4087,4324,1544,496,-7743⟩)) (.branch (.leaf ⟨4054,4070,1071,524,-7046⟩) (.leaf ⟨4063,4130,1235,559,-7290⟩) (.leaf ⟨4046,3990,1102,666,-7071⟩) (.leaf ⟨4055,4048,1264,710,-7316⟩)) (.branch (.leaf ⟨4071,4186,1401,609,-7540⟩) (.leaf ⟨4080,4239,1571,677,-7797⟩) (.leaf ⟨4064,4103,1429,772,-7567⟩) (.leaf ⟨4073,4155,1597,851,-7824⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02302 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1664,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3997,3651,519,734,-6192⟩) (.leaf ⟨4007,3721,667,732,-6400⟩) (.leaf ⟨3987,3578,555,837,-6201⟩) (.leaf ⟨3997,3646,701,840,-6404⟩)) (.branch (.leaf ⟨4017,3787,819,741,-6617⟩) (.leaf ⟨4027,3850,973,764,-6842⟩) (.leaf ⟨4008,3711,851,855,-6615⟩) (.leaf ⟨4019,3773,1004,883,-6836⟩)) (.branch (.leaf ⟨3976,3506,589,936,-6203⟩) (.leaf ⟨3988,3573,734,944,-6401⟩) (.leaf ⟨3967,3435,623,1032,-6202⟩) (.leaf ⟨3978,3500,766,1044,-6394⟩)) (.branch (.leaf ⟨3999,3636,882,963,-6607⟩) (.leaf ⟨4010,3696,1033,997,-6821⟩) (.leaf ⟨3990,3562,912,1068,-6593⟩) (.leaf ⟨4002,3620,1062,1105,-6800⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02303 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1664,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4037,3910,1131,801,-7076⟩) (.leaf ⟨4047,3966,1292,854,-7317⟩) (.leaf ⟨4029,3831,1160,927,-7064⟩) (.leaf ⟨4039,3886,1319,987,-7301⟩)) (.branch (.leaf ⟨4056,4020,1456,924,-7567⟩) (.leaf ⟨4066,4070,1623,1014,-7823⟩) (.leaf ⟨4049,3938,1481,1065,-7545⟩) (.leaf ⟨4059,3987,1647,1164,-7796⟩)) (.branch (.leaf ⟨4021,3752,1188,1046,-7042⟩) (.leaf ⟨4031,3806,1345,1111,-7272⟩) (.leaf ⟨4013,3675,1215,1159,-7015⟩) (.leaf ⟨4024,3727,1371,1229,-7236⟩)) (.branch (.leaf ⟨4042,3856,1506,1196,-7509⟩) (.leaf ⟨4052,3903,1671,1300,-7752⟩) (.leaf ⟨4034,3775,1530,1317,-7464⟩) (.leaf ⟨4045,3821,1694,1426,-7698⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02310 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1536,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4101,4460,1691,376,-7925⟩) (.leaf ⟨4109,4505,1868,459,-8189⟩) (.leaf ⟨4095,4374,1718,570,-8003⟩) (.leaf ⟨4103,4420,1895,666,-8268⟩)) (.branch (.leaf ⟨4116,4543,2049,565,-8456⟩) (.leaf ⟨4124,4567,2231,698,-8729⟩) (.leaf ⟨4111,4458,2075,786,-8537⟩) (.leaf ⟨4118,4484,2257,933,-8810⟩)) (.branch (.leaf ⟨4088,4289,1744,764,-8059⟩) (.leaf ⟨4096,4334,1920,874,-8326⟩) (.leaf ⟨4081,4203,1769,951,-8088⟩) (.leaf ⟨4090,4247,1944,1075,-8356⟩)) (.branch (.leaf ⟨4105,4372,2099,1008,-8597⟩) (.leaf ⟨4113,4399,2281,1170,-8872⟩) (.leaf ⟨4099,4285,2123,1224,-8629⟩) (.leaf ⟨4107,4312,2304,1401,-8904⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02311 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1536,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4131,4572,2414,861,-9003⟩) (.leaf ⟨4138,4547,2595,1059,-9280⟩) (.leaf ⟨4126,4492,2440,1111,-9086⟩) (.leaf ⟨4133,4472,2622,1324,-9362⟩)) (.leaf ⟨4163,0,0,1577,-9743⟩) (.branch (.leaf ⟨4121,4409,2465,1364,-9149⟩) (.leaf ⟨4129,4391,2647,1593,-9426⟩) (.leaf ⟨4116,4323,2487,1611,-9182⟩) (.leaf ⟨4124,4308,2669,1856,-9460⟩)) (.leaf ⟨4163,0,0,2165,-9869⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02312 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1664,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4075,4118,1793,1126,-8085⟩) (.leaf ⟨4084,4160,1967,1262,-8352⟩) (.leaf ⟨4068,4032,1816,1285,-8053⟩) (.leaf ⟨4078,4074,1989,1430,-8315⟩)) (.branch (.leaf ⟨4093,4197,2145,1424,-8624⟩) (.leaf ⟨4102,4224,2325,1616,-8898⟩) (.leaf ⟨4087,4110,2166,1603,-8582⟩) (.leaf ⟨4096,4136,2345,1805,-8851⟩)) (.branch (.leaf ⟨4062,3947,1839,1428,-8001⟩) (.leaf ⟨4072,3988,2010,1580,-8254⟩) (.leaf ⟨4055,3863,1860,1558,-7936⟩) (.leaf ⟨4065,3902,2030,1715,-8179⟩)) (.branch (.leaf ⟨4081,4022,2185,1759,-8511⟩) (.leaf ⟨4091,4048,2364,1969,-8770⟩) (.leaf ⟨4076,3935,2204,1898,-8424⟩) (.leaf ⟨4086,3959,2381,2111,-8670⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02313 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1664,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4111,4236,2508,1840,-9174⟩) (.leaf ⟨4119,4222,2690,2100,-9450⟩) (.leaf ⟨4106,4148,2527,2041,-9121⟩) (.leaf ⟨4115,4134,2709,2313,-9390⟩)) (.leaf ⟨4163,0,0,2695,-9835⟩) (.branch (.leaf ⟨4101,4058,2545,2212,-9030⟩) (.leaf ⟨4110,4045,2726,2490,-9287⟩) (.leaf ⟨4096,3969,2561,2357,-8915⟩) (.leaf ⟨4105,3954,2742,2637,-9157⟩)) (.leaf ⟨4163,0,0,3063,-9589⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1792,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3957,3365,656,1125,-6198⟩) (.leaf ⟨3969,3428,797,1140,-6384⟩) (.leaf ⟨3947,3296,688,1215,-6193⟩) (.leaf ⟨3960,3357,828,1234,-6373⟩)) (.branch (.leaf ⟨3981,3488,942,1168,-6577⟩) (.leaf ⟨3993,3545,1090,1210,-6777⟩) (.leaf ⟨3973,3415,970,1265,-6560⟩) (.leaf ⟨3985,3470,1117,1309,-6752⟩)) (.branch (.leaf ⟨3938,3227,720,1302,-6186⟩) (.leaf ⟨3951,3287,857,1324,-6360⟩) (.leaf ⟨3929,3160,750,1386,-6177⟩) (.leaf ⟨3942,3218,886,1411,-6345⟩)) (.branch (.leaf ⟨3964,3344,998,1358,-6540⟩) (.leaf ⟨3977,3397,1143,1406,-6726⟩) (.leaf ⟨3956,3272,1025,1448,-6519⟩) (.leaf ⟨3969,3324,1168,1498,-6697⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1792,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4005,3598,1241,1266,-6984⟩) (.leaf ⟨4016,3648,1396,1340,-7197⟩) (.leaf ⟨3997,3522,1266,1369,-6951⟩) (.leaf ⟨4009,3570,1420,1446,-7155⟩)) (.branch (.leaf ⟨4027,3695,1554,1432,-7415⟩) (.leaf ⟨4038,3739,1715,1544,-7639⟩) (.leaf ⟨4020,3616,1576,1541,-7364⟩) (.leaf ⟨4031,3658,1736,1655,-7577⟩)) (.branch (.leaf ⟨3989,3446,1291,1468,-6916⟩) (.leaf ⟨4001,3493,1443,1547,-7112⟩) (.leaf ⟨3982,3372,1315,1563,-6880⟩) (.leaf ⟨3994,3417,1465,1644,-7067⟩)) (.branch (.leaf ⟨4013,3537,1598,1644,-7311⟩) (.leaf ⟨4025,3577,1756,1761,-7514⟩) (.leaf ⟨4006,3459,1618,1742,-7258⟩) (.leaf ⟨4018,3497,1775,1860,-7451⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3920,3093,779,1468,-6167⟩) (.leaf ⟨3934,3149,913,1495,-6329⟩) (.leaf ⟨3911,3028,808,1546,-6156⟩) (.leaf ⟨3925,3082,940,1576,-6312⟩)) (.branch (.leaf ⟨3948,3202,1051,1534,-6497⟩) (.leaf ⟨3961,3252,1193,1586,-6668⟩) (.leaf ⟨3939,3133,1076,1617,-6473⟩) (.leaf ⟨3953,3181,1216,1671,-6638⟩)) (.branch (.leaf ⟨3902,2963,835,1622,-6143⟩) (.leaf ⟨3917,3015,966,1654,-6294⟩) (.leaf ⟨3894,2899,862,1696,-6130⟩) (.leaf ⟨3909,2949,991,1729,-6275⟩)) (.branch (.leaf ⟨3931,3064,1101,1697,-6449⟩) (.leaf ⟨3945,3110,1239,1753,-6607⟩) (.leaf ⟨3923,2996,1124,1773,-6424⟩) (.leaf ⟨3938,3041,1261,1831,-6575⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3974,3298,1338,1653,-6844⟩) (.leaf ⟨3987,3341,1486,1736,-7022⟩) (.leaf ⟨3966,3225,1359,1740,-6806⟩) (.leaf ⟨3980,3267,1506,1824,-6977⟩)) (.branch (.leaf ⟨3999,3381,1638,1836,-7204⟩) (.leaf ⟨4011,3418,1794,1954,-7387⟩) (.leaf ⟨3992,3305,1657,1925,-7149⟩) (.leaf ⟨4005,3340,1811,2044,-7322⟩)) (.branch (.leaf ⟨3959,3153,1381,1823,-6768⟩) (.leaf ⟨3972,3193,1526,1908,-6930⟩) (.leaf ⟨3952,3082,1401,1902,-6729⟩) (.leaf ⟨3965,3120,1544,1987,-6884⟩)) (.branch (.leaf ⟨3986,3229,1675,2009,-7094⟩) (.leaf ⟨3998,3263,1827,2128,-7258⟩) (.leaf ⟨3979,3154,1692,2089,-7039⟩) (.leaf ⟨3992,3186,1843,2208,-7194⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02330 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1792,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4049,3780,1880,1679,-7866⟩) (.leaf ⟨4059,3816,2049,1838,-8097⟩) (.leaf ⟨4042,3697,1900,1792,-7793⟩) (.leaf ⟨4053,3732,2067,1952,-8012⟩)) (.branch (.leaf ⟨4070,3848,2222,2023,-8329⟩) (.leaf ⟨4080,3871,2398,2238,-8561⟩) (.leaf ⟨4064,3761,2238,2138,-8230⟩) (.leaf ⟨4075,3782,2413,2353,-8448⟩)) (.branch (.leaf ⟨4036,3614,1918,1898,-7719⟩) (.leaf ⟨4047,3648,2084,2059,-7925⟩) (.leaf ⟨4030,3533,1936,1999,-7645⟩) (.leaf ⟨4041,3564,2101,2160,-7839⟩)) (.branch (.leaf ⟨4059,3675,2254,2245,-8131⟩) (.leaf ⟨4070,3694,2427,2458,-8334⟩) (.leaf ⟨4053,3590,2269,2345,-8032⟩) (.leaf ⟨4065,3607,2441,2556,-8222⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02331 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1792,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4091,3879,2577,2483,-8790⟩) (.leaf ⟨4101,3862,2756,2763,-9015⟩) (.leaf ⟨4086,3789,2591,2597,-8662⟩) (.leaf ⟨4096,3770,2769,2874,-8870⟩)) (.leaf ⟨4163,0,0,3306,-9251⟩) (.branch (.leaf ⟨4081,3698,2604,2700,-8533⟩) (.leaf ⟨4091,3676,2781,2974,-8725⟩) (.leaf ⟨4076,3608,2616,2795,-8406⟩) (.leaf ⟨4087,3582,2791,3064,-8582⟩)) (.leaf ⟨4163,0,0,3488,-8908⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02332 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4024,3452,1953,2093,-7570⟩) (.leaf ⟨4035,3481,2116,2254,-7753⟩) (.leaf ⟨4017,3372,1969,2182,-7495⟩) (.leaf ⟨4030,3399,2130,2342,-7667⟩)) (.branch (.leaf ⟨4047,3505,2283,2437,-7933⟩) (.leaf ⟨4059,3520,2453,2646,-8110⟩) (.leaf ⟨4042,3421,2295,2524,-7836⟩) (.leaf ⟨4054,3433,2464,2730,-8000⟩)) (.branch (.leaf ⟨4011,3292,1983,2266,-7421⟩) (.leaf ⟨4024,3318,2143,2424,-7582⟩) (.leaf ⟨4005,3214,1997,2345,-7348⟩) (.leaf ⟨4018,3237,2156,2501,-7498⟩)) (.branch (.leaf ⟨4036,3337,2307,2604,-7740⟩) (.leaf ⟨4049,3346,2475,2807,-7891⟩) (.leaf ⟨4031,3254,2318,2679,-7645⟩) (.leaf ⟨4044,3259,2484,2878,-7785⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02333 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4071,3517,2626,2882,-8280⟩) (.leaf ⟨4082,3487,2800,3146,-8441⟩) (.leaf ⟨4066,3427,2636,2962,-8156⟩) (.leaf ⟨4078,3390,2809,3221,-8303⟩)) (.leaf ⟨4163,0,0,3632,-8579⟩) (.branch (.leaf ⟨4061,3336,2645,3035,-8035⟩) (.leaf ⟨4073,3292,2816,3288,-8169⟩) (.leaf ⟨4056,3244,2653,3101,-7916⟩) (.leaf ⟨4069,3192,2823,3348,-8037⟩)) (.leaf ⟨4163,0,0,3743,-8267⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0020 : BoxCovered ⟨⟨-4096,-3584⟩,⟨512,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3753,-1910,-964,8035,556⟩) (.leaf ⟨3807,-2128,-1088,8158,665⟩) (.leaf ⟨3769,-1850,-1065,7981,611⟩) (.leaf ⟨3823,-2059,-1201,8098,731⟩)) (.branch (.leaf ⟨3865,-2373,-1228,8306,789⟩) (.leaf ⟨3924,-2649,-1389,8480,930⟩) (.leaf ⟨3879,-2294,-1356,8236,867⟩) (.leaf ⟨3939,-2559,-1533,8401,1021⟩)) (.branch (.leaf ⟨3784,-1783,-1161,7923,662⟩) (.leaf ⟨3839,-1983,-1309,8031,792⟩) (.leaf ⟨3800,-1711,-1253,7859,709⟩) (.leaf ⟨3854,-1901,-1413,7959,849⟩)) (.branch (.leaf ⟨3894,-2208,-1478,8161,940⟩) (.leaf ⟨3953,-2461,-1670,8315,1108⟩) (.leaf ⟨3910,-2115,-1594,8079,1008⟩) (.leaf ⟨3967,-2354,-1800,8222,1188⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0021 : BoxCovered ⟨⟨-3584,-3072⟩,⟨512,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3984,-2958,-1572,8684,1091⟩) (.leaf ⟨4040,-3259,-1757,8923,1277⟩) (.leaf ⟨3998,-2855,-1733,8593,1199⟩) (.leaf ⟨4055,-3148,-1942,8818,1402⟩)) (.branch (.leaf ⟨4081,-3357,-1827,9201,1491⟩) (.leaf ⟨4106,-3240,-1687,9523,1741⟩) (.leaf ⟨4096,-3260,-2044,9080,1637⟩) (.leaf ⟨4121,-3142,-1934,9383,1909⟩)) (.branch (.leaf ⟨4013,-2745,-1889,8495,1299⟩) (.leaf ⟨4069,-3022,-2116,8705,1519⟩) (.leaf ⟨4027,-2621,-2034,8389,1393⟩) (.branch (.leaf ⟨3975,-2858,-2182,8562,1541⟩) (.leaf ⟨4004,-2968,-2291,8669,1665⟩) (.leaf ⟨3980,-2787,-2259,8501,1591⟩) (.leaf ⟨4009,-2891,-2372,8604,1719⟩))) (.branch (.leaf ⟨4112,-3134,-2244,8949,1772⟩) (.branch (.leaf ⟨4060,-3086,-2143,9194,1951⟩) (.leaf ⟨4078,-3005,-2059,9348,2106⟩) (.leaf ⟨4066,-3014,-2246,9118,2024⟩) (.leaf ⟨4084,-2926,-2165,9266,2185⟩)) (.branch (.leaf ⟨4030,-3021,-2365,8784,1798⟩) (.leaf ⟨4053,-3004,-2382,8907,1940⟩) (.leaf ⟨4036,-2940,-2448,8714,1856⟩) (.leaf ⟨4058,-2918,-2468,8832,2003⟩)) (.branch (.leaf ⟨4072,-2933,-2343,9039,2094⟩) (.leaf ⟨4089,-2838,-2265,9181,2260⟩) (.leaf ⟨4078,-2843,-2432,8958,2161⟩) (.leaf ⟨4095,-2740,-2356,9094,2331⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0022 : BoxCovered ⟨⟨-4096,-3584⟩,⟨768,1024⟩⟩ :=
  covered_branch box00220 box00221 box00222 box00223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0023 : BoxCovered ⟨⟨-3584,-3072⟩,⟨768,1024⟩⟩ :=
  covered_branch box00230 box00231 box00232 box00233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0030 : BoxCovered ⟨⟨-3072,-2560⟩,⟨512,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4127,-3156,-1470,9897,2032⟩) (.leaf ⟨4144,-3139,-1253,10328,2374⟩) (.leaf ⟨4142,-3019,-1727,9732,2226⟩) (.leaf ⟨4157,-2945,-1508,10134,2597⟩)) (.branch (.leaf ⟨4157,-3163,-1049,10825,2776⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,10589,3026⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4094,-2928,-1957,0,0⟩) (.leaf ⟨4107,-2861,-1848,0,0⟩) (.leaf ⟨4099,-2839,-2065,9424,2358⟩) (.leaf ⟨4113,-2758,-1955,0,0⟩)) (.branch (.leaf ⟨4119,-2801,-1736,0,0⟩) (.leaf ⟨4129,-2748,-1623,0,0⟩) (.leaf ⟨4124,-2683,-1841,0,0⟩) (.leaf ⟨4134,-2611,-1724,0,0⟩)) (.branch (.leaf ⟨4104,-2740,-2165,9333,2438⟩) (.leaf ⟨4117,-2645,-2053,9494,2630⟩) (.leaf ⟨4109,-2631,-2256,9238,2514⟩) (.leaf ⟨4122,-2520,-2142,9392,2710⟩)) (.branch (.leaf ⟨4129,-2552,-1936,0,0⟩) (.leaf ⟨4138,-2460,-1815,0,0⟩) (.leaf ⟨4133,-2408,-2020,9552,2917⟩) (.leaf ⟨4142,-2294,-1893,0,0⟩))) (.branch (.branch (.leaf ⟨4137,-2699,-1510,0,0⟩) (.leaf ⟨4144,-2651,-1398,0,0⟩) (.leaf ⟨4142,-2541,-1606,0,0⟩) (.leaf ⟨4148,-2470,-1489,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4145,-2367,-1691,0,0⟩) (.leaf ⟨4151,-2269,-1565,0,0⟩) (.leaf ⟨4149,-2174,-1761,0,0⟩) (.leaf ⟨4154,-2047,-1626,0,0⟩)) (.branch (.leaf ⟨4156,-2166,-1439,0,0⟩) (.leaf ⟨4159,-2057,-1311,0,0⟩) (.leaf ⟨4158,-1910,-1488,0,0⟩) (.leaf ⟨4161,-1766,-1347,0,0⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0031 : BoxCovered ⟨⟨-2560,-2048⟩,⟨512,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨768,1024⟩⟩ :=
  covered_branch box00320 box00321 box00322 box00323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0033 : BoxCovered ⟨⟨-2560,-2048⟩,⟨768,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,6344,80⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4163,0,0,1057,-4315⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0200 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02000 box02001 box02002 box02003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0201 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02010 box02011 box02012 box02013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0202 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02020 box02021 box02022 box02023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0203 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02030 box02031 box02032 box02033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0210 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1024,1280⟩⟩ :=
  covered_branch box02100 box02101 box02102 box02103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0211 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1024,1280⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4163,0,0,1242,-3874⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,459,-4556⟩) (.leaf ⟨4163,0,0,-23,-5089⟩)) (.leaf ⟨4163,0,0,-236,-5485⟩) (.branch (.leaf ⟨4163,0,0,-151,-5141⟩) (.leaf ⟨4163,0,0,-501,-5594⟩) (.leaf ⟨4163,0,0,-577,-5623⟩) (.leaf ⟨4163,0,0,-813,-6008⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,-950,-6341⟩) (.leaf ⟨4163,0,0,0,0⟩))) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,-934,-6908⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4163,0,0,-837,-6009⟩) (.leaf ⟨4163,0,0,-985,-6341⟩) (.leaf ⟨4163,0,0,-963,-6315⟩) (.leaf ⟨4163,0,0,-1050,-6612⟩)) (.branch (.leaf ⟨4163,0,0,-1062,-6641⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,-1087,-6890⟩) (.leaf ⟨4163,0,0,-1082,-7160⟩)) (.branch (.leaf ⟨4163,0,0,-991,-6562⟩) (.leaf ⟨4163,0,0,-1039,-6837⟩) (.leaf ⟨4160,4937,1335,-952,-6766⟩) (.leaf ⟨4163,0,0,-977,-7031⟩)) (.branch (.leaf ⟨4163,0,0,-1051,-7104⟩) (.leaf ⟨4163,0,0,-1028,-7369⟩) (.leaf ⟨4163,0,0,-972,-7293⟩) (.leaf ⟨4163,0,0,-937,-7556⟩))) (.branch (.leaf ⟨4163,0,0,-1013,-7442⟩) (.leaf ⟨4163,0,0,-733,-7949⟩) (.leaf ⟨4163,0,0,-876,-7858⟩) (.leaf ⟨4163,0,0,-577,-8377⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0212 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02120 box02121 box02122 box02123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0213 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1280,1536⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4155,4953,1396,-871,-6942⟩) (.leaf ⟨4158,4977,1570,-879,-7202⟩) (.leaf ⟨4149,4938,1448,-762,-7099⟩) (.leaf ⟨4153,4966,1623,-758,-7357⟩)) (.branch (.leaf ⟨4161,4980,1742,-862,-7463⟩) (.leaf ⟨4163,0,0,-817,-7727⟩) (.leaf ⟨4156,4975,1797,-730,-7619⟩) (.leaf ⟨4160,4960,1968,-676,-7884⟩)) (.branch (.leaf ⟨4142,4899,1492,-634,-7244⟩) (.leaf ⟨4147,4932,1669,-619,-7502⟩) (.leaf ⟨4136,4845,1532,-492,-7379⟩) (.leaf ⟨4141,4881,1710,-466,-7637⟩)) (.branch (.leaf ⟨4151,4948,1845,-581,-7764⟩) (.leaf ⟨4155,4941,2020,-517,-8030⟩) (.leaf ⟨4145,4903,1888,-418,-7900⟩) (.leaf ⟨4150,4905,2065,-344,-8167⟩))) (.branch (.leaf ⟨4163,0,0,-614,-8206⟩) (.leaf ⟨4163,0,0,-295,-8737⟩) (.leaf ⟨4163,0,0,-272,-8507⟩) (.leaf ⟨4163,0,0,76,-9047⟩)) (.branch (.branch (.leaf ⟨4129,4778,1568,-337,-7504⟩) (.leaf ⟨4134,4818,1746,-301,-7763⟩) (.leaf ⟨4122,4705,1601,-172,-7622⟩) (.leaf ⟨4128,4747,1780,-125,-7882⟩)) (.branch (.leaf ⟨4140,4845,1926,-242,-8027⟩) (.leaf ⟨4145,4854,2105,-158,-8296⟩) (.leaf ⟨4134,4778,1960,-55,-8147⟩) (.leaf ⟨4140,4792,2141,41,-8417⟩)) (.branch (.leaf ⟨4115,4626,1633,3,-7733⟩) (.leaf ⟨4122,4670,1811,61,-7993⟩) (.leaf ⟨4108,4544,1662,186,-7834⟩) (.leaf ⟨4115,4589,1840,256,-8096⟩)) (.branch (.leaf ⟨4128,4704,1992,142,-8259⟩) (.leaf ⟨4134,4723,2173,250,-8529⟩) (.leaf ⟨4122,4625,2021,350,-8363⟩) (.leaf ⟨4129,4647,2203,469,-8634⟩))) (.branch (.leaf ⟨4163,0,0,133,-8772⟩) (.leaf ⟨4163,0,0,517,-9317⟩) (.leaf ⟨4163,0,0,590,-9003⟩) (.leaf ⟨4163,0,0,1020,-9549⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0220 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02200 box02201 box02202 box02203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0221 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02210 box02211 box02212 box02213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0222 : BoxCovered ⟨⟨-4096,-3584⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02220 box02221 box02222 box02223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0223 : BoxCovered ⟨⟨-3584,-3072⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02230 box02231 box02232 box02233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0230 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02300 box02301 box02302 box02303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1536,1792⟩⟩ :=
  covered_branch box02310 box02311 box02312 box02313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02320 box02321 box02322 box02323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1792,2048⟩⟩ :=
  covered_branch box02330 box02331 box02332 box02333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0320 : BoxCovered ⟨⟨-2048,-1536⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4163,0,0,2247,-10272⟩) (.leaf ⟨4163,0,0,3151,-10762⟩) (.leaf ⟨4163,0,0,2902,-10394⟩) (.leaf ⟨4163,0,0,3872,-10874⟩)) (.branch (.leaf ⟨4163,0,0,4348,-11184⟩) (.leaf ⟨4163,0,0,5913,-11501⟩) (.leaf ⟨4163,0,0,5131,-11276⟩) (.leaf ⟨4163,0,0,6748,-11557⟩)) (.branch (.leaf ⟨4163,0,0,3494,-10341⟩) (.leaf ⟨4163,0,0,4518,-10786⟩) (.leaf ⟨4163,0,0,3875,-10031⟩) (.leaf ⟨4163,0,0,4885,-10390⟩)) (.branch (.leaf ⟨4163,0,0,5808,-11126⟩) (.leaf ⟨4162,522,2780,7396,-11290⟩) (.leaf ⟨4163,0,0,6113,-10612⟩) (.leaf ⟨4157,379,2840,7563,-10624⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0321 : BoxCovered ⟨⟨-1536,-1024⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4159,-1065,1757,0,0⟩) (.leaf ⟨4157,-2728,878,0,0⟩) (.leaf ⟨4158,-1025,1900,0,0⟩) (.leaf ⟨4157,-2669,978,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4157,-1056,2003,9276,-11169⟩) (.leaf ⟨4156,-2662,1051,0,0⟩) (.leaf ⟨4156,-1149,2068,9211,-10336⟩) (.leaf ⟨4155,-2708,1093,0,0⟩)) (.branch (.leaf ⟨4145,-3748,347,0,0⟩) (.leaf ⟨4131,-4060,111,0,0⟩) (.leaf ⟨4144,-3763,356,0,0⟩) (.leaf ⟨4130,-4044,122,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0322 : BoxCovered ⟨⟨-2048,-1536⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4163,0,0,4091,-9610⟩) (.leaf ⟨4163,0,0,5048,-9874⟩) (.leaf ⟨4163,0,0,4235,-9190⟩) (.leaf ⟨4163,0,0,5132,-9371⟩)) (.branch (.leaf ⟨4163,0,0,6186,-9991⟩) (.leaf ⟨4152,182,2866,7504,-9900⟩) (.leaf ⟨4163,0,0,6182,-9404⟩) (.leaf ⟨4146,-65,2862,7379,-9234⟩)) (.branch (.leaf ⟨4163,0,0,4337,-8793⟩) (.leaf ⟨4163,0,0,5172,-8902⟩) (.leaf ⟨4163,0,0,4405,-8421⟩) (.leaf ⟨4163,0,0,5179,-8470⟩)) (.branch (.leaf ⟨4159,924,3282,6136,-8866⟩) (.leaf ⟨4146,-354,2833,7219,-8635⟩) (.leaf ⟨4149,574,3243,6060,-8377⟩) (.leaf ⟨4146,-679,2781,7032,-8101⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0323 : BoxCovered ⟨⟨-1536,-1024⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4155,-1299,2095,8975,-9524⟩) (.leaf ⟨4153,-2798,1104,10510,-8803⟩) (.leaf ⟨4154,-1496,2089,8690,-8799⟩) (.leaf ⟨4151,-2925,1084,9976,-8098⟩)) (.branch (.leaf ⟨4142,-4053,173,0,0⟩) (.leaf ⟨4128,-4026,134,0,0⟩) (.leaf ⟨4139,-4032,189,0,0⟩) (.leaf ⟨4125,-4005,144,0,0⟩)) (.branch (.leaf ⟨4153,-1732,2053,8377,-8163⟩) (.leaf ⟨4149,-3077,1036,9411,-7545⟩) (.leaf ⟨4151,-1996,1989,8040,-7618⟩) (.leaf ⟨4146,-3241,964,8846,-7128⟩)) (.branch (.leaf ⟨4135,-4007,206,9806,-7413⟩) (.leaf ⟨4121,-3981,155,0,0⟩) (.leaf ⟨4130,-3980,221,9091,-7203⟩) (.leaf ⟨4117,-3955,164,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box000 : BoxCovered ⟨⟨-4096,-3072⟩,⟨0,512⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3786,-2210,-82,8329,77⟩) (.leaf ⟨3888,-2542,-83,8695,108⟩) (.leaf ⟨3828,-2252,-377,8302,228⟩) (.leaf ⟨3926,-2543,-251,8659,321⟩)) (.branch (.leaf ⟨3976,-2870,-80,9204,149⟩) (.leaf ⟨4047,-3174,-72,9903,204⟩) (.leaf ⟨4008,-2876,-240,9157,443⟩) (.leaf ⟨4073,-3184,-216,9839,608⟩)) (.branch (.leaf ⟨3872,-2191,-622,8248,375⟩) (.branch (.leaf ⟨3808,-2608,-674,8512,439⟩) (.leaf ⟨3869,-2918,-763,8716,517⟩) (.leaf ⟨3822,-2562,-818,8472,531⟩) (.leaf ⟨3882,-2865,-926,8670,626⟩)) (.branch (.leaf ⟨3722,-2014,-752,8126,438⟩) (.leaf ⟨3777,-2246,-849,8262,523⟩) (.leaf ⟨3738,-1965,-860,8084,499⟩) (.leaf ⟨3792,-2190,-970,8213,596⟩)) (.branch (.leaf ⟨3836,-2507,-959,8424,621⟩) (.leaf ⟨3896,-2803,-1085,8615,732⟩) (.leaf ⟨3850,-2444,-1096,8368,707⟩) (.leaf ⟨3910,-2731,-1240,8551,833⟩))) (.branch (.branch (.leaf ⟨3920,-2801,-369,8956,608⟩) (.leaf ⟨3963,-2966,-355,9237,712⟩) (.leaf ⟨3939,-2807,-453,8903,735⟩) (.leaf ⟨3982,-2975,-436,9175,861⟩)) (.branch (.leaf ⟨4002,-3123,-336,0,0⟩) (.leaf ⟨4035,-3271,-313,0,0⟩) (.leaf ⟨4019,-3135,-413,9494,1007⟩) (.leaf ⟨4051,-3285,-384,0,0⟩)) (.branch (.leaf ⟨3955,-3131,-1228,8839,859⟩) (.leaf ⟨4002,-2986,-520,9102,1006⟩) (.leaf ⟨3969,-3050,-1403,8766,978⟩) (.leaf ⟨4025,-3352,-1563,9018,1145⟩)) (.branch (.leaf ⟨4038,-3150,-492,9408,1176⟩) (.leaf ⟨4069,-3302,-457,9765,1374⟩) (.leaf ⟨4060,-3167,-572,9310,1338⟩) (.leaf ⟨4090,-3323,-530,9651,1562⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box001 : BoxCovered ⟨⟨-3072,-2048⟩,⟨0,512⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4098,-3438,-60,10862,280⟩) (.leaf ⟨4131,-3653,-47,0,0⟩) (.leaf ⟨4119,-3451,-181,10772,833⟩) (.leaf ⟨4147,-3666,-141,12055,1153⟩)) (.branch (.leaf ⟨4147,-3816,-34,0,0⟩) (.leaf ⟨4151,-3931,-23,0,0⟩) (.leaf ⟨4160,-3828,-103,0,0⟩) (.leaf ⟨4161,-3941,-70,0,0⟩)) (.branch (.branch (.leaf ⟨4063,-3406,-286,0,0⟩) (.leaf ⟨4086,-3528,-257,0,0⟩) (.leaf ⟨4078,-3422,-351,0,0⟩) (.leaf ⟨4100,-3545,-315,0,0⟩)) (.branch (.leaf ⟨4104,-3633,-234,0,0⟩) (.leaf ⟨4118,-3730,-197,0,0⟩) (.leaf ⟨4117,-3653,-278,0,0⟩) (.leaf ⟨4129,-3747,-240,0,0⟩)) (.branch (.leaf ⟨4095,-3441,-417,0,0⟩) (.leaf ⟨4115,-3565,-373,0,0⟩) (.leaf ⟨4112,-3261,-1192,10047,1825⟩) (.leaf ⟨4130,-3297,-976,10505,2134⟩)) (.branch (.leaf ⟨4130,-3536,-525,0,0⟩) (.leaf ⟨4141,-3639,-414,0,0⟩) (.leaf ⟨4144,-3377,-783,0,0⟩) (.leaf ⟨4154,-3465,-625,0,0⟩))) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box002 : BoxCovered ⟨⟨-4096,-3072⟩,⟨512,1024⟩⟩ :=
  covered_branch box0020 box0021 box0022 box0023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box003 : BoxCovered ⟨⟨-3072,-2048⟩,⟨512,1024⟩⟩ :=
  covered_branch box0030 box0031 box0032 box0033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020 : BoxCovered ⟨⟨-4096,-3072⟩,⟨1024,1536⟩⟩ :=
  covered_branch box0200 box0201 box0202 box0203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021 : BoxCovered ⟨⟨-3072,-2048⟩,⟨1024,1536⟩⟩ :=
  covered_branch box0210 box0211 box0212 box0213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022 : BoxCovered ⟨⟨-4096,-3072⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0220 box0221 box0222 box0223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023 : BoxCovered ⟨⟨-3072,-2048⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0230 box0231 box0232 box0233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box030 : BoxCovered ⟨⟨-2048,-1024⟩,⟨1024,1536⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.branch (.leaf ⟨4163,0,0,231,-9251⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,620,-9573⟩) (.leaf ⟨4163,0,0,1419,-10061⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,-187,1559,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.branch (.leaf ⟨4163,0,0,1092,-9848⟩) (.leaf ⟨4163,0,0,1910,-10344⟩) (.leaf ⟨4163,0,0,1636,-10081⟩) (.leaf ⟨4163,0,0,2489,-10577⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,3642,-11007⟩) (.leaf ⟨4163,0,0,0,0⟩))) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4162,-1373,1366,0,0⟩) (.leaf ⟨4157,-2994,623,0,0⟩) (.leaf ⟨4160,-1180,1578,0,0⟩) (.leaf ⟨4158,-2839,757,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box031 : BoxCovered ⟨⟨-1024,0⟩,⟨1024,1536⟩⟩ :=
  ⟨(.leaf ⟨4163,0,0,0,0⟩), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032 : BoxCovered ⟨⟨-2048,-1024⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0320 box0321 box0322 box0323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box033 : BoxCovered ⟨⟨-1024,0⟩,⟨1536,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4146,-4055,60,0,0⟩) (.leaf ⟨4131,-4046,17,0,0⟩) (.leaf ⟨4148,-4028,70,0,0⟩) (.leaf ⟨4137,-4023,15,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4149,-3994,79,0,0⟩) (.leaf ⟨4142,-3995,9,0,0⟩) (.branch (.leaf ⟨4113,-3966,106,0,0⟩) (.leaf ⟨4111,-3962,61,0,0⟩) (.leaf ⟨4110,-3942,111,0,0⟩) (.leaf ⟨4109,-3939,61,0,0⟩)) (.leaf ⟨4146,-3961,-1,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00 : BoxCovered ⟨⟨-4096,-2048⟩,⟨0,1024⟩⟩ :=
  covered_branch box000 box001 box002 box003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box01 : BoxCovered ⟨⟨-2048,0⟩,⟨0,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4143,-4085,-6,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4157,-4094,-15,0,0⟩)) (.leaf ⟨4116,-4096,0,0,0⟩) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩)) (.leaf ⟨4153,-4096,2,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02 : BoxCovered ⟨⟨-4096,-2048⟩,⟨1024,2048⟩⟩ :=
  covered_branch box020 box021 box022 box023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03 : BoxCovered ⟨⟨-2048,0⟩,⟨1024,2048⟩⟩ :=
  covered_branch box030 box031 box032 box033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0 : BoxCovered ⟨⟨-4096,0⟩,⟨0,2048⟩⟩ :=
  covered_branch box00 box01 box02 box03

end EHP.Certificates.SexticSmallThird.SmallFourth
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SexticSmallThird.SmallFourth.caps j := by unfold EHP.Certificates.SexticSmallThird.SmallFourth.caps; split <;> norm_num
  have inside : (⟨⟨-4096,0⟩,⟨0,2048⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SexticSmallThird.SmallFourth.box0
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SexticSmallThird.SmallFourth.caps, Finset.sum_range_succ] at h ⊢
  exact h

