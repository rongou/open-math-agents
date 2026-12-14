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
theorem box200100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3694,2366,26,1782,-5143⟩) (.outside) (.leaf ⟨3689,2343,44,1810,-5151⟩)) (.branch (.leaf ⟨3704,2403,73,1767,-5199⟩) (.leaf ⟨3713,2439,121,1754,-5256⟩) (.leaf ⟨3698,2379,91,1795,-5206⟩) (.leaf ⟨3707,2414,139,1783,-5262⟩)) (.branch (.outside) (.leaf ⟨3683,2320,62,1837,-5158⟩) (.outside) (.outside)) (.branch (.leaf ⟨3692,2355,108,1823,-5213⟩) (.leaf ⟨3702,2390,156,1811,-5268⟩) (.leaf ⟨3687,2332,126,1850,-5219⟩) (.leaf ⟨3696,2366,173,1839,-5274⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3722,2474,170,1742,-5314⟩) (.leaf ⟨3731,2508,221,1732,-5373⟩) (.leaf ⟨3717,2449,188,1771,-5320⟩) (.leaf ⟨3726,2483,238,1762,-5378⟩)) (.branch (.leaf ⟨3740,2542,273,1723,-5433⟩) (.leaf ⟨3749,2575,326,1716,-5494⟩) (.leaf ⟨3734,2516,289,1753,-5437⟩) (.leaf ⟨3743,2548,342,1747,-5497⟩)) (.branch (.leaf ⟨3711,2424,205,1800,-5325⟩) (.leaf ⟨3720,2457,255,1791,-5382⟩) (.leaf ⟨3705,2399,221,1828,-5330⟩) (.leaf ⟨3715,2432,271,1819,-5386⟩)) (.branch (.leaf ⟨3729,2490,306,1783,-5440⟩) (.leaf ⟨3738,2522,358,1777,-5500⟩) (.leaf ⟨3724,2464,322,1812,-5444⟩) (.leaf ⟨3733,2496,374,1807,-5502⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3682,2309,143,1877,-5225⟩) (.leaf ⟨3691,2342,190,1866,-5279⟩) (.leaf ⟨3676,2285,159,1904,-5231⟩) (.leaf ⟨3685,2318,206,1893,-5285⟩)) (.outside) (.branch (.leaf ⟨3671,2263,176,1930,-5237⟩) (.leaf ⟨3680,2295,222,1920,-5290⟩) (.outside) (.leaf ⟨3675,2271,238,1946,-5294⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box200103 : BoxCovered ⟨⟨-3456,-3328⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3700,2375,238,1856,-5334⟩) (.leaf ⟨3709,2407,287,1848,-5390⟩) (.leaf ⟨3695,2351,254,1884,-5339⟩) (.leaf ⟨3704,2382,303,1876,-5394⟩)) (.branch (.leaf ⟨3718,2439,337,1841,-5447⟩) (.leaf ⟨3727,2469,389,1836,-5504⟩) (.leaf ⟨3713,2413,353,1869,-5450⟩) (.leaf ⟨3722,2444,404,1864,-5506⟩)) (.branch (.leaf ⟨3690,2327,270,1911,-5343⟩) (.leaf ⟨3699,2358,318,1903,-5397⟩) (.leaf ⟨3684,2303,285,1938,-5347⟩) (.leaf ⟨3694,2333,334,1930,-5401⟩)) (.branch (.leaf ⟨3708,2388,368,1897,-5452⟩) (.leaf ⟨3717,2418,419,1893,-5508⟩) (.leaf ⟨3703,2363,383,1925,-5455⟩) (.leaf ⟨3712,2392,433,1921,-5510⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2048,2176⟩⟩ :=
  covered_branch box200100 box200101 box200102 box200103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3757,2607,380,1711,-5556⟩) (.leaf ⟨3766,2639,435,1708,-5619⟩) (.leaf ⟨3752,2580,396,1742,-5558⟩) (.leaf ⟨3760,2611,450,1739,-5620⟩)) (.leaf ⟨3838,2671,527,1722,-5714⟩) (.branch (.leaf ⟨3746,2553,411,1773,-5560⟩) (.leaf ⟨3755,2584,466,1770,-5621⟩) (.leaf ⟨3741,2526,427,1803,-5561⟩) (.leaf ⟨3750,2556,481,1801,-5621⟩)) (.leaf ⟨3828,2614,556,1785,-5713⟩)) (.branch (.leaf ⟨3854,2729,643,1728,-5845⟩) (.leaf ⟨3870,2783,763,1742,-5979⟩) (.leaf ⟨3845,2670,671,1793,-5839⟩) (.leaf ⟨3861,2723,789,1809,-5969⟩)) (.branch (.branch (.leaf ⟨3736,2500,442,1832,-5563⟩) (.leaf ⟨3745,2529,495,1831,-5622⟩) (.leaf ⟨3731,2473,456,1861,-5564⟩) (.leaf ⟨3740,2502,510,1860,-5622⟩)) (.leaf ⟨3820,2558,585,1847,-5711⟩) (.branch (.leaf ⟨3726,2447,471,1890,-5565⟩) (.leaf ⟨3735,2475,524,1889,-5622⟩) (.leaf ⟨3721,2421,485,1918,-5566⟩) (.leaf ⟨3730,2449,538,1918,-5622⟩)) (.leaf ⟨3811,2503,612,1906,-5709⟩)) (.branch (.leaf ⟨3836,2612,698,1856,-5833⟩) (.leaf ⟨3853,2663,815,1873,-5958⟩) (.leaf ⟨3827,2555,723,1916,-5826⟩) (.leaf ⟨3844,2604,839,1935,-5947⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.branch (.outside) (.leaf ⟨3670,2248,254,1972,-5299⟩) (.outside) (.leaf ⟨3664,2225,269,1998,-5304⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3679,2279,301,1964,-5351⟩) (.leaf ⟨3688,2309,349,1957,-5404⟩) (.leaf ⟨3674,2255,316,1990,-5355⟩) (.leaf ⟨3683,2285,363,1983,-5407⟩)) (.branch (.leaf ⟨3698,2338,398,1952,-5457⟩) (.leaf ⟨3707,2367,448,1948,-5511⟩) (.leaf ⟨3692,2313,412,1978,-5459⟩) (.leaf ⟨3702,2342,462,1975,-5513⟩)) (.branch (.leaf ⟨3669,2232,330,2016,-5358⟩) (.leaf ⟨3678,2260,378,2009,-5410⟩) (.leaf ⟨3664,2208,345,2041,-5362⟩) (.leaf ⟨3673,2237,392,2035,-5412⟩)) (.branch (.leaf ⟨3687,2289,426,2005,-5461⟩) (.leaf ⟨3697,2316,476,2002,-5514⟩) (.leaf ⟨3682,2264,440,2031,-5463⟩) (.leaf ⟨3691,2291,489,2028,-5515⟩))) (.outside) (.branch (.branch (.leaf ⟨3659,2185,359,2066,-5365⟩) (.leaf ⟨3668,2213,406,2060,-5415⟩) (.outside) (.leaf ⟨3663,2189,419,2085,-5417⟩)) (.branch (.leaf ⟨3677,2240,454,2056,-5465⟩) (.leaf ⟨3687,2267,502,2054,-5516⟩) (.leaf ⟨3672,2216,467,2081,-5466⟩) (.leaf ⟨3682,2242,515,2079,-5517⟩)) (.branch (.outside) (.leaf ⟨3658,2166,433,2109,-5419⟩) (.outside) (.leaf ⟨3653,2143,446,2133,-5421⟩)) (.branch (.leaf ⟨3667,2192,480,2106,-5468⟩) (.leaf ⟨3677,2218,528,2104,-5517⟩) (.leaf ⟨3662,2168,493,2130,-5469⟩) (.leaf ⟨3672,2193,541,2129,-5518⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3716,2395,499,1946,-5566⟩) (.leaf ⟨3724,2422,551,1946,-5622⟩) (.leaf ⟨3711,2369,513,1973,-5567⟩) (.leaf ⟨3720,2396,565,1974,-5621⟩)) (.leaf ⟨3802,2448,638,1963,-5705⟩) (.leaf ⟨3775,2344,558,2014,-5594⟩) (.leaf ⟨3793,2395,663,2019,-5701⟩)) (.branch (.leaf ⟨3819,2498,748,1975,-5819⟩) (.leaf ⟨3836,2546,862,1994,-5935⟩) (.leaf ⟨3810,2443,772,2031,-5811⟩) (.leaf ⟨3828,2488,885,2052,-5923⟩)) (.branch (.leaf ⟨3767,2293,584,2066,-5593⟩) (.leaf ⟨3784,2342,687,2072,-5697⟩) (.leaf ⟨3758,2242,609,2117,-5592⟩) (.leaf ⟨3776,2289,711,2123,-5692⟩)) (.branch (.leaf ⟨3802,2388,795,2085,-5803⟩) (.leaf ⟨3820,2431,906,2107,-5910⟩) (.leaf ⟨3794,2333,817,2137,-5794⟩) (.leaf ⟨3812,2375,927,2159,-5897⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3658,2145,505,2154,-5470⟩) (.leaf ⟨3667,2169,553,2153,-5518⟩) (.leaf ⟨3653,2121,518,2178,-5471⟩) (.leaf ⟨3662,2145,565,2176,-5518⟩)) (.outside) (.branch (.leaf ⟨3648,2098,530,2201,-5472⟩) (.leaf ⟨3657,2121,577,2200,-5518⟩) (.outside) (.leaf ⟨3653,2098,588,2223,-5518⟩))) (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3648,2074,600,2245,-5518⟩) (.outside) (.leaf ⟨3643,2051,611,2267,-5518⟩)) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20031 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3749,2192,632,2166,-5590⟩) (.leaf ⟨3768,2237,733,2173,-5687⟩) (.leaf ⟨3741,2143,655,2213,-5588⟩) (.leaf ⟨3760,2186,754,2221,-5681⟩)) (.branch (.leaf ⟨3786,2280,838,2188,-5785⟩) (.leaf ⟨3804,2319,946,2210,-5884⟩) (.leaf ⟨3778,2227,858,2236,-5775⟩) (.leaf ⟨3796,2265,965,2259,-5870⟩)) (.branch (.leaf ⟨3733,2095,676,2259,-5585⟩) (.leaf ⟨3752,2136,775,2267,-5675⟩) (.leaf ⟨3725,2047,697,2302,-5582⟩) (.leaf ⟨3744,2086,794,2311,-5669⟩)) (.branch (.leaf ⟨3770,2174,877,2283,-5766⟩) (.leaf ⟨3788,2210,983,2305,-5857⟩) (.leaf ⟨3762,2123,895,2327,-5756⟩) (.leaf ⟨3780,2157,999,2350,-5844⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20032 : BoxCovered ⟨⟨-3584,-3328⟩,⟨2432,2560⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20033 : BoxCovered ⟨⟨-3328,-3072⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3717,2000,717,2345,-5580⟩) (.leaf ⟨3736,2037,813,2354,-5663⟩) (.leaf ⟨3709,1953,736,2386,-5576⟩) (.leaf ⟨3728,1988,830,2395,-5657⟩)) (.branch (.leaf ⟨3754,2072,912,2370,-5747⟩) (.leaf ⟨3773,2104,1015,2393,-5830⟩) (.leaf ⟨3747,2022,929,2411,-5737⟩) (.leaf ⟨3765,2052,1030,2434,-5817⟩)) (.branch (.outside) (.leaf ⟨3720,1941,847,2434,-5650⟩) (.outside) (.leaf ⟨3712,1893,863,2472,-5644⟩)) (.branch (.leaf ⟨3739,1972,944,2450,-5727⟩) (.leaf ⟨3758,2001,1045,2473,-5804⟩) (.leaf ⟨3731,1923,959,2488,-5718⟩) (.leaf ⟨3750,1950,1058,2510,-5791⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3885,2835,887,1766,-6116⟩) (.leaf ⟨3901,2884,1015,1801,-6256⟩) (.leaf ⟨3877,2773,912,1834,-6101⟩) (.leaf ⟨3893,2820,1038,1870,-6235⟩)) (.branch (.leaf ⟨3915,2929,1146,1847,-6398⟩) (.leaf ⟨3930,2972,1281,1905,-6543⟩) (.leaf ⟨3908,2863,1168,1917,-6372⟩) (.leaf ⟨3923,2904,1301,1976,-6511⟩)) (.branch (.leaf ⟨3869,2711,936,1900,-6085⟩) (.leaf ⟨3885,2756,1060,1937,-6214⟩) (.leaf ⟨3861,2650,958,1963,-6069⟩) (.leaf ⟨3877,2693,1081,2001,-6193⟩)) (.branch (.leaf ⟨3900,2798,1188,1985,-6345⟩) (.leaf ⟨3915,2837,1320,2044,-6478⟩) (.leaf ⟨3892,2733,1208,2049,-6318⟩) (.leaf ⟨3908,2770,1339,2109,-6445⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20101 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3944,3011,1420,1977,-6690⟩) (.leaf ⟨3958,3047,1562,2063,-6837⟩) (.leaf ⟨3937,2941,1438,2049,-6650⟩) (.leaf ⟨3951,2976,1579,2135,-6790⟩)) (.branch (.leaf ⟨3972,3080,1708,2165,-6984⟩) (.leaf ⟨3986,3110,1857,2283,-7130⟩) (.leaf ⟨3965,3007,1723,2236,-6929⟩) (.leaf ⟨3979,3035,1871,2353,-7067⟩)) (.branch (.leaf ⟨3930,2872,1456,2117,-6611⟩) (.leaf ⟨3944,2905,1595,2203,-6743⟩) (.leaf ⟨3923,2804,1473,2182,-6571⟩) (.leaf ⟨3938,2835,1610,2267,-6697⟩)) (.branch (.leaf ⟨3959,2934,1738,2303,-6875⟩) (.leaf ⟨3973,2960,1884,2419,-7005⟩) (.leaf ⟨3952,2862,1751,2367,-6821⟩) (.leaf ⟨3967,2886,1896,2482,-6943⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3853,2590,980,2023,-6052⟩) (.leaf ⟨3869,2631,1102,2062,-6171⟩) (.leaf ⟨3845,2530,1001,2081,-6035⟩) (.leaf ⟨3861,2570,1121,2120,-6149⟩)) (.branch (.leaf ⟨3885,2669,1227,2111,-6291⟩) (.leaf ⟨3900,2704,1356,2171,-6412⟩) (.leaf ⟨3877,2606,1245,2169,-6264⟩) (.leaf ⟨3893,2639,1372,2230,-6379⟩)) (.branch (.leaf ⟨3837,2471,1021,2137,-6018⟩) (.leaf ⟨3853,2509,1140,2176,-6127⟩) (.leaf ⟨3829,2413,1040,2190,-6001⟩) (.leaf ⟨3846,2449,1157,2229,-6105⟩)) (.branch (.leaf ⟨3870,2544,1262,2225,-6237⟩) (.leaf ⟨3886,2575,1388,2285,-6346⟩) (.leaf ⟨3862,2482,1278,2279,-6209⟩) (.leaf ⟨3879,2512,1402,2338,-6313⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20103 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3916,2736,1488,2243,-6532⟩) (.leaf ⟨3931,2765,1624,2328,-6651⟩) (.leaf ⟨3909,2670,1503,2301,-6493⟩) (.leaf ⟨3924,2697,1637,2386,-6605⟩)) (.branch (.leaf ⟨3946,2791,1764,2427,-6768⟩) (.leaf ⟨3960,2813,1907,2540,-6883⟩) (.leaf ⟨3939,2721,1775,2483,-6716⟩) (.leaf ⟨3954,2741,1917,2594,-6823⟩)) (.branch (.leaf ⟨3902,2604,1517,2357,-6454⟩) (.leaf ⟨3917,2629,1650,2440,-6560⟩) (.leaf ⟨3895,2539,1530,2409,-6416⟩) (.leaf ⟨3910,2562,1661,2491,-6516⟩)) (.branch (.leaf ⟨3932,2651,1786,2536,-6664⟩) (.leaf ⟨3948,2669,1927,2645,-6764⟩) (.leaf ⟨3926,2582,1796,2585,-6613⟩) (.leaf ⟨3942,2598,1935,2692,-6707⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3999,3136,2010,2418,-7275⟩) (.leaf ⟨4012,3157,2167,2573,-7416⟩) (.leaf ⟨3993,3059,2023,2487,-7203⟩) (.leaf ⟨4006,3078,2178,2640,-7334⟩)) (.branch (.leaf ⟨4025,3171,2328,2748,-7551⟩) (.leaf ⟨4039,3173,2493,2944,-7680⟩) (.leaf ⟨4020,3089,2337,2811,-7460⟩) (.leaf ⟨4034,3086,2501,3003,-7578⟩)) (.branch (.leaf ⟨3987,2982,2034,2552,-7132⟩) (.leaf ⟨4001,2999,2188,2702,-7254⟩) (.leaf ⟨3981,2906,2044,2612,-7062⟩) (.leaf ⟨3995,2920,2197,2759,-7175⟩)) (.branch (.leaf ⟨4015,3007,2346,2870,-7370⟩) (.leaf ⟨4028,2998,2508,3058,-7478⟩) (.leaf ⟨4009,2924,2354,2924,-7282⟩) (.leaf ⟨4023,2909,2515,3107,-7381⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4052,3151,2661,3161,-7800⟩) (.leaf ⟨4064,3089,2828,3402,-7909⟩) (.leaf ⟨4047,3056,2667,3216,-7687⟩) (.leaf ⟨4059,2982,2833,3451,-7784⟩)) (.branch (.leaf ⟨4075,2967,2990,3667,-8004⟩) (.leaf ⟨4085,2766,3137,3957,-8081⟩) (.leaf ⟨4071,2844,2993,3708,-7867⟩) (.leaf ⟨4081,2623,3137,3988,-7933⟩)) (.branch (.leaf ⟨4042,2959,2673,3265,-7577⟩) (.leaf ⟨4055,2872,2838,3493,-7663⟩) (.leaf ⟨4037,2859,2679,3309,-7469⟩) (.leaf ⟨4050,2755,2842,3530,-7546⟩)) (.branch (.leaf ⟨4066,2714,2995,3742,-7735⟩) (.leaf ⟨4076,2471,3135,4013,-7790⟩) (.leaf ⟨4062,2575,2996,3771,-7607⟩) (.leaf ⟨4072,2309,3133,4032,-7652⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3975,2831,2054,2668,-6993⟩) (.leaf ⟨3989,2842,2205,2812,-7098⟩) (.leaf ⟨3969,2757,2063,2720,-6926⟩) (.leaf ⟨3984,2764,2213,2861,-7023⟩)) (.branch (.leaf ⟨4004,2841,2361,2973,-7196⟩) (.leaf ⟨4018,2818,2521,3152,-7286⟩) (.leaf ⟨3999,2758,2368,3018,-7113⟩) (.leaf ⟨4013,2724,2527,3192,-7194⟩)) (.branch (.leaf ⟨3963,2682,2071,2768,-6860⟩) (.leaf ⟨3978,2686,2220,2906,-6949⟩) (.leaf ⟨3957,2608,2078,2813,-6795⟩) (.leaf ⟨3973,2607,2227,2947,-6878⟩)) (.branch (.leaf ⟨3993,2672,2374,3059,-7031⟩) (.leaf ⟨4008,2626,2533,3227,-7104⟩) (.leaf ⟨3988,2584,2380,3096,-6952⟩) (.leaf ⟨4003,2522,2540,3259,-7018⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4032,2755,2684,3348,-7365⟩) (.leaf ⟨4045,2631,2845,3562,-7432⟩) (.leaf ⟨4027,2645,2689,3382,-7264⟩) (.leaf ⟨4041,2498,2850,3589,-7322⟩)) (.branch (.leaf ⟨4057,2427,2998,3795,-7484⟩) (.leaf ⟨4067,2134,3131,4047,-7519⟩) (.leaf ⟨4052,2266,3000,3814,-7365⟩) (.leaf ⟨4062,1946,3130,4057,-7391⟩)) (.branch (.leaf ⟨4022,2527,2695,3412,-7167⟩) (.leaf ⟨4036,2353,2855,3612,-7216⟩) (.leaf ⟨4018,2400,2702,3437,-7072⟩) (.leaf ⟨4031,2196,2861,3631,-7115⟩)) (.leaf ⟨4131,1827,3071,3948,-7204⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3821,2356,1058,2241,-5983⟩) (.leaf ⟨3838,2390,1174,2280,-6083⟩) (.leaf ⟨3814,2300,1075,2290,-5966⟩) (.leaf ⟨3831,2332,1190,2329,-6061⟩)) (.branch (.leaf ⟨3855,2421,1293,2329,-6182⟩) (.leaf ⟨3871,2449,1416,2389,-6281⟩) (.leaf ⟨3848,2361,1308,2378,-6156⟩) (.leaf ⟨3864,2387,1429,2436,-6249⟩)) (.branch (.leaf ⟨3806,2244,1092,2336,-5948⟩) (.leaf ⟨3823,2274,1205,2375,-6039⟩) (.leaf ⟨3798,2188,1107,2381,-5931⟩) (.leaf ⟨3816,2217,1219,2420,-6017⟩)) (.branch (.leaf ⟨3840,2302,1321,2424,-6129⟩) (.leaf ⟨3857,2326,1441,2481,-6218⟩) (.leaf ⟨3833,2243,1334,2467,-6103⟩) (.leaf ⟨3850,2266,1452,2524,-6187⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20121 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3888,2474,1542,2458,-6378⟩) (.leaf ⟨3904,2496,1672,2539,-6472⟩) (.leaf ⟨3881,2411,1554,2505,-6340⟩) (.leaf ⟨3897,2431,1682,2584,-6429⟩)) (.branch (.leaf ⟨3920,2514,1806,2631,-6563⟩) (.leaf ⟨3935,2528,1943,2736,-6651⟩) (.leaf ⟨3913,2447,1814,2674,-6515⟩) (.leaf ⟨3929,2457,1951,2777,-6596⟩)) (.branch (.leaf ⟨3874,2348,1564,2548,-6304⟩) (.leaf ⟨3890,2366,1691,2626,-6387⟩) (.leaf ⟨3867,2285,1574,2590,-6268⟩) (.leaf ⟨3884,2301,1700,2666,-6347⟩)) (.branch (.leaf ⟨3907,2380,1822,2715,-6467⟩) (.leaf ⟨3923,2387,1958,2814,-6543⟩) (.leaf ⟨3900,2313,1829,2752,-6421⟩) (.leaf ⟨3917,2316,1964,2849,-6491⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20122 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3791,2134,1122,2423,-5914⟩) (.leaf ⟨3808,2161,1232,2462,-5996⟩) (.leaf ⟨3783,2080,1136,2464,-5897⟩) (.leaf ⟨3801,2105,1244,2501,-5975⟩)) (.branch (.leaf ⟨3826,2185,1345,2508,-6077⟩) (.leaf ⟨3843,2206,1462,2564,-6156⟩) (.leaf ⟨3819,2128,1356,2547,-6052⟩) (.leaf ⟨3836,2147,1472,2601,-6127⟩)) (.branch (.leaf ⟨3776,2027,1148,2502,-5880⟩) (.leaf ⟨3794,2050,1256,2539,-5955⟩) (.leaf ⟨3768,1975,1160,2539,-5864⟩) (.leaf ⟨3786,1996,1266,2575,-5935⟩)) (.branch (.leaf ⟨3811,2071,1366,2584,-6028⟩) (.leaf ⟨3829,2089,1480,2637,-6098⟩) (.leaf ⟨3804,2015,1376,2619,-6004⟩) (.leaf ⟨3822,2031,1489,2670,-6071⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20123 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3860,2224,1583,2628,-6233⟩) (.leaf ⟨3877,2238,1707,2702,-6307⟩) (.leaf ⟨3853,2163,1591,2664,-6199⟩) (.leaf ⟨3870,2174,1715,2736,-6269⟩)) (.branch (.leaf ⟨3894,2246,1836,2786,-6377⟩) (.leaf ⟨3911,2244,1971,2880,-6442⟩) (.leaf ⟨3888,2178,1843,2818,-6334⟩) (.leaf ⟨3905,2169,1979,2909,-6395⟩)) (.branch (.leaf ⟨3846,2102,1599,2698,-6167⟩) (.leaf ⟨3864,2111,1722,2768,-6232⟩) (.leaf ⟨3840,2042,1606,2730,-6136⟩) (.leaf ⟨3857,2046,1729,2797,-6197⟩)) (.branch (.leaf ⟨3881,2109,1851,2847,-6293⟩) (.leaf ⟨3898,2130,1969,2934,-6351⟩) (.leaf ⟨3875,2038,1859,2873,-6256⟩) (.leaf ⟨3892,2066,1971,2957,-6310⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20130 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3951,2534,2085,2854,-6733⟩) (.leaf ⟨3967,2526,2233,2984,-6808⟩) (.leaf ⟨3945,2459,2092,2891,-6672⟩) (.leaf ⟨3961,2443,2240,3018,-6741⟩)) (.branch (.leaf ⟨3983,2492,2387,3129,-6876⟩) (.leaf ⟨3998,2410,2548,3287,-6934⟩) (.leaf ⟨3977,2393,2395,3158,-6802⟩) (.leaf ⟨3993,2288,2557,3311,-6854⟩)) (.branch (.leaf ⟨3939,2383,2099,2925,-6613⟩) (.leaf ⟨3956,2356,2248,3048,-6676⟩) (.leaf ⟨3934,2304,2106,2956,-6556⟩) (.leaf ⟨3950,2262,2257,3075,-6614⟩)) (.branch (.leaf ⟨3972,2287,2405,3183,-6731⟩) (.leaf ⟨3988,2152,2570,3331,-6777⟩) (.leaf ⟨3967,2168,2418,3206,-6664⟩) (.leaf ⟨3982,1998,2587,3348,-6705⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20131 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4012,2260,2711,3459,-6982⟩) (.leaf ⟨4025,2022,2870,3645,-7017⟩) (.leaf ⟨4007,2104,2722,3477,-6895⟩) (.leaf ⟨4020,1829,2882,3656,-6924⟩)) (.branch (.leaf ⟨4036,1694,3015,3845,-7038⟩) (.leaf ⟨4043,1289,3134,4059,-7043⟩) (.leaf ⟨4029,1467,3026,3847,-6939⟩) (.leaf ⟨4036,1036,3142,4052,-6939⟩)) (.branch (.leaf ⟨4002,1930,2738,3491,-6813⟩) (.leaf ⟨4013,1616,2899,3662,-6837⟩) (.leaf ⟨3996,1734,2759,3501,-6736⟩) (.leaf ⟨4007,1379,2922,3665,-6755⟩)) (.branch (.leaf ⟨4022,1220,3041,3846,-6847⟩) (.leaf ⟨4028,765,3153,4040,-6843⟩) (.leaf ⟨4014,952,3063,3840,-6762⟩) (.leaf ⟨4019,479,3169,4025,-6755⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20132 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3928,2221,2115,2984,-6502⟩) (.leaf ⟨3945,2160,2269,3099,-6555⟩) (.leaf ⟨3922,2132,2126,3009,-6450⟩) (.leaf ⟨3939,2045,2286,3120,-6500⟩)) (.branch (.leaf ⟨3961,2035,2435,3225,-6600⟩) (.leaf ⟨3977,1822,2611,3361,-6637⟩) (.leaf ⟨3956,1881,2459,3240,-6541⟩) (.leaf ⟨3971,1620,2643,3371,-6575⟩)) (.branch (.leaf ⟨3916,2133,2100,3031,-6403⟩) (.leaf ⟨3934,1912,2309,3137,-6449⟩) (.leaf ⟨3911,1919,2161,3050,-6360⟩) (.leaf ⟨3928,1756,2341,3151,-6404⟩)) (.branch (.leaf ⟨3950,1701,2493,3252,-6488⟩) (.leaf ⟨3964,1389,2686,3377,-6520⟩) (.leaf ⟨3944,1493,2538,3261,-6442⟩) (.leaf ⟨3957,1127,2743,3380,-6474⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20133 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3989,1513,2787,3507,-6664⟩) (.leaf ⟨3999,1118,2953,3664,-6681⟩) (.leaf ⟨3982,1264,2826,3511,-6600⟩) (.leaf ⟨3991,834,2992,3660,-6615⟩)) (.leaf ⟨4069,271,3161,3919,-6622⟩) (.branch (.leaf ⟨3974,988,2875,3510,-6544⟩) (.leaf ⟨3982,527,3041,3652,-6560⟩) (.leaf ⟨3966,685,2936,3506,-6500⟩) (.leaf ⟨3972,204,3099,3640,-6519⟩)) (.branch (.leaf ⟨3986,42,3168,3801,-6568⟩) (.leaf ⟨4006,-440,3243,3963,-6547⟩) (.leaf ⟨3987,-282,3214,3785,-6517⟩) (.leaf ⟨4007,-748,3272,3940,-6493⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20300 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3761,1923,1172,2574,-5848⟩) (.leaf ⟨3779,1943,1276,2609,-5915⟩) (.leaf ⟨3754,1872,1182,2607,-5833⟩) (.leaf ⟨3772,1890,1285,2641,-5897⟩)) (.branch (.leaf ⟨3797,1960,1384,2652,-5981⟩) (.leaf ⟨3815,1973,1497,2701,-6045⟩) (.leaf ⟨3790,1905,1393,2682,-5960⟩) (.leaf ⟨3808,1916,1504,2730,-6021⟩)) (.branch (.leaf ⟨3746,1821,1191,2638,-5819⟩) (.leaf ⟨3764,1838,1293,2671,-5880⟩) (.leaf ⟨3739,1771,1200,2668,-5806⟩) (.leaf ⟨3757,1786,1302,2699,-5866⟩)) (.branch (.leaf ⟨3783,1851,1400,2711,-5940⟩) (.leaf ⟨3801,1859,1511,2757,-5999⟩) (.leaf ⟨3775,1799,1404,2737,-5924⟩) (.leaf ⟨3794,1800,1520,2782,-5982⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20301 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3833,1982,1613,2759,-6106⟩) (.leaf ⟨3851,1981,1737,2824,-6165⟩) (.leaf ⟨3826,1920,1621,2785,-6080⟩) (.leaf ⟨3844,1912,1747,2848,-6137⟩)) (.branch (.leaf ⟨3868,2001,1848,2896,-6222⟩) (.leaf ⟨3887,1906,2020,2977,-6274⟩) (.leaf ⟨3862,1940,1849,2917,-6192⟩) (.leaf ⟨3881,1794,2046,2994,-6244⟩)) (.branch (.leaf ⟨3819,1858,1630,2810,-6057⟩) (.leaf ⟨3837,1877,1732,2869,-6114⟩) (.leaf ⟨3812,1816,1621,2832,-6040⟩) (.leaf ⟨3831,1757,1778,2889,-6097⟩)) (.branch (.leaf ⟨3856,1880,1850,2936,-6169⟩) (.leaf ⟨3875,1879,1971,3009,-6222⟩) (.leaf ⟨3850,1821,1850,2952,-6154⟩) (.leaf ⟨3869,1818,1969,3021,-6211⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20302 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3731,1722,1208,2695,-5796⟩) (.leaf ⟨3750,1734,1310,2726,-5855⟩) (.leaf ⟨3724,1673,1218,2722,-5788⟩) (.leaf ⟨3742,1686,1313,2750,-5849⟩)) (.branch (.leaf ⟨3768,1747,1409,2762,-5912⟩) (.leaf ⟨3787,1740,1530,2804,-5970⟩) (.leaf ⟨3761,1686,1425,2785,-5907⟩) (.leaf ⟨3780,1676,1543,2825,-5967⟩)) (.branch (.leaf ⟨3716,1626,1222,2747,-5781⟩) (.leaf ⟨3735,1637,1318,2774,-5849⟩) (.outside) (.leaf ⟨3728,1588,1322,2796,-5854⟩)) (.branch (.leaf ⟨3754,1627,1437,2806,-5912⟩) (.leaf ⟨3773,1650,1520,2844,-5975⟩) (.leaf ⟨3747,1595,1420,2826,-5930⟩) (.leaf ⟨3765,1598,1521,2862,-6002⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20303 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3805,1761,1623,2852,-6029⟩) (.leaf ⟨3824,1763,1735,2906,-6090⟩) (.leaf ⟨3798,1706,1625,2870,-6029⟩) (.leaf ⟨3818,1707,1735,2921,-6093⟩)) (.branch (.leaf ⟨3844,1762,1849,2966,-6150⟩) (.leaf ⟨3864,1758,1967,3032,-6210⟩) (.leaf ⟨3838,1704,1848,2978,-6160⟩) (.leaf ⟨3858,1699,1964,3041,-6226⟩)) (.branch (.leaf ⟨3792,1652,1625,2887,-6042⟩) (.leaf ⟨3811,1651,1734,2935,-6114⟩) (.leaf ⟨3785,1599,1625,2902,-6075⟩) (.leaf ⟨3805,1597,1732,2949,-6154⟩)) (.branch (.leaf ⟨3832,1648,1845,2989,-6186⟩) (.leaf ⟨3853,821,2410,3050,-6259⟩) (.leaf ⟨3826,1591,1842,3001,-6235⟩) (.leaf ⟨3845,543,2527,3058,-6324⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20310 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3905,1787,2191,3066,-6323⟩) (.leaf ⟨3923,1573,2386,3163,-6366⟩) (.leaf ⟨3900,1629,2233,3079,-6293⟩) (.leaf ⟨3917,1355,2447,3171,-6338⟩)) (.branch (.leaf ⟨3937,1251,2599,3267,-6405⟩) (.leaf ⟨3949,835,2814,3380,-6439⟩) (.leaf ⟨3930,975,2676,3270,-6380⟩) (.leaf ⟨3940,517,2898,3376,-6420⟩)) (.branch (.leaf ⟨3894,1439,2292,3090,-6273⟩) (.leaf ⟨3910,1103,2526,3177,-6322⟩) (.leaf ⟨3888,1215,2369,3098,-6265⟩) (.leaf ⟨3903,817,2624,3180,-6320⟩)) (.branch (.leaf ⟨3922,669,2769,3271,-6371⟩) (.leaf ⟨3929,183,2992,3370,-6424⟩) (.leaf ⟨3912,344,2874,3268,-6384⟩) (.leaf ⟨3926,-154,3089,3365,-6432⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20311 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3956,362,3008,3499,-6471⟩) (.leaf ⟨3967,-128,3162,3628,-6488⟩) (.leaf ⟨3946,26,3088,3489,-6460⟩) (.leaf ⟨3970,-459,3227,3616,-6457⟩)) (.branch (.leaf ⟨3989,-603,3260,3768,-6474⟩) (.leaf ⟨4006,-1046,3298,3915,-6451⟩) (.leaf ⟨3990,-912,3305,3750,-6443⟩) (.leaf ⟨4005,-1326,3320,3890,-6420⟩)) (.branch (.leaf ⟨3949,-310,3170,3482,-6442⟩) (.leaf ⟨3972,-777,3288,3604,-6436⟩) (.leaf ⟨3953,-634,3247,3476,-6430⟩) (.leaf ⟨3973,-1073,3340,3592,-6428⟩)) (.branch (.leaf ⟨3990,-1202,3342,3732,-6423⟩) (.leaf ⟨4002,-1584,3335,3864,-6405⟩) (.leaf ⟨3988,-1467,3370,3713,-6420⟩) (.leaf ⟨3998,-1818,3340,3839,-6407⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20312 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3882,956,2466,3104,-6271⟩) (.leaf ⟨3894,507,2735,3182,-6342⟩) (.leaf ⟨3874,669,2578,3109,-6301⟩) (.leaf ⟨3884,187,2850,3182,-6393⟩)) (.branch (.leaf ⟨3901,12,2982,3264,-6427⟩) (.leaf ⟨3931,-478,3178,3364,-6430⟩) (.leaf ⟨3907,-308,3081,3268,-6435⟩) (.leaf ⟨3934,-775,3252,3362,-6444⟩)) (.branch (.leaf ⟨3865,367,2697,3114,-6359⟩) (.leaf ⟨3880,-124,2957,3186,-6449⟩) (.leaf ⟨3854,68,2808,3119,-6457⟩) (.leaf ⟨3884,-410,3043,3194,-6486⟩)) (.branch (.leaf ⟨3911,-600,3162,3271,-6458⟩) (.leaf ⟨3933,-1034,3302,3361,-6484⟩) (.leaf ⟨3911,-853,3215,3275,-6510⟩) (.leaf ⟨3930,-1250,3324,3361,-6550⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20313 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3954,-932,3311,3469,-6436⟩) (.leaf ⟨3972,-1340,3378,3579,-6437⟩) (.leaf ⟨3954,-1196,3356,3462,-6457⟩) (.leaf ⟨3968,-1572,3398,3567,-6472⟩)) (.branch (.leaf ⟨3984,-1702,3384,3694,-6438⟩) (.leaf ⟨3993,-2025,3336,3815,-6427⟩) (.leaf ⟨3979,-1906,3384,3678,-6476⟩) (.leaf ⟨3986,-2205,3319,3793,-6474⟩)) (.branch (.leaf ⟨3950,-1421,3378,3456,-6510⟩) (.leaf ⟨3962,-1767,3398,3557,-6536⟩) (.leaf ⟨3944,-1605,3375,3453,-6594⟩) (.leaf ⟨3955,-1927,3377,3551,-6628⟩)) (.branch (.leaf ⟨3971,-2079,3367,3664,-6551⟩) (.leaf ⟨3977,-2359,3290,3776,-6554⟩) (.leaf ⟨3962,-2220,3333,3655,-6657⟩) (.leaf ⟨3968,-2487,3248,3764,-6660⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3720,1540,1326,2818,-5861⟩) (.outside) (.outside)) (.branch (.leaf ⟨3739,1545,1423,2846,-5963⟩) (.leaf ⟨3759,1547,1522,2879,-6048⟩) (.leaf ⟨3732,1497,1424,2867,-6004⟩) (.leaf ⟨3752,1497,1522,2898,-6122⟩)) (.outside) (.branch (.leaf ⟨3725,1449,1425,2889,-6042⟩) (.leaf ⟨3745,1448,1521,2920,-6219⟩) (.leaf ⟨3718,1401,1425,2912,-6066⟩) (.leaf ⟨3738,1399,1520,2947,-6324⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3779,1547,1625,2918,-6130⟩) (.leaf ⟨3799,1543,1730,2963,-6218⟩) (.leaf ⟨3772,1495,1623,2936,-6219⟩) (.leaf ⟨3793,1490,1727,2979,-6312⟩)) (.branch (.leaf ⟨3820,1536,1838,3013,-6308⟩) (.leaf ⟨3835,261,2640,3068,-6428⟩) (.leaf ⟨3814,1482,1834,3029,-6411⟩) (.leaf ⟨3824,-6,2735,3082,-6578⟩)) (.branch (.leaf ⟨3766,1444,1621,2957,-6340⟩) (.leaf ⟨3787,1438,1723,3000,-6443⟩) (.leaf ⟨3760,1394,1618,2985,-6498⟩) (.leaf ⟨3781,1386,1719,3027,-6615⟩)) (.branch (.leaf ⟨3804,190,2561,3048,-6573⟩) (.leaf ⟨3827,-244,2802,3104,-6669⟩) (.leaf ⟨3794,-43,2634,3076,-6781⟩) (.leaf ⟨3824,1361,1929,3130,-6823⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨3732,1351,1518,2977,-6404⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3753,1345,1615,3020,-6688⟩) (.leaf ⟨3772,139,2465,3065,-6851⟩) (.leaf ⟨3747,1296,1610,3064,-6862⟩) (.leaf ⟨3763,-61,2517,3116,-7128⟩)) (.branch (.leaf ⟨3796,-244,2677,3112,-6936⟩) (.leaf ⟨3818,1307,1921,3166,-7031⟩) (.leaf ⟨3790,1271,1809,3160,-7192⟩) (.leaf ⟨3812,1254,1912,3213,-7273⟩)) (.branch (.leaf ⟨3739,96,2362,3111,-6983⟩) (.leaf ⟨3762,1236,1702,3177,-7367⟩) (.outside) (.leaf ⟨3755,1188,1694,3249,-7601⟩)) (.branch (.leaf ⟨3784,1221,1801,3225,-7490⟩) (.leaf ⟨3804,-821,2766,3276,-7570⟩) (.leaf ⟨3777,1171,1792,3308,-7833⟩) (.leaf ⟨3793,-889,2705,3359,-7928⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20330 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3856,-210,2899,3131,-6519⟩) (.leaf ⟨3884,1497,2181,3203,-6556⟩) (.leaf ⟨3857,-452,2960,3146,-6600⟩) (.leaf ⟨3879,1438,2172,3216,-6674⟩)) (.branch (.leaf ⟨3906,1477,2301,3281,-6606⟩) (.leaf ⟨3923,-1422,3317,3365,-6662⟩) (.leaf ⟨3901,-1225,3228,3292,-6726⟩) (.leaf ⟨3914,-1554,3283,3374,-6818⟩)) (.branch (.leaf ⟨3852,1399,2048,3165,-6741⟩) (.leaf ⟨3874,1380,2162,3234,-6818⟩) (.leaf ⟨3846,1343,2038,3192,-6917⟩) (.leaf ⟨3867,-1138,3077,3260,-7005⟩)) (.branch (.leaf ⟨3891,-1348,3190,3309,-6914⟩) (.leaf ⟨3903,-1650,3225,3392,-7026⟩) (.leaf ⟨3880,-1436,3130,3337,-7148⟩) (.leaf ⟨3890,-1715,3149,3421,-7295⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20331 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3936,-1750,3347,3455,-6717⟩) (.leaf ⟨3945,-2052,3334,3551,-6770⟩) (.leaf ⟨3925,-1858,3296,3463,-6896⟩) (.leaf ⟨3933,-2144,3273,3559,-6964⟩)) (.branch (.leaf ⟨3952,-2331,3282,3653,-6802⟩) (.leaf ⟨3957,-2589,3192,3760,-6811⟩) (.leaf ⟨3940,-2414,3214,3661,-6998⟩) (.leaf ⟨3945,-2665,3122,3766,-7004⟩)) (.branch (.leaf ⟨3912,-1935,3225,3482,-7134⟩) (.leaf ⟨3920,-2207,3194,3578,-7209⟩) (.leaf ⟨3898,-1984,3139,3513,-7426⟩) (.leaf ⟨3905,-2246,3102,3611,-7520⟩)) (.branch (.leaf ⟨3926,-2469,3132,3680,-7255⟩) (.leaf ⟨3932,-2716,3039,3785,-7244⟩) (.leaf ⟨3911,-2500,3038,3713,-7567⟩) (.leaf ⟨3918,-2744,2946,3817,-7535⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20332 : BoxCovered ⟨⟨-2560,-2304⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3840,1288,2029,3227,-7123⟩) (.leaf ⟨3855,-1224,3018,3298,-7274⟩) (.leaf ⟨3830,-1018,2895,3276,-7398⟩) (.leaf ⟨3842,-1283,2944,3350,-7589⟩)) (.branch (.leaf ⟨3866,-1496,3053,3377,-7453⟩) (.leaf ⟨3875,-1757,3060,3464,-7627⟩) (.leaf ⟨3852,-1535,2965,3432,-7792⟩) (.leaf ⟨3860,-1780,2962,3522,-7992⟩)) (.branch (.leaf ⟨3818,-1080,2827,3341,-7726⟩) (.leaf ⟨3828,-1323,2860,3418,-7941⟩) (.leaf ⟨3804,-1124,2748,3425,-8094⟩) (.leaf ⟨3813,-1348,2770,3504,-8313⟩)) (.branch (.leaf ⟨3837,-1558,2870,3503,-8163⟩) (.leaf ⟨3844,-1790,2860,3596,-8386⟩) (.leaf ⟨3821,-1569,2772,3591,-8548⟩) (.leaf ⟨3828,-1790,2757,3685,-8775⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box20333 : BoxCovered ⟨⟨-2304,-2048⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3883,-2012,3042,3558,-7771⟩) (.leaf ⟨3889,-2263,3001,3658,-7885⟩) (.leaf ⟨3867,-2023,2938,3619,-8160⟩) (.leaf ⟨3873,-2265,2893,3721,-8282⟩)) (.branch (.leaf ⟨3896,-2511,2935,3762,-7918⟩) (.leaf ⟨3903,-2751,2844,3865,-7875⟩) (.leaf ⟨3879,-2506,2827,3827,-8329⟩) (.leaf ⟨3886,-2742,2736,3932,-8277⟩)) (.branch (.leaf ⟨3850,-2022,2832,3695,-8578⟩) (.leaf ⟨3856,-2255,2784,3799,-8708⟩) (.leaf ⟨3833,-2013,2725,3786,-8988⟩) (.leaf ⟨3838,-2237,2675,3892,-9142⟩)) (.branch (.leaf ⟨3862,-2489,2716,3907,-8759⟩) (.leaf ⟨3869,-2719,2627,4013,-8703⟩) (.leaf ⟨3844,-2463,2605,4001,-9202⟩) (.leaf ⟨3851,-2688,2516,4110,-9151⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3790,-1154,2665,3527,-8462⟩) (.leaf ⟨3798,-1364,2678,3605,-8671⟩) (.leaf ⟨3775,-1173,2579,3645,-8817⟩) (.leaf ⟨3783,-1372,2585,3719,-8995⟩)) (.branch (.leaf ⟨3805,-1573,2674,3693,-8909⟩) (.leaf ⟨3811,-1784,2655,3788,-9147⟩) (.leaf ⟨3789,-1571,2577,3806,-9225⟩) (.leaf ⟨3795,-1773,2554,3901,-9457⟩)) (.branch (.leaf ⟨3761,-1186,2493,3776,-9120⟩) (.leaf ⟨3768,-1375,2494,3843,-9269⟩) (.leaf ⟨3746,-1194,2407,3915,-9369⟩) (.leaf ⟨3752,-1374,2405,3975,-9491⟩)) (.branch (.leaf ⟨3773,-1566,2482,3928,-9484⟩) (.leaf ⟨3778,-1760,2456,4023,-9715⟩) (.leaf ⟨3758,-1560,2390,4055,-9674⟩) (.leaf ⟨3762,-1744,2361,4149,-9898⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3816,-1998,2619,3890,-9365⟩) (.leaf ⟨3821,-2214,2567,3996,-9529⟩) (.leaf ⟨3799,-1979,2516,4004,-9688⟩) (.leaf ⟨3803,-2187,2462,4111,-9876⟩)) (.branch (.leaf ⟨3827,-2432,2497,4106,-9607⟩) (.leaf ⟨3833,-2649,2408,4218,-9586⟩) (.leaf ⟨3809,-2397,2391,4222,-9978⟩) (.leaf ⟨3815,-2606,2302,4336,-9985⟩)) (.branch (.leaf ⟨3783,-1957,2416,4125,-9936⟩) (.leaf ⟨3786,-2157,2360,4233,-10145⟩) (.leaf ⟨3766,-1934,2319,4252,-10125⟩) (.leaf ⟨3769,-2127,2262,4361,-10342⟩)) (.branch (.leaf ⟨3791,-2359,2288,4346,-10284⟩) (.leaf ⟨3797,-2561,2199,4462,-10329⟩) (.leaf ⟨3773,-2320,2189,4476,-10515⟩) (.leaf ⟨3779,-2515,2100,4594,-10605⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3731,-1198,2324,4050,-9521⟩) (.leaf ⟨3737,-1371,2318,4109,-9649⟩) (.leaf ⟨3717,-1199,2243,4143,-9474⟩) (.leaf ⟨3722,-1365,2234,4243,-9756⟩)) (.branch (.leaf ⟨3742,-1547,2300,4185,-9812⟩) (.leaf ⟨3746,-1726,2269,4278,-10021⟩) (.leaf ⟨3727,-1535,2213,4313,-9895⟩) (.leaf ⟨3731,-1708,2181,4405,-10090⟩)) (.branch (.outside) (.leaf ⟨3708,-1359,2152,4363,-9778⟩) (.outside) (.outside)) (.branch (.leaf ⟨3712,-1522,2130,4439,-9940⟩) (.leaf ⟨3715,-1688,2095,4530,-10123⟩) (.leaf ⟨3697,-1507,2049,4560,-9947⟩) (.leaf ⟨3700,-1668,2013,4651,-10124⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box22113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3750,-1910,2225,4381,-10245⟩) (.leaf ⟨3752,-2094,2167,4492,-10472⟩) (.leaf ⟨3734,-1884,2135,4509,-10312⟩) (.leaf ⟨3736,-2062,2076,4624,-10541⟩)) (.branch (.leaf ⟨3756,-2281,2094,4609,-10667⟩) (.leaf ⟨3761,-2468,2005,4731,-10805⟩) (.leaf ⟨3738,-2241,2002,4745,-10759⟩) (.leaf ⟨3743,-2420,1914,4870,-10933⟩)) (.branch (.leaf ⟨3717,-1857,2049,4637,-10340⟩) (.leaf ⟨3719,-2029,1988,4754,-10568⟩) (.leaf ⟨3702,-1831,1965,4760,-10334⟩) (.leaf ⟨3703,-1995,1904,4881,-10561⟩)) (.branch (.leaf ⟨3720,-2200,1915,4879,-10798⟩) (.leaf ⟨3725,-2372,1826,5010,-10999⟩) (.leaf ⟨3703,-2160,1830,5011,-10794⟩) (.leaf ⟨3707,-2324,1743,5148,-11015⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3694,-2433,1561,5431,-11204⟩) (.leaf ⟨3700,-2586,1446,5579,-11344⟩) (.leaf ⟨3677,-2380,1486,5570,-11173⟩) (.leaf ⟨3682,-2526,1373,5727,-11352⟩)) (.branch (.leaf ⟨3702,-2470,1081,5714,-11345⟩) (.leaf ⟨3697,-2504,981,5821,-11168⟩) (.leaf ⟨3682,-2420,1063,5875,-11428⟩) (.leaf ⟨3678,-2455,965,5994,-11318⟩)) (.branch (.leaf ⟨3659,-2327,1414,5704,-11119⟩) (.leaf ⟨3665,-2466,1302,5870,-11320⟩) (.leaf ⟨3642,-2275,1344,5834,-11048⟩) (.leaf ⟨3646,-2281,1121,6010,-11265⟩)) (.branch (.leaf ⟨3662,-2370,1044,6032,-11454⟩) (.leaf ⟨3662,-2407,948,6155,-11385⟩) (.leaf ⟨3642,-2322,1024,6183,-11434⟩) (.leaf ⟨3647,-2360,930,6310,-11399⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.leaf ⟨3799,-2526,831,3294,-4955⟩) (.leaf ⟨3802,-2581,649,3285,-4753⟩) (.leaf ⟨3775,-2434,800,3202,-4958⟩) (.leaf ⟨3779,-2494,622,3180,-4766⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3624,-2223,1279,5960,-10967⟩) (.leaf ⟨3625,-2232,1099,6144,-11192⟩) (.leaf ⟨3607,-2173,1216,6082,-10878⟩) (.leaf ⟨3608,-2185,1076,6273,-11102⟩)) (.branch (.leaf ⟨3628,-2275,1004,6323,-11367⟩) (.leaf ⟨3633,-2314,911,6456,-11368⟩) (.leaf ⟨3614,-2228,983,6457,-11281⟩) (.leaf ⟨3620,-2268,892,6592,-11300⟩)) (.branch (.leaf ⟨3589,-2090,1145,6199,-10783⟩) (.leaf ⟨3594,-2139,1053,6395,-11001⟩) (.leaf ⟨3575,-2045,1120,6311,-10682⟩) (.leaf ⟨3581,-2093,1030,6511,-10892⟩)) (.branch (.leaf ⟨3600,-2183,962,6584,-11180⟩) (.leaf ⟨3607,-2224,873,6717,-11205⟩) (.leaf ⟨3587,-2138,941,6702,-11065⟩) (.leaf ⟨3594,-2180,853,6827,-11083⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.leaf ⟨3752,-2344,767,3114,-4966⟩) (.leaf ⟨3757,-2407,593,3082,-4785⟩) (.branch (.leaf ⟨3614,-2261,785,6673,-10834⟩) (.leaf ⟨3621,-2296,698,6297,-9885⟩) (.leaf ⟨3601,-2218,767,6755,-10707⟩) (.leaf ⟨3609,-2253,681,6305,-9720⟩)) (.branch (.leaf ⟨3630,-2328,613,5542,-8467⟩) (.leaf ⟨3639,-2359,529,4658,-7037⟩) (.leaf ⟨3617,-2286,597,5496,-8315⟩) (.leaf ⟨3626,-2720,173,4573,-6904⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23120 : BoxCovered ⟨⟨-1024,-768⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.leaf ⟨3907,-2826,-158,2745,-3455⟩) (.branch (.leaf ⟨3867,-3393,-2337,2606,-3217⟩) (.leaf ⟨3874,-3263,-2601,2475,-3079⟩) (.leaf ⟨3849,-3263,-2278,2538,-3279⟩) (.leaf ⟨3856,-3136,-2531,2408,-3147⟩)) (.branch (.leaf ⟨3814,-3319,-1725,2696,-3601⟩) (.leaf ⟨3823,-3239,-1974,2590,-3469⟩) (.leaf ⟨3797,-3197,-1690,2632,-3650⟩) (.leaf ⟨3806,-3118,-1929,2526,-3525⟩)) (.branch (.leaf ⟨3831,-3138,-2221,2473,-3340⟩) (.leaf ⟨3838,-3014,-2463,2345,-3214⟩) (.leaf ⟨3814,-3018,-2166,2411,-3401⟩) (.leaf ⟨3820,-2898,-2396,2284,-3280⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23121 : BoxCovered ⟨⟨-768,-512⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3880,-3109,-2858,2331,-2946⟩) (.leaf ⟨3885,-2932,-3104,2175,-2818⟩) (.leaf ⟨3862,-2986,-2776,2267,-3020⟩) (.leaf ⟨3866,-2814,-3011,2114,-2898⟩)) (.branch (.leaf ⟨3888,-2732,-3337,2008,-2697⟩) (.leaf ⟨3891,-2510,-3556,1830,-2584⟩) (.leaf ⟨3870,-2621,-3234,1951,-2782⟩) (.leaf ⟨3872,-2407,-3442,1777,-2675⟩)) (.branch (.leaf ⟨3844,-2869,-2697,2206,-3093⟩) (.leaf ⟨3848,-2702,-2921,2056,-2976⟩) (.leaf ⟨3826,-2757,-2620,2148,-3164⟩) (.leaf ⟨3830,-2596,-2834,2001,-3053⟩)) (.leaf ⟨3930,-2366,-3183,1787,-2856⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23122 : BoxCovered ⟨⟨-1024,-768⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3781,-3079,-1656,2570,-3700⟩) (.leaf ⟨3789,-3001,-1885,2465,-3579⟩) (.leaf ⟨3764,-2967,-1622,2511,-3749⟩) (.leaf ⟨3773,-2890,-1842,2407,-3634⟩)) (.branch (.leaf ⟨3797,-2904,-2111,2351,-3461⟩) (.leaf ⟨3803,-2786,-2332,2226,-3346⟩) (.leaf ⟨3780,-2794,-2058,2294,-3520⟩) (.leaf ⟨3786,-2680,-2269,2171,-3410⟩)) (.branch (.leaf ⟨3748,-2859,-1589,2454,-3798⟩) (.leaf ⟨3756,-2783,-1799,2351,-3688⟩) (.leaf ⟨3732,-2755,-1555,2399,-3847⟩) (.leaf ⟨3740,-2681,-1757,2297,-3741⟩)) (.branch (.leaf ⟨3763,-2690,-2006,2239,-3579⟩) (.leaf ⟨3769,-2578,-2208,2118,-3473⟩) (.leaf ⟨3747,-2589,-1956,2186,-3637⟩) (.leaf ⟨3752,-2481,-2149,2067,-3535⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23123 : BoxCovered ⟨⟨-768,-512⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3808,-2650,-2546,2092,-3234⟩) (.leaf ⟨3812,-2494,-2750,1948,-3128⟩) (.leaf ⟨3791,-2547,-2474,2039,-3303⟩) (.leaf ⟨3795,-2396,-2669,1897,-3202⟩)) (.leaf ⟨3894,-2181,-2988,1691,-3020⟩) (.branch (.leaf ⟨3774,-2449,-2404,1988,-3371⟩) (.leaf ⟨3778,-2303,-2590,1849,-3274⟩) (.leaf ⟨3757,-2356,-2336,1939,-3438⟩) (.leaf ⟨3761,-2214,-2514,1803,-3345⟩)) (.leaf ⟨3860,-2013,-2806,1604,-3177⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3568,-2049,1006,6620,-10776⟩) (.outside) (.leaf ⟨3557,-2006,983,6718,-10649⟩)) (.branch (.leaf ⟨3575,-2095,919,6807,-10933⟩) (.leaf ⟨3581,-2136,833,6919,-10936⟩) (.leaf ⟨3563,-2052,898,6897,-10785⟩) (.leaf ⟨3570,-2094,813,6974,-10745⟩)) (.outside) (.branch (.leaf ⟨3551,-2010,876,6962,-10616⟩) (.leaf ⟨3558,-2052,793,6993,-10524⟩) (.outside) (.leaf ⟨3547,-2012,772,6951,-10250⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3589,-2175,748,6794,-10521⟩) (.leaf ⟨3597,-2211,664,6269,-9505⟩) (.leaf ⟨3577,-2133,730,6790,-10288⟩) (.leaf ⟨3585,-2170,647,6182,-9239⟩)) (.branch (.leaf ⟨3606,-2574,299,5377,-8076⟩) (.leaf ⟨3611,-2638,142,4496,-6791⟩) (.leaf ⟨3592,-2499,265,5275,-7876⟩) (.leaf ⟨3596,-2559,114,4398,-6660⟩)) (.branch (.leaf ⟨3565,-2092,711,6730,-10005⟩) (.leaf ⟨3573,-2361,373,6040,-8928⟩) (.leaf ⟨3554,-2225,466,6590,-9654⟩) (.leaf ⟨3559,-2294,339,5884,-8628⟩)) (.branch (.leaf ⟨3577,-2426,234,5157,-7673⟩) (.leaf ⟨3582,-2483,87,4267,-6500⟩) (.leaf ⟨3563,-2356,204,4988,-7427⟩) (.leaf ⟨3567,-2409,62,4136,-6351⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3712,3840⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3541,-2164,431,6415,-9297⟩) (.leaf ⟨3546,-2230,307,5662,-8279⟩) (.outside) (.outside)) (.branch (.leaf ⟨3549,-2287,176,4794,-7171⟩) (.leaf ⟨3553,-2337,38,3980,-6186⟩) (.leaf ⟨3536,-2221,150,4566,-6896⟩) (.leaf ⟨3539,-2268,17,3820,-6028⟩)) (.outside) (.branch (.outside) (.leaf ⟨3526,-2200,-4,3648,-5870⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23210 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3617,-2692,-22,3768,-5794⟩) (.leaf ⟨3632,-2735,-194,3232,-5084⟩) (.leaf ⟨3604,-2610,-45,3658,-5692⟩) (.leaf ⟨3619,-2649,-211,3148,-5044⟩)) (.branch (.leaf ⟨3648,-2766,-372,2943,-4695⟩) (.leaf ⟨3662,-2784,-556,2789,-4478⟩) (.leaf ⟨3634,-2677,-384,2879,-4694⟩) (.leaf ⟨3648,-2693,-561,2733,-4496⟩)) (.branch (.leaf ⟨3591,-2530,-67,3543,-5592⟩) (.leaf ⟨3606,-2566,-228,3066,-5008⟩) (.leaf ⟨3577,-2452,-87,3434,-5507⟩) (.leaf ⟨3592,-2486,-242,2989,-4982⟩)) (.branch (.leaf ⟨3620,-2591,-394,2818,-4697⟩) (.leaf ⟨3634,-2605,-565,2680,-4516⟩) (.leaf ⟨3607,-2508,-403,2757,-4701⟩) (.leaf ⟨3620,-2519,-568,2628,-4538⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23211 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3675,-2789,-745,2690,-4332⟩) (.leaf ⟨3687,-2778,-937,2607,-4213⟩) (.leaf ⟨3660,-2695,-743,2637,-4361⟩) (.leaf ⟨3672,-2683,-928,2556,-4248⟩)) (.branch (.leaf ⟨3698,-2753,-1132,2526,-4105⟩) (.leaf ⟨3708,-2712,-1328,2440,-3999⟩) (.leaf ⟨3683,-2657,-1115,2475,-4144⟩) (.leaf ⟨3692,-2616,-1303,2389,-4043⟩)) (.branch (.leaf ⟨3646,-2605,-740,2587,-4390⟩) (.leaf ⟨3658,-2592,-918,2506,-4284⟩) (.leaf ⟨3632,-2518,-737,2538,-4420⟩) (.leaf ⟨3643,-2504,-908,2459,-4319⟩)) (.branch (.leaf ⟨3668,-2565,-1098,2426,-4184⟩) (.leaf ⟨3677,-2524,-1279,2340,-4087⟩) (.leaf ⟨3653,-2477,-1081,2379,-4224⟩) (.leaf ⟨3663,-2436,-1255,2294,-4131⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23212 : BoxCovered ⟨⟨-1536,-1280⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3565,-2377,-106,3308,-5410⟩) (.leaf ⟨3580,-2408,-256,2907,-4953⟩) (.leaf ⟨3553,-2305,-123,3187,-5326⟩) (.leaf ⟨3567,-2333,-268,2833,-4935⟩)) (.branch (.leaf ⟨3594,-2428,-411,2699,-4709⟩) (.leaf ⟨3606,-2437,-570,2579,-4561⟩) (.leaf ⟨3581,-2351,-418,2643,-4719⟩) (.leaf ⟨3593,-2358,-571,2531,-4585⟩)) (.branch (.leaf ⟨3541,-2235,-139,3073,-5255⟩) (.leaf ⟨3555,-2261,-279,2760,-4920⟩) (.leaf ⟨3529,-2167,-153,2968,-5198⟩) (.leaf ⟨3543,-2191,-289,2692,-4912⟩)) (.branch (.leaf ⟨3568,-2276,-424,2591,-4733⟩) (.leaf ⟨3580,-2282,-572,2486,-4611⟩) (.leaf ⟨3556,-2205,-429,2540,-4749⟩) (.leaf ⟨3568,-2208,-572,2442,-4638⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23213 : BoxCovered ⟨⟨-1280,-1024⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3619,-2435,-733,2491,-4451⟩) (.leaf ⟨3630,-2420,-898,2413,-4355⟩) (.leaf ⟨3605,-2354,-728,2447,-4483⟩) (.leaf ⟨3616,-2338,-887,2369,-4392⟩)) (.branch (.leaf ⟨3639,-2392,-1064,2333,-4264⟩) (.leaf ⟨3648,-2351,-1231,2248,-4175⟩) (.leaf ⟨3625,-2310,-1047,2290,-4304⟩) (.leaf ⟨3634,-2269,-1207,2205,-4219⟩)) (.branch (.leaf ⟨3592,-2277,-723,2403,-4515⟩) (.leaf ⟨3602,-2260,-876,2327,-4428⟩) (.leaf ⟨3578,-2202,-717,2362,-4548⟩) (.leaf ⟨3589,-2184,-865,2286,-4465⟩)) (.branch (.leaf ⟨3611,-2231,-1030,2247,-4345⟩) (.leaf ⟨3620,-2191,-1184,2163,-4262⟩) (.leaf ⟨3598,-2156,-1013,2207,-4385⟩) (.leaf ⟨3606,-2116,-1161,2123,-4305⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23300 : BoxCovered ⟨⟨-1024,-768⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3716,-2656,-1523,2347,-3896⟩) (.leaf ⟨3724,-2583,-1716,2246,-3794⟩) (.leaf ⟨3701,-2560,-1491,2297,-3944⟩) (.leaf ⟨3708,-2489,-1676,2196,-3846⟩)) (.branch (.leaf ⟨3730,-2493,-1906,2136,-3694⟩) (.leaf ⟨3736,-2388,-2092,2018,-3597⟩) (.leaf ⟨3715,-2401,-1858,2088,-3750⟩) (.leaf ⟨3720,-2299,-2036,1971,-3657⟩)) (.branch (.leaf ⟨3686,-2469,-1459,2248,-3992⟩) (.leaf ⟨3693,-2398,-1637,2149,-3898⟩) (.leaf ⟨3671,-2381,-1428,2202,-4040⟩) (.leaf ⟨3678,-2312,-1598,2103,-3950⟩)) (.branch (.leaf ⟨3699,-2313,-1811,2041,-3806⟩) (.leaf ⟨3704,-2213,-1981,1927,-3717⟩) (.leaf ⟨3684,-2229,-1766,1997,-3861⟩) (.leaf ⟨3689,-2132,-1928,1884,-3776⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23301 : BoxCovered ⟨⟨-768,-512⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3741,-2266,-2270,1892,-3503⟩) (.leaf ⟨3745,-2129,-2441,1758,-3414⟩) (.leaf ⟨3725,-2181,-2207,1847,-3568⟩) (.leaf ⟨3729,-2048,-2370,1716,-3483⟩)) (.leaf ⟨3827,-1859,-2637,1524,-3328⟩) (.branch (.leaf ⟨3709,-2099,-2145,1805,-3631⟩) (.leaf ⟨3713,-1971,-2301,1675,-3550⟩) (.leaf ⟨3694,-2021,-2085,1764,-3694⟩) (.leaf ⟨3698,-1896,-2235,1636,-3615⟩)) (.leaf ⟨3796,-1719,-2480,1451,-3472⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23302 : BoxCovered ⟨⟨-1024,-768⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3656,-2297,-1397,2157,-4087⟩) (.leaf ⟨3663,-2229,-1561,2059,-4000⟩) (.leaf ⟨3641,-2216,-1367,2114,-4134⟩) (.leaf ⟨3648,-2150,-1524,2017,-4051⟩)) (.branch (.leaf ⟨3669,-2148,-1721,1954,-3916⟩) (.leaf ⟨3674,-2053,-1877,1843,-3834⟩) (.leaf ⟨3654,-2070,-1678,1914,-3970⟩) (.leaf ⟨3659,-1978,-1827,1803,-3891⟩)) (.branch (.leaf ⟨3627,-2138,-1337,2073,-4181⟩) (.leaf ⟨3634,-2073,-1488,1977,-4101⟩) (.leaf ⟨3614,-2064,-1308,2034,-4227⟩) (.leaf ⟨3620,-2000,-1453,1938,-4150⟩)) (.branch (.leaf ⟨3640,-1996,-1636,1874,-4023⟩) (.leaf ⟨3645,-1907,-1779,1765,-3947⟩) (.leaf ⟨3626,-1925,-1594,1837,-4075⟩) (.leaf ⟨3631,-1838,-1732,1729,-4003⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23303 : BoxCovered ⟨⟨-768,-512⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3679,-1946,-2027,1724,-3755⟩) (.leaf ⟨3682,-1825,-2170,1599,-3680⟩) (.leaf ⟨3664,-1874,-1971,1687,-3815⟩) (.leaf ⟨3667,-1757,-2108,1564,-3744⟩)) (.branch (.leaf ⟨3685,-1693,-2305,1468,-3610⟩) (.leaf ⟨3686,-1549,-2430,1331,-3544⟩) (.leaf ⟨3670,-1629,-2237,1435,-3676⟩) (.leaf ⟨3671,-1490,-2356,1300,-3613⟩)) (.branch (.leaf ⟨3649,-1805,-1917,1650,-3875⟩) (.leaf ⟨3652,-1692,-2048,1529,-3806⟩) (.leaf ⟨3635,-1739,-1864,1616,-3933⟩) (.leaf ⟨3638,-1630,-1989,1497,-3867⟩)) (.branch (.leaf ⟨3655,-1568,-2171,1403,-3741⟩) (.leaf ⟨3656,-1434,-2285,1271,-3681⟩) (.leaf ⟨3640,-1510,-2107,1372,-3805⟩) (.leaf ⟨3641,-1380,-2217,1243,-3748⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23320 : BoxCovered ⟨⟨-1024,-768⟩,⟨3840,3968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3600,-1992,-1279,1996,-4273⟩) (.leaf ⟨3606,-1930,-1418,1901,-4199⟩) (.leaf ⟨3587,-1923,-1251,1959,-4319⟩) (.leaf ⟨3593,-1862,-1385,1865,-4248⟩)) (.branch (.leaf ⟨3612,-1856,-1554,1801,-4127⟩) (.leaf ⟨3617,-1772,-1686,1694,-4058⟩) (.leaf ⟨3598,-1791,-1515,1766,-4179⟩) (.leaf ⟨3603,-1708,-1642,1661,-4112⟩)) (.branch (.leaf ⟨3574,-1857,-1224,1924,-4364⟩) (.leaf ⟨3580,-1797,-1352,1831,-4296⟩) (.leaf ⟨3561,-1794,-1197,1890,-4409⟩) (.leaf ⟨3567,-1735,-1320,1798,-4344⟩)) (.branch (.leaf ⟨3585,-1728,-1477,1732,-4230⟩) (.leaf ⟨3589,-1648,-1599,1629,-4165⟩) (.leaf ⟨3572,-1667,-1440,1700,-4280⟩) (.leaf ⟨3576,-1589,-1557,1598,-4218⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23321 : BoxCovered ⟨⟨-768,-512⟩,⟨3840,3968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3621,-1676,-1813,1583,-3991⟩) (.leaf ⟨3623,-1570,-1933,1465,-3928⟩) (.leaf ⟨3606,-1616,-1763,1551,-4048⟩) (.leaf ⟨3609,-1513,-1878,1435,-3987⟩)) (.branch (.leaf ⟨3625,-1454,-2046,1343,-3868⟩) (.leaf ⟨3626,-1329,-2151,1216,-3813⟩) (.leaf ⟨3611,-1401,-1987,1315,-3930⟩) (.leaf ⟨3612,-1280,-2087,1190,-3878⟩)) (.branch (.leaf ⟨3593,-1558,-1715,1520,-4104⟩) (.leaf ⟨3595,-1458,-1825,1406,-4046⟩) (.leaf ⟨3579,-1502,-1668,1491,-4159⟩) (.leaf ⟨3581,-1406,-1774,1379,-4103⟩)) (.branch (.leaf ⟨3597,-1350,-1929,1288,-3991⟩) (.leaf ⟨3598,-1233,-2025,1165,-3941⟩) (.leaf ⟨3583,-1301,-1874,1262,-4051⟩) (.leaf ⟨3584,-1188,-1966,1142,-4002⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23322 : BoxCovered ⟨⟨-1024,-768⟩,⟨3968,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3548,-1733,-1170,1858,-4454⟩) (.leaf ⟨3554,-1675,-1289,1766,-4391⟩) (.outside) (.outside)) (.branch (.leaf ⟨3559,-1609,-1404,1670,-4330⟩) (.leaf ⟨3563,-1533,-1516,1568,-4270⟩) (.leaf ⟨3546,-1553,-1369,1640,-4379⟩) (.leaf ⟨3550,-1480,-1477,1540,-4322⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23323 : BoxCovered ⟨⟨-768,-512⟩,⟨3968,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3566,-1449,-1623,1463,-4214⟩) (.leaf ⟨3568,-1356,-1725,1352,-4160⟩) (.leaf ⟨3552,-1398,-1579,1435,-4267⟩) (.leaf ⟨3555,-1307,-1677,1327,-4216⟩)) (.branch (.leaf ⟨3569,-1254,-1820,1238,-4110⟩) (.leaf ⟨3570,-1145,-1908,1119,-4063⟩) (.leaf ⟨3556,-1209,-1768,1214,-4168⟩) (.leaf ⟨3556,-1103,-1853,1097,-4123⟩)) (.branch (.leaf ⟨3539,-1349,-1537,1409,-4320⟩) (.leaf ⟨3541,-1261,-1630,1302,-4271⟩) (.outside) (.outside)) (.branch (.leaf ⟨3542,-1166,-1718,1191,-4224⟩) (.leaf ⟨3543,-1064,-1799,1076,-4182⟩) (.outside) (.outside))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.leaf ⟨4163,0,0,4446,-8075⟩) (.leaf ⟨4156,1305,3368,5158,-8073⟩) (.leaf ⟨4155,1849,3285,4461,-7755⟩) (.leaf ⟨4142,888,3328,5115,-7711⟩)) (.branch (.leaf ⟨4136,188,3189,5958,-7936⟩) (.leaf ⟨4146,-1032,2709,6825,-7629⟩) (.leaf ⟨4131,-230,3124,5837,-7540⟩) (.leaf ⟨4145,-1403,2622,6604,-7218⟩)) (.branch (.leaf ⟨4141,1434,3267,4457,-7460⟩) (.leaf ⟨4126,431,3283,5052,-7384⟩) (.leaf ⟨4124,966,3250,4434,-7192⟩) (.leaf ⟨4110,-61,3237,4973,-7091⟩)) (.branch (.leaf ⟨4133,-672,3051,5701,-7188⟩) (.leaf ⟨4145,-1777,2522,6375,-6864⟩) (.leaf ⟨4134,-1124,2969,5553,-6880⟩) (.leaf ⟨4143,-2139,2413,6143,-6563⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2101 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4149,-2274,1903,7689,-7163⟩) (.leaf ⟨4141,-3400,876,8313,-6810⟩) (.leaf ⟨4146,-2553,1799,7336,-6789⟩) (.leaf ⟨4135,-3540,778,7831,-6549⟩)) (.branch (.leaf ⟨4124,-3949,237,8489,-7007⟩) (.leaf ⟨4111,-3926,173,0,0⟩) (.leaf ⟨4117,-3915,251,7981,-6808⟩) (.leaf ⟨4105,-3894,181,7981,-7286⟩)) (.branch (.leaf ⟨4141,-2816,1683,6994,-6483⟩) (.leaf ⟨4128,-3909,346,7403,-6321⟩) (.leaf ⟨4135,-3048,1560,6669,-6228⟩) (.leaf ⟨4118,-3865,365,7018,-6119⟩)) (.branch (.leaf ⟨4109,-3877,264,7546,-6598⟩) (.leaf ⟨4099,-3859,188,7566,-7042⟩) (.leaf ⟨4100,-3836,276,7168,-6371⟩) (.leaf ⟨4091,-3820,193,7204,-6764⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2102 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4104,446,3240,4396,-6951⟩) (.leaf ⟨4115,-576,3189,4883,-6831⟩) (.leaf ⟨4087,-117,3238,4344,-6740⟩) (.leaf ⟨4120,-1092,3141,4783,-6603⟩)) (.branch (.leaf ⟨4135,-1568,2882,5399,-6612⟩) (.leaf ⟨4139,-2470,2297,5913,-6309⟩) (.leaf ⟨4134,-1985,2790,5241,-6382⟩) (.leaf ⟨4133,-2759,2180,5690,-6096⟩)) (.branch (.leaf ⟨4098,-697,3243,4285,-6552⟩) (.leaf ⟨4123,-1584,3088,4679,-6406⟩) (.branch (.leaf ⟨4023,-901,3260,4133,-6511⟩) (.leaf ⟨4035,-1333,3218,4307,-6463⟩) (.leaf ⟨4021,-1184,3270,4100,-6458⟩) (.leaf ⟨4032,-1585,3209,4266,-6410⟩)) (.leaf ⟨4123,-2026,3029,4570,-6240⟩)) (.branch (.leaf ⟨4132,-2356,2694,5083,-6187⟩) (.leaf ⟨4124,-2996,2065,5475,-5921⟩) (.leaf ⟨4126,-2670,2594,4928,-6028⟩) (.leaf ⟨4113,-3183,1953,5270,-5779⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2103 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4127,-3238,1436,6364,-6014⟩) (.leaf ⟨4107,-3817,382,6674,-5929⟩) (.leaf ⟨4117,-3381,1319,6081,-5833⟩) (.leaf ⟨4094,-3765,397,6361,-5751⟩)) (.branch (.leaf ⟨4090,-3791,286,6831,-6128⟩) (.leaf ⟨4083,-3779,197,6881,-6439⟩) (.leaf ⟨4079,-3744,294,6524,-5869⟩) (.leaf ⟨4074,-3735,199,6581,-6073⟩)) (.branch (.leaf ⟨4104,-3741,530,5816,-5682⟩) (.leaf ⟨4080,-3710,411,6073,-5581⟩) (.leaf ⟨4088,-3676,548,5570,-5560⟩) (.leaf ⟨4065,-3651,421,5805,-5419⟩)) (.branch (.leaf ⟨4066,-3692,301,6235,-5607⟩) (.leaf ⟨4064,-3688,199,6294,-5674⟩) (.leaf ⟨4054,-3638,305,5960,-5327⟩) (.leaf ⟨4054,-3638,198,6009,-5245⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2110 : BoxCovered ⟨⟨-1024,-512⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4106,-3915,114,0,0⟩) (.leaf ⟨4106,-3914,60,0,0⟩) (.leaf ⟨4102,-3885,116,0,0⟩) (.leaf ⟨4103,-3887,57,0,0⟩)) (.leaf ⟨4151,-3919,-17,0,0⟩) (.branch (.leaf ⟨4097,-3852,117,0,0⟩) (.leaf ⟨4100,-3857,53,0,0⟩) (.leaf ⟨4091,-3817,117,7145,-7139⟩) (.leaf ⟨4095,-3825,47,0,0⟩)) (.branch (.leaf ⟨4108,-3872,-6,0,0⟩) (.leaf ⟨4121,-3895,-58,0,0⟩) (.leaf ⟨4106,-3843,-16,0,0⟩) (.leaf ⟨4121,-3863,-74,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2111 : BoxCovered ⟨⟨-512,0⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2112 : BoxCovered ⟨⟨-1024,-512⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4084,-3779,115,6824,-6739⟩) (.leaf ⟨4091,-3790,40,0,0⟩) (.leaf ⟨4077,-3739,111,6522,-6270⟩) (.leaf ⟨4085,-3753,31,6314,-6431⟩)) (.branch (.leaf ⟨4104,-3812,-28,0,0⟩) (.leaf ⟨4121,-3831,-93,0,0⟩) (.leaf ⟨4101,-3778,-43,0,0⟩) (.leaf ⟨4121,-3813,-108,0,0⟩)) (.branch (.leaf ⟨4069,-3695,106,6225,-5741⟩) (.leaf ⟨4080,-3713,20,5997,-5772⟩) (.leaf ⟨4060,-3649,98,5925,-5170⟩) (.leaf ⟨4073,-3671,7,5674,-5060⟩)) (.branch (.leaf ⟨4098,-3742,-59,5574,-5740⟩) (.leaf ⟨4120,-3781,-129,0,0⟩) (.leaf ⟨4094,-3704,-76,5224,-4891⟩) (.leaf ⟨4119,-3747,-152,4556,-4706⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2113 : BoxCovered ⟨⟨-512,0⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4141,-3660,-212,0,0⟩) (.leaf ⟨4157,-2927,-422,0,0⟩) (.leaf ⟨4143,-3510,-309,0,0⟩) (.leaf ⟨4159,-2678,-608,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩) (.branch (.leaf ⟨4144,-3312,-461,0,0⟩) (.leaf ⟨4159,-2424,-853,0,0⟩) (.leaf ⟨4144,-3082,-682,0,0⟩) (.leaf ⟨4159,-2174,-1167,0,0⟩)) (.leaf ⟨4163,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2120 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4019,-1452,3276,4068,-6416⟩) (.leaf ⟨4028,-1821,3196,4224,-6370⟩) (.leaf ⟨4015,-1700,3277,4034,-6389⟩) (.leaf ⟨4023,-2038,3179,4183,-6344⟩)) (.leaf ⟨4121,-2402,2960,4462,-6104⟩) (.branch (.leaf ⟨4011,-1927,3271,4001,-6375⟩) (.leaf ⟨4017,-2235,3157,4143,-6334⟩) (.leaf ⟨4005,-2131,3259,3969,-6382⟩) (.leaf ⟨4010,-2412,3130,4104,-6343⟩)) (.branch (.leaf ⟨4021,-2512,2997,4287,-6279⟩) (.leaf ⟨4023,-2762,2795,4433,-6211⟩) (.leaf ⟨4013,-2664,2959,4242,-6289⟩) (.leaf ⟨4015,-2889,2749,4380,-6218⟩))) (.branch (.leaf ⟨4117,-2927,2493,4777,-5901⟩) (.leaf ⟨4099,-3323,1849,5077,-5670⟩) (.leaf ⟨4104,-3131,2390,4633,-5810⟩) (.leaf ⟨4082,-3562,729,4897,-5592⟩)) (.branch (.branch (.leaf ⟨3998,-2313,3238,3940,-6409⟩) (.leaf ⟨4002,-2570,3097,4069,-6372⟩) (.leaf ⟨3990,-2472,3209,3913,-6460⟩) (.leaf ⟨3994,-2710,3059,4037,-6420⟩)) (.branch (.leaf ⟨4005,-2799,2917,4200,-6315⟩) (.leaf ⟨4005,-3002,2700,4332,-6249⟩) (.leaf ⟨3995,-2920,2871,4163,-6368⟩) (.leaf ⟨3996,-3103,2650,4289,-6290⟩)) (.branch (.leaf ⟨3981,-2610,3171,3892,-6539⟩) (.leaf ⟨3984,-2832,3014,4011,-6499⟩) (.leaf ⟨3971,-2726,3123,3877,-6649⟩) (.leaf ⟨3975,-2937,2962,3992,-6594⟩)) (.branch (.leaf ⟨3986,-3026,2821,4132,-6434⟩) (.leaf ⟨3986,-3192,2597,4253,-6352⟩) (.leaf ⟨3977,-3119,2767,4108,-6518⟩) (.leaf ⟨3977,-3272,2542,4223,-6423⟩))) (.branch (.leaf ⟨4091,-3291,2286,4499,-5746⟩) (.leaf ⟨4059,-3479,743,4731,-5559⟩) (.leaf ⟨4075,-3412,935,4376,-5717⟩) (.leaf ⟨4035,-3393,752,4583,-5555⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2121 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4070,-3608,563,5342,-5463⟩) (.leaf ⟨4049,-3589,439,5554,-5268⟩) (.leaf ⟨4051,-3536,575,5131,-5384⟩) (.leaf ⟨4032,-3524,440,5316,-5128⟩)) (.branch (.leaf ⟨4041,-3581,307,5691,-5053⟩) (.leaf ⟨4042,-3585,194,5723,-4826⟩) (.leaf ⟨4027,-3521,306,5426,-4797⟩) (.leaf ⟨4030,-3529,188,5431,-4426⟩)) (.branch (.leaf ⟨4030,-3461,583,4936,-5327⟩) (.leaf ⟨4013,-3456,441,5089,-5007⟩) (.leaf ⟨4009,-3384,587,4756,-5281⟩) (.leaf ⟨3996,-3386,440,4871,-4884⟩)) (.branch (.leaf ⟨4012,-3458,303,5164,-4568⟩) (.leaf ⟨4018,-3471,180,5138,-4073⟩) (.leaf ⟨3996,-3392,298,4907,-4374⟩) (.leaf ⟨4004,-3410,170,4849,-3802⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2122 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3961,-2821,3065,3871,-6786⟩) (.leaf ⟨3965,-3025,2902,3982,-6719⟩) (.leaf ⟨3950,-2894,2995,3874,-6960⟩) (.leaf ⟨3954,-3095,2835,3981,-6877⟩)) (.branch (.leaf ⟨3966,-3199,2707,4093,-6636⟩) (.leaf ⟨3966,-3342,2483,4202,-6525⟩) (.leaf ⟨3955,-3265,2642,4088,-6777⟩) (.leaf ⟨3955,-3402,2421,4190,-6645⟩)) (.branch (.leaf ⟨3937,-2944,2915,3890,-7187⟩) (.leaf ⟨3942,-3146,2758,3993,-7073⟩) (.leaf ⟨3924,-2972,2824,3920,-7448⟩) (.leaf ⟨3928,-3176,2673,4020,-7321⟩)) (.branch (.leaf ⟨3944,-3316,2571,4093,-6940⟩) (.leaf ⟨3944,-3451,2355,4188,-6783⟩) (.leaf ⟨3931,-3351,2492,4114,-7149⟩) (.leaf ⟨3932,-3489,2283,4199,-6949⟩))) (.branch (.leaf ⟨4047,-3314,944,4273,-5766⟩) (.leaf ⟨4010,-3306,757,4455,-5582⟩) (.leaf ⟨4017,-3214,946,4198,-5877⟩) (.leaf ⟨3983,-3216,757,4350,-5644⟩)) (.branch (.branch (.leaf ⟨3909,-2979,2726,3967,-7769⟩) (.leaf ⟨3914,-3187,2580,4062,-7602⟩) (.leaf ⟨3893,-2969,2622,4031,-8137⟩) (.leaf ⟨3899,-3179,2481,4122,-7926⟩)) (.branch (.leaf ⟨3917,-3367,2406,4150,-7396⟩) (.leaf ⟨3919,-3511,2205,4225,-7147⟩) (.leaf ⟨3903,-3364,2314,4201,-7670⟩) (.leaf ⟨3905,-3517,2121,4266,-7379⟩)) (.branch (.leaf ⟨3876,-2943,2514,4113,-8547⟩) (.leaf ⟨3882,-3154,2378,4202,-8308⟩) (.leaf ⟨3858,-2907,2406,4212,-8989⟩) (.leaf ⟨3865,-3117,2273,4299,-8713⟩)) (.branch (.leaf ⟨3887,-3345,2217,4274,-7998⟩) (.leaf ⟨3889,-3024,1094,4329,-7663⟩) (.leaf ⟨3870,-3309,2118,4366,-8366⟩) (.leaf ⟨3870,-2970,1089,4419,-8017⟩))) (.branch (.leaf ⟨3987,-3114,944,4157,-6045⟩) (.leaf ⟨3956,-3126,752,4269,-5730⟩) (.leaf ⟨3956,-3013,935,3833,-5059⟩) (.leaf ⟨3928,-3034,744,4214,-5843⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2123 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3986,-3304,588,4593,-5255⟩) (.leaf ⟨3978,-3317,439,4662,-4777⟩) (.leaf ⟨3962,-3223,585,4443,-5243⟩) (.leaf ⟨3959,-3235,427,4461,-4687⟩)) (.branch (.leaf ⟨3980,-3324,290,4656,-4215⟩) (.leaf ⟨3990,-3347,157,4568,-3608⟩) (.leaf ⟨3964,-3255,280,4414,-4092⟩) (.leaf ⟨3976,-3285,139,4301,-3491⟩)) (.branch (.leaf ⟨3939,-3140,578,4305,-5229⟩) (.leaf ⟨3940,-3159,417,4267,-4609⟩) (.leaf ⟨3918,-3056,568,4172,-5203⟩) (.leaf ⟨3920,-3081,405,4081,-4546⟩)) (.branch (.leaf ⟨3947,-3183,267,4184,-4009⟩) (.leaf ⟨3961,-3214,126,4052,-3439⟩) (.leaf ⟨3929,-3110,253,3968,-3960⟩) (.leaf ⟨3946,-3144,108,3822,-3436⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2130 : BoxCovered ⟨⟨-1024,-512⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4051,-3600,89,5617,-4579⟩) (.leaf ⟨4066,-3626,-7,5345,-4318⟩) (.leaf ⟨4041,-3548,78,5304,-4022⟩) (.leaf ⟨4059,-3578,-24,5017,-3607⟩)) (.branch (.leaf ⟨4090,-3662,-96,4878,-4015⟩) (.leaf ⟨4118,-3710,-177,4204,-3734⟩) (.leaf ⟨4086,-3619,-118,4551,-3185⟩) (.leaf ⟨4116,-3670,-204,3899,-2838⟩)) (.branch (.leaf ⟨4030,-3494,65,4990,-3551⟩) (.leaf ⟨4052,-3528,-42,4698,-3007⟩) (.leaf ⟨4019,-3437,49,4682,-3201⟩) (.leaf ⟨4044,-3475,-63,4393,-2590⟩)) (.branch (.leaf ⟨4081,-3572,-142,4251,-2497⟩) (.leaf ⟨4114,-3627,-234,3642,-2084⟩) (.leaf ⟨4075,-3523,-168,3973,-2028⟩) (.leaf ⟨4112,-3582,-265,3417,-1557⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2131 : BoxCovered ⟨⟨-512,0⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4143,-2845,-983,3334,-3558⟩) (.leaf ⟨4158,-1938,-1552,0,0⟩) (.leaf ⟨4143,-2624,-1370,3068,-2639⟩) (.leaf ⟨4156,-1732,-2004,2083,-2679⟩)) (.branch (.leaf ⟨4163,-849,-1962,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4158,-660,-2446,0,0⟩) (.leaf ⟨4162,529,-2618,0,0⟩)) (.branch (.leaf ⟨4141,-2442,-1838,2873,-1868⟩) (.leaf ⟨4152,-1577,-2502,1953,-1926⟩) (.leaf ⟨4139,-2324,-2366,2720,-1292⟩) (.leaf ⟨4147,-1490,-3015,1880,-1317⟩)) (.branch (.leaf ⟨4152,-535,-2936,0,0⟩) (.leaf ⟨4156,619,-3075,0,0⟩) (.leaf ⟨4144,-484,-3410,0,0⟩) (.leaf ⟨4147,628,-3501,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2132 : BoxCovered ⟨⟨-1024,-512⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4008,-3380,25,4387,-2987⟩) (.leaf ⟨4035,-3419,-85,4103,-2376⟩) (.leaf ⟨3995,-3317,14,4111,-2901⟩) (.leaf ⟨4027,-3361,-109,3833,-2328⟩)) (.branch (.leaf ⟨4070,-3471,-195,3711,-1806⟩) (.leaf ⟨4109,-3533,-299,3203,-1318⟩) (.leaf ⟨4064,-3416,-225,3462,-1799⟩) (.leaf ⟨4106,-3482,-334,2992,-1330⟩)) (.branch (.leaf ⟨3983,-3253,-7,3857,-2900⟩) (.leaf ⟨4018,-3300,-134,3586,-2388⟩) (.leaf ⟨3971,-3186,-29,3625,-2955⟩) (.leaf ⟨4008,-3237,-161,3361,-2501⟩)) (.branch (.leaf ⟨4057,-3358,-256,3231,-1913⟩) (.leaf ⟨4102,-3427,-371,2789,-1485⟩) (.leaf ⟨4050,-3297,-288,3020,-2077⟩) (.branch (.leaf ⟨4042,-3365,-371,2760,-1740⟩) (.leaf ⟨4051,-3046,-3842,2529,-1557⟩) (.leaf ⟨4037,-3391,-3696,2668,-1839⟩) (.leaf ⟨4042,-3120,-4028,2443,-1664⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2133 : BoxCovered ⟨⟨-512,0⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4136,-2284,-2919,2577,-989⟩) (.leaf ⟨4139,-1477,-3518,1825,-922⟩) (.leaf ⟨4130,-2329,-3462,2423,-970⟩) (.leaf ⟨4132,-1539,-3997,1753,-786⟩)) (.branch (.leaf ⟨4135,-508,-3858,947,-1136⟩) (.leaf ⟨4134,564,-3900,0,0⟩) (.leaf ⟨4124,-599,-4280,977,-855⟩) (.leaf ⟨4118,435,-4278,0,0⟩)) (.branch (.branch (.leaf ⟨4072,-2582,-3692,2443,-1190⟩) (.leaf ⟨4077,-2232,-3989,2153,-1044⟩) (.leaf ⟨4064,-2657,-3936,2359,-1283⟩) (.leaf ⟨4069,-2306,-4217,2081,-1134⟩)) (.leaf ⟨4122,-1665,-4440,1658,-888⟩) (.branch (.leaf ⟨4056,-2736,-4152,2278,-1390⟩) (.leaf ⟨4060,-2384,-4420,2010,-1243⟩) (.leaf ⟨4046,-2807,-4325,2200,-1504⟩) (.leaf ⟨4049,-2455,-4581,1941,-1361⟩)) (.leaf ⟨4110,-1824,-4810,1552,-1112⟩)) (.branch (.leaf ⟨4111,-747,-4677,973,-820⟩) (.leaf ⟨4099,255,-4643,0,0⟩) (.leaf ⟨4096,-928,-5020,936,-975⟩) (.leaf ⟨4076,43,-4977,256,-1026⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2210 : BoxCovered ⟨⟨-3072,-2560⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.branch (.outside) (.leaf ⟨3749,1140,1687,3313,-7692⟩) (.outside) (.outside)) (.branch (.leaf ⟨3767,-711,2581,3412,-8192⟩) (.leaf ⟨3780,-938,2633,3464,-8319⟩) (.leaf ⟨3756,-766,2517,3516,-8430⟩) (.leaf ⟨3767,-973,2557,3588,-8695⟩)) (.outside) (.branch (.leaf ⟨3743,-807,2447,3591,-8442⟩) (.leaf ⟨3753,-998,2477,3722,-8999⟩) (.outside) (.leaf ⟨3739,-1015,2398,3833,-9103⟩))) (.outside) (.outside)), by decide +kernel⟩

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
  ⟨(.branch (.branch (.outside) (.branch (.leaf ⟨3682,-1492,1971,4657,-9879⟩) (.leaf ⟨3685,-1647,1934,4767,-10100⟩) (.outside) (.leaf ⟨3670,-1625,1857,4874,-10049⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3686,-1803,1885,4880,-10307⟩) (.leaf ⟨3686,-1961,1824,5005,-10531⟩) (.leaf ⟨3671,-1776,1808,4995,-10264⟩) (.leaf ⟨3671,-1928,1746,5124,-10484⟩)) (.branch (.leaf ⟨3686,-2120,1750,5140,-10764⟩) (.leaf ⟨3690,-2277,1662,5283,-10994⟩) (.leaf ⟨3670,-2079,1672,5264,-10715⟩) (.leaf ⟨3672,-2231,1586,5414,-10949⟩)) (.branch (.leaf ⟨3656,-1748,1733,5104,-10206⟩) (.leaf ⟨3655,-1894,1672,5240,-10427⟩) (.leaf ⟨3641,-1720,1662,5208,-10139⟩) (.leaf ⟨3640,-1860,1600,5351,-10360⟩)) (.branch (.leaf ⟨3654,-2039,1598,5385,-10654⟩) (.leaf ⟨3655,-2184,1512,5541,-10888⟩) (.leaf ⟨3638,-2000,1527,5502,-10584⟩) (.leaf ⟨3637,-2138,1442,5664,-10816⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨3625,-1826,1531,5459,-10287⟩) (.outside) (.outside)) (.branch (.leaf ⟨3623,-1960,1459,5616,-10508⟩) (.leaf ⟨3620,-2093,1374,5783,-10736⟩) (.leaf ⟨3608,-1921,1393,5725,-10428⟩) (.leaf ⟨3604,-2048,1310,5898,-10651⟩)) (.outside) (.branch (.outside) (.leaf ⟨3589,-2004,1248,6010,-10561⟩) (.outside) (.outside)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2300 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3840,-2863,2299,4324,-9431⟩) (.leaf ⟨3847,-3069,2169,4413,-9146⟩) (.leaf ⟨3822,-2814,2194,4445,-9854⟩) (.leaf ⟨3828,-3015,2067,4541,-9593⟩)) (.branch (.leaf ⟨3852,-3262,2018,4478,-8771⟩) (.leaf ⟨3851,-2916,1081,4528,-8397⟩) (.leaf ⟨3834,-3206,1919,4605,-9184⟩) (.leaf ⟨3832,-2862,1073,4655,-8792⟩)) (.branch (.leaf ⟨3803,-2761,2092,4577,-10253⟩) (.leaf ⟨3810,-2957,1967,4677,-10003⟩) (.leaf ⟨3785,-2707,1994,4713,-10580⟩) (.leaf ⟨3791,-2896,1871,4822,-10392⟩)) (.branch (.leaf ⟨3816,-3143,1823,4744,-9596⟩) (.leaf ⟨3812,-2809,1063,4801,-9214⟩) (.leaf ⟨3797,-3077,1729,4897,-10008⟩) (.leaf ⟨3793,-2757,1052,4955,-9615⟩))) (.branch (.leaf ⟨3923,-2913,922,3715,-5020⟩) (.leaf ⟨3899,-2943,732,4187,-5982⟩) (.leaf ⟨3890,-2814,905,3602,-4991⟩) (.leaf ⟨3873,-2851,716,4170,-6095⟩)) (.branch (.branch (.leaf ⟨3767,-2655,1901,4854,-10839⟩) (.leaf ⟨3773,-2834,1778,4969,-10713⟩) (.leaf ⟨3748,-2597,1810,4999,-11032⟩) (.leaf ⟨3754,-2771,1689,5122,-10980⟩)) (.branch (.leaf ⟨3779,-3009,1639,5054,-10372⟩) (.leaf ⟨3774,-2705,1040,5119,-10000⟩) (.leaf ⟨3760,-2939,1553,5217,-10707⟩) (.leaf ⟨3755,-2654,1026,5290,-10357⟩)) (.branch (.leaf ⟨3730,-2542,1723,5145,-11146⟩) (.leaf ⟨3736,-2710,1605,5275,-11167⟩) (.leaf ⟨3712,-2487,1640,5289,-11199⟩) (.leaf ⟨3718,-2648,1524,5428,-11286⟩)) (.branch (.leaf ⟨3742,-2870,1471,5381,-10972⟩) (.leaf ⟨3735,-2603,1012,5469,-10691⟩) (.leaf ⟨3723,-2521,1098,5546,-11185⟩) (.leaf ⟨3716,-2553,997,5645,-10958⟩))) (.branch (.leaf ⟨3857,-2716,884,3494,-4971⟩) (.leaf ⟨3849,-2760,696,4154,-6170⟩) (.leaf ⟨3824,-2620,859,3392,-4960⟩) (.leaf ⟨3825,-2670,674,3396,-4745⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2301 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3896,-2971,555,4046,-5181⟩) (.leaf ⟨3900,-3001,391,3902,-4495⟩) (.leaf ⟨3874,-2886,539,3923,-5155⟩) (.leaf ⟨3880,-2921,374,3730,-4456⟩)) (.branch (.leaf ⟨3911,-3035,236,3765,-3939⟩) (.leaf ⟨3930,-3073,88,3612,-3467⟩) (.leaf ⟨3893,-2959,217,3577,-3940⟩) (.leaf ⟨3914,-3000,67,3420,-3519⟩)) (.branch (.leaf ⟨3852,-2801,521,3800,-5121⟩) (.leaf ⟨3860,-2841,355,3565,-4428⟩) (.leaf ⟨3830,-2716,500,3674,-5079⟩) (.leaf ⟨3840,-2759,334,3408,-4412⟩)) (.branch (.leaf ⟨3875,-2882,196,3403,-3959⟩) (.leaf ⟨3897,-2926,44,3245,-3585⟩) (.leaf ⟨3857,-2804,175,3242,-3992⟩) (.leaf ⟨3880,-2851,20,3085,-3660⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2302 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23020 box23021 box23022 box23023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2303 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3808,-2631,477,3542,-5029⟩) (.leaf ⟨3820,-2678,311,3259,-4408⟩) (.leaf ⟨3787,-2547,452,3401,-4970⟩) (.leaf ⟨3800,-2597,287,3120,-4415⟩)) (.branch (.leaf ⟨3838,-2725,151,3095,-4037⟩) (.leaf ⟨3863,-2774,-4,2937,-3738⟩) (.leaf ⟨3819,-2646,127,2959,-4090⟩) (.leaf ⟨3848,-2696,-30,2802,-3820⟩)) (.branch (.leaf ⟨3766,-2464,425,3256,-4913⟩) (.leaf ⟨3779,-2516,262,2990,-4435⟩) (.leaf ⟨3742,-2848,-73,2925,-4621⟩) (.leaf ⟨3760,-2436,236,2869,-4463⟩)) (.branch (.leaf ⟨3800,-2567,102,2835,-4149⟩) (.leaf ⟨3832,-2618,-56,2678,-3903⟩) (.leaf ⟨3781,-2488,77,2720,-4211⟩) (.branch (.leaf ⟨3729,-2957,-1164,2635,-4026⟩) (.leaf ⟨3739,-2916,-1376,2548,-3911⟩) (.leaf ⟨3713,-2853,-1148,2579,-4065⟩) (.leaf ⟨3723,-2812,-1352,2493,-3955⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2310 : BoxCovered ⟨⟨-1024,-512⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3959,-3118,-53,3415,-3039⟩) (.leaf ⟨3998,-3171,-189,3157,-2634⟩) (.leaf ⟨3946,-3048,-78,3224,-3137⟩) (.leaf ⟨3988,-3103,-218,2971,-2773⟩)) (.branch (.leaf ⟨4043,-3233,-321,2829,-2254⟩) (.branch (.leaf ⟨4026,-3440,-3834,2579,-1940⟩) (.leaf ⟨4031,-3166,-4151,2360,-1774⟩) (.leaf ⟨4014,-3443,-3900,2495,-2042⟩) (.leaf ⟨4018,-3169,-4204,2282,-1883⟩)) (.leaf ⟨4035,-3167,-356,2655,-2429⟩) (.branch (.leaf ⟨3999,-3397,-3898,2415,-2141⟩) (.leaf ⟨4003,-3126,-4189,2208,-1990⟩) (.leaf ⟨3982,-3313,-3845,2339,-2239⟩) (.leaf ⟨3986,-3049,-4123,2137,-2095⟩))) (.branch (.leaf ⟨3933,-2976,-104,3050,-3242⟩) (.leaf ⟨3977,-3032,-248,2803,-2912⟩) (.leaf ⟨3920,-2902,-130,2891,-3348⟩) (.leaf ⟨3966,-2959,-279,2649,-3047⟩)) (.branch (.branch (.leaf ⟨3954,-3632,-3177,2618,-2635⟩) (.leaf ⟨3960,-3433,-3477,2449,-2481⟩) (.leaf ⟨3936,-3502,-3104,2541,-2715⟩) (.leaf ⟨3941,-3308,-3389,2376,-2568⟩)) (.branch (.leaf ⟨3964,-3205,-3760,2266,-2335⟩) (.leaf ⟨3968,-2948,-4025,2069,-2198⟩) (.leaf ⟨3946,-3097,-3672,2197,-2429⟩) (.leaf ⟨3949,-2849,-3925,2005,-2298⟩)) (.branch (.leaf ⟨3917,-3368,-3023,2468,-2793⟩) (.leaf ⟨3922,-3179,-3294,2306,-2653⟩) (.leaf ⟨3898,-3236,-2940,2398,-2870⟩) (.leaf ⟨3903,-3053,-3198,2239,-2736⟩)) (.branch (.leaf ⟨3926,-2965,-3551,2131,-2520⟩) (.leaf ⟨3929,-2726,-3792,1944,-2396⟩) (.leaf ⟨3907,-2848,-3445,2068,-2610⟩) (.leaf ⟨3910,-2617,-3674,1885,-2491⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2311 : BoxCovered ⟨⟨-512,0⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4035,-2852,-4437,2125,-1621⟩) (.leaf ⟨4037,-2503,-4685,1874,-1483⟩) (.leaf ⟨4021,-2859,-4479,2054,-1737⟩) (.leaf ⟨4023,-2516,-4720,1811,-1605⟩)) (.branch (.leaf ⟨4038,-2121,-4891,1610,-1364⟩) (.leaf ⟨4038,-1711,-5050,1332,-1265⟩) (.leaf ⟨4024,-2144,-4923,1555,-1490⟩) (.leaf ⟨4024,-1746,-5083,1287,-1394⟩)) (.branch (.leaf ⟨4006,-2824,-4454,1986,-1851⟩) (.leaf ⟨4007,-2492,-4688,1750,-1726⟩) (.leaf ⟨3988,-2755,-4377,1921,-1963⟩) (.leaf ⟨3990,-2435,-4604,1693,-1844⟩)) (.leaf ⟨4064,-1930,-4935,1352,-1629⟩)) (.branch (.leaf ⟨4077,-1082,-5218,882,-1218⟩) (.leaf ⟨4055,-159,-5208,275,-1186⟩) (.leaf ⟨4049,-1142,-5177,826,-1482⟩) (.leaf ⟨4029,-295,-5229,271,-1421⟩)) (.branch (.branch (.leaf ⟨3970,-2666,-4269,1859,-2072⟩) (.leaf ⟨3971,-2358,-4487,1638,-1958⟩) (.leaf ⟨3951,-2577,-4158,1801,-2178⟩) (.leaf ⟨3952,-2271,-4353,1585,-2070⟩)) (.leaf ⟨4029,-1824,-4690,1264,-1873⟩) (.leaf ⟨4000,-2280,-4052,1616,-2281⟩) (.leaf ⟨3990,-1689,-4395,1185,-2104⟩)) (.branch (.leaf ⟨4014,-1108,-4938,772,-1738⟩) (.leaf ⟨3996,-344,-5036,258,-1674⟩) (.leaf ⟨3976,-1033,-4624,723,-1982⟩) (.leaf ⟨3959,-340,-4736,243,-1920⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2312 : BoxCovered ⟨⟨-1024,-512⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23120 box23121 box23122 box23123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2313 : BoxCovered ⟨⟨-512,0⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3962,-2094,-3785,1520,-2482⟩) (.leaf ⟨3952,-1549,-4096,1113,-2321⟩) (.leaf ⟨3925,-1925,-3539,1433,-2672⟩) (.leaf ⟨3915,-1423,-3820,1048,-2527⟩)) (.branch (.leaf ⟨3938,-952,-4311,679,-2210⟩) (.leaf ⟨3921,-321,-4422,228,-2154⟩) (.leaf ⟨3901,-873,-4015,639,-2426⟩) (.leaf ⟨3884,-295,-4115,215,-2375⟩)) (.branch (.leaf ⟨3889,-1773,-3311,1354,-2853⟩) (.leaf ⟨3879,-1309,-3566,989,-2720⟩) (.leaf ⟨3854,-1634,-3100,1282,-3024⟩) (.leaf ⟨3844,-1205,-3332,935,-2904⟩)) (.branch (.leaf ⟨3864,-803,-3743,602,-2629⟩) (.leaf ⟨3848,-271,-3833,202,-2582⟩) (.leaf ⟨3830,-739,-3493,569,-2821⟩) (.leaf ⟨3813,-249,-3575,191,-2779⟩))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.branch (.outside) (.leaf ⟨3531,-2123,-298,2630,-4911⟩) (.outside) (.outside)) (.branch (.leaf ⟨3543,-2135,-433,2493,-4768⟩) (.leaf ⟨3555,-2137,-571,2400,-4666⟩) (.outside) (.leaf ⟨3542,-2069,-569,2360,-4695⟩)) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3566,-2130,-711,2322,-4581⟩) (.leaf ⟨3575,-2112,-853,2247,-4502⟩) (.leaf ⟨3553,-2061,-704,2284,-4615⟩) (.leaf ⟨3563,-2042,-841,2209,-4539⟩)) (.branch (.leaf ⟨3584,-2083,-996,2168,-4425⟩) (.leaf ⟨3593,-2043,-1138,2085,-4348⟩) (.leaf ⟨3571,-2013,-978,2131,-4465⟩) (.leaf ⟨3580,-1973,-1115,2048,-4391⟩)) (.branch (.leaf ⟨3541,-1994,-697,2247,-4648⟩) (.leaf ⟨3550,-1975,-829,2173,-4576⟩) (.outside) (.outside)) (.branch (.leaf ⟨3559,-1946,-961,2095,-4504⟩) (.leaf ⟨3567,-1907,-1093,2012,-4434⟩) (.leaf ⟨3547,-1881,-944,2060,-4544⟩) (.leaf ⟨3554,-1842,-1071,1977,-4476⟩))) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2330 : BoxCovered ⟨⟨-1024,-512⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23300 box23301 box23302 box23303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2331 : BoxCovered ⟨⟨-512,0⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3821,-1507,-2905,1216,-3188⟩) (.leaf ⟨3810,-1111,-3116,886,-3078⟩) (.leaf ⟨3789,-1392,-2724,1157,-3344⟩) (.leaf ⟨3777,-1025,-2916,842,-3244⟩)) (.branch (.leaf ⟨3796,-681,-3262,539,-3003⟩) (.leaf ⟨3779,-229,-3336,181,-2964⟩) (.leaf ⟨3763,-628,-3049,511,-3175⟩) (.leaf ⟨3746,-211,-3117,172,-3140⟩)) (.branch (.leaf ⟨3757,-1287,-2556,1102,-3494⟩) (.leaf ⟨3746,-947,-2732,801,-3402⟩) (.leaf ⟨3727,-1191,-2400,1052,-3637⟩) (.leaf ⟨3715,-876,-2561,764,-3553⟩)) (.branch (.leaf ⟨3731,-579,-2853,486,-3339⟩) (.leaf ⟨3714,-195,-2914,163,-3307⟩) (.leaf ⟨3700,-536,-2671,463,-3495⟩) (.leaf ⟨3683,-180,-2727,155,-3466⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2332 : BoxCovered ⟨⟨-1024,-512⟩,⟨3840,4096⟩⟩ :=
  covered_branch box23320 box23321 box23322 box23323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2333 : BoxCovered ⟨⟨-512,0⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3697,-1103,-2255,1006,-3774⟩) (.leaf ⟨3685,-811,-2402,730,-3697⟩) (.leaf ⟨3668,-1023,-2121,964,-3906⟩) (.leaf ⟨3656,-751,-2255,699,-3835⟩)) (.branch (.leaf ⟨3670,-496,-2503,443,-3644⟩) (.leaf ⟨3653,-167,-2554,148,-3617⟩) (.leaf ⟨3641,-459,-2347,423,-3787⟩) (.leaf ⟨3624,-154,-2394,142,-3762⟩)) (.branch (.branch (.leaf ⟨3570,-1028,-1989,997,-4021⟩) (.leaf ⟨3569,-905,-2061,871,-3983⟩) (.leaf ⟨3556,-991,-1930,977,-4082⟩) (.leaf ⟨3556,-872,-1999,854,-4046⟩)) (.leaf ⟨3628,-697,-2118,670,-3968⟩) (.branch (.leaf ⟨3543,-955,-1873,958,-4143⟩) (.leaf ⟨3542,-840,-1939,837,-4108⟩) (.leaf ⟨3529,-921,-1818,940,-4202⟩) (.leaf ⟨3529,-810,-1881,821,-4169⟩)) (.leaf ⟨3600,-647,-1991,644,-4095⟩)) (.branch (.leaf ⟨3613,-425,-2203,406,-3924⟩) (.leaf ⟨3596,-143,-2246,136,-3901⟩) (.leaf ⟨3585,-395,-2069,390,-4055⟩) (.leaf ⟨3568,-133,-2108,130,-4034⟩))), by decide +kernel⟩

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
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨3724,1874,973,2524,-5709⟩) (.leaf ⟨3742,1900,1070,2545,-5779⟩) (.leaf ⟨3716,1827,985,2558,-5700⟩) (.leaf ⟨3735,1850,1082,2579,-5767⟩)) (.outside) (.branch (.leaf ⟨3709,1780,998,2591,-5691⟩) (.leaf ⟨3728,1802,1093,2611,-5755⟩) (.outside) (.leaf ⟨3720,1753,1103,2642,-5745⟩))) (.outside) (.branch (.outside) (.branch (.outside) (.leaf ⟨3712,1706,1112,2671,-5735⟩) (.outside) (.outside)) (.outside) (.outside))) (.outside) (.outside)), by decide +kernel⟩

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

end EHP.Certificates.SexticSmallThird.SmallFourth
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SexticSmallThird.SmallFourth.caps j := by unfold EHP.Certificates.SexticSmallThird.SmallFourth.caps; split <;> norm_num
  have inside : (⟨⟨-4096,0⟩,⟨2048,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SexticSmallThird.SmallFourth.box2
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SexticSmallThird.SmallFourth.caps, Finset.sum_range_succ] at h ⊢
  exact h

