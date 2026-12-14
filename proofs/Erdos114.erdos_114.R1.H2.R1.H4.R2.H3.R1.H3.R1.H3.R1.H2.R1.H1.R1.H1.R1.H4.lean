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
theorem box32230 : BoxCovered ⟨⟨512,768⟩,⟨3840,3968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3648,1329,-2151,-1251,-3832⟩) (.leaf ⟨3649,1454,-2046,-1447,-3926⟩) (.leaf ⟨3633,1280,-2087,-1219,-3892⟩) (.leaf ⟨3634,1404,-1983,-1401,-3974⟩)) (.branch (.leaf ⟨3649,1570,-1933,-1743,-4084⟩) (.leaf ⟨3647,1691,-1784,-2236,-4363⟩) (.leaf ⟨3634,1519,-1869,-1668,-4109⟩) (.leaf ⟨3633,1628,-1742,-2108,-4346⟩)) (.branch (.leaf ⟨3619,1233,-2025,-1189,-3951⟩) (.leaf ⟨3620,1350,-1929,-1359,-4024⟩) (.leaf ⟨3604,1189,-1965,-1161,-4010⟩) (.leaf ⟨3606,1301,-1874,-1322,-4076⟩)) (.branch (.leaf ⟨3620,1464,-1818,-1602,-4140⟩) (.leaf ⟨3619,1568,-1698,-1996,-4341⟩) (.leaf ⟨3606,1406,-1774,-1544,-4177⟩) (.leaf ⟨3605,1511,-1655,-1899,-4348⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32231 : BoxCovered ⟨⟨768,1024⟩,⟨3840,3968⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3627,2640,-103,-3046,-4826⟩) (.leaf ⟨3601,2580,32,-3956,-5350⟩) (.leaf ⟨3616,2571,-130,-2845,-4752⟩) (.leaf ⟨3589,2515,2,-3759,-5266⟩)) (.leaf ⟨3654,2450,204,-1931,-4260⟩) (.branch (.leaf ⟨3606,2505,-156,-2655,-4690⟩) (.leaf ⟨3579,2451,-27,-3548,-5178⟩) (.leaf ⟨3596,2439,-181,-2488,-4646⟩) (.leaf ⟨3569,2389,-54,-3347,-5098⟩)) (.branch (.leaf ⟨3558,2393,95,-4233,-5592⟩) (.leaf ⟨3540,2330,212,-4541,-5845⟩) (.leaf ⟨3547,2334,66,-4081,-5527⟩) (.leaf ⟨3529,2274,180,-4450,-5807⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32232 : BoxCovered ⟨⟨512,768⟩,⟨3968,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3591,1145,-1908,-1136,-4069⟩) (.leaf ⟨3592,1254,-1820,-1289,-4129⟩) (.leaf ⟨3576,1104,-1852,-1112,-4128⟩) (.leaf ⟨3578,1209,-1768,-1258,-4183⟩)) (.branch (.leaf ⟨3592,1359,-1720,-1494,-4218⟩) (.leaf ⟨3592,1449,-1623,-1817,-4365⟩) (.leaf ⟨3579,1307,-1677,-1451,-4262⟩) (.leaf ⟨3578,1404,-1571,-1752,-4391⟩)) (.branch (.leaf ⟨3563,1064,-1799,-1089,-4185⟩) (.leaf ⟨3564,1167,-1717,-1231,-4237⟩) (.outside) (.outside)) (.branch (.leaf ⟨3565,1261,-1630,-1415,-4309⟩) (.leaf ⟨3565,1349,-1537,-1699,-4424⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32233 : BoxCovered ⟨⟨768,1024⟩,⟨3968,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3586,2375,-204,-2350,-4621⟩) (.leaf ⟨3559,2328,-80,-3174,-5037⟩) (.leaf ⟨3575,2313,-225,-2245,-4615⟩) (.leaf ⟨3549,2269,-104,-3041,-4998⟩)) (.branch (.leaf ⟨3535,2276,38,-3950,-5474⟩) (.leaf ⟨3517,2219,149,-4372,-5777⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3020 : BoxCovered ⟨⟨0,512⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,-2701,-4492⟩)) (.branch (.leaf ⟨4163,0,0,-3805,-5733⟩) (.leaf ⟨4146,4641,-180,-4773,-6431⟩) (.leaf ⟨4163,0,0,-3840,-5198⟩) (.leaf ⟨4140,4692,-469,-4808,-5970⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,-2633,-3965⟩) (.leaf ⟨4154,1769,-3270,0,0⟩) (.leaf ⟨4157,2853,-2732,-2471,-3505⟩)) (.branch (.leaf ⟨4156,3894,-1653,-3759,-4762⟩) (.leaf ⟨4131,4650,-734,-4748,-5590⟩) (.leaf ⟨4146,3797,-1943,-3597,-4379⟩) (.leaf ⟨4121,4536,-987,-4615,-5261⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3021 : BoxCovered ⟨⟨512,1024⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4131,5199,750,-5550,-7086⟩) (.leaf ⟨4116,5487,1706,-6113,-7674⟩) (.leaf ⟨4117,5218,499,-5590,-6686⟩) (.leaf ⟨4103,5477,1478,-6172,-7302⟩)) (.branch (.leaf ⟨4096,5515,2621,-6449,-8178⟩) (.leaf ⟨4070,5302,3432,-6566,-8585⟩) (.leaf ⟨4083,5481,2397,-6526,-7826⟩) (.leaf ⟨4056,5248,3192,-6653,-8246⟩)) (.branch (.leaf ⟨4101,5155,265,-5553,-6355⟩) (.leaf ⟨4087,5399,1259,-6164,-6995⟩) (.leaf ⟨4083,5032,39,-5461,-6074⟩) (.leaf ⟨4070,5272,1047,-6111,-6732⟩)) (.branch (.leaf ⟨4067,5392,2177,-6545,-7529⟩) (.leaf ⟨4041,5148,2950,-6685,-7953⟩) (.leaf ⟨4051,5264,1961,-6525,-7273⟩) (.leaf ⟨4023,5016,2707,-6673,-7695⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3022 : BoxCovered ⟨⟨0,512⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4141,1663,-3626,0,0⟩) (.leaf ⟨4144,2713,-3052,-2242,-3086⟩) (.leaf ⟨4125,1497,-3973,0,0⟩) (.leaf ⟨4129,2517,-3373,-1967,-2678⟩)) (.branch (.leaf ⟨4134,3636,-2228,-3369,-4021⟩) (.leaf ⟨4109,4367,-1239,-4424,-4964⟩) (.leaf ⟨4120,3423,-2522,-3087,-3669⟩) (.leaf ⟨4096,4153,-1500,-4181,-4680⟩)) (.branch (.leaf ⟨4106,1283,-4318,-677,-1502⟩) (.leaf ⟨4112,2276,-3705,-1667,-2291⟩) (.leaf ⟨4085,1038,-4656,-500,-1325⟩) (.leaf ⟨4093,2003,-4048,-1376,-1969⟩)) (.branch (.leaf ⟨4105,3169,-2835,-1678,-783⟩) (.leaf ⟨4082,3903,-1782,-3891,-4395⟩) (.leaf ⟨4088,2884,-3173,-1558,-1084⟩) (.leaf ⟨4068,3623,-2094,-3555,-4095⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3023 : BoxCovered ⟨⟨512,1024⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4069,4863,-185,-5327,-5822⟩) (.leaf ⟨4051,5109,837,-6024,-6506⟩) (.leaf ⟨4057,4659,-415,-5152,-5590⟩) (.leaf ⟨4030,4919,626,-5909,-6309⟩)) (.branch (.leaf ⟨4032,5107,1746,-6473,-7050⟩) (.leaf ⟨4005,4863,2467,-6628,-7467⟩) (.leaf ⟨4013,4931,1534,-6399,-6853⟩) (.leaf ⟨3985,4697,2232,-6554,-7264⟩)) (.branch (.leaf ⟨4043,4426,-660,-4938,-5373⟩) (.leaf ⟨4008,4708,409,-5773,-6133⟩) (.leaf ⟨4030,4169,-928,-4685,-5157⟩) (.leaf ⟨3984,4481,181,-5618,-5974⟩)) (.branch (.leaf ⟨3992,4740,1324,-6304,-6680⟩) (.leaf ⟨3965,4524,2006,-6457,-7083⟩) (.leaf ⟨3970,4540,1113,-6194,-6526⟩) (.leaf ⟨3944,4347,1789,-6344,-6920⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3030 : BoxCovered ⟨⟨1024,1536⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4039,4872,4073,-6477,-8889⟩) (.leaf ⟨3999,4267,4490,-6202,-9099⟩) (.leaf ⟨4023,4798,3793,-6556,-8562⟩) (.leaf ⟨3982,4192,4167,-6262,-8785⟩)) (.branch (.leaf ⟨3952,3578,4702,-5796,-9221⟩) (.leaf ⟨3902,2887,4775,-5329,-9263⟩) (.leaf ⟨3935,3528,4364,-5843,-8924⟩) (.leaf ⟨3886,2875,4447,-5379,-8988⟩)) (.branch (.leaf ⟨4006,4690,3508,-6576,-8274⟩) (.leaf ⟨3964,4097,3849,-6262,-8506⟩) (.leaf ⟨3987,4560,3226,-6547,-8017⟩) (.leaf ⟨3945,3991,3545,-6217,-8254⟩)) (.branch (.leaf ⟨3918,3468,4042,-5838,-8659⟩) (.leaf ⟨3870,2853,4138,-5385,-8739⟩) (.leaf ⟨3901,3399,3739,-5800,-8418⟩) (.leaf ⟨3854,2822,3846,-5368,-8512⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3031 : BoxCovered ⟨⟨1536,2048⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.leaf ⟨4038,1945,4566,-4696,-9063⟩) (.leaf ⟨3924,870,4297,-3886,-8820⟩) (.branch (.leaf ⟨3821,2269,4156,-4945,-8754⟩) (.leaf ⟨3770,1725,4111,-4535,-8713⟩) (.leaf ⟨3806,2272,3882,-4953,-8544⟩) (.leaf ⟨3757,1757,3856,-4567,-8520⟩)) (.leaf ⟨3916,1026,3833,-4027,-8480⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3032 : BoxCovered ⟨⟨1024,1536⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3968,4419,2953,-6481,-7786⟩) (.leaf ⟨3926,3880,3258,-6144,-8027⟩) (.leaf ⟨3948,4272,2693,-6389,-7579⟩) (.leaf ⟨3908,3765,2989,-6055,-7821⟩)) (.branch (.leaf ⟨3883,3325,3455,-5743,-8198⟩) (.leaf ⟨3838,2784,3572,-5337,-8303⟩) (.leaf ⟨3865,3247,3189,-5676,-7996⟩) (.leaf ⟨3822,2740,3315,-5299,-8110⟩)) (.branch (.leaf ⟨3928,4123,2448,-6279,-7392⟩) (.leaf ⟨3888,3649,2738,-5957,-7633⟩) (.leaf ⟨3908,3973,2219,-6159,-7223⟩) (.leaf ⟨3869,3533,2504,-5855,-7461⟩)) (.branch (.leaf ⟨3847,3166,2940,-5604,-7811⟩) (.leaf ⟨3805,2690,3074,-5255,-7931⟩) (.leaf ⟨3829,3082,2707,-5530,-7641⟩) (.leaf ⟨3788,2637,2847,-5207,-7765⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3033 : BoxCovered ⟨⟨1536,2048⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3791,2266,3623,-4949,-8348⟩) (.leaf ⟨3743,1778,3615,-4588,-8341⟩) (.leaf ⟨3776,2252,3378,-4938,-8166⟩) (.leaf ⟨3730,1792,3386,-4600,-8173⟩)) (.branch (.leaf ⟨3694,1326,3556,-4257,-8289⟩) (.leaf ⟨3642,911,3455,-3960,-8199⟩) (.leaf ⟨3682,1362,3344,-4289,-8136⟩) (.leaf ⟨3632,966,3262,-4009,-8063⟩)) (.branch (.leaf ⟨3761,2232,3148,-4920,-7997⟩) (.leaf ⟨3716,1797,3168,-4605,-8016⟩) (.leaf ⟨3746,2206,2930,-4897,-7840⟩) (.leaf ⟨3702,1795,2963,-4603,-7869⟩)) (.branch (.leaf ⟨3670,1389,3143,-4314,-7993⟩) (.leaf ⟨3622,1012,3077,-4050,-7935⟩) (.leaf ⟨3657,1409,2951,-4331,-7858⟩) (.leaf ⟨3611,1049,2901,-4083,-7813⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3200 : BoxCovered ⟨⟨0,512⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4060,790,-4934,-382,-1335⟩) (.leaf ⟨4071,1720,-4373,-1131,-1778⟩) (.leaf ⟨4031,582,-5053,-312,-1482⟩) (.leaf ⟨4046,1454,-4604,-951,-1749⟩)) (.branch (.leaf ⟨4070,2580,-3527,-2055,-2625⟩) (.leaf ⟨4053,3322,-2441,-3181,-3779⟩) (.leaf ⟨4050,2278,-3852,-1738,-2384⟩) (.leaf ⟨4037,3010,-2808,-2787,-3458⟩)) (.branch (.leaf ⟨3997,446,-4956,-272,-1696⟩) (.leaf ⟨4015,1237,-4652,-830,-1851⟩) (.leaf ⟨3960,370,-4709,-248,-1927⟩) (.leaf ⟨3980,1079,-4516,-748,-2025⟩)) (.branch (.leaf ⟨4025,2002,-4064,-1487,-2278⟩) (.leaf ⟨4019,2704,-3148,-2405,-3170⟩) (.leaf ⟨3995,1770,-4101,-1303,-2301⟩) (.leaf ⟨3997,2422,-3382,-2069,-2967⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3201 : BoxCovered ⟨⟨512,1024⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4017,3891,-1230,-4390,-4933⟩) (.leaf ⟨3962,4238,-66,-5441,-5825⟩) (.leaf ⟨4004,3598,-1572,-4050,-4690⟩) (.leaf ⟨3950,3983,-341,-5228,-5673⟩)) (.branch (.leaf ⟨3947,4332,899,-6071,-6388⟩) (.leaf ⟨3922,4169,1580,-6220,-6774⟩) (.leaf ⟨3923,4118,678,-5937,-6264⟩) (.leaf ⟨3900,3991,1379,-6090,-6643⟩)) (.branch (.leaf ⟨3991,3296,-1944,-3668,-4424⟩) (.leaf ⟨3939,3716,-654,-4980,-5517⟩) (.leaf ⟨3976,4527,-48,-2008,-2503⟩) (.leaf ⟨3929,3442,-1005,-4690,-5347⟩)) (.branch (.leaf ⟨3897,3898,441,-5795,-6152⟩) (.leaf ⟨3878,3814,1182,-5955,-6525⟩) (.leaf ⟨3870,3672,180,-5645,-6051⟩) (.leaf ⟨3855,3637,985,-5821,-6419⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3202 : BoxCovered ⟨⟨0,512⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3923,326,-4410,-230,-2156⟩) (.leaf ⟨3943,966,-4275,-689,-2227⟩) (.leaf ⟨3886,296,-4113,-215,-2375⟩) (.leaf ⟨3907,878,-4005,-643,-2431⟩)) (.branch (.leaf ⟨3960,1586,-3983,-1173,-2411⟩) (.leaf ⟨3969,2176,-3460,-1802,-2877⟩) (.leaf ⟨3925,1438,-3781,-1077,-2565⟩) (.leaf ⟨3937,1968,-3398,-1601,-2886⟩)) (.branch (.leaf ⟨3851,271,-3833,-202,-2583⟩) (.leaf ⟨3872,803,-3743,-604,-2631⟩) (.leaf ⟨3816,249,-3575,-191,-2779⟩) (.leaf ⟨3837,739,-3493,-570,-2822⟩)) (.branch (.leaf ⟨3889,1315,-3554,-1002,-2737⟩) (.leaf ⟨3903,1793,-3254,-1450,-2963⟩) (.leaf ⟨3856,1205,-3332,-941,-2911⟩) (.leaf ⟨3869,1643,-3078,-1336,-3080⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3203 : BoxCovered ⟨⟨512,1024⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3957,4293,-149,-1892,-2684⟩) (.leaf ⟨3911,4082,286,-4373,-5170⟩) (.leaf ⟨3936,2463,-2748,-1787,-2856⟩) (.leaf ⟨3886,3880,177,-4037,-4988⟩)) (.branch (.leaf ⟨3849,3441,-115,-5479,-5954⟩) (.leaf ⟨3830,3458,781,-5687,-6325⟩) (.leaf ⟨3843,3207,-444,-5275,-5851⟩) (.leaf ⟨3805,3278,559,-5554,-6240⟩)) (.branch (.leaf ⟨3908,2240,-2773,-1691,-3020⟩) (.leaf ⟨3862,3686,78,-3665,-4788⟩) (.leaf ⟨3877,2046,-2705,-1604,-3177⟩) (.leaf ⟨3838,3500,-10,-3275,-4583⟩)) (.branch (.leaf ⟨3827,3483,438,-5059,-5750⟩) (.leaf ⟨3778,3096,311,-5423,-6164⟩) (.leaf ⟨3804,3317,335,-2153,-3556⟩) (.leaf ⟨3750,2911,30,-5293,-6095⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3210 : BoxCovered ⟨⟨1024,1536⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3887,3825,2004,-6036,-7070⟩) (.leaf ⟨3849,3416,2285,-5753,-7304⟩) (.leaf ⟨3867,3679,1804,-5912,-6931⟩) (.leaf ⟨3830,3300,2082,-5651,-7161⟩)) (.branch (.leaf ⟨3811,2996,2490,-5454,-7484⟩) (.leaf ⟨3771,2580,2635,-5157,-7613⟩) (.leaf ⟨3792,2909,2287,-5377,-7341⟩) (.leaf ⟨3754,2520,2435,-5104,-7472⟩)) (.branch (.leaf ⟨3846,3536,1616,-5788,-6805⟩) (.leaf ⟨3810,3186,1894,-5549,-7031⟩) (.leaf ⟨3825,3394,1439,-5667,-6691⟩) (.leaf ⟨3790,3072,1718,-5450,-6912⟩)) (.branch (.leaf ⟨3774,2821,2098,-5299,-7209⟩) (.leaf ⟨3737,2458,2249,-5048,-7342⟩) (.leaf ⟨3755,2733,1922,-5221,-7089⟩) (.leaf ⟨3719,2394,2074,-4992,-7223⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3211 : BoxCovered ⟨⟨1536,2048⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3730,2175,2726,-4869,-7694⟩) (.leaf ⟨3688,1788,2769,-4596,-7732⟩) (.leaf ⟨3715,2140,2533,-4838,-7559⟩) (.leaf ⟨3673,1775,2585,-4585,-7605⟩)) (.branch (.leaf ⟨3645,1422,2769,-4343,-7732⟩) (.leaf ⟨3600,1080,2732,-4110,-7700⟩) (.leaf ⟨3631,1428,2596,-4348,-7615⟩) (.leaf ⟨3588,1103,2572,-4131,-7593⟩)) (.branch (.leaf ⟨3699,2102,2352,-4804,-7434⟩) (.leaf ⟨3659,1757,2412,-4569,-7487⟩) (.leaf ⟨3683,2060,2182,-4767,-7318⟩) (.leaf ⟨3645,1736,2248,-4550,-7377⟩)) (.branch (.leaf ⟨3618,1429,2433,-4349,-7505⟩) (.leaf ⟨3576,1121,2419,-4147,-7493⟩) (.leaf ⟨3605,1426,2278,-4346,-7403⟩) (.leaf ⟨3564,1133,2274,-4157,-7399⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3212 : BoxCovered ⟨⟨1024,1536⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3803,3255,1271,-5549,-6589⟩) (.leaf ⟨3770,2960,1554,-5351,-6804⟩) (.leaf ⟨3781,3118,1107,-5433,-6497⟩) (.leaf ⟨3750,2850,1401,-5255,-6707⟩)) (.branch (.leaf ⟨3736,2645,1757,-5144,-6979⟩) (.leaf ⟨3701,2328,1911,-4934,-7114⟩) (.leaf ⟨3717,2558,1604,-5067,-6879⟩) (.leaf ⟨3683,2262,1758,-4876,-7014⟩)) (.branch (.leaf ⟨3759,2982,943,-5320,-6414⟩) (.leaf ⟨3729,2741,1257,-5161,-6619⟩) (.leaf ⟨3736,2847,770,-5211,-6340⟩) (.leaf ⟨3708,2635,1121,-5068,-6540⟩)) (.branch (.leaf ⟨3697,2471,1461,-4991,-6788⟩) (.leaf ⟨3665,2195,1616,-4817,-6923⟩) (.leaf ⟨3678,2385,1328,-4915,-6706⟩) (.leaf ⟨3647,2128,1482,-4758,-6840⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3213 : BoxCovered ⟨⟨1536,2048⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3666,2015,2022,-4728,-7212⟩) (.leaf ⟨3630,1710,2094,-4528,-7276⟩) (.leaf ⟨3650,1969,1872,-4687,-7114⟩) (.leaf ⟨3615,1682,1949,-4503,-7182⟩)) (.branch (.leaf ⟨3591,1418,2131,-4339,-7308⟩) (.leaf ⟨3552,1140,2136,-4164,-7312⟩) (.leaf ⟨3577,1406,1992,-4329,-7220⟩) (.leaf ⟨3539,1143,2004,-4166,-7231⟩)) (.branch (.leaf ⟨3633,1921,1731,-4644,-7025⟩) (.leaf ⟨3599,1651,1812,-4476,-7096⟩) (.leaf ⟨3615,1871,1599,-4600,-6943⟩) (.leaf ⟨3584,1618,1683,-4447,-7017⟩)) (.branch (.leaf ⟨3564,1391,1861,-4315,-7139⟩) (.leaf ⟨3527,1142,1880,-4165,-7156⟩) (.leaf ⟨3550,1373,1737,-4299,-7064⟩) (.leaf ⟨3513,1137,1762,-4161,-7087⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3220 : BoxCovered ⟨⟨0,512⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3782,229,-3336,-181,-2964⟩) (.leaf ⟨3803,681,-3262,-539,-3003⟩) (.leaf ⟨3749,211,-3117,-172,-3140⟩) (.leaf ⟨3771,628,-3049,-512,-3175⟩)) (.branch (.leaf ⟨3822,1111,-3116,-889,-3081⟩) (.leaf ⟨3836,1512,-2896,-1247,-3215⟩) (.leaf ⟨3790,1025,-2916,-843,-3245⟩) (.leaf ⟨3804,1394,-2720,-1174,-3358⟩)) (.branch (.leaf ⟨3717,195,-2914,-163,-3307⟩) (.leaf ⟨3739,579,-2853,-486,-3339⟩) (.leaf ⟨3686,180,-2727,-155,-3466⟩) (.leaf ⟨3708,536,-2671,-463,-3495⟩)) (.branch (.leaf ⟨3758,947,-2732,-802,-3403⟩) (.leaf ⟨3773,1288,-2555,-1112,-3500⟩) (.leaf ⟨3727,876,-2561,-764,-3553⟩) (.leaf ⟨3743,1191,-2400,-1058,-3640⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3221 : BoxCovered ⟨⟨512,1024⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3846,1878,-2591,-1737,-3518⟩) (.leaf ⟨3820,3321,-90,-1804,-3492⟩) (.leaf ⟨3814,1730,-2458,-1451,-3472⟩) (.leaf ⟨3801,3150,-161,-1721,-3622⟩)) (.branch (.leaf ⟨3780,3157,242,-2054,-3674⟩) (.leaf ⟨3745,2724,-272,-5152,-6029⟩) (.leaf ⟨3755,3003,157,-1963,-3790⟩) (.leaf ⟨3725,2831,442,-2176,-3970⟩)) (.branch (.branch (.leaf ⟨3708,1549,-2430,-1414,-3605⟩) (.leaf ⟨3709,1693,-2305,-1697,-3776⟩) (.leaf ⟨3693,1490,-2356,-1367,-3659⟩) (.leaf ⟨3693,1637,-2223,-1623,-3805⟩)) (.branch (.leaf ⟨3708,1845,-2127,-2155,-4079⟩) (.leaf ⟨3696,2996,-129,-2903,-4574⟩) (.leaf ⟨3693,1773,-2077,-2033,-4063⟩) (.leaf ⟨3686,2918,-160,-2710,-4497⟩)) (.branch (.leaf ⟨3677,1437,-2281,-1324,-3715⟩) (.leaf ⟨3678,1574,-2161,-1557,-3840⟩) (.leaf ⟨3662,1382,-2214,-1286,-3773⟩) (.leaf ⟨3663,1515,-2100,-1499,-3881⟩)) (.branch (.leaf ⟨3678,1704,-2025,-1925,-4060⟩) (.leaf ⟨3675,2841,-190,-2532,-4435⟩) (.leaf ⟨3663,1640,-1973,-1829,-4068⟩) (.leaf ⟨3662,1758,-1826,-2374,-4391⟩))) (.branch (.leaf ⟨3731,2855,81,-1879,-3902⟩) (.leaf ⟨3702,2699,355,-2088,-4068⟩) (.leaf ⟨3706,2713,12,-1802,-4012⟩) (.leaf ⟨3678,2572,276,-2006,-4165⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3222 : BoxCovered ⟨⟨0,512⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3656,167,-2554,-148,-3617⟩) (.leaf ⟨3678,496,-2503,-443,-3644⟩) (.leaf ⟨3627,154,-2394,-142,-3762⟩) (.leaf ⟨3648,459,-2347,-423,-3787⟩)) (.branch (.leaf ⟨3697,811,-2402,-730,-3697⟩) (.leaf ⟨3713,1103,-2255,-1010,-3776⟩) (.leaf ⟨3668,751,-2255,-699,-3835⟩) (.leaf ⟨3684,1023,-2121,-966,-3907⟩)) (.branch (.leaf ⟨3599,143,-2246,-136,-3901⟩) (.leaf ⟨3620,425,-2203,-406,-3924⟩) (.leaf ⟨3571,133,-2108,-130,-4034⟩) (.leaf ⟨3592,395,-2069,-390,-4055⟩)) (.branch (.leaf ⟨3639,697,-2118,-670,-3968⟩) (.branch (.leaf ⟨3586,905,-2061,-872,-3983⟩) (.leaf ⟨3588,1028,-1988,-1002,-4023⟩) (.leaf ⟨3572,872,-1999,-855,-4046⟩) (.leaf ⟨3575,991,-1930,-981,-4084⟩)) (.leaf ⟨3611,647,-1991,-644,-4095⟩) (.branch (.leaf ⟨3558,840,-1939,-838,-4108⟩) (.leaf ⟨3561,955,-1873,-962,-4144⟩) (.leaf ⟨3544,810,-1881,-822,-4169⟩) (.leaf ⟨3547,921,-1818,-943,-4203⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3223 : BoxCovered ⟨⟨512,1024⟩,⟨3840,4096⟩⟩ :=
  covered_branch box32230 box32231 box32232 box32233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3230 : BoxCovered ⟨⟨1024,1536⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3712,2712,580,-5105,-6274⟩) (.leaf ⟨3687,2531,989,-4978,-6469⟩) (.leaf ⟨3686,2575,360,-5001,-6216⟩) (.leaf ⟨3665,2429,857,-4890,-6406⟩)) (.branch (.leaf ⟨3658,2300,1204,-4841,-6632⟩) (.leaf ⟨3628,2061,1358,-4699,-6765⟩) (.leaf ⟨3638,2216,1088,-4767,-6565⟩) (.leaf ⟨3609,1994,1242,-4640,-6697⟩)) (.branch (.leaf ⟨3659,2435,107,-4899,-6164⟩) (.leaf ⟨3643,2329,718,-4804,-6350⟩) (.leaf ⟨3650,2289,-161,-2185,-4324⟩) (.leaf ⟨3620,2230,555,-4720,-6300⟩)) (.branch (.leaf ⟨3617,2134,979,-4695,-6506⟩) (.leaf ⟨3590,1927,1133,-4581,-6636⟩) (.leaf ⟨3597,2053,888,-4624,-6453⟩) (.leaf ⟨3570,1861,1033,-4523,-6581⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3231 : BoxCovered ⟨⟨1536,2048⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3598,1821,1476,-4556,-6869⟩) (.leaf ⟨3568,1583,1562,-4416,-6945⟩) (.leaf ⟨3580,1769,1360,-4511,-6801⟩) (.leaf ⟨3551,1547,1448,-4383,-6879⟩)) (.branch (.leaf ⟨3535,1352,1620,-4281,-6996⟩) (.leaf ⟨3500,1129,1650,-4154,-7023⟩) (.leaf ⟨3520,1329,1509,-4261,-6933⟩) (.outside)) (.branch (.leaf ⟨3563,1718,1252,-4465,-6740⟩) (.leaf ⟨3535,1509,1342,-4350,-6819⟩) (.leaf ⟨3544,1666,1150,-4419,-6685⟩) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3232 : BoxCovered ⟨⟨1024,1536⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3628,2305,429,-2108,-4407⟩) (.leaf ⟨3597,2128,313,-2263,-4557⟩) (.branch (.leaf ⟨3522,2262,321,-4623,-5994⟩) (.leaf ⟨3503,2190,424,-4622,-6099⟩) (.leaf ⟨3510,2209,287,-4565,-5972⟩) (.leaf ⟨3493,2141,388,-4576,-6082⟩)) (.leaf ⟨3572,2022,96,-2190,-4629⟩)) (.branch (.leaf ⟨3576,1974,793,-4555,-6406⟩) (.leaf ⟨3551,1796,938,-4465,-6532⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3233 : BoxCovered ⟨⟨1536,2048⟩,⟨3840,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box300 : BoxCovered ⟨⟨0,1024⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4150,1337,4944,-650,-15211⟩) (.leaf ⟨4163,0,0,-2440,-12423⟩) (.leaf ⟨4163,0,0,-3385,-12445⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,-2841,-9116⟩) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4163,0,0,0,0⟩)) (.branch (.leaf ⟨4163,0,0,0,0⟩) (.leaf ⟨4160,4153,528,-4289,-7731⟩) (.leaf ⟨4163,0,0,-3627,-6396⟩) (.leaf ⟨4152,4469,148,-4612,-7005⟩))) (.branch (.leaf ⟨4163,0,0,-4572,-9754⟩) (.leaf ⟨4163,0,0,-5519,-10202⟩) (.branch (.leaf ⟨4149,4794,1345,-5086,-8244⟩) (.leaf ⟨4134,5180,2217,-5654,-8723⟩) (.leaf ⟨4142,5069,1028,-5401,-7589⟩) (.leaf ⟨4127,5401,1950,-5958,-8132⟩)) (.branch (.leaf ⟨4114,5306,3087,-5990,-9141⟩) (.leaf ⟨4090,5183,3895,-6113,-9477⟩) (.leaf ⟨4107,5468,2850,-6287,-8604⟩) (.leaf ⟨4081,5290,3667,-6398,-8986⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box301 : BoxCovered ⟨⟨1024,2048⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4108,1185,5555,-586,-14790⟩) (.leaf ⟨4077,1171,6176,-637,-13751⟩) (.leaf ⟨4163,0,0,-3941,-12031⟩) (.leaf ⟨4149,2623,6327,-3950,-11479⟩)) (.branch (.leaf ⟨4032,658,6688,-696,-12520⟩) (.leaf ⟨3974,-447,6414,-709,-11292⟩) (.leaf ⟨4066,1347,6480,-3234,-10958⟩) (.leaf ⟨3939,27,5914,-2308,-10383⟩)) (.branch (.leaf ⟨4163,0,0,-5682,-10423⟩) (.leaf ⟨4163,0,0,-5206,-10392⟩) (.leaf ⟨4163,0,0,-6347,-9481⟩) (.leaf ⟨4155,3245,5277,-5600,-9672⟩)) (.branch (.leaf ⟨4067,1659,5858,-4225,-10134⟩) (.leaf ⟨3934,383,5344,-3281,-9667⟩) (.leaf ⟨4054,1837,5186,-4567,-9553⟩) (.leaf ⟨3930,659,4801,-3678,-9202⟩))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.leaf ⟨3911,-3095,2922,-718,-10131⟩) (.leaf ⟨3854,-3051,2261,-794,-9047⟩) (.leaf ⟨3928,-994,5084,-2082,-9418⟩) (.leaf ⟨3872,-2742,2289,-1761,-8596⟩)) (.branch (.leaf ⟨3805,-2956,1658,-925,-8071⟩) (.leaf ⟨3746,-2809,1113,-1054,-7254⟩) (.leaf ⟨3820,-2675,1712,-1596,-7824⟩) (.leaf ⟨3765,-2557,1192,-1560,-7128⟩)) (.branch (.leaf ⟨3879,-593,4661,-2655,-9033⟩) (.leaf ⟨3879,-1295,3911,-2254,-8344⟩) (.leaf ⟨3831,-262,4253,-3014,-8716⟩) (.leaf ⟨3837,-942,3624,-2575,-8156⟩)) (.branch (.leaf ⟨3836,-2407,1751,-2004,-7689⟩) (.leaf ⟨3781,-2317,1255,-1906,-7078⟩) (.leaf ⟨3838,-1411,2970,-2309,-7590⟩) (.leaf ⟨3796,-2089,1305,-2189,-7048⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box311 : BoxCovered ⟨⟨3072,4096⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3673,-2614,627,-1218,-6581⟩) (.leaf ⟨3577,-2371,205,-1422,-6053⟩) (.leaf ⟨3695,-2392,729,-1625,-6524⟩) (.leaf ⟨3604,-2182,329,-1767,-6021⟩)) (.outside) (.branch (.leaf ⟨3714,-2181,816,-1928,-6525⟩) (.leaf ⟨3630,-2003,435,-2037,-6039⟩) (.leaf ⟨3732,-1981,887,-2184,-6544⟩) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box312 : BoxCovered ⟨⟨2048,3072⟩,⟨2560,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3788,9,3865,-3268,-8437⟩) (.leaf ⟨3790,-643,3343,-2839,-7978⟩) (.leaf ⟨3790,228,3500,-3463,-8185⟩) (.leaf ⟨3747,-391,3071,-3059,-7808⟩)) (.branch (.leaf ⟨3800,-1107,2782,-2571,-7493⟩) (.branch (.leaf ⟨3473,-1940,1443,-2336,-7316⟩) (.leaf ⟨3435,-1907,1228,-2296,-7136⟩) (.leaf ⟨3461,-1277,2327,-2486,-7227⟩) (.leaf ⟨3437,-1805,1246,-2451,-7022⟩)) (.leaf ⟨3759,-844,2594,-2797,-7394⟩) (.branch (.leaf ⟨3444,-1147,2261,-2614,-7163⟩) (.leaf ⟨3428,-1264,2012,-2577,-6958⟩) (.leaf ⟨3427,-1025,2194,-2728,-7109⟩) (.leaf ⟨3412,-1145,1960,-2688,-6917⟩))) (.branch (.leaf ⟨3790,402,3158,-3617,-7954⟩) (.leaf ⟨3706,-181,2810,-3242,-7648⟩) (.branch (.leaf ⟨3571,667,2978,-3815,-7847⟩) (.leaf ⟨3517,356,2852,-3610,-7736⟩) (.leaf ⟨3562,720,2817,-3862,-7740⟩) (.leaf ⟨3510,420,2707,-3668,-7643⟩)) (.branch (.leaf ⟨3460,78,2704,-3435,-7606⟩) (.leaf ⟨3432,-166,2539,-3289,-7463⟩) (.leaf ⟨3455,153,2575,-3501,-7527⟩) (.leaf ⟨3413,-84,2427,-3361,-7397⟩))) (.branch (.branch (.leaf ⟨3447,-575,2562,-2996,-7428⟩) (.leaf ⟨3427,-760,2345,-2899,-7247⟩) (.leaf ⟨3431,-472,2461,-3087,-7367⟩) (.leaf ⟨3412,-655,2261,-2993,-7197⟩)) (.branch (.leaf ⟨3411,-912,2126,-2831,-7064⟩) (.leaf ⟨3395,-1033,1908,-2789,-6883⟩) (.leaf ⟨3395,-806,2058,-2925,-7025⟩) (.outside)) (.branch (.leaf ⟨3416,-377,2363,-3170,-7310⟩) (.leaf ⟨3398,-557,2178,-3079,-7151⟩) (.leaf ⟨3399,-290,2266,-3247,-7257⟩) (.leaf ⟨3383,-467,2096,-3158,-7109⟩)) (.branch (.leaf ⟨3380,-708,1990,-3012,-6990⟩) (.outside) (.outside) (.outside)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box313 : BoxCovered ⟨⟨3072,4096⟩,⟨2560,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3397,-1863,1027,-2288,-6970⟩) (.outside) (.leaf ⟨3399,-1767,1050,-2437,-6858⟩) (.outside)) (.outside) (.branch (.leaf ⟨3401,-1674,1070,-2564,-6775⟩) (.outside) (.outside) (.outside)) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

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
  ⟨(.branch (.branch (.branch (.branch (.leaf ⟨3552,765,2663,-3902,-7639⟩) (.leaf ⟨3502,478,2568,-3718,-7555⟩) (.leaf ⟨3543,803,2516,-3935,-7544⟩) (.leaf ⟨3494,527,2435,-3762,-7472⟩)) (.branch (.leaf ⟨3449,219,2451,-3559,-7452⟩) (.leaf ⟨3395,-10,2318,-3426,-7335⟩) (.leaf ⟨3443,279,2332,-3612,-7381⟩) (.leaf ⟨3388,57,2212,-3485,-7275⟩)) (.branch (.leaf ⟨3532,834,2375,-3963,-7454⟩) (.leaf ⟨3486,571,2306,-3800,-7393⟩) (.leaf ⟨3522,860,2241,-3986,-7370⟩) (.leaf ⟨3477,608,2183,-3833,-7319⟩)) (.branch (.leaf ⟨3436,332,2216,-3658,-7314⟩) (.leaf ⟨3383,117,2109,-3538,-7219⟩) (.leaf ⟨3429,378,2105,-3699,-7250⟩) (.leaf ⟨3378,171,2010,-3586,-7166⟩))) (.branch (.branch (.leaf ⟨3381,-211,2171,-3316,-7206⟩) (.leaf ⟨3367,-385,2016,-3231,-7070⟩) (.leaf ⟨3364,-139,2079,-3380,-7158⟩) (.outside)) (.outside) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3511,880,2112,-4004,-7292⟩) (.leaf ⟨3468,639,2065,-3861,-7250⟩) (.leaf ⟨3500,896,1990,-4018,-7218⟩) (.leaf ⟨3458,666,1952,-3884,-7185⟩)) (.branch (.leaf ⟨3422,419,1998,-3736,-7190⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3488,907,1874,-4027,-7150⟩) (.leaf ⟨3449,688,1845,-3904,-7125⟩) (.leaf ⟨3477,914,1763,-4034,-7087⟩) (.outside)) (.outside)) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3 : BoxCovered ⟨⟨0,4096⟩,⟨2048,4096⟩⟩ :=
  covered_branch box30 box31 box32 box33

end EHP.Certificates.SexticSmallThird.SmallFourth
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SexticSmallThird.SmallFourth.caps j := by unfold EHP.Certificates.SexticSmallThird.SmallFourth.caps; split <;> norm_num
  have inside : (⟨⟨0,4096⟩,⟨2048,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SexticSmallThird.SmallFourth.box3
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SexticSmallThird.SmallFourth.caps, Finset.sum_range_succ] at h ⊢
  exact h

