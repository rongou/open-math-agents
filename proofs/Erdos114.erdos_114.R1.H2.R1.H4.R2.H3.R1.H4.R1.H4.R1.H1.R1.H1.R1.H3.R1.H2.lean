import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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

namespace EHP.Certificates.SepticCriticalPairs.SmallTop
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

end EHP.Certificates.SepticCriticalPairs.SmallTop

namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210000 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4361,2216,-1833,0,0⟩) (.leaf ⟨4362,2299,-1703,0,0⟩) (.leaf ⟨4360,2291,-1832,0,0⟩) (.leaf ⟨4361,2374,-1702,0,0⟩)) (.branch (.leaf ⟨4362,2380,-1570,0,0⟩) (.leaf ⟨4363,2460,-1431,0,0⟩) (.leaf ⟨4361,2455,-1567,0,0⟩) (.leaf ⟨4361,2534,-1427,0,0⟩)) (.branch (.leaf ⟨4359,2366,-1831,0,0⟩) (.leaf ⟨4359,2449,-1699,0,0⟩) (.leaf ⟨4358,2441,-1828,0,0⟩) (.leaf ⟨4358,2524,-1695,0,0⟩)) (.branch (.leaf ⟨4360,2530,-1563,0,0⟩) (.leaf ⟨4360,2609,-1422,0,0⟩) (.leaf ⟨4359,2605,-1557,0,0⟩) (.leaf ⟨4359,2684,-1415,0,0⟩))) (.branch (.leaf ⟨4374,2613,-1212,666,-2352⟩) (.leaf ⟨4373,2763,-907,487,-2559⟩) (.leaf ⟨4372,2762,-1197,430,-2337⟩) (.leaf ⟨4371,2909,-886,248,-2541⟩)) (.branch (.branch (.leaf ⟨4356,2516,-1823,0,0⟩) (.leaf ⟨4357,2599,-1690,0,0⟩) (.leaf ⟨4355,2592,-1818,0,0⟩) (.leaf ⟨4356,2674,-1683,0,0⟩)) (.branch (.leaf ⟨4357,2680,-1551,0,0⟩) (.leaf ⟨4358,2758,-1408,0,0⟩) (.leaf ⟨4356,2755,-1543,0,0⟩) (.leaf ⟨4356,2833,-1399,0,0⟩)) (.branch (.leaf ⟨4354,2667,-1811,0,0⟩) (.leaf ⟨4354,2750,-1675,0,0⟩) (.leaf ⟨4352,2743,-1802,0,0⟩) (.leaf ⟨4353,2825,-1666,0,0⟩)) (.leaf ⟨4369,2907,-1457,160,-2142⟩)) (.branch (.leaf ⟨4370,2910,-1178,197,-2327⟩) (.leaf ⟨4369,3054,-862,12,-2528⟩) (.leaf ⟨4368,3057,-1155,-34,-2323⟩) (.leaf ⟨4367,3198,-833,-221,-2521⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210001 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4372,2906,-585,316,-2786⟩) (.leaf ⟨4371,3043,-246,153,-3032⟩) (.leaf ⟨4370,3048,-558,74,-2764⟩) (.leaf ⟨4369,3181,-212,-91,-3007⟩)) (.branch (.leaf ⟨4370,3174,110,-1,-3298⟩) (.leaf ⟨4372,3300,482,-162,-3576⟩) (.leaf ⟨4368,3307,151,-247,-3269⟩) (.leaf ⟨4370,3426,530,-410,-3544⟩)) (.branch (.leaf ⟨4368,3189,-527,-164,-2749⟩) (.leaf ⟨4366,3317,-175,-326,-2990⟩) (.leaf ⟨4366,3328,-493,-399,-2738⟩) (.leaf ⟨4364,3450,-135,-562,-2976⟩)) (.branch (.leaf ⟨4366,3436,195,-489,-3246⟩) (.leaf ⟨4368,3547,581,-654,-3517⟩) (.leaf ⟨4364,3562,240,-727,-3228⟩) (.leaf ⟨4366,3665,632,-893,-3496⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210002 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4351,2819,-1793,0,0⟩) (.leaf ⟨4351,2901,-1656,0,0⟩) (.leaf ⟨4349,2896,-1782,0,0⟩) (.leaf ⟨4350,2977,-1644,0,0⟩)) (.leaf ⟨4366,3057,-1434,-60,-2148⟩) (.branch (.leaf ⟨4348,2972,-1771,0,0⟩) (.leaf ⟨4348,3053,-1632,0,0⟩) (.leaf ⟨4346,3049,-1758,0,0⟩) (.leaf ⟨4347,3129,-1618,0,0⟩)) (.leaf ⟨4364,3207,-1406,-281,-2156⟩)) (.branch (.leaf ⟨4366,3204,-1127,-261,-2324⟩) (.leaf ⟨4365,3340,-801,-449,-2519⟩) (.leaf ⟨4363,3350,-1096,-478,-2331⟩) (.leaf ⟨4362,3482,-766,-667,-2524⟩)) (.branch (.branch (.leaf ⟨4345,3126,-1744,0,0⟩) (.leaf ⟨4345,3206,-1603,0,0⟩) (.leaf ⟨4343,3204,-1728,0,0⟩) (.leaf ⟨4343,3282,-1587,0,0⟩)) (.leaf ⟨4361,3357,-1374,-491,-2170⟩) (.branch (.leaf ⟨4341,3281,-1712,0,0⟩) (.leaf ⟨4341,3359,-1570,0,0⟩) (.leaf ⟨4339,3359,-1695,0,0⟩) (.leaf ⟨4340,3435,-1553,0,0⟩)) (.leaf ⟨4358,3507,-1339,-692,-2189⟩)) (.branch (.leaf ⟨4360,3496,-1061,-688,-2343⟩) (.leaf ⟨4359,3621,-728,-878,-2533⟩) (.leaf ⟨4357,3640,-1023,-889,-2360⟩) (.leaf ⟨4356,3759,-687,-1079,-2547⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210003 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4363,3466,-457,-623,-2735⟩) (.leaf ⟨4361,3580,-94,-788,-2969⟩) (.leaf ⟨4360,3601,-417,-842,-2736⟩) (.leaf ⟨4358,3708,-50,-1008,-2966⟩)) (.branch (.leaf ⟨4362,3684,287,-959,-3215⟩) (.leaf ⟨4364,3778,684,-1126,-3479⟩) (.leaf ⟨4360,3803,335,-1184,-3207⟩) (.leaf ⟨4361,3887,737,-1346,-3468⟩)) (.branch (.leaf ⟨4357,3733,-375,-1053,-2742⟩) (.leaf ⟨4355,3832,-4,-1219,-2968⟩) (.leaf ⟨4354,3864,-331,-1255,-2752⟩) (.leaf ⟨4352,3954,42,-1421,-2975⟩)) (.branch (.leaf ⟨4357,3918,384,-1396,-3205⟩) (.leaf ⟨4359,3991,789,-1563,-3460⟩) (.leaf ⟨4355,4030,434,-1603,-3206⟩) (.leaf ⟨4356,4092,842,-1764,-3458⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210010 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4373,3421,870,-310,-3876⟩) (.leaf ⟨4373,3538,1273,-442,-4196⟩) (.leaf ⟨4371,3539,926,-559,-3840⟩) (.leaf ⟨4372,3646,1337,-698,-4154⟩)) (.branch (.leaf ⟨4374,3650,1693,-572,-4532⟩) (.leaf ⟨4373,3758,2128,-681,-4890⟩) (.leaf ⟨4372,3748,1764,-822,-4489⟩) (.leaf ⟨4371,3846,2206,-931,-4844⟩)) (.branch (.leaf ⟨4369,3651,983,-803,-3809⟩) (.leaf ⟨4370,3749,1401,-943,-4120⟩) (.leaf ⟨4367,3759,1040,-1043,-3783⟩) (.leaf ⟨4368,3846,1464,-1183,-4089⟩)) (.branch (.leaf ⟨4370,3840,1834,-1067,-4450⟩) (.leaf ⟨4369,3926,2283,-1176,-4800⟩) (.leaf ⟨4368,3926,1903,-1307,-4415⟩) (.leaf ⟨4367,3998,2357,-1415,-4761⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210011 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2048,2112⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4373,3862,2577,-789,-5262⟩) (.leaf ⟨4372,3961,3037,0,0⟩) (.leaf ⟨4371,3938,2662,-1037,-5212⟩) (.leaf ⟨4370,4023,3128,-1129,-5599⟩)) (.leaf ⟨4381,0,0,-1202,-6209⟩) (.branch (.leaf ⟨4369,4005,2744,-1281,-5165⟩) (.leaf ⟨4367,4076,3214,-1365,-5550⟩) (.leaf ⟨4366,4063,2823,-1513,-5123⟩) (.leaf ⟨4365,4120,3296,-1601,-5501⟩)) (.branch (.leaf ⟨4365,4138,3679,0,0⟩) (.leaf ⟨4363,4183,4113,0,0⟩) (.leaf ⟨4363,4166,3760,-1675,-5895⟩) (.leaf ⟨4360,4195,4183,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210012 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4365,3862,1097,-1276,-3762⟩) (.leaf ⟨4365,3938,1526,-1411,-4065⟩) (.leaf ⟨4362,3960,1154,-1497,-3747⟩) (.leaf ⟨4363,4023,1587,-1638,-4043⟩)) (.branch (.leaf ⟨4365,4005,1970,-1535,-4386⟩) (.leaf ⟨4365,4063,2428,-1648,-4725⟩) (.leaf ⟨4363,4077,2035,-1761,-4359⟩) (.leaf ⟨4362,4122,2497,-1868,-4694⟩)) (.branch (.leaf ⟨4360,4053,1210,-1714,-3734⟩) (.leaf ⟨4360,4103,1647,-1849,-4027⟩) (.leaf ⟨4357,4141,1266,-1915,-3728⟩) (.leaf ⟨4357,4178,1704,-2050,-4015⟩)) (.branch (.leaf ⟨4360,4143,2098,-1973,-4338⟩) (.leaf ⟨4359,4173,2561,-2079,-4666⟩) (.leaf ⟨4357,4203,2157,-2173,-4320⟩) (.leaf ⟨4356,4218,2622,-2279,-4643⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210013 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2112,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4364,4114,2898,-1745,-5081⟩) (.leaf ⟨4362,4156,3372,-1826,-5456⟩) (.leaf ⟨4361,4157,2969,-1964,-5045⟩) (.leaf ⟨4359,4183,3443,-2043,-5413⟩)) (.branch (.leaf ⟨4360,4185,3833,-1897,-5845⟩) (.leaf ⟨4357,4197,4243,0,0⟩) (.leaf ⟨4357,4196,3899,-2111,-5797⟩) (.leaf ⟨4353,4191,4293,0,0⟩)) (.branch (.leaf ⟨4358,4193,3035,-2174,-5011⟩) (.leaf ⟨4356,4202,3508,-2251,-5374⟩) (.leaf ⟨4355,4222,3096,-2373,-4981⟩) (.leaf ⟨4353,4214,3567,-2449,-5337⟩)) (.branch (.leaf ⟨4354,4198,3957,-2318,-5750⟩) (.leaf ⟨4350,4179,4332,-2362,-6144⟩) (.leaf ⟨4350,4194,4007,-2509,-5709⟩) (.leaf ⟨4346,4161,4362,-2551,-6095⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210020 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4337,3436,-1677,0,0⟩) (.leaf ⟨4338,3512,-1534,0,0⟩) (.leaf ⟨4335,3514,-1658,0,0⟩) (.leaf ⟨4336,3589,-1515,0,0⟩)) (.leaf ⟨4355,3656,-1300,-882,-2212⟩) (.branch (.leaf ⟨4333,3592,-1638,0,0⟩) (.leaf ⟨4334,3665,-1494,0,0⟩) (.leaf ⟨4331,3670,-1618,0,0⟩) (.leaf ⟨4332,3742,-1473,0,0⟩)) (.leaf ⟨4352,3805,-1258,-1059,-2240⟩)) (.branch (.leaf ⟨4354,3783,-982,-1079,-2380⟩) (.leaf ⟨4353,3895,-643,-1268,-2565⟩) (.leaf ⟨4350,3925,-938,-1250,-2407⟩) (.leaf ⟨4349,4029,-598,-1439,-2589⟩)) (.branch (.branch (.leaf ⟨4329,3749,-1596,-835,-2103⟩) (.leaf ⟨4330,3818,-1451,-944,-2173⟩) (.leaf ⟨4327,3827,-1574,-914,-2121⟩) (.leaf ⟨4328,3895,-1429,-1022,-2191⟩)) (.leaf ⟨4348,3952,-1213,-1215,-2274⟩) (.leaf ⟨4345,3977,-1467,-1153,-2164⟩) (.leaf ⟨4344,4099,-1165,-1352,-2312⟩)) (.branch (.leaf ⟨4347,4065,-891,-1409,-2438⟩) (.leaf ⟨4345,4161,-550,-1592,-2618⟩) (.leaf ⟨4343,4204,-843,-1545,-2474⟩) (.leaf ⟨4341,4290,-501,-1726,-2651⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210021 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4351,3991,-286,-1444,-2767⟩) (.leaf ⟨4350,4072,90,-1615,-2984⟩) (.leaf ⟨4347,4116,-238,-1614,-2788⟩) (.leaf ⟨4347,4187,139,-1789,-3000⟩)) (.branch (.leaf ⟨4352,4137,484,-1791,-3214⟩) (.leaf ⟨4353,4188,894,-1953,-3461⟩) (.leaf ⟨4349,4241,534,-1964,-3225⟩) (.leaf ⟨4350,4279,946,-2125,-3468⟩)) (.branch (.leaf ⟨4343,4238,-190,-1767,-2813⟩) (.leaf ⟨4343,4298,189,-1941,-3022⟩) (.leaf ⟨4339,4357,-140,-1900,-2844⟩) (.leaf ⟨4340,4406,239,-2076,-3047⟩)) (.branch (.leaf ⟨4345,4341,584,-2114,-3243⟩) (.leaf ⟨4347,4367,996,-2278,-3481⟩) (.leaf ⟨4342,4437,634,-2248,-3265⟩) (.leaf ⟨4343,4450,1046,-2406,-3499⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210022 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4341,4131,-1419,-1273,-2209⟩) (.leaf ⟨4340,4245,-1116,-1469,-2356⟩) (.leaf ⟨4337,4284,-1369,-1371,-2259⟩) (.leaf ⟨4336,4389,-1065,-1564,-2404⟩)) (.branch (.leaf ⟨4339,4340,-793,-1659,-2515⟩) (.leaf ⟨4337,4417,-451,-1838,-2690⟩) (.leaf ⟨4335,4475,-742,-1750,-2562⟩) (.leaf ⟨4333,4541,-400,-1928,-2734⟩)) (.branch (.leaf ⟨4333,4437,-1317,-1447,-2314⟩) (.leaf ⟨4331,4532,-1013,-1633,-2458⟩) (.leaf ⟨4328,4588,-1264,-1500,-2373⟩) (.leaf ⟨4327,4673,-959,-1683,-2515⟩)) (.branch (.leaf ⟨4330,4607,-689,-1816,-2614⟩) (.leaf ⟨4328,4663,-348,-1990,-2783⟩) (.leaf ⟨4325,4738,-636,-1860,-2669⟩) (.leaf ⟨4323,4782,-295,-2031,-2836⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210023 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4335,4474,-90,-2010,-2879⟩) (.leaf ⟨4336,4511,288,-2185,-3080⟩) (.leaf ⟨4331,4587,-39,-2098,-2920⟩) (.leaf ⟨4333,4613,338,-2272,-3116⟩)) (.branch (.leaf ⟨4338,4530,683,-2353,-3294⟩) (.leaf ⟨4340,4529,1094,-2513,-3522⟩) (.leaf ⟨4335,4619,732,-2437,-3326⟩) (.leaf ⟨4336,4605,1140,-2591,-3552⟩)) (.branch (.leaf ⟨4326,4697,12,-2158,-2966⟩) (.leaf ⟨4329,4711,388,-2330,-3158⟩) (.leaf ⟨4322,4805,63,-2197,-3016⟩) (.leaf ⟨4324,4807,437,-2362,-3206⟩)) (.branch (.leaf ⟨4331,4705,779,-2493,-3365⟩) (.leaf ⟨4332,4678,1185,-2643,-3586⟩) (.leaf ⟨4326,4788,826,-2520,-3410⟩) (.leaf ⟨4328,4747,1229,-2670,-3626⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210030 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4354,4224,1320,-2103,-3725⟩) (.leaf ⟨4354,4247,1760,-2237,-4008⟩) (.leaf ⟨4351,4302,1372,-2275,-3728⟩) (.leaf ⟨4351,4311,1813,-2409,-4004⟩)) (.branch (.leaf ⟨4354,4258,2214,-2360,-4306⟩) (.leaf ⟨4353,4256,2679,-2465,-4623⟩) (.leaf ⟨4351,4307,2267,-2531,-4297⟩) (.leaf ⟨4350,4289,2732,-2636,-4607⟩)) (.branch (.leaf ⟨4348,4376,1423,-2427,-3735⟩) (.leaf ⟨4348,4371,1863,-2560,-4006⟩) (.leaf ⟨4344,4446,1472,-2553,-3749⟩) (.leaf ⟨4344,4425,1911,-2686,-4014⟩)) (.branch (.leaf ⟨4347,4351,2316,-2678,-4294⟩) (.leaf ⟨4346,4317,2780,-2783,-4597⟩) (.leaf ⟨4344,4390,2362,-2807,-4295⟩) (.leaf ⟨4343,4340,2824,-2912,-4591⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210031 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2176,2240⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4352,4244,3152,-2559,-4955⟩) (.leaf ⟨4349,4220,3620,-2629,-5305⟩) (.leaf ⟨4348,4260,3203,-2724,-4934⟩) (.leaf ⟨4346,4219,3667,-2799,-5275⟩)) (.branch (.leaf ⟨4346,4184,4049,-2688,-5669⟩) (.leaf ⟨4342,4138,4383,-2728,-6048⟩) (.leaf ⟨4342,4169,4084,-2852,-5633⟩) (.leaf ⟨4338,4112,4395,-2892,-6004⟩)) (.branch (.leaf ⟨4345,4271,3249,-2876,-4915⟩) (.leaf ⟨4342,4214,3707,-2946,-5250⟩) (.leaf ⟨4341,4277,3289,-3001,-4903⟩) (.leaf ⟨4338,4204,3741,-3071,-5231⟩)) (.branch (.leaf ⟨4338,4149,4111,-2998,-5601⟩) (.leaf ⟨4334,4079,4519,-3038,-5963⟩) (.leaf ⟨4334,4125,4131,-3124,-5572⟩) (.leaf ⟨4329,4051,4396,-3159,-5928⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210032 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4340,4511,1518,-2656,-3768⟩) (.leaf ⟨4341,4476,1956,-2791,-4027⟩) (.leaf ⟨4337,4573,1563,-2735,-3791⟩) (.leaf ⟨4337,4523,1998,-2866,-4046⟩)) (.branch (.leaf ⟨4340,4424,2405,-2908,-4302⟩) (.leaf ⟨4339,4358,2863,-3013,-4592⟩) (.leaf ⟨4336,4455,2443,-2982,-4315⟩) (.leaf ⟨4334,4373,2898,-3083,-4599⟩)) (.branch (.leaf ⟨4332,4631,1605,-2782,-3822⟩) (.leaf ⟨4332,4566,2036,-2911,-4071⟩) (.leaf ⟨4328,4686,1645,-2806,-3857⟩) (.leaf ⟨4328,4606,2072,-2933,-4100⟩)) (.branch (.leaf ⟨4332,4483,2478,-3029,-4333⟩) (.leaf ⟨4330,4384,2928,-3129,-4610⟩) (.leaf ⟨4327,4508,2510,-3046,-4357⟩) (.leaf ⟨4325,4393,2955,-3145,-4628⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210033 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2240,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4337,4279,3325,-3101,-4897⟩) (.leaf ⟨4334,4190,3769,-3172,-5216⟩) (.leaf ⟨4332,4277,3355,-3171,-4896⟩) (.leaf ⟨4329,4172,3791,-3243,-5208⟩)) (.branch (.leaf ⟨4330,4099,4144,-3226,-5549⟩) (.leaf ⟨4325,4010,4458,-3261,-5896⟩) (.leaf ⟨4325,4070,4150,-3297,-5532⟩) (.leaf ⟨4320,3975,4427,-3334,-5870⟩)) (.branch (.leaf ⟨4328,4272,3379,-3217,-4900⟩) (.leaf ⟨4325,4152,3807,-3289,-5204⟩) (.leaf ⟨4323,4264,3399,-3233,-4911⟩) (.leaf ⟨4320,4129,3818,-3304,-5206⟩)) (.branch (.leaf ⟨4320,4039,4151,-3341,-5521⟩) (.leaf ⟨4315,3941,4396,-3378,-5849⟩) (.leaf ⟨4315,4007,4146,-3357,-5515⟩) (.leaf ⟨4310,3907,4365,-3395,-5834⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210200 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4323,4738,-1210,-1532,-2436⟩) (.leaf ⟨4322,4812,-905,-1711,-2576⟩) (.leaf ⟨4318,4887,-1155,-1546,-2501⟩) (.leaf ⟨4316,4950,-850,-1718,-2641⟩)) (.branch (.leaf ⟨4320,4866,-582,-1883,-2729⟩) (.leaf ⟨4318,4899,-242,-2049,-2894⟩) (.leaf ⟨4315,4992,-528,-1887,-2791⟩) (.leaf ⟨4313,5013,-190,-2049,-2954⟩)) (.branch (.leaf ⟨4312,5034,-1099,-1543,-2569⟩) (.leaf ⟨4311,5086,-794,-1710,-2707⟩) (.leaf ⟨4307,5180,-1043,-1527,-2638⟩) (.leaf ⟨4305,5220,-738,-1688,-2775⟩)) (.branch (.leaf ⟨4310,5116,-473,-1874,-2856⟩) (.leaf ⟨4308,5126,-137,-2031,-3016⟩) (.leaf ⟨4304,5239,-418,-1846,-2922⟩) (.leaf ⟨4302,5237,-84,-1999,-3080⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210201 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4318,4910,114,-2213,-3070⟩) (.leaf ⟨4320,4900,485,-2374,-3257⟩) (.leaf ⟨4313,5013,164,-2208,-3127⟩) (.leaf ⟨4315,4990,533,-2363,-3312⟩)) (.branch (.leaf ⟨4322,4868,871,-2527,-3457⟩) (.leaf ⟨4323,4814,1271,-2671,-3670⟩) (.leaf ⟨4317,4945,915,-2511,-3509⟩) (.leaf ⟨4318,4878,1311,-2650,-3718⟩)) (.branch (.leaf ⟨4308,5113,215,-2185,-3187⟩) (.leaf ⟨4311,5078,580,-2336,-3369⟩) (.leaf ⟨4303,5212,265,-2148,-3248⟩) (.leaf ⟨4306,5165,626,-2293,-3427⟩)) (.branch (.leaf ⟨4312,5021,958,-2478,-3562⟩) (.leaf ⟨4314,4940,1349,-2613,-3767⟩) (.leaf ⟨4307,5094,1001,-2430,-3618⟩) (.leaf ⟨4309,5001,1386,-2560,-3819⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210202 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4301,5325,-986,-1499,-2708⟩) (.leaf ⟨4300,5353,-682,-1656,-2843⟩) (.leaf ⟨4295,5468,-930,-1463,-2777⟩) (.leaf ⟨4293,5485,-625,-1614,-2911⟩)) (.branch (.leaf ⟨4298,5360,-363,-1808,-2988⟩) (.leaf ⟨4296,5346,-31,-1955,-3144⟩) (.leaf ⟨4292,5480,-308,-1761,-3055⟩) (.leaf ⟨4290,5454,22,-1903,-3209⟩)) (.branch (.leaf ⟨4288,5610,-872,-1419,-2846⟩) (.leaf ⟨4287,5615,-569,-1565,-2979⟩) (.leaf ⟨4282,5750,-814,-1371,-2914⟩) (.leaf ⟨4281,5745,-512,-1512,-3045⟩)) (.branch (.leaf ⟨4285,5599,-253,-1707,-3121⟩) (.leaf ⟨4284,5562,75,-1844,-3272⟩) (.leaf ⟨4279,5718,-197,-1649,-3185⟩) (.leaf ⟨4279,5669,127,-1781,-3335⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210203 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,5309,314,-2100,-3310⟩) (.leaf ⟨4301,5250,672,-2239,-3487⟩) (.leaf ⟨4293,5405,364,-2042,-3372⟩) (.leaf ⟨4295,5334,718,-2175,-3546⟩)) (.branch (.leaf ⟨4302,5167,1042,-2370,-3674⟩) (.leaf ⟨4303,5061,1422,-2495,-3872⟩) (.leaf ⟨4297,5239,1082,-2302,-3730⟩) (.leaf ⟨4298,5119,1456,-2421,-3924⟩)) (.branch (.leaf ⟨4287,5501,413,-1978,-3433⟩) (.leaf ⟨4290,5417,762,-2106,-3604⟩) (.leaf ⟨4282,5596,462,-1910,-3494⟩) (.leaf ⟨4284,5501,807,-2033,-3662⟩)) (.branch (.leaf ⟨4291,5310,1121,-2228,-3785⟩) (.leaf ⟨4292,5178,1489,-2342,-3976⟩) (.leaf ⟨4286,5381,1160,-2149,-3839⟩) (.leaf ⟨4286,5237,1522,-2258,-4027⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210210 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4324,4739,1682,-2805,-3896⟩) (.leaf ⟨4323,4644,2105,-2927,-4135⟩) (.leaf ⟨4319,4789,1718,-2781,-3939⟩) (.leaf ⟨4319,4679,2135,-2901,-4172⟩)) (.branch (.leaf ⟨4322,4530,2537,-3038,-4386⟩) (.leaf ⟨4321,4399,2976,-3138,-4649⟩) (.leaf ⟨4318,4550,2562,-3009,-4418⟩) (.leaf ⟨4316,4403,2994,-3105,-4676⟩)) (.branch (.leaf ⟨4314,4838,1751,-2738,-3985⟩) (.leaf ⟨4314,4713,2163,-2854,-4213⟩) (.leaf ⟨4309,4885,1782,-2680,-4032⟩) (.leaf ⟨4308,4746,2187,-2791,-4256⟩)) (.branch (.leaf ⟨4313,4569,2582,-2959,-4453⟩) (.leaf ⟨4311,4406,3008,-3052,-4705⟩) (.leaf ⟨4307,4587,2600,-2892,-4491⟩) (.leaf ⟨4305,4409,3018,-2982,-4736⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210211 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2304,2368⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4318,4254,3414,-3222,-4926⟩) (.leaf ⟨4315,4105,3824,-3292,-5214⟩) (.leaf ⟨4313,4243,3425,-3187,-4945⟩) (.leaf ⟨4310,4080,3825,-3256,-5225⟩)) (.leaf ⟨4359,3887,4284,-3443,-5642⟩) (.branch (.leaf ⟨4308,4230,3431,-3132,-4967⟩) (.leaf ⟨4304,4053,3821,-3198,-5241⟩) (.leaf ⟨4303,4217,3433,-3059,-4992⟩) (.leaf ⟨4299,4027,3814,-3123,-5259⟩)) (.leaf ⟨4349,3837,4183,-3286,-5659⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210212 : BoxCovered ⟨⟨-1792,-1664⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4304,4931,1812,-2611,-4080⟩) (.leaf ⟨4303,4778,2210,-2717,-4299⟩) (.leaf ⟨4298,4976,1839,-2532,-4128⟩) (.leaf ⟨4298,4810,2230,-2635,-4343⟩)) (.branch (.leaf ⟨4302,4604,2615,-2814,-4529⟩) (.leaf ⟨4300,4411,3025,-2900,-4769⟩) (.leaf ⟨4296,4622,2627,-2727,-4568⟩) (.leaf ⟨4294,4414,3028,-2809,-4802⟩)) (.branch (.leaf ⟨4292,5022,1865,-2448,-4176⟩) (.leaf ⟨4292,4842,2248,-2546,-4386⟩) (.leaf ⟨4287,5068,1890,-2360,-4223⟩) (.leaf ⟨4286,4876,2265,-2453,-4429⟩)) (.branch (.leaf ⟨4291,4640,2637,-2634,-4606⟩) (.leaf ⟨4288,4417,3029,-2711,-4835⟩) (.leaf ⟨4285,4660,2644,-2537,-4644⟩) (.leaf ⟨4283,4422,3027,-2611,-4867⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210213 : BoxCovered ⟨⟨-1664,-1536⟩,⟨2368,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4297,4204,3431,-2974,-5019⟩) (.leaf ⟨4293,4001,3802,-3035,-5279⟩) (.leaf ⟨4291,4192,3425,-2879,-5046⟩) (.leaf ⟨4288,3975,3787,-2937,-5299⟩)) (.leaf ⟨4339,3753,4156,-3078,-5683⟩) (.leaf ⟨4339,4053,3592,-2766,-5204⟩) (.leaf ⟨4328,3701,4070,-2847,-5707⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210220 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4275,5888,-756,-1319,-2981⟩) (.leaf ⟨4274,5873,-454,-1455,-3111⟩) (.leaf ⟨4268,6023,-696,-1265,-3046⟩) (.leaf ⟨4267,6000,-395,-1396,-3174⟩)) (.branch (.leaf ⟨4272,5836,-141,-1587,-3249⟩) (.leaf ⟨4273,5775,181,-1715,-3396⟩) (.leaf ⟨4265,5953,-85,-1523,-3311⟩) (.leaf ⟨4267,5882,235,-1647,-3456⟩)) (.branch (.leaf ⟨4261,6154,-635,-1209,-3110⟩) (.leaf ⟨4259,6125,-335,-1335,-3236⟩) (.leaf ⟨4253,6280,-572,-1152,-3172⟩) (.leaf ⟨4252,6246,-274,-1274,-3297⟩)) (.branch (.leaf ⟨4258,6070,-27,-1458,-3371⟩) (.leaf ⟨4261,5990,289,-1577,-3514⟩) (.leaf ⟨4251,6185,32,-1393,-3430⟩) (.leaf ⟨4254,6097,345,-1507,-3570⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210221 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2432,2496⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4276,5692,512,-1838,-3553⟩) (.leaf ⟨4278,5585,852,-1956,-3718⟩) (.leaf ⟨4270,5788,562,-1765,-3610⟩) (.leaf ⟨4272,5669,897,-1878,-3772⟩)) (.branch (.leaf ⟨4280,5453,1199,-2068,-3892⟩) (.leaf ⟨4281,5297,1554,-2173,-4076⟩) (.leaf ⟨4273,5526,1238,-1985,-3944⟩) (.leaf ⟨4274,5358,1586,-2086,-4124⟩)) (.branch (.leaf ⟨4263,5885,613,-1691,-3665⟩) (.leaf ⟨4266,5756,942,-1800,-3825⟩) (.leaf ⟨4257,5983,664,-1617,-3719⟩) (.leaf ⟨4259,5844,989,-1722,-3876⟩)) (.branch (.leaf ⟨4267,5601,1278,-1903,-3993⟩) (.leaf ⟨4268,5422,1618,-1998,-4170⟩) (.leaf ⟨4261,5679,1318,-1820,-4041⟩) (.leaf ⟨4262,5488,1651,-1912,-4214⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210222 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4245,6397,-507,-1094,-3232⟩) (.leaf ⟨4244,6361,-211,-1213,-3355⟩) (.leaf ⟨4237,6503,-440,-1037,-3291⟩) (.leaf ⟨4236,6469,-146,-1151,-3412⟩)) (.branch (.leaf ⟨4244,6297,93,-1327,-3486⟩) (.leaf ⟨4248,6203,403,-1438,-3625⟩) (.leaf ⟨4237,6404,156,-1262,-3541⟩) (.leaf ⟨4241,6307,462,-1369,-3677⟩)) (.branch (.leaf ⟨4229,6595,-370,-980,-3348⟩) (.leaf ⟨4228,6567,-78,-1090,-3467⟩) (.leaf ⟨4220,6670,-298,-923,-3403⟩) (.leaf ⟨4219,6650,-9,-1030,-3521⟩)) (.branch (.leaf ⟨4231,6504,220,-1197,-3594⟩) (.leaf ⟨4235,6408,524,-1300,-3728⟩) (.leaf ⟨4224,6594,287,-1133,-3646⟩) (.leaf ⟨4228,6502,588,-1232,-3777⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210223 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2496,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4250,6082,718,-1543,-3771⟩) (.leaf ⟨4253,5933,1037,-1644,-3925⟩) (.leaf ⟨4244,6181,773,-1470,-3821⟩) (.leaf ⟨4246,6025,1087,-1567,-3973⟩)) (.branch (.leaf ⟨4254,5759,1359,-1738,-4087⟩) (.leaf ⟨4255,5557,1685,-1826,-4257⟩) (.leaf ⟨4248,5841,1403,-1657,-4132⟩) (.leaf ⟨4249,5630,1720,-1741,-4298⟩)) (.branch (.leaf ⟨4238,6279,830,-1398,-3870⟩) (.leaf ⟨4240,6118,1139,-1491,-4018⟩) (.leaf ⟨4231,6373,890,-1327,-3916⟩) (.leaf ⟨4234,6210,1194,-1416,-4062⟩)) (.branch (.leaf ⟨4242,5927,1449,-1577,-4174⟩) (.leaf ⟨4243,5707,1759,-1658,-4337⟩) (.leaf ⟨4235,6015,1498,-1499,-4215⟩) (.leaf ⟨4237,5788,1800,-1576,-4375⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212000 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4211,6724,-225,-867,-3456⟩) (.leaf ⟨4212,6717,63,-970,-3572⟩) (.leaf ⟨4202,6758,-150,-811,-3508⟩) (.leaf ⟨4204,6764,135,-911,-3622⟩)) (.branch (.leaf ⟨4217,6671,356,-1070,-3695⟩) (.leaf ⟨4221,6586,654,-1165,-3825⟩) (.leaf ⟨4210,6731,426,-1007,-3743⟩) (.leaf ⟨4214,6657,721,-1100,-3871⟩)) (.branch (.leaf ⟨4192,6768,-74,-756,-3558⟩) (.leaf ⟨4197,6789,209,-853,-3670⟩) (.leaf ⟨4182,6756,2,-702,-3606⟩) (.leaf ⟨4189,6791,282,-795,-3717⟩)) (.branch (.leaf ⟨4202,6771,498,-946,-3789⟩) (.leaf ⟨4207,6712,790,-1035,-3915⟩) (.leaf ⟨4194,6790,569,-886,-3834⟩) (.leaf ⟨4199,6748,860,-972,-3957⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212001 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2560,2624⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4224,6462,953,-1256,-3961⟩) (.leaf ⟨4227,6301,1252,-1342,-4105⟩) (.leaf ⟨4218,6542,1018,-1187,-4005⟩) (.leaf ⟨4220,6386,1313,-1270,-4145⟩)) (.branch (.leaf ⟨4229,6103,1550,-1422,-4254⟩) (.leaf ⟨4230,5872,1845,-1496,-4411⟩) (.leaf ⟨4222,6191,1606,-1346,-4292⟩) (.leaf ⟨4224,5958,1894,-1417,-4445⟩)) (.branch (.leaf ⟨4210,6610,1084,-1119,-4046⟩) (.leaf ⟨4213,6464,1376,-1199,-4184⟩) (.leaf ⟨4203,6661,1151,-1053,-4087⟩) (.leaf ⟨4206,6529,1441,-1129,-4222⟩)) (.branch (.leaf ⟨4216,6274,1665,-1272,-4328⟩) (.leaf ⟨4217,6044,1947,-1340,-4478⟩) (.leaf ⟨4209,6350,1726,-1200,-4363⟩) (.leaf ⟨4211,6127,2004,-1264,-4509⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212002 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4174,6723,76,-648,-3653⟩) (.leaf ⟨4180,6772,354,-739,-3762⟩) (.leaf ⟨4165,6671,149,-595,-3699⟩) (.leaf ⟨4171,6732,425,-683,-3806⟩)) (.branch (.leaf ⟨4186,6787,639,-826,-3878⟩) (.leaf ⟨4191,6762,928,-909,-3998⟩) (.leaf ⟨4177,6761,708,-768,-3919⟩) (.leaf ⟨4183,6754,995,-848,-4038⟩)) (.branch (.leaf ⟨4156,6602,220,-544,-3743⟩) (.leaf ⟨4162,6673,493,-629,-3849⟩) (.leaf ⟨4146,6520,289,-492,-3786⟩) (.leaf ⟨4153,6599,559,-575,-3890⟩)) (.branch (.leaf ⟨4169,6716,774,-710,-3960⟩) (.leaf ⟨4174,6724,1060,-788,-4076⟩) (.leaf ⟨4160,6652,837,-654,-3999⟩) (.leaf ⟨4165,6674,1121,-728,-4113⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212003 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2624,2688⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4195,6693,1219,-987,-4125⟩) (.leaf ⟨4199,6578,1507,-1061,-4258⟩) (.leaf ⟨4187,6705,1285,-923,-4162⟩) (.leaf ⟨4191,6609,1573,-994,-4292⟩)) (.branch (.leaf ⟨4202,6415,1790,-1129,-4396⟩) (.leaf ⟨4204,6203,2065,-1190,-4539⟩) (.leaf ⟨4195,6464,1855,-1059,-4427⟩) (.leaf ⟨4197,6269,2128,-1118,-4568⟩)) (.branch (.leaf ⟨4179,6694,1349,-860,-4198⟩) (.leaf ⟨4184,6619,1636,-928,-4326⟩) (.leaf ⟨4171,6661,1409,-799,-4233⟩) (.leaf ⟨4175,6607,1697,-864,-4358⟩)) (.branch (.leaf ⟨4187,6495,1919,-991,-4458⟩) (.leaf ⟨4190,6320,2191,-1047,-4595⟩) (.leaf ⟨4179,6505,1980,-924,-4487⟩) (.leaf ⟨4182,6353,2254,-978,-4622⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212020 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4137,6427,354,-442,-3827⟩) (.leaf ⟨4144,6511,621,-522,-3929⟩) (.leaf ⟨4127,6326,417,-393,-3867⟩) (.leaf ⟨4134,6413,681,-470,-3968⟩)) (.branch (.leaf ⟨4150,6572,897,-598,-4037⟩) (.leaf ⟨4156,6607,1179,-671,-4149⟩) (.leaf ⟨4141,6480,953,-544,-4073⟩) (.leaf ⟨4147,6524,1233,-614,-4183⟩)) (.branch (.leaf ⟨4117,6219,476,-344,-3906⟩) (.leaf ⟨4124,6307,737,-419,-4005⟩) (.leaf ⟨4107,6108,533,-296,-3944⟩) (.leaf ⟨4114,6196,790,-369,-4041⟩)) (.branch (.leaf ⟨4131,6378,1006,-491,-4108⟩) (.leaf ⟨4137,6428,1284,-558,-4217⟩) (.leaf ⟨4121,6269,1056,-438,-4143⟩) (.leaf ⟨4127,6323,1330,-503,-4249⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212021 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2688,2752⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4162,6609,1466,-738,-4266⟩) (.leaf ⟨4167,6573,1754,-801,-4388⟩) (.leaf ⟨4153,6538,1519,-679,-4298⟩) (.leaf ⟨4158,6519,1806,-740,-4418⟩)) (.branch (.leaf ⟨4171,6493,2038,-859,-4515⟩) (.leaf ⟨4175,6365,2314,-911,-4647⟩) (.leaf ⟨4163,6459,2091,-795,-4542⟩) (.leaf ⟨4166,6354,2369,-845,-4671⟩)) (.branch (.leaf ⟨4143,6453,1567,-621,-4329⟩) (.leaf ⟨4149,6447,1853,-679,-4446⟩) (.leaf ⟨4134,6355,1611,-564,-4359⟩) (.leaf ⟨4139,6360,1895,-620,-4474⟩)) (.branch (.leaf ⟨4154,6405,2138,-732,-4568⟩) (.leaf ⟨4158,6322,2419,-780,-4693⟩) (.leaf ⟨4145,6333,2180,-671,-4593⟩) (.leaf ⟨4149,6269,2462,-717,-4715⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212022 : BoxCovered ⟨⟨-2048,-1920⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4097,5994,586,-249,-3981⟩) (.leaf ⟨4104,6081,840,-320,-4076⟩) (.leaf ⟨4086,5879,637,-203,-4016⟩) (.leaf ⟨4093,5964,886,-272,-4110⟩)) (.branch (.leaf ⟨4111,6154,1102,-387,-4176⟩) (.leaf ⟨4117,6211,1373,-450,-4280⟩) (.leaf ⟨4100,6036,1145,-336,-4207⟩) (.leaf ⟨4107,6093,1412,-397,-4309⟩)) (.branch (.leaf ⟨4076,5763,685,-158,-4050⟩) (.leaf ⟨4083,5845,930,-224,-4142⟩) (.leaf ⟨4066,5648,731,-113,-4084⟩) (.leaf ⟨4072,5727,972,-178,-4174⟩)) (.branch (.leaf ⟨4090,5916,1185,-287,-4238⟩) (.leaf ⟨4097,5973,1448,-346,-4338⟩) (.leaf ⟨4079,5795,1222,-238,-4268⟩) (.leaf ⟨4086,5850,1480,-295,-4366⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box212023 : BoxCovered ⟨⟨-1920,-1792⟩,⟨2752,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4124,6247,1650,-508,-4388⟩) (.leaf ⟨4130,6261,1932,-562,-4500⟩) (.leaf ⟨4114,6133,1686,-454,-4415⟩) (.leaf ⟨4120,6152,1965,-506,-4525⟩)) (.leaf ⟨4237,6181,2375,-604,-4687⟩) (.leaf ⟨4206,5967,1869,-399,-4508⟩) (.leaf ⟨4220,5973,2426,-488,-4728⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21000 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2048,2176⟩⟩ :=
  covered_branch box210000 box210001 box210002 box210003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21001 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2048,2176⟩⟩ :=
  covered_branch box210010 box210011 box210012 box210013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21002 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2176,2304⟩⟩ :=
  covered_branch box210020 box210021 box210022 box210023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21003 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2176,2304⟩⟩ :=
  covered_branch box210030 box210031 box210032 box210033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21010 : BoxCovered ⟨⟨-1536,-1280⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,-1361,-7065⟩) (.leaf ⟨4381,0,0,-1501,-7966⟩) (.leaf ⟨4381,0,0,-1843,-6926⟩) (.leaf ⟨4381,0,0,-1959,-7811⟩)) (.branch (.leaf ⟨4381,0,0,-1627,-8908⟩) (.leaf ⟨4376,3972,5372,-1712,-9892⟩) (.leaf ⟨4378,4019,5149,-2037,-8738⟩) (.leaf ⟨4370,3894,5311,-2070,-9703⟩)) (.branch (.leaf ⟨4381,0,0,-2302,-6789⟩) (.leaf ⟨4381,0,0,-2396,-7651⟩) (.leaf ⟨4381,0,0,-2728,-6657⟩) (.leaf ⟨4374,3991,4874,-2763,-7503⟩)) (.branch (.leaf ⟨4371,3943,5090,-2405,-8566⟩) (.leaf ⟨4363,3815,5248,-2405,-9501⟩) (.leaf ⟨4364,3867,5028,-2748,-8387⟩) (.leaf ⟨4356,3737,5182,-2718,-9288⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21011 : BoxCovered ⟨⟨-1280,-1024⟩,⟨2048,2176⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4370,3841,5539,0,0⟩) (.leaf ⟨4366,3696,5704,0,0⟩) (.leaf ⟨4364,3761,5474,-2103,-10686⟩) (.leaf ⟨4360,3619,5638,0,0⟩)) (.leaf ⟨4381,0,0,-2163,-13366⟩) (.branch (.leaf ⟨4357,3681,5407,-2399,-10449⟩) (.leaf ⟨4353,3540,5568,0,0⟩) (.leaf ⟨4351,3602,5339,-2681,-10197⟩) (.leaf ⟨4347,3460,5497,-2623,-11109⟩)) (.leaf ⟨4381,0,0,-2564,-12632⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21012 : BoxCovered ⟨⟨-1536,-1280⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4379,4039,4646,-3093,-6538⟩) (.leaf ⟨4367,3918,4815,-3088,-7359⟩) (.leaf ⟨4371,3970,4599,-3354,-6441⟩) (.leaf ⟨4359,3845,4753,-3343,-7225⟩)) (.branch (.leaf ⟨4357,3791,4964,-3054,-8207⟩) (.leaf ⟨4349,3660,5116,-2996,-9071⟩) (.leaf ⟨4349,3717,4899,-3294,-8034⟩) (.leaf ⟨4342,3584,5048,-3216,-8858⟩)) (.branch (.leaf ⟨4363,3899,4547,-3517,-6363⟩) (.leaf ⟨4351,3773,4689,-3505,-7107⟩) (.leaf ⟨4354,3829,4484,-3561,-6308⟩) (.leaf ⟨4342,3702,4625,-3548,-7011⟩)) (.branch (.leaf ⟨4341,3643,4834,-3444,-7876⟩) (.leaf ⟨4334,3510,4981,-3343,-8659⟩) (.leaf ⟨4333,3571,4768,-3481,-7738⟩) (.leaf ⟨4326,3436,4913,-3356,-8479⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21013 : BoxCovered ⟨⟨-1280,-1024⟩,⟨2176,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4344,3524,5269,-2922,-9941⟩) (.leaf ⟨4340,3382,5425,-2819,-10808⟩) (.leaf ⟨4336,3447,5200,-3101,-9687⟩) (.leaf ⟨4333,3305,5352,-2949,-10510⟩)) (.leaf ⟨4381,0,0,-2743,-11875⟩) (.branch (.leaf ⟨4329,3372,5130,-3193,-9445⟩) (.leaf ⟨4326,3229,5280,-2984,-10224⟩) (.leaf ⟨4321,3298,5059,-3168,-9223⟩) (.leaf ⟨4318,3154,5207,-2904,-9959⟩)) (.leaf ⟨4381,0,0,-2486,-11176⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2304,2432⟩⟩ :=
  covered_branch box210200 box210201 box210202 box210203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2304,2432⟩⟩ :=
  covered_branch box210210 box210211 box210212 box210213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2432,2560⟩⟩ :=
  covered_branch box210220 box210221 box210222 box210223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4281,5116,1915,-2270,-4268⟩) (.leaf ⟨4280,4910,2281,-2358,-4470⟩) (.leaf ⟨4275,5165,1938,-2178,-4312⟩) (.leaf ⟨4274,4947,2295,-2263,-4510⟩)) (.branch (.leaf ⟨4279,4681,2650,-2438,-4680⟩) (.leaf ⟨4276,4429,3022,-2508,-4899⟩) (.leaf ⟨4273,4704,2655,-2338,-4715⟩) (.leaf ⟨4270,4439,3016,-2404,-4928⟩)) (.branch (.leaf ⟨4268,5217,1962,-2087,-4355⟩) (.leaf ⟨4268,4986,2309,-2167,-4548⟩) (.leaf ⟨4262,5271,1986,-1996,-4395⟩) (.leaf ⟨4261,5029,2324,-2073,-4584⟩)) (.leaf ⟨4324,4606,2833,-2223,-4866⟩)) (.branch (.leaf ⟨4328,4024,3553,-2543,-5251⟩) (.leaf ⟨4317,3619,4026,-2610,-5728⟩) (.leaf ⟨4317,4007,3505,-2323,-5292⟩) (.leaf ⟨4306,3552,3961,-2378,-5745⟩)) (.branch (.branch (.leaf ⟨4256,5330,2011,-1906,-4434⟩) (.leaf ⟨4255,5076,2339,-1979,-4619⟩) (.leaf ⟨4249,5392,2038,-1818,-4472⟩) (.leaf ⟨4249,5127,2355,-1887,-4652⟩)) (.leaf ⟨4314,4662,2829,-2024,-4923⟩) (.branch (.leaf ⟨4243,5459,2067,-1731,-4507⟩) (.leaf ⟨4243,5184,2374,-1797,-4684⟩) (.leaf ⟨4237,5532,2099,-1646,-4541⟩) (.leaf ⟨4236,5246,2396,-1708,-4714⟩)) (.leaf ⟨4304,4742,2830,-1833,-4973⟩)) (.branch (.leaf ⟨4306,4007,3452,-2111,-5328⟩) (.leaf ⟨4294,3485,3895,-2155,-5757⟩) (.leaf ⟨4295,4032,3399,-1909,-5358⟩) (.leaf ⟨4281,3419,3829,-1942,-5765⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21030 : BoxCovered ⟨⟨-1536,-1280⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4345,3760,4420,-3490,-6273⟩) (.leaf ⟨4333,3631,4560,-3475,-6936⟩) (.leaf ⟨4335,3691,4356,-3329,-6255⟩) (.leaf ⟨4324,3561,4494,-3310,-6879⟩)) (.branch (.leaf ⟨4324,3499,4701,-3398,-7622⟩) (.leaf ⟨4317,3364,4844,-3253,-8321⟩) (.leaf ⟨4315,3428,4634,-3222,-7525⟩) (.leaf ⟨4308,3292,4776,-3061,-8182⟩)) (.branch (.leaf ⟨4325,3623,4291,-3113,-6245⟩) (.leaf ⟨4314,3492,4428,-3085,-6833⟩) (.leaf ⟨4315,3555,4226,-2871,-6238⟩) (.leaf ⟨4304,3423,4362,-2835,-6792⟩)) (.branch (.leaf ⟨4305,3358,4567,-2988,-7440⟩) (.leaf ⟨4299,3222,4707,-2817,-8056⟩) (.leaf ⟨4296,3289,4499,-2730,-7362⟩) (.leaf ⟨4290,3152,4638,-2553,-7938⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21031 : BoxCovered ⟨⟨-1280,-1024⟩,⟨2304,2432⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4313,3225,4989,-3035,-9022⟩) (.leaf ⟨4311,3081,5134,-2729,-9714⟩) (.leaf ⟨4305,3153,4918,-2821,-8840⟩) (.leaf ⟨4303,3009,5061,-2490,-9488⟩)) (.leaf ⟨4376,2817,5314,-1952,-10554⟩) (.branch (.leaf ⟨4296,3082,4847,-2565,-8672⟩) (.leaf ⟨4294,2938,4988,-2224,-9275⟩) (.leaf ⟨4287,3012,4776,-2297,-8513⟩) (.leaf ⟨4286,2868,4915,-1957,-9073⟩)) (.leaf ⟨4365,2672,5162,-1409,-9993⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21032 : BoxCovered ⟨⟨-1536,-1280⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4304,3488,4160,-2624,-6230⟩) (.leaf ⟨4293,3355,4296,-2579,-6751⟩) (.leaf ⟨4293,3420,4094,-2382,-6219⟩) (.leaf ⟨4283,3288,4229,-2330,-6710⟩)) (.branch (.leaf ⟨4286,3221,4432,-2469,-7286⟩) (.leaf ⟨4281,3083,4568,-2289,-7825⟩) (.leaf ⟨4275,3153,4364,-2216,-7211⟩) (.leaf ⟨4271,3015,4499,-2035,-7715⟩)) (.branch (.leaf ⟨4281,3353,4028,-2150,-6205⟩) (.leaf ⟨4271,3220,4162,-2092,-6667⟩) (.leaf ⟨4269,3287,3962,-1930,-6187⟩) (.leaf ⟨4260,3154,4095,-1866,-6622⟩)) (.branch (.leaf ⟨4265,3086,4296,-1975,-7137⟩) (.leaf ⟨4261,2948,4430,-1795,-7607⟩) (.leaf ⟨4254,3019,4228,-1748,-7062⟩) (.leaf ⟨4250,2882,4360,-1570,-7502⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21033 : BoxCovered ⟨⟨-1280,-1024⟩,⟨2432,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4278,2943,4705,-2034,-8360⟩) (.leaf ⟨4278,2799,4842,-1700,-8880⟩) (.leaf ⟨4268,2875,4634,-1784,-8213⟩) (.leaf ⟨4270,2732,4769,-1459,-8694⟩)) (.leaf ⟨4353,2518,5020,-937,-9482⟩) (.leaf ⟨4340,2704,4594,-1292,-8218⟩) (.leaf ⟨4339,2309,4925,-540,-9017⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2560,2688⟩⟩ :=
  covered_branch box212000 box212001 box212002 box212003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4231,5609,2135,-1562,-4573⟩) (.leaf ⟨4230,5315,2421,-1622,-4742⟩) (.leaf ⟨4224,5691,2176,-1481,-4604⟩) (.leaf ⟨4224,5390,2451,-1537,-4769⟩)) (.leaf ⟨4294,4850,2843,-1651,-5017⟩) (.leaf ⟨4292,5670,2378,-1388,-4727⟩) (.leaf ⟨4286,4990,2878,-1477,-5056⟩)) (.branch (.leaf ⟨4283,3484,3631,-1716,-5383⟩) (.leaf ⟨4269,3353,3764,-1741,-5768⟩) (.leaf ⟨4269,3418,3565,-1533,-5404⟩) (.leaf ⟨4255,3286,3698,-1550,-5768⟩)) (.branch (.leaf ⟨4284,5842,2483,-1233,-4776⟩) (.leaf ⟨4272,3482,3366,-1312,-5090⟩) (.leaf ⟨4276,3546,3165,-1084,-4821⟩) (.leaf ⟨4257,3415,3301,-1155,-5120⟩)) (.branch (.leaf ⟨4255,3351,3500,-1359,-5421⟩) (.leaf ⟨4242,3220,3632,-1370,-5765⟩) (.leaf ⟨4241,3285,3434,-1194,-5434⟩) (.leaf ⟨4228,3154,3567,-1199,-5760⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2688,2816⟩⟩ :=
  covered_branch box212020 box212021 box212022 box212023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4260,3478,3100,-942,-4862⟩) (.leaf ⟨4241,3348,3235,-1005,-5146⟩) (.leaf ⟨4243,3409,3034,-807,-4898⟩) (.leaf ⟨4225,3280,3171,-863,-5169⟩)) (.branch (.leaf ⟨4226,3218,3369,-1039,-5444⟩) (.leaf ⟨4213,3089,3502,-1039,-5752⟩) (.leaf ⟨4210,3152,3305,-891,-5451⟩) (.leaf ⟨4199,3023,3437,-887,-5742⟩)) (.branch (.leaf ⟨4226,3341,2970,-679,-4931⟩) (.leaf ⟨4209,3213,3107,-729,-5188⟩) (.leaf ⟨4208,3271,2906,-556,-4961⟩) (.leaf ⟨4192,3145,3043,-600,-5205⟩)) (.branch (.leaf ⟨4195,3085,3241,-751,-5456⟩) (.leaf ⟨4184,2957,3373,-743,-5731⟩) (.leaf ⟨4179,3019,3177,-619,-5459⟩) (.leaf ⟨4169,2892,3309,-608,-5719⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21220 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4055,5533,773,-70,-4116⟩) (.leaf ⟨4062,5609,1011,-132,-4205⟩) (.leaf ⟨4045,5420,814,-27,-4148⟩) (.leaf ⟨4052,5492,1047,-87,-4235⟩)) (.leaf ⟨4170,5641,1398,-195,-4358⟩) (.leaf ⟨4133,5287,983,7,-4235⟩) (.leaf ⟨4150,5400,1452,-102,-4411⟩)) (.branch (.leaf ⟨4187,5720,1916,-295,-4555⟩) (.leaf ⟨4201,5735,2458,-378,-4766⟩) (.leaf ⟨4167,5470,1952,-195,-4600⟩) (.leaf ⟨4181,5486,2476,-272,-4801⟩)) (.branch (.leaf ⟨4114,5066,1046,90,-4291⟩) (.leaf ⟨4131,5165,1498,-12,-4460⟩) (.leaf ⟨4095,4852,1102,170,-4344⟩) (.leaf ⟨4112,4937,1537,73,-4506⟩)) (.branch (.leaf ⟨4146,5224,1979,-100,-4641⟩) (.leaf ⟨4160,5235,2483,-171,-4833⟩) (.leaf ⟨4126,4985,1998,-9,-4679⟩) (.leaf ⟨4139,4989,2482,-75,-4863⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21221 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4190,3202,2843,-440,-4988⟩) (.leaf ⟨4175,3077,2980,-479,-5220⟩) (.leaf ⟨4172,3133,2782,-329,-5012⟩) (.leaf ⟨4157,3010,2919,-364,-5233⟩)) (.branch (.leaf ⟨4162,2953,3114,-493,-5460⟩) (.leaf ⟨4153,2827,3246,-481,-5706⟩) (.leaf ⟨4146,2886,3052,-375,-5460⟩) (.leaf ⟨4138,2762,3183,-361,-5692⟩)) (.branch (.leaf ⟨4153,3063,2721,-223,-5034⟩) (.leaf ⟨4140,2942,2857,-255,-5244⟩) (.leaf ⟨4134,2994,2661,-123,-5054⟩) (.leaf ⟨4122,2875,2797,-151,-5253⟩)) (.branch (.leaf ⟨4129,2820,2991,-263,-5459⟩) (.leaf ⟨4122,2698,3121,-247,-5678⟩) (.leaf ⟨4112,2755,2930,-157,-5457⟩) (.leaf ⟨4106,2634,3060,-140,-5664⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21222 : BoxCovered ⟨⟨-2048,-1792⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4077,4646,1150,246,-4394⟩) (.leaf ⟨4092,4718,1568,155,-4550⟩) (.leaf ⟨4058,4447,1192,320,-4442⟩) (.leaf ⟨4073,4508,1593,234,-4591⟩)) (.branch (.leaf ⟨4106,4755,2010,78,-4715⟩) (.leaf ⟨4118,4750,2473,17,-4890⟩) (.leaf ⟨4086,4534,2017,161,-4749⟩) (.leaf ⟨4098,4520,2460,104,-4916⟩)) (.branch (.leaf ⟨4039,4256,1227,391,-4486⟩) (.leaf ⟨4053,4306,1613,309,-4629⟩) (.leaf ⟨4020,4073,1257,458,-4529⟩) (.leaf ⟨4034,4112,1627,381,-4666⟩)) (.branch (.leaf ⟨4066,4322,2018,241,-4781⟩) (.leaf ⟨4077,4300,2442,187,-4940⟩) (.leaf ⟨4046,4119,2015,317,-4811⟩) (.leaf ⟨4057,4090,2420,266,-4962⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box21223 : BoxCovered ⟨⟨-1792,-1536⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4115,2925,2602,-28,-5073⟩) (.leaf ⟨4104,2808,2738,-53,-5261⟩) (.leaf ⟨4096,2856,2544,63,-5089⟩) (.leaf ⟨4085,2741,2680,40,-5268⟩)) (.branch (.leaf ⟨4095,2689,2870,-57,-5454⟩) (.leaf ⟨4090,2570,2999,-40,-5649⟩) (.leaf ⟨4078,2624,2811,37,-5451⟩) (.leaf ⟨4073,2506,2939,55,-5635⟩)) (.branch (.leaf ⟨4076,2787,2487,149,-5105⟩) (.leaf ⟨4067,2674,2622,128,-5274⟩) (.leaf ⟨4057,2718,2432,231,-5119⟩) (.leaf ⟨4048,2608,2566,212,-5280⟩)) (.branch (.leaf ⟨4061,2559,2753,126,-5447⟩) (.leaf ⟨4057,2443,2880,144,-5620⟩) (.leaf ⟨4043,2495,2696,211,-5443⟩) (.leaf ⟨4040,2381,2822,228,-5607⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2100 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2048,2304⟩⟩ :=
  covered_branch box21000 box21001 box21002 box21003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2101 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2048,2304⟩⟩ :=
  covered_branch box21010 box21011 box21012 box21013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2102 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2304,2560⟩⟩ :=
  covered_branch box21020 box21021 box21022 box21023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2103 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2304,2560⟩⟩ :=
  covered_branch box21030 box21031 box21032 box21033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2120 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2560,2816⟩⟩ :=
  covered_branch box21200 box21201 box21202 box21203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2121 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4257,3221,3896,-1722,-6167⟩) (.leaf ⟨4248,3088,4028,-1654,-6576⟩) (.leaf ⟨4244,3155,3830,-1526,-6145⟩) (.leaf ⟨4236,3022,3961,-1455,-6529⟩)) (.branch (.leaf ⟨4243,2953,4160,-1535,-6989⟩) (.leaf ⟨4239,2816,4291,-1360,-7399⟩) (.leaf ⟨4231,2887,4092,-1335,-6916⟩) (.leaf ⟨4228,2751,4222,-1164,-7298⟩)) (.branch (.leaf ⟨4231,3089,3764,-1341,-6120⟩) (.leaf ⟨4224,2956,3894,-1268,-6482⟩) (.leaf ⟨4218,3023,3698,-1166,-6095⟩) (.leaf ⟨4211,2891,3828,-1092,-6434⟩)) (.branch (.leaf ⟨4219,2822,4024,-1149,-6843⟩) (.leaf ⟨4217,2686,4153,-981,-7200⟩) (.leaf ⟨4207,2758,3957,-975,-6773⟩) (.leaf ⟨4206,2622,4085,-811,-7105⟩))) (.branch (.leaf ⟨4325,2570,4458,-895,-7920⟩) (.leaf ⟨4324,1972,4973,-207,-8596⟩) (.leaf ⟨4310,2445,4310,-555,-7645⟩) (.leaf ⟨4309,1562,5216,70,-8217⟩)) (.branch (.branch (.leaf ⟨4204,2958,3632,-1003,-6068⟩) (.leaf ⟨4198,2827,3762,-928,-6386⟩) (.leaf ⟨4190,2893,3567,-848,-6040⟩) (.leaf ⟨4185,2763,3696,-774,-6339⟩)) (.branch (.leaf ⟨4195,2694,3890,-812,-6703⟩) (.leaf ⟨4195,2559,4017,-653,-7014⟩) (.leaf ⟨4182,2630,3823,-660,-6636⟩) (.leaf ⟨4184,2496,3949,-506,-6925⟩)) (.branch (.leaf ⟨4176,2829,3502,-703,-6011⟩) (.leaf ⟨4172,2699,3630,-629,-6292⟩) (.leaf ⟨4162,2765,3438,-567,-5983⟩) (.leaf ⟨4158,2636,3565,-493,-6247⟩)) (.branch (.leaf ⟨4169,2567,3757,-518,-6570⟩) (.leaf ⟨4173,2434,3881,-369,-6839⟩) (.leaf ⟨4157,2505,3691,-385,-6506⟩) (.leaf ⟨4162,2372,3814,-242,-6757⟩))) (.branch (.leaf ⟨4294,2321,4169,-265,-7392⟩) (.leaf ⟨4296,1200,5635,301,-7875⟩) (.leaf ⟨4278,2199,4030,-17,-7162⟩) (.leaf ⟨4286,1917,4268,493,-7569⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2122 : BoxCovered ⟨⟨-2048,-1536⟩,⟨2816,3072⟩⟩ :=
  covered_branch box21220 box21221 box21222 box21223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2123 : BoxCovered ⟨⟨-1536,-1024⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4147,2701,3374,-439,-5954⟩) (.leaf ⟨4144,2573,3501,-366,-6202⟩) (.leaf ⟨4133,2637,3311,-318,-5926⟩) (.leaf ⟨4130,2510,3437,-247,-6158⟩)) (.branch (.leaf ⟨4145,2443,3625,-262,-6445⟩) (.leaf ⟨4150,2311,3747,-124,-6679⟩) (.leaf ⟨4133,2382,3560,-146,-6385⟩) (.leaf ⟨4139,2251,3681,-14,-6603⟩)) (.branch (.leaf ⟨4117,2574,3248,-205,-5898⟩) (.leaf ⟨4116,2448,3373,-136,-6116⟩) (.leaf ⟨4102,2511,3186,-99,-5870⟩) (.leaf ⟨4103,2387,3310,-32,-6075⟩)) (.branch (.leaf ⟨4121,2321,3495,-38,-6328⟩) (.leaf ⟨4127,2191,3616,88,-6531⟩) (.leaf ⟨4109,2260,3431,62,-6273⟩) (.leaf ⟨4116,2132,3550,183,-6462⟩))) (.branch (.leaf ⟨4262,2080,3893,194,-6953⟩) (.leaf ⟨4271,1802,4125,652,-7295⟩) (.leaf ⟨4245,1963,3758,374,-6764⟩) (.leaf ⟨4256,1690,3984,784,-7052⟩)) (.branch (.branch (.leaf ⟨4087,2449,3125,1,-5844⟩) (.leaf ⟨4090,2326,3248,66,-6035⟩) (.leaf ⟨4071,2387,3064,95,-5818⟩) (.leaf ⟨4077,2265,3186,158,-5997⟩)) (.branch (.leaf ⟨4096,2201,3368,156,-6221⟩) (.leaf ⟨4104,2073,3486,271,-6397⟩) (.leaf ⟨4084,2141,3305,244,-6170⟩) (.leaf ⟨4092,2015,3422,353,-6334⟩)) (.branch (.leaf ⟨4058,2325,3004,183,-5793⟩) (.leaf ⟨4064,2205,3125,243,-5961⟩) (.leaf ⟨4044,2264,2945,266,-5768⟩) (.leaf ⟨4051,2146,3065,323,-5926⟩)) (.branch (.leaf ⟨4072,2083,3243,325,-6123⟩) (.leaf ⟨4080,1958,3359,430,-6275⟩) (.leaf ⟨4059,2025,3182,401,-6077⟩) (.leaf ⟨4069,1901,3296,500,-6219⟩))) (.branch (.leaf ⟨4228,1849,3625,527,-6595⟩) (.leaf ⟨4241,1580,3846,892,-6835⟩) (.leaf ⟨4210,1738,3495,657,-6443⟩) (.leaf ⟨4223,433,6855,980,-6644⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2130 : BoxCovered ⟨⟨-1024,-512⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4307,642,5580,698,-9109⟩) (.leaf ⟨4315,-978,5667,1785,-9383⟩) (.leaf ⟨4289,254,5785,879,-8636⟩) (.leaf ⟨4311,-1281,5842,1837,-8840⟩)) (.branch (.leaf ⟨4331,-2611,5103,2992,-9353⟩) (.leaf ⟨4305,-4000,282,4230,-8970⟩) (.leaf ⟨4326,-2826,5307,2888,-8775⟩) (.leaf ⟨4297,-3973,317,3956,-8405⟩)) (.branch (.leaf ⟨4279,-92,6102,1022,-8216⟩) (.leaf ⟨4308,-1571,6098,1865,-8364⟩) (.leaf ⟨4282,-379,6553,1134,-7845⟩) (.leaf ⟨4308,-1840,6455,1874,-7948⟩)) (.branch (.leaf ⟨4320,-3053,5562,2780,-8275⟩) (.leaf ⟨4288,-3942,355,3700,-7921⟩) (.leaf ⟨4316,-3287,5886,2670,-7842⟩) (.leaf ⟨4277,-3906,396,3464,-7505⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2131 : BoxCovered ⟨⟨-512,0⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.leaf ⟨4312,-3899,210,5638,-7476⟩) (.leaf ⟨4263,-3839,72,0,0⟩) (.leaf ⟨4295,-3826,259,4703,-6716⟩) (.leaf ⟨4236,-3759,88,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2132 : BoxCovered ⟨⟨-1024,-512⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4287,-583,7111,1220,-7518⟩) (.leaf ⟨4309,-2069,6909,1870,-7585⟩) (.leaf ⟨4275,1404,4202,1285,-7230⟩) (.leaf ⟨4300,1107,4411,1854,-7268⟩)) (.branch (.leaf ⟨4315,-3513,6285,2561,-7467⟩) (.leaf ⟨4266,-3864,438,3244,-7148⟩) (.leaf ⟨4313,-3692,6691,2454,-7143⟩) (.leaf ⟨4253,-3817,482,3041,-6843⟩)) (.branch (.leaf ⟨4262,1299,4058,1334,-6976⟩) (.leaf ⟨4289,1006,4261,1831,-6992⟩) (.leaf ⟨4235,-867,7122,1369,-6754⟩) (.leaf ⟨4264,-2264,7079,1801,-6753⟩)) (.branch (.leaf ⟨4303,-3755,6883,2350,-6864⟩) (.leaf ⟨4239,-3763,528,2854,-6582⟩) (.leaf ⟨4276,-3671,6678,2250,-6623⟩) (.leaf ⟨4223,-3702,574,2681,-6359⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2133 : BoxCovered ⟨⟨-512,0⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.leaf ⟨4274,-3735,312,3953,-6175⟩) (.leaf ⟨4203,-3663,105,0,0⟩) (.branch (.leaf ⟨4185,-3683,412,3299,-6147⟩) (.leaf ⟨4146,-3627,295,0,0⟩) (.leaf ⟨4166,-3622,446,3058,-5962⟩) (.leaf ⟨4124,-3566,318,3345,-5447⟩)) (.leaf ⟨4165,-3549,123,3712,-4515⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box210 : BoxCovered ⟨⟨-2048,-1024⟩,⟨2048,2560⟩⟩ :=
  covered_branch box2100 box2101 box2102 box2103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box211 : BoxCovered ⟨⟨-1024,0⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4381,0,0,-2069,-15502⟩) (.leaf ⟨4366,-134,4847,0,0⟩) (.leaf ⟨4381,0,0,-2038,-14457⟩) (.leaf ⟨4363,143,5180,0,0⟩)) (.branch (.leaf ⟨4362,-4131,92,0,0⟩) (.leaf ⟨4342,-4099,88,0,0⟩) (.leaf ⟨4362,-4131,110,0,0⟩) (.leaf ⟨4340,-4094,104,0,0⟩)) (.branch (.leaf ⟨4381,0,0,-1667,-13439⟩) (.leaf ⟨4359,263,5362,456,-14657⟩) (.leaf ⟨4381,0,0,-1118,-12505⟩) (.leaf ⟨4352,243,5440,865,-13474⟩)) (.branch (.leaf ⟨4361,-4129,131,0,0⟩) (.leaf ⟨4337,-4088,122,0,0⟩) (.leaf ⟨4358,-2066,4167,3258,-13878⟩) (.leaf ⟨4333,-4079,142,0,0⟩))) (.branch (.leaf ⟨4348,-4055,73,0,0⟩) (.leaf ⟨4327,-4024,27,0,0⟩) (.leaf ⟨4343,-4035,116,0,0⟩) (.leaf ⟨4317,-3994,35,0,0⟩)) (.branch (.branch (.leaf ⟨4371,2087,5599,-598,-11666⟩) (.leaf ⟨4343,110,5464,1177,-12431⟩) (.leaf ⟨4358,1815,5498,-165,-10913⟩) (.leaf ⟨4333,-106,5473,1410,-11515⟩)) (.branch (.leaf ⟨4354,-2058,4422,3265,-12697⟩) (.leaf ⟨4329,-4069,165,0,0⟩) (.leaf ⟨4349,-2125,4614,3232,-11674⟩) (.leaf ⟨4325,-4057,190,0,0⟩)) (.branch (.leaf ⟨4343,1461,5447,187,-10241⟩) (.leaf ⟨4327,-375,5497,1581,-10710⟩) (.leaf ⟨4325,1055,5471,470,-9642⟩) (.leaf ⟨4321,-672,5557,1703,-10003⟩)) (.branch (.leaf ⟨4343,-2250,4776,3170,-10787⟩) (.leaf ⟨4319,-4041,218,4835,-10396⟩) (.leaf ⟨4337,-2416,4932,3087,-10019⟩) (.leaf ⟨4313,-4022,249,4523,-9629⟩))) (.branch (.leaf ⟨4336,-4000,130,8281,-10028⟩) (.leaf ⟨4303,-3954,46,0,0⟩) (.leaf ⟨4326,-3956,167,6808,-8539⟩) (.leaf ⟨4286,-3921,59,0,0⟩))), by decide +kernel⟩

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
theorem box21 : BoxCovered ⟨⟨-2048,0⟩,⟨2048,3072⟩⟩ :=
  covered_branch box210 box211 box212 box213

end EHP.Certificates.SepticCriticalPairs.SmallTop
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.SmallTop.caps j := by unfold EHP.Certificates.SepticCriticalPairs.SmallTop.caps; split <;> norm_num
  have inside : (⟨⟨-2048,0⟩,⟨2048,3072⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.SmallTop.box21
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.SmallTop.caps, Finset.sum_range_succ] at h ⊢
  exact h

