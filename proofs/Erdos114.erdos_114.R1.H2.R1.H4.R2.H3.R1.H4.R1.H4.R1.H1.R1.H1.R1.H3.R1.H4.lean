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
theorem box23000 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4001,3896,1282,524,-4569⟩) (.leaf ⟨4015,3926,1637,450,-4701⟩) (.leaf ⟨3983,3727,1302,586,-4608⟩) (.leaf ⟨3995,3749,1642,516,-4733⟩)) (.branch (.leaf ⟨4026,3925,2008,389,-4839⟩) (.leaf ⟨4036,3889,2394,341,-4983⟩) (.leaf ⟨4006,3740,1997,458,-4865⟩) (.leaf ⟨4016,3698,2366,413,-5003⟩)) (.branch (.leaf ⟨3964,3565,1318,646,-4644⟩) (.leaf ⟨3976,3578,1644,579,-4765⟩) (.leaf ⟨3946,3409,1330,703,-4679⟩) (.leaf ⟨3957,3415,1642,640,-4795⟩)) (.branch (.leaf ⟨3987,3563,1983,524,-4891⟩) (.leaf ⟨3996,3516,2335,481,-5022⟩) (.leaf ⟨3967,3394,1967,587,-4915⟩) (.leaf ⟨3976,3342,2302,546,-5039⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23001 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4037,2650,2377,308,-5132⟩) (.leaf ⟨4030,2542,2511,291,-5285⟩) (.leaf ⟨4017,2583,2324,382,-5144⟩) (.leaf ⟨4011,2477,2456,365,-5289⟩)) (.branch (.leaf ⟨4025,2431,2640,290,-5439⟩) (.leaf ⟨4024,2319,2765,307,-5593⟩) (.leaf ⟨4008,2368,2584,365,-5435⟩) (.leaf ⟨4009,2257,2709,382,-5580⟩)) (.branch (.leaf ⟨3997,2516,2272,451,-5156⟩) (.leaf ⟨3992,2412,2403,436,-5293⟩) (.leaf ⟨3977,2449,2221,518,-5167⟩) (.leaf ⟨3973,2348,2351,503,-5297⟩)) (.branch (.leaf ⟨3990,2305,2530,436,-5431⟩) (.leaf ⟨3995,2196,2653,452,-5568⟩) (.leaf ⟨3973,2243,2477,503,-5427⟩) (.leaf ⟨3981,2136,2598,518,-5556⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23002 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3928,3259,1338,758,-4713⟩) (.leaf ⟨3938,3259,1637,697,-4823⟩) (.leaf ⟨3910,3116,1343,811,-4745⟩) (.leaf ⟨3920,3110,1629,752,-4850⟩)) (.branch (.leaf ⟨3948,3233,1947,647,-4938⟩) (.leaf ⟨3956,3176,2267,608,-5056⟩) (.leaf ⟨3929,3079,1926,704,-4960⟩) (.leaf ⟨3936,3019,2230,666,-5073⟩)) (.branch (.leaf ⟨3891,2978,1345,861,-4776⟩) (.leaf ⟨3901,2967,1619,805,-4877⟩) (.leaf ⟨3874,2847,1344,909,-4806⟩) (.leaf ⟨3883,2831,1606,855,-4902⟩)) (.branch (.leaf ⟨3910,2932,1902,758,-4981⟩) (.leaf ⟨3917,2869,2192,722,-5088⟩) (.leaf ⟨3891,2791,1877,810,-5002⟩) (.leaf ⟨3898,2726,2153,775,-5104⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23003 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3957,2384,2172,580,-5178⟩) (.leaf ⟨3955,2284,2300,566,-5300⟩) (.leaf ⟨3938,2319,2123,640,-5188⟩) (.leaf ⟨3936,2221,2250,626,-5304⟩)) (.branch (.leaf ⟨3959,2182,2424,566,-5423⟩) (.leaf ⟨3968,2077,2545,580,-5545⟩) (.leaf ⟨3945,2121,2373,626,-5420⟩) (.leaf ⟨3954,2018,2492,638,-5535⟩)) (.branch (.leaf ⟨3918,2254,2076,696,-5198⟩) (.leaf ⟨3921,2159,2201,683,-5308⟩) (.leaf ⟨3898,2191,2030,750,-5207⟩) (.leaf ⟨3907,2098,2153,736,-5312⟩)) (.branch (.leaf ⟨3931,2061,2323,682,-5417⟩) (.leaf ⟨3938,2314,3367,693,-5525⟩) (.leaf ⟨3915,2359,2993,735,-5415⟩) (.leaf ⟨3918,2175,3266,745,-5517⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3856,2721,1340,955,-4835⟩) (.leaf ⟨3864,2701,1591,903,-4927⟩) (.leaf ⟨3838,2600,1335,999,-4863⟩) (.leaf ⟨3846,2576,1575,948,-4950⟩)) (.branch (.leaf ⟨3872,2658,1850,859,-5021⟩) (.leaf ⟨3879,2216,1858,825,-5119⟩) (.leaf ⟨3854,2530,1822,906,-5041⟩) (.leaf ⟨3858,2152,1816,872,-5133⟩)) (.branch (.leaf ⟨3820,2484,1327,1041,-4890⟩) (.leaf ⟨3828,2457,1557,992,-4973⟩) (.leaf ⟨3803,2373,1318,1082,-4916⟩) (.leaf ⟨3811,2343,1538,1033,-4996⟩)) (.branch (.leaf ⟨3835,2408,1792,951,-5060⟩) (.leaf ⟨3843,2089,1775,918,-5147⟩) (.leaf ⟨3817,2103,1611,993,-5078⟩) (.leaf ⟨3827,2220,1990,961,-5161⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3883,2129,1985,801,-5217⟩) (.leaf ⟨3892,2374,2646,787,-5315⟩) (.leaf ⟨3868,2067,1941,849,-5226⟩) (.leaf ⟨3874,2245,2578,835,-5320⟩)) (.branch (.leaf ⟨3896,2224,2910,785,-5413⟩) (.leaf ⟨3898,2045,3167,794,-5509⟩) (.leaf ⟨3878,2097,2828,832,-5412⟩) (.leaf ⟨3879,1921,3071,839,-5502⟩)) (.branch (.leaf ⟨3851,2243,2272,894,-5236⟩) (.leaf ⟨3856,2123,2512,880,-5324⟩) (.leaf ⟨3834,2125,2218,937,-5245⟩) (.leaf ⟨3839,2007,2446,923,-5329⟩)) (.branch (.leaf ⟨3859,1977,2748,876,-5411⟩) (.leaf ⟨3860,1805,2978,882,-5496⟩) (.leaf ⟨3841,1864,2669,918,-5411⟩) (.leaf ⟨3841,1695,2886,922,-5491⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3786,2267,1307,1120,-4942⟩) (.leaf ⟨3793,2234,1517,1073,-5018⟩) (.leaf ⟨3769,2166,1294,1157,-4967⟩) (.leaf ⟨3777,2130,1495,1111,-5039⟩)) (.branch (.leaf ⟨3802,2182,1731,1033,-5096⟩) (.leaf ⟨3811,2109,1948,1002,-5175⟩) (.leaf ⟨3787,2076,1700,1072,-5114⟩) (.leaf ⟨3795,2003,1906,1040,-5189⟩)) (.branch (.leaf ⟨3752,2043,1256,1192,-4991⟩) (.leaf ⟨3763,2031,1473,1147,-5061⟩) (.leaf ⟨3739,1975,1266,1226,-5015⟩) (.leaf ⟨3749,1936,1449,1181,-5081⟩)) (.branch (.leaf ⟨3772,1976,1668,1108,-5131⟩) (.leaf ⟨3779,1902,1864,1077,-5203⟩) (.leaf ⟨3757,1880,1635,1143,-5149⟩) (.leaf ⟨3764,1806,1822,1112,-5217⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3817,2014,2165,978,-5255⟩) (.leaf ⟨3821,1897,2381,963,-5334⟩) (.leaf ⟨3801,1908,2113,1017,-5264⟩) (.leaf ⟨3804,1793,2317,1001,-5339⟩)) (.branch (.leaf ⟨3823,1756,2592,957,-5411⟩) (.leaf ⟨3823,1592,2797,960,-5486⟩) (.leaf ⟨3806,1655,2517,994,-5412⟩) (.leaf ⟨3805,1495,2710,996,-5483⟩)) (.branch (.leaf ⟨3784,1808,2060,1053,-5274⟩) (.leaf ⟨3787,1694,2254,1037,-5345⟩) (.leaf ⟨3769,1713,2009,1088,-5284⟩) (.leaf ⟨3771,1601,2192,1071,-5351⟩)) (.branch (.leaf ⟨3788,1559,2443,1029,-5414⟩) (.leaf ⟨3788,1403,2626,1029,-5480⟩) (.leaf ⟨3771,1469,2371,1062,-5416⟩) (.leaf ⟨3770,1317,2544,1061,-5479⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3735,1846,1425,1214,-5102⟩) (.outside) (.leaf ⟨3722,1760,1401,1245,-5122⟩)) (.branch (.leaf ⟨3743,1789,1603,1176,-5166⟩) (.leaf ⟨3749,1715,1781,1145,-5231⟩) (.leaf ⟨3729,1702,1570,1207,-5183⟩) (.leaf ⟨3734,1628,1739,1176,-5244⟩)) (.outside) (.branch (.leaf ⟨3715,1619,1537,1237,-5200⟩) (.leaf ⟨3719,1546,1698,1206,-5258⟩) (.outside) (.leaf ⟨3705,1467,1658,1234,-5273⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3753,1623,1958,1121,-5295⟩) (.leaf ⟨3755,1512,2132,1103,-5358⟩) (.leaf ⟨3738,1537,1908,1152,-5305⟩) (.leaf ⟨3739,1429,2073,1134,-5365⟩)) (.branch (.leaf ⟨3755,1383,2301,1093,-5419⟩) (.leaf ⟨3753,1235,2464,1090,-5478⟩) (.leaf ⟨3738,1302,2233,1122,-5423⟩) (.leaf ⟨3736,1158,2386,1118,-5478⟩)) (.branch (.leaf ⟨3722,1456,1858,1181,-5316⟩) (.leaf ⟨3723,1349,2015,1162,-5372⟩) (.leaf ⟨3708,1379,1810,1209,-5327⟩) (.leaf ⟨3708,1274,1958,1189,-5380⟩)) (.branch (.leaf ⟨3722,1226,2166,1150,-5427⟩) (.leaf ⟨3720,1086,2311,1144,-5479⟩) (.leaf ⟨3706,1154,2101,1176,-5432⟩) (.leaf ⟨3704,1018,2238,1168,-5481⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨3712,3840⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box23203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3693,1305,1762,1235,-5339⟩) (.leaf ⟨3692,1203,1902,1215,-5389⟩) (.outside) (.outside)) (.branch (.leaf ⟨3691,1086,2038,1200,-5437⟩) (.leaf ⟨3688,953,2167,1191,-5483⟩) (.leaf ⟨3675,1021,1976,1223,-5444⟩) (.leaf ⟨3672,893,2098,1213,-5487⟩)) (.outside) (.branch (.outside) (.leaf ⟨3656,836,2031,1233,-5491⟩) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2300 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3072,3328⟩⟩ :=
  covered_branch box23000 box23001 box23002 box23003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2301 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4030,2204,2887,343,-5745⟩) (.leaf ⟨4038,2087,3005,398,-5893⟩) (.leaf ⟨4017,2144,2829,416,-5723⟩) (.leaf ⟨4025,2029,2946,468,-5862⟩)) (.branch (.leaf ⟨4047,1967,3121,472,-6034⟩) (.leaf ⟨4057,1845,3234,566,-6166⟩) (.leaf ⟨4035,1910,3061,538,-5993⟩) (.leaf ⟨4042,1884,5319,627,-6116⟩)) (.branch (.leaf ⟨4003,2085,2772,484,-5702⟩) (.leaf ⟨4012,1971,2888,534,-5832⟩) (.leaf ⟨3990,2027,2716,549,-5682⟩) (.leaf ⟨4000,1914,2831,595,-5804⟩)) (.branch (.leaf ⟨4022,1854,3001,600,-5955⟩) (.leaf ⟨4019,1734,5121,683,-6069⟩) (.leaf ⟨4000,1952,4647,657,-5919⟩) (.leaf ⟨3996,1595,4930,736,-6025⟩))) (.branch (.leaf ⟨4193,1630,3366,767,-6308⟩) (.leaf ⟨4174,247,6313,1052,-6476⟩) (.leaf ⟨4166,1042,5409,860,-6190⟩) (.leaf ⟨4124,88,5787,1110,-6328⟩)) (.branch (.branch (.leaf ⟨3977,1969,2661,609,-5664⟩) (.leaf ⟨3980,2117,4195,652,-5777⟩) (.leaf ⟨3959,2235,3767,665,-5646⟩) (.leaf ⟨3958,1974,4053,706,-5753⟩)) (.branch (.leaf ⟨3977,1809,4481,711,-5885⟩) (.leaf ⟨3974,1465,4745,784,-5983⟩) (.leaf ⟨3956,1676,4321,761,-5853⟩) (.leaf ⟨3952,1343,4567,829,-5944⟩)) (.branch (.leaf ⟨3938,2094,3647,718,-5630⟩) (.leaf ⟨3937,1839,3915,756,-5730⟩) (.leaf ⟨3918,1960,3530,768,-5615⟩) (.leaf ⟨3916,1713,3781,803,-5708⟩)) (.branch (.leaf ⟨3935,1551,4166,807,-5823⟩) (.leaf ⟨3930,1231,4395,871,-5908⟩) (.leaf ⟨3913,1435,4016,850,-5795⟩) (.leaf ⟨3909,1126,4230,909,-5874⟩))) (.branch (.leaf ⟨4117,830,4985,939,-6085⟩) (.leaf ⟨4079,-43,5302,1157,-6200⟩) (.leaf ⟨4070,649,4595,1005,-5994⟩) (.leaf ⟨4042,-149,4859,1194,-6088⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2302 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3328,3584⟩⟩ :=
  covered_branch box23020 box23021 box23022 box23023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2303 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3898,1835,3416,814,-5601⟩) (.leaf ⟨3896,1596,3652,846,-5688⟩) (.leaf ⟨3879,1717,3306,858,-5588⟩) (.leaf ⟨3876,1485,3527,887,-5670⟩)) (.branch (.leaf ⟨3893,1326,3872,890,-5769⟩) (.leaf ⟨3888,1029,4071,945,-5843⟩) (.leaf ⟨3872,1225,3732,927,-5746⟩) (.leaf ⟨3867,938,3918,978,-5814⟩)) (.branch (.leaf ⟨3859,1606,3198,899,-5577⟩) (.leaf ⟨3856,1381,3406,925,-5654⟩) (.leaf ⟨3840,1502,3094,937,-5567⟩) (.leaf ⟨3837,1284,3289,961,-5638⟩)) (.branch (.leaf ⟨3852,1130,3598,962,-5724⟩) (.leaf ⟨3847,854,3771,1009,-5787⟩) (.leaf ⟨3833,1042,3468,994,-5704⟩) (.leaf ⟨3827,776,3630,1037,-5762⟩))) (.branch (.leaf ⟨4025,495,4237,1060,-5916⟩) (.leaf ⟨4007,-235,4456,1222,-5992⟩) (.leaf ⟨3980,365,3908,1107,-5849⟩) (.leaf ⟨3973,-303,4089,1244,-5911⟩)) (.branch (.branch (.leaf ⟨3821,1404,2992,973,-5558⟩) (.leaf ⟨3818,1193,3175,994,-5625⟩) (.leaf ⟨3803,1312,2894,1006,-5550⟩) (.leaf ⟨3799,1108,3066,1025,-5612⟩)) (.branch (.leaf ⟨3814,959,3344,1024,-5686⟩) (.leaf ⟨3808,703,3494,1063,-5740⟩) (.leaf ⟨3795,882,3223,1052,-5669⟩) (.leaf ⟨3789,635,3363,1087,-5720⟩)) (.branch (.leaf ⟨3785,1226,2799,1038,-5543⟩) (.leaf ⟨3781,1028,2960,1054,-5602⟩) (.leaf ⟨3767,1145,2706,1067,-5538⟩) (.leaf ⟨3763,953,2858,1081,-5592⟩)) (.branch (.leaf ⟨3776,810,3107,1078,-5655⟩) (.leaf ⟨3770,573,3237,1109,-5702⟩) (.leaf ⟨3758,743,2995,1102,-5642⟩) (.leaf ⟨3751,515,3116,1130,-5686⟩))) (.branch (.leaf ⟨3937,255,3605,1145,-5792⟩) (.leaf ⟨3940,-356,3755,1261,-5842⟩) (.leaf ⟨3896,162,3328,1177,-5746⟩) (.leaf ⟨3908,-397,3450,1273,-5787⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2310 : BoxCovered ⟨⟨-1024,-512⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4196,-935,6546,1392,-6561⟩) (.leaf ⟨4223,-2205,6518,1768,-6545⟩) (.leaf ⟨4157,-984,5974,1406,-6392⟩) (.leaf ⟨4182,-2128,5930,1731,-6366⟩)) (.branch (.leaf ⟨4236,-3495,6191,2154,-6417⟩) (.leaf ⟨4207,-3635,621,2522,-6170⟩) (.leaf ⟨4191,-3290,5630,2062,-6240⟩) (.leaf ⟨4186,-4400,5061,2375,-6010⟩)) (.branch (.leaf ⟨4116,-1014,5445,1414,-6246⟩) (.leaf ⟨4140,-2045,5384,1693,-6212⟩) (.leaf ⟨4077,-1030,4966,1415,-6120⟩) (.leaf ⟨4098,-1958,4889,1654,-6080⟩)) (.branch (.leaf ⟨4148,-3086,5098,1976,-6089⟩) (.leaf ⟨4140,-4078,4575,2240,-5875⟩) (.leaf ⟨4104,-2890,4612,1894,-5962⟩) (.leaf ⟨4095,-3776,4130,2115,-5762⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2311 : BoxCovered ⟨⟨-512,0⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4146,-3555,480,2839,-5808⟩) (.leaf ⟨4101,-3499,341,3076,-5343⟩) (.leaf ⟨4124,-3483,513,2641,-5679⟩) (.leaf ⟨4076,-3428,364,2834,-5259⟩)) (.leaf ⟨4122,-3418,140,3077,-4503⟩) (.branch (.leaf ⟨4101,-3404,545,2461,-5573⟩) (.leaf ⟨4050,-3351,385,2616,-5193⟩) (.leaf ⟨4074,-4565,3452,2297,-5486⟩) (.leaf ⟨4022,-3270,406,2420,-5142⟩)) (.leaf ⟨4074,-3269,157,2569,-4524⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2312 : BoxCovered ⟨⟨-1024,-512⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4040,-1034,4533,1411,-6013⟩) (.leaf ⟨4058,-1871,4445,1615,-5969⟩) (.leaf ⟨4003,-1028,4141,1405,-5922⟩) (.leaf ⟨4019,-1783,4045,1576,-5874⟩)) (.branch (.leaf ⟨4061,-2706,4179,1817,-5854⟩) (.leaf ⟨4051,-3497,3731,2000,-5669⟩) (.leaf ⟨4020,-2533,3790,1744,-5765⟩) (.leaf ⟨4009,-3240,3375,1895,-5593⟩)) (.branch (.leaf ⟨3968,-1015,3786,1395,-5845⟩) (.leaf ⟨3981,-1697,3684,1537,-5796⟩) (.leaf ⟨3934,-996,3464,1384,-5783⟩) (.leaf ⟨3945,-1612,3360,1500,-5732⟩)) (.branch (.leaf ⟨3980,-2371,3442,1676,-5692⟩) (.leaf ⟨3969,-3004,3057,1797,-5532⟩) (.leaf ⟨3942,-2219,3129,1612,-5632⟩) (.leaf ⟨3930,-2786,2773,1708,-5484⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2313 : BoxCovered ⟨⟨-512,0⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4030,-4199,3112,2148,-5416⟩) (.leaf ⟨3994,-3185,426,2243,-5105⟩) (.leaf ⟨3988,-3866,2809,2012,-5362⟩) (.leaf ⟨3958,-4373,2111,2082,-5079⟩)) (.leaf ⟨4021,-3104,171,2161,-4570⟩) (.branch (.leaf ⟨3947,-3562,2539,1889,-5320⟩) (.leaf ⟨3916,-4013,1905,1937,-5063⟩) (.leaf ⟨3908,-3285,2298,1776,-5289⟩) (.leaf ⟨3876,-3688,1722,1805,-5055⟩)) (.leaf ⟨3965,-2925,183,1829,-4633⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2320 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3584,3840⟩⟩ :=
  covered_branch box23200 box23201 box23202 box23203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2321 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3750,1068,2617,1095,-5533⟩) (.leaf ⟨3745,883,2759,1106,-5584⟩) (.leaf ⟨3732,997,2530,1120,-5530⟩) (.leaf ⟨3728,818,2664,1129,-5578⟩)) (.branch (.leaf ⟨3740,680,2888,1124,-5631⟩) (.leaf ⟨3733,461,3000,1149,-5673⟩) (.leaf ⟨3722,622,2784,1144,-5622⟩) (.leaf ⟨3715,411,2889,1166,-5663⟩)) (.branch (.leaf ⟨3716,929,2447,1145,-5528⟩) (.leaf ⟨3711,756,2572,1151,-5572⟩) (.leaf ⟨3699,866,2365,1167,-5526⟩) (.leaf ⟨3694,699,2483,1171,-5569⟩)) (.branch (.leaf ⟨3705,567,2684,1163,-5615⟩) (.leaf ⟨3697,364,2781,1181,-5657⟩) (.leaf ⟨3688,517,2587,1180,-5611⟩) (.leaf ⟨3680,321,2678,1194,-5657⟩))) (.branch (.leaf ⟨3856,84,3073,1203,-5711⟩) (.leaf ⟨3876,-427,3171,1281,-5745⟩) (.leaf ⟨3817,19,2839,1224,-5690⟩) (.leaf ⟨3847,-449,2918,1288,-5720⟩)) (.branch (.branch (.leaf ⟨3683,806,2287,1188,-5526⟩) (.leaf ⟨3678,645,2397,1190,-5567⟩) (.leaf ⟨3667,750,2211,1208,-5527⟩) (.leaf ⟨3662,594,2314,1206,-5569⟩)) (.branch (.leaf ⟨3671,469,2495,1195,-5612⟩) (.leaf ⟨3663,281,2579,1206,-5666⟩) (.leaf ⟨3655,425,2406,1208,-5621⟩) (.leaf ⟨3646,244,2484,1216,-5690⟩)) (.branch (.leaf ⟨3651,698,2137,1226,-5528⟩) (.leaf ⟨3646,547,2234,1220,-5580⟩) (.leaf ⟨3636,648,2066,1244,-5533⟩) (.leaf ⟨3630,503,2157,1231,-5619⟩)) (.branch (.leaf ⟨3639,384,2320,1218,-5646⟩) (.leaf ⟨3630,210,2392,1223,-5735⟩) (.leaf ⟨3623,346,2237,1226,-5701⟩) (.leaf ⟨3614,178,2304,1229,-5817⟩))) (.branch (.leaf ⟨3786,-35,2624,1242,-5692⟩) (.leaf ⟨3818,-464,2686,1294,-5722⟩) (.leaf ⟨3760,-80,2426,1257,-5733⟩) (.leaf ⟨3790,-473,2474,1303,-5765⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2322 : BoxCovered ⟨⟨-2048,-1536⟩,⟨3840,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2323 : BoxCovered ⟨⟨-1536,-1024⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.branch (.outside) (.leaf ⟨3615,461,2083,1251,-5618⟩) (.outside) (.outside)) (.branch (.leaf ⟨3607,310,2157,1231,-5861⟩) (.leaf ⟨3598,149,2220,1234,-5966⟩) (.outside) (.leaf ⟨3583,122,2139,1253,-6122⟩)) (.outside) (.outside)) (.branch (.leaf ⟨3735,-117,2245,1271,-5855⟩) (.leaf ⟨3764,-477,2281,1318,-5885⟩) (.leaf ⟨3712,-147,2078,1273,-5624⟩) (.leaf ⟨3740,-477,2104,1355,-6261⟩)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2330 : BoxCovered ⟨⟨-1024,-512⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3901,-972,3173,1372,-5736⟩) (.leaf ⟨3910,-1530,3067,1465,-5682⟩) (.leaf ⟨3869,-945,2908,1361,-5705⟩) (.leaf ⟨3876,-1450,2802,1433,-5647⟩)) (.branch (.leaf ⟨3906,-2076,2848,1552,-5586⟩) (.leaf ⟨3893,-2586,2518,1625,-5447⟩) (.leaf ⟨3872,-1943,2596,1497,-5551⟩) (.leaf ⟨3857,-2402,2289,1549,-5421⟩)) (.branch (.leaf ⟨3838,-916,2668,1354,-5699⟩) (.leaf ⟨3845,-1374,2563,1406,-5628⟩) (.leaf ⟨3809,-885,2450,1353,-5731⟩) (.leaf ⟨3815,-1300,2346,1388,-5635⟩)) (.branch (.leaf ⟨3840,-1819,2368,1447,-5527⟩) (.leaf ⟨3822,-2231,2084,1479,-5404⟩) (.leaf ⟨3809,-1703,2163,1403,-5516⟩) (.leaf ⟨3790,-2075,1899,1414,-5395⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2331 : BoxCovered ⟨⟨-512,0⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3869,-3033,2083,1673,-5269⟩) (.leaf ⟨3837,-3392,1558,1685,-5056⟩) (.leaf ⟨3833,-2802,1891,1579,-5257⟩) (.leaf ⟨3799,-3123,1413,1577,-5063⟩)) (.leaf ⟨3907,-2736,192,1559,-4709⟩) (.branch (.leaf ⟨3797,-2591,1718,1492,-5253⟩) (.leaf ⟨3763,-2879,1282,1478,-5076⟩) (.leaf ⟨3763,-2398,1563,1414,-5256⟩) (.leaf ⟨3729,-2656,1165,1387,-5094⟩)) (.leaf ⟨3849,-2540,197,1337,-4796⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2332 : BoxCovered ⟨⟨-1024,-512⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3782,-853,2251,1366,-5829⟩) (.leaf ⟨3787,-1230,2150,1385,-5687⟩) (.leaf ⟨3756,-820,2070,1402,-6075⟩) (.leaf ⟨3760,-1164,1972,1406,-5825⟩)) (.branch (.leaf ⟨3779,-1595,1977,1370,-5523⟩) (.leaf ⟨3759,-1930,1733,1355,-5393⟩) (.leaf ⟨3750,-1494,1809,1357,-5569⟩) (.leaf ⟨3730,-1797,1583,1300,-5398⟩)) (.branch (.leaf ⟨3731,-788,1905,1390,-6263⟩) (.leaf ⟨3733,-1100,1811,1415,-6031⟩) (.outside) (.outside)) (.branch (.leaf ⟨3723,-1399,1657,1386,-5726⟩) (.leaf ⟨3702,-1674,1448,1252,-5411⟩) (.leaf ⟨3697,-1312,1520,1287,-5751⟩) (.leaf ⟨3675,-1560,1325,1208,-5459⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box2333 : BoxCovered ⟨⟨-512,0⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3730,-2221,1424,1341,-5265⟩) (.leaf ⟨3695,-2453,1060,1305,-5117⟩) (.leaf ⟨3699,-2059,1299,1275,-5280⟩) (.leaf ⟨3663,-2268,966,1230,-5144⟩)) (.leaf ⟨3791,-2340,198,1154,-4890⟩) (.branch (.leaf ⟨3671,-1910,1186,1214,-5299⟩) (.leaf ⟨3632,-2099,881,1161,-5174⟩) (.leaf ⟨3643,-1774,1085,1158,-5322⟩) (.leaf ⟨3605,-1944,805,1098,-5208⟩)) (.leaf ⟨3731,-2183,348,1002,-4991⟩)), by decide +kernel⟩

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
theorem box23 : BoxCovered ⟨⟨-2048,0⟩,⟨3072,4096⟩⟩ :=
  covered_branch box230 box231 box232 box233

end EHP.Certificates.SepticCriticalPairs.SmallTop
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.SmallTop.caps j := by unfold EHP.Certificates.SepticCriticalPairs.SmallTop.caps; split <;> norm_num
  have inside : (⟨⟨-2048,0⟩,⟨3072,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    simp only [IntRectangle.Contains,IntSpan.Contains,base, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, zero_add, add_zero, Int.cast_ofNat, Int.cast_neg]
    exact ⟨⟨by simpa only [Nat.cast_ofNat, Int.cast_zero] using xlo, by simpa only [Nat.cast_ofNat, Int.cast_zero] using xhi⟩, ⟨by simpa only [Nat.cast_ofNat, Int.cast_zero] using ylo, by simpa only [Nat.cast_ofNat, Int.cast_zero] using yhi⟩⟩
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.SmallTop.box23
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.SmallTop.caps, Finset.sum_range_succ] at h ⊢
  exact h

