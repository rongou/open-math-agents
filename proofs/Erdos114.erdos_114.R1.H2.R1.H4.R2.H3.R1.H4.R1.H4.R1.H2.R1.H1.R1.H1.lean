import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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

namespace EHP.Certificates.SepticCriticalPairs.Full
open CriticalPair





def caps : ℕ → ℚ
  | 1 => 400/1000
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 853/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 7 caps Limit box

end EHP.Certificates.SepticCriticalPairs.Full

namespace EHP.Certificates.SepticCriticalPairs.Full
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0230330 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.leaf ⟨4425,-2181,-2896,6383,-2222⟩) (.leaf ⟨4429,-2083,-2927,6260,-2083⟩) (.leaf ⟨4424,-2135,-3033,6295,-2101⟩) (.leaf ⟨4428,-2033,-3065,6166,-1965⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0230331 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.leaf ⟨4432,-1980,-2950,6133,-1956⟩) (.branch (.leaf ⟨4410,-1914,-2923,6123,-1980⟩) (.leaf ⟨4412,-1859,-2927,6056,-1922⟩) (.leaf ⟨4409,-1884,-2996,6073,-1920⟩) (.leaf ⟨4411,-1828,-3000,6004,-1863⟩)) (.branch (.leaf ⟨4403,-1966,-3050,6161,-1987⟩) (.leaf ⟨4405,-1911,-3059,6094,-1925⟩) (.leaf ⟨4401,-1938,-3115,6116,-1934⟩) (.leaf ⟨4404,-1882,-3124,6044,-1870⟩)) (.branch (.leaf ⟨4407,-1855,-3066,6025,-1866⟩) (.leaf ⟨4410,-1797,-3070,5952,-1806⟩) (.leaf ⟨4406,-1825,-3131,5974,-1811⟩) (.leaf ⟨4409,-1766,-3135,5899,-1752⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0230332 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.leaf ⟨4422,-2088,-3149,6206,-1993⟩) (.branch (.leaf ⟨4395,-2021,-3148,6205,-2010⟩) (.leaf ⟨4398,-1967,-3162,6135,-1942⟩) (.leaf ⟨4394,-1996,-3202,6158,-1956⟩) (.leaf ⟨4396,-1941,-3217,6089,-1892⟩)) (.branch (.leaf ⟨4387,-2079,-3214,6251,-2043⟩) (.leaf ⟨4390,-2026,-3234,6182,-1973⟩) (.leaf ⟨4386,-2055,-3259,6206,-1992⟩) (.leaf ⟨4389,-2001,-3280,6135,-1923⟩)) (.branch (.leaf ⟨4393,-1971,-3252,6110,-1905⟩) (.leaf ⟨4395,-1914,-3268,6040,-1842⟩) (.leaf ⟨4391,-1945,-3298,6065,-1859⟩) (.leaf ⟨4394,-1887,-3315,5990,-1793⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0230333 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4400,-1911,-3174,6067,-1880⟩) (.leaf ⟨4403,-1854,-3184,5994,-1816⟩) (.leaf ⟨4399,-1884,-3230,6017,-1828⟩) (.leaf ⟨4401,-1825,-3240,5945,-1768⟩)) (.branch (.leaf ⟨4405,-1795,-3191,5922,-1758⟩) (.leaf ⟨4407,-1735,-3196,5848,-1703⟩) (.leaf ⟨4404,-1765,-3248,5869,-1708⟩) (.leaf ⟨4406,-1704,-3253,5794,-1653⟩)) (.branch (.leaf ⟨4398,-1856,-3281,5966,-1778⟩) (.leaf ⟨4400,-1797,-3292,5892,-1719⟩) (.leaf ⟨4396,-1828,-3329,5917,-1733⟩) (.leaf ⟨4399,-1768,-3340,5839,-1672⟩)) (.branch (.leaf ⟨4403,-1735,-3301,5815,-1659⟩) (.leaf ⟨4405,-1673,-3307,5738,-1605⟩) (.leaf ⟨4401,-1705,-3350,5763,-1616⟩) (.leaf ⟨4404,-1642,-3356,5682,-1559⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231210 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1664,1696⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4436,-1671,-2205,5882,-2069⟩) (.leaf ⟨4438,-1615,-2194,5815,-2039⟩) (.leaf ⟨4436,-1626,-2290,5823,-1989⟩) (.leaf ⟨4437,-1569,-2277,5757,-1964⟩)) (.branch (.leaf ⟨4440,-1558,-2180,5747,-2014⟩) (.leaf ⟨4441,-1501,-2165,5681,-1997⟩) (.leaf ⟨4439,-1511,-2262,5687,-1939⟩) (.leaf ⟨4441,-1452,-2244,5617,-1917⟩)) (.branch (.leaf ⟨4435,-1580,-2374,5765,-1916⟩) (.leaf ⟨4437,-1522,-2360,5694,-1887⟩) (.leaf ⟨4434,-1535,-2457,5705,-1846⟩) (.leaf ⟨4436,-1476,-2441,5633,-1817⟩)) (.branch (.leaf ⟨4438,-1463,-2343,5626,-1866⟩) (.leaf ⟨4440,-1403,-2323,5554,-1844⟩) (.leaf ⟨4438,-1416,-2423,5561,-1792⟩) (.leaf ⟨4439,-1355,-2402,5490,-1774⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231211 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1664,1696⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4443,-1442,-2147,5611,-1979⟩) (.leaf ⟨4444,-1382,-2127,5544,-1970⟩) (.leaf ⟨4442,-1392,-2225,5548,-1904⟩) (.leaf ⟨4443,-1331,-2203,5479,-1895⟩)) (.branch (.leaf ⟨4445,-1320,-2105,5476,-1965⟩) (.leaf ⟨4447,-1258,-2080,5404,-1960⟩) (.leaf ⟨4445,-1269,-2178,5406,-1885⟩) (.leaf ⟨4446,-1206,-2152,5336,-1885⟩)) (.branch (.leaf ⟨4441,-1342,-2302,5484,-1831⟩) (.leaf ⟨4443,-1280,-2278,5410,-1818⟩) (.leaf ⟨4441,-1293,-2379,5415,-1757⟩) (.leaf ⟨4442,-1229,-2353,5343,-1747⟩)) (.branch (.leaf ⟨4444,-1217,-2252,5339,-1813⟩) (.leaf ⟨4446,-1153,-2223,5263,-1807⟩) (.leaf ⟨4444,-1165,-2325,5267,-1738⟩) (.leaf ⟨4445,-1100,-2295,5193,-1737⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231212 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1696,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4433,-1491,-2539,5645,-1778⟩) (.leaf ⟨4435,-1430,-2522,5572,-1749⟩) (.leaf ⟨4433,-1446,-2620,5581,-1708⟩) (.leaf ⟨4434,-1384,-2601,5509,-1684⟩)) (.branch (.leaf ⟨4437,-1369,-2502,5497,-1724⟩) (.leaf ⟨4438,-1306,-2479,5425,-1707⟩) (.leaf ⟨4436,-1322,-2579,5433,-1659⟩) (.leaf ⟨4438,-1258,-2556,5356,-1637⟩)) (.branch (.leaf ⟨4432,-1402,-2698,5518,-1646⟩) (.leaf ⟨4434,-1339,-2678,5442,-1617⟩) (.leaf ⟨4431,-1358,-2774,5455,-1585⟩) (.leaf ⟨4433,-1293,-2753,5377,-1557⟩)) (.branch (.leaf ⟨4435,-1275,-2655,5367,-1596⟩) (.leaf ⟨4437,-1210,-2630,5288,-1575⟩) (.leaf ⟨4434,-1228,-2730,5301,-1536⟩) (.leaf ⟨4436,-1162,-2703,5220,-1515⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231213 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1696,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4440,-1243,-2454,5349,-1689⟩) (.leaf ⟨4441,-1179,-2427,5275,-1680⟩) (.leaf ⟨4439,-1193,-2529,5281,-1624⟩) (.leaf ⟨4441,-1128,-2500,5202,-1610⟩)) (.branch (.leaf ⟨4443,-1113,-2398,5197,-1670⟩) (.leaf ⟨4444,-1047,-2366,5122,-1669⟩) (.leaf ⟨4442,-1062,-2469,5126,-1605⟩) (.leaf ⟨4444,-994,-2436,5046,-1599⟩)) (.branch (.leaf ⟨4438,-1144,-2603,5212,-1561⟩) (.leaf ⟨4440,-1077,-2572,5132,-1548⟩) (.leaf ⟨4438,-1095,-2675,5139,-1497⟩) (.leaf ⟨4439,-1027,-2643,5061,-1487⟩)) (.branch (.leaf ⟨4441,-1010,-2540,5054,-1542⟩) (.leaf ⟨4443,-941,-2505,4972,-1536⟩) (.leaf ⟨4441,-958,-2609,4978,-1478⟩) (.leaf ⟨4442,-888,-2572,4898,-1476⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231220 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4414,-1803,-2928,5987,-1866⟩) (.leaf ⟨4416,-1746,-2927,5917,-1814⟩) (.leaf ⟨4413,-1771,-3002,5934,-1808⟩) (.leaf ⟨4415,-1712,-3001,5863,-1756⟩)) (.branch (.leaf ⟨4418,-1687,-2924,5845,-1764⟩) (.leaf ⟨4420,-1628,-2917,5773,-1717⟩) (.leaf ⟨4417,-1652,-2997,5790,-1706⟩) (.leaf ⟨4419,-1591,-2991,5715,-1660⟩)) (.branch (.leaf ⟨4412,-1738,-3071,5881,-1752⟩) (.leaf ⟨4414,-1678,-3070,5807,-1700⟩) (.leaf ⟨4411,-1706,-3137,5826,-1698⟩) (.leaf ⟨4413,-1644,-3136,5751,-1647⟩)) (.branch (.leaf ⟨4416,-1617,-3067,5733,-1651⟩) (.leaf ⟨4418,-1554,-3060,5657,-1605⟩) (.leaf ⟨4415,-1582,-3133,5675,-1598⟩) (.leaf ⟨4417,-1518,-3126,5598,-1553⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231221 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4422,-1567,-2909,5699,-1673⟩) (.leaf ⟨4424,-1505,-2898,5623,-1632⟩) (.leaf ⟨4421,-1529,-2982,5640,-1616⟩) (.leaf ⟨4423,-1466,-2970,5563,-1575⟩)) (.branch (.leaf ⟨4426,-1442,-2884,5547,-1594⟩) (.leaf ⟨4428,-1378,-2867,5469,-1559⟩) (.leaf ⟨4425,-1401,-2956,5485,-1537⟩) (.leaf ⟨4427,-1336,-2939,5406,-1503⟩)) (.branch (.leaf ⟨4420,-1491,-3051,5580,-1562⟩) (.leaf ⟨4422,-1426,-3040,5501,-1521⟩) (.leaf ⟨4419,-1453,-3118,5519,-1510⟩) (.leaf ⟨4421,-1387,-3106,5439,-1469⟩)) (.branch (.leaf ⟨4424,-1361,-3025,5422,-1484⟩) (.leaf ⟨4426,-1294,-3008,5341,-1449⟩) (.leaf ⟨4423,-1320,-3091,5358,-1432⟩) (.leaf ⟨4425,-1252,-3074,5276,-1398⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231222 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4410,-1674,-3198,5771,-1647⟩) (.leaf ⟨4412,-1611,-3198,5694,-1596⟩) (.leaf ⟨4408,-1641,-3256,5717,-1600⟩) (.leaf ⟨4411,-1577,-3256,5637,-1547⟩)) (.branch (.leaf ⟨4414,-1547,-3195,5617,-1548⟩) (.leaf ⟨4416,-1482,-3189,5538,-1502⟩) (.leaf ⟨4413,-1512,-3253,5557,-1499⟩) (.leaf ⟨4415,-1446,-3248,5477,-1454⟩)) (.branch (.leaf ⟨4407,-1609,-3310,5660,-1553⟩) (.leaf ⟨4409,-1544,-3311,5581,-1503⟩) (.leaf ⟨4406,-1576,-3360,5602,-1508⟩) (.leaf ⟨4408,-1510,-3361,5522,-1458⟩)) (.branch (.leaf ⟨4412,-1477,-3308,5497,-1453⟩) (.leaf ⟨4414,-1409,-3303,5415,-1408⟩) (.leaf ⟨4410,-1442,-3360,5439,-1412⟩) (.leaf ⟨4413,-1373,-3355,5353,-1365⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231223 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4418,-1415,-3180,5458,-1460⟩) (.leaf ⟨4420,-1348,-3169,5376,-1420⟩) (.leaf ⟨4417,-1378,-3240,5395,-1412⟩) (.leaf ⟨4419,-1309,-3228,5312,-1372⟩)) (.branch (.leaf ⟨4422,-1280,-3154,5293,-1383⟩) (.leaf ⟨4424,-1210,-3137,5209,-1349⟩) (.leaf ⟨4421,-1239,-3214,5228,-1336⟩) (.leaf ⟨4423,-1168,-3197,5142,-1302⟩)) (.branch (.leaf ⟨4416,-1340,-3295,5332,-1366⟩) (.leaf ⟨4418,-1270,-3284,5247,-1327⟩) (.leaf ⟨4415,-1303,-3348,5268,-1323⟩) (.leaf ⟨4417,-1231,-3338,5182,-1284⟩)) (.branch (.leaf ⟨4420,-1199,-3271,5161,-1291⟩) (.leaf ⟨4422,-1127,-3254,5074,-1258⟩) (.leaf ⟨4419,-1159,-3324,5094,-1248⟩) (.leaf ⟨4421,-1085,-3307,5006,-1215⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231230 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4430,-1314,-2848,5391,-1527⟩) (.leaf ⟨4432,-1248,-2826,5311,-1499⟩) (.leaf ⟨4429,-1270,-2919,5325,-1471⟩) (.leaf ⟨4431,-1203,-2897,5244,-1443⟩)) (.branch (.leaf ⟨4434,-1181,-2802,5230,-1474⟩) (.leaf ⟨4435,-1114,-2775,5151,-1457⟩) (.leaf ⟨4433,-1135,-2872,5161,-1419⟩) (.leaf ⟨4434,-1066,-2844,5081,-1401⟩)) (.branch (.leaf ⟨4428,-1226,-2988,5259,-1418⟩) (.leaf ⟨4430,-1158,-2965,5176,-1390⟩) (.leaf ⟨4427,-1183,-3054,5192,-1367⟩) (.leaf ⟨4429,-1113,-3030,5108,-1339⟩)) (.branch (.leaf ⟨4432,-1088,-2939,5092,-1366⟩) (.leaf ⟨4433,-1018,-2911,5011,-1348⟩) (.leaf ⟨4431,-1042,-3004,5022,-1315⟩) (.leaf ⟨4432,-971,-2975,4939,-1297⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231231 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4437,-1045,-2745,5069,-1439⟩) (.leaf ⟨4438,-976,-2712,4988,-1429⟩) (.leaf ⟨4436,-996,-2813,4997,-1384⟩) (.leaf ⟨4437,-926,-2779,4915,-1374⟩)) (.branch (.leaf ⟨4440,-906,-2677,4904,-1420⟩) (.leaf ⟨4441,-835,-2639,4822,-1418⟩) (.leaf ⟨4439,-854,-2743,4829,-1364⟩) (.leaf ⟨4440,-782,-2704,4746,-1362⟩)) (.branch (.leaf ⟨4435,-947,-2879,4925,-1331⟩) (.leaf ⟨4437,-875,-2845,4838,-1317⟩) (.leaf ⟨4434,-898,-2943,4851,-1280⟩) (.leaf ⟨4436,-825,-2908,4763,-1266⟩)) (.branch (.leaf ⟨4438,-803,-2808,4754,-1311⟩) (.leaf ⟨4439,-729,-2767,4669,-1309⟩) (.leaf ⟨4437,-751,-2870,4677,-1260⟩) (.leaf ⟨4439,-676,-2829,4587,-1254⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231232 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4426,-1140,-3116,5124,-1318⟩) (.leaf ⟨4428,-1068,-3093,5038,-1291⟩) (.leaf ⟨4425,-1097,-3176,5056,-1272⟩) (.leaf ⟨4427,-1024,-3153,4968,-1244⟩)) (.branch (.leaf ⟨4430,-996,-3067,4951,-1266⟩) (.leaf ⟨4431,-923,-3037,4866,-1249⟩) (.leaf ⟨4429,-950,-3126,4879,-1220⟩) (.leaf ⟨4430,-876,-3097,4793,-1203⟩)) (.branch (.leaf ⟨4424,-1053,-3233,4986,-1227⟩) (.leaf ⟨4426,-979,-3210,4897,-1200⟩) (.leaf ⟨4423,-1010,-3287,4916,-1185⟩) (.leaf ⟨4425,-935,-3264,4825,-1158⟩)) (.branch (.leaf ⟨4427,-904,-3184,4810,-1179⟩) (.leaf ⟨4429,-828,-3154,4719,-1159⟩) (.leaf ⟨4426,-858,-3238,4736,-1137⟩) (.leaf ⟨4428,-781,-3208,4644,-1117⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231233 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4433,-849,-3005,4777,-1232⟩) (.leaf ⟨4435,-775,-2969,4687,-1218⟩) (.leaf ⟨4432,-801,-3064,4702,-1185⟩) (.leaf ⟨4434,-725,-3028,4611,-1172⟩)) (.branch (.leaf ⟨4436,-699,-2930,4600,-1212⟩) (.leaf ⟨4438,-623,-2889,4509,-1206⟩) (.leaf ⟨4435,-648,-2989,4522,-1165⟩) (.leaf ⟨4437,-570,-2946,4429,-1159⟩)) (.branch (.leaf ⟨4431,-752,-3121,4626,-1141⟩) (.leaf ⟨4432,-674,-3085,4537,-1131⟩) (.leaf ⟨4430,-703,-3175,4550,-1099⟩) (.leaf ⟨4431,-624,-3139,4459,-1089⟩)) (.branch (.leaf ⟨4434,-596,-3045,4443,-1121⟩) (.leaf ⟨4436,-518,-3002,4348,-1115⟩) (.leaf ⟨4433,-545,-3099,4363,-1079⟩) (.leaf ⟨4434,-465,-3056,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231300 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1664,1696⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4448,-1195,-2053,5334,-1964⟩) (.leaf ⟨4449,-1131,-2024,5264,-1973⟩) (.leaf ⟨4448,-1142,-2123,5261,-1884⟩) (.leaf ⟨4449,-1076,-2092,5190,-1892⟩)) (.branch (.leaf ⟨4450,-1065,-1992,5194,-1986⟩) (.leaf ⟨4452,-999,-1958,5119,-1998⟩) (.leaf ⟨4450,-1010,-2058,5118,-1905⟩) (.leaf ⟨4451,-943,-2022,5045,-1922⟩)) (.branch (.leaf ⟨4447,-1088,-2193,5191,-1811⟩) (.leaf ⟨4448,-1022,-2159,5117,-1819⟩) (.leaf ⟨4446,-1034,-2262,5119,-1740⟩) (.leaf ⟨4448,-967,-2227,5040,-1744⟩)) (.branch (.leaf ⟨4449,-955,-2124,5044,-1831⟩) (.leaf ⟨4450,-886,-2086,4970,-1849⟩) (.leaf ⟨4449,-899,-2189,4965,-1756⟩) (.leaf ⟨4450,-830,-2150,4889,-1773⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231301 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1664,1696⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4453,-931,-1922,0,0⟩) (.leaf ⟨4454,-863,-1883,0,0⟩) (.leaf ⟨4452,-875,-1984,0,0⟩) (.leaf ⟨4453,-805,-1943,0,0⟩)) (.branch (.leaf ⟨4454,-793,-1842,0,0⟩) (.leaf ⟨4455,-722,-1798,0,0⟩) (.leaf ⟨4454,-735,-1899,0,0⟩) (.leaf ⟨4455,-663,-1854,0,0⟩)) (.branch (.leaf ⟨4451,-817,-2045,0,0⟩) (.leaf ⟨4452,-747,-2002,0,0⟩) (.leaf ⟨4451,-760,-2107,0,0⟩) (.leaf ⟨4452,-689,-2062,0,0⟩)) (.branch (.leaf ⟨4453,-676,-1957,0,0⟩) (.leaf ⟨4454,-604,-1909,0,0⟩) (.leaf ⟨4453,-617,-2015,0,0⟩) (.leaf ⟨4454,-544,-1965,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231302 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1696,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4446,-980,-2331,5042,-1668⟩) (.leaf ⟨4447,-912,-2294,4966,-1675⟩) (.leaf ⟨4445,-926,-2399,4968,-1602⟩) (.leaf ⟨4446,-857,-2361,4890,-1609⟩)) (.branch (.leaf ⟨4448,-843,-2255,4889,-1687⟩) (.leaf ⟨4449,-773,-2213,0,0⟩) (.leaf ⟨4447,-787,-2320,4812,-1621⟩) (.leaf ⟨4449,-716,-2276,0,0⟩)) (.branch (.leaf ⟨4444,-872,-2467,4893,-1539⟩) (.leaf ⟨4445,-802,-2426,4814,-1546⟩) (.leaf ⟨4443,-818,-2533,4817,-1478⟩) (.leaf ⟨4445,-746,-2491,4732,-1481⟩)) (.branch (.leaf ⟨4447,-731,-2384,4730,-1553⟩) (.leaf ⟨4448,-659,-2338,0,0⟩) (.leaf ⟨4446,-674,-2447,0,0⟩) (.leaf ⟨4447,-601,-2400,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231303 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1696,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4450,-702,-2169,0,0⟩) (.leaf ⟨4451,-630,-2122,0,0⟩) (.leaf ⟨4450,-644,-2230,0,0⟩) (.leaf ⟨4451,-571,-2181,0,0⟩)) (.branch (.leaf ⟨4452,-557,-2072,0,0⟩) (.leaf ⟨4453,-484,-2020,0,0⟩) (.leaf ⟨4452,-498,-2129,0,0⟩) (.leaf ⟨4453,-423,-2075,0,0⟩)) (.branch (.leaf ⟨4449,-586,-2290,0,0⟩) (.leaf ⟨4450,-512,-2239,0,0⟩) (.leaf ⟨4448,-527,-2350,0,0⟩) (.leaf ⟨4449,-453,-2297,0,0⟩)) (.branch (.leaf ⟨4451,-438,-2186,0,0⟩) (.leaf ⟨4452,-362,-2130,0,0⟩) (.leaf ⟨4450,-377,-2242,0,0⟩) (.leaf ⟨4451,-301,-2184,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231320 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4443,-763,-2598,4737,-1416⟩) (.leaf ⟨4444,-691,-2555,4654,-1423⟩) (.leaf ⟨4442,-709,-2662,4659,-1360⟩) (.leaf ⟨4443,-636,-2618,4574,-1367⟩)) (.branch (.leaf ⟨4445,-618,-2509,0,0⟩) (.leaf ⟨4446,-544,-2460,0,0⟩) (.leaf ⟨4444,-561,-2570,0,0⟩) (.leaf ⟨4446,-486,-2520,0,0⟩)) (.branch (.leaf ⟨4441,-655,-2724,4580,-1307⟩) (.leaf ⟨4442,-580,-2679,0,0⟩) (.leaf ⟨4440,-601,-2785,4500,-1256⟩) (.leaf ⟨4441,-525,-2738,0,0⟩)) (.branch (.leaf ⟨4443,-505,-2630,0,0⟩) (.leaf ⟨4445,-428,-2578,0,0⟩) (.leaf ⟨4443,-448,-2688,0,0⟩) (.leaf ⟨4444,-371,-2635,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231321 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1728,1760⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4447,-469,-2409,0,0⟩) (.leaf ⟨4448,-393,-2355,0,0⟩) (.leaf ⟨4447,-410,-2467,0,0⟩) (.leaf ⟨4448,-334,-2411,0,0⟩)) (.branch (.leaf ⟨4449,-317,-2298,0,0⟩) (.leaf ⟨4450,-240,-2238,0,0⟩) (.leaf ⟨4449,-256,-2352,0,0⟩) (.leaf ⟨4450,-178,-2291,0,0⟩)) (.branch (.leaf ⟨4446,-351,-2524,0,0⟩) (.leaf ⟨4447,-274,-2466,0,0⟩) (.leaf ⟨4445,-293,-2579,0,0⟩) (.leaf ⟨4446,-214,-2520,0,0⟩)) (.branch (.leaf ⟨4448,-195,-2406,0,0⟩) (.leaf ⟨4449,-116,-2343,0,0⟩) (.leaf ⟨4447,-135,-2459,0,0⟩) (.leaf ⟨4448,-55,-2394,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231322 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4439,-547,-2844,4420,-1207⟩) (.leaf ⟨4440,-469,-2796,0,0⟩) (.leaf ⟨4438,-492,-2901,0,0⟩) (.leaf ⟨4439,-414,-2852,0,0⟩)) (.branch (.leaf ⟨4442,-391,-2745,0,0⟩) (.leaf ⟨4443,-313,-2691,0,0⟩) (.leaf ⟨4441,-335,-2800,0,0⟩) (.leaf ⟨4442,-255,-2745,0,0⟩)) (.branch (.leaf ⟨4437,-438,-2956,0,0⟩) (.leaf ⟨4438,-358,-2906,0,0⟩) (.leaf ⟨4436,-384,-3009,0,0⟩) (.leaf ⟨4437,-303,-2959,0,0⟩)) (.branch (.leaf ⟨4440,-278,-2854,0,0⟩) (.leaf ⟨4441,-197,-2798,0,0⟩) (.leaf ⟨4439,-221,-2905,0,0⟩) (.leaf ⟨4440,-139,-2848,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0231323 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1760,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4444,-234,-2634,0,0⟩) (.leaf ⟨4445,-154,-2573,0,0⟩) (.leaf ⟨4443,-174,-2687,0,0⟩) (.leaf ⟨4444,-94,-2625,0,0⟩)) (.branch (.leaf ⟨4446,-73,-2510,0,0⟩) (.leaf ⟨4447,8,-2444,0,0⟩) (.leaf ⟨4445,-12,-2560,0,0⟩) (.leaf ⟨4447,70,-2493,0,0⟩)) (.branch (.leaf ⟨4442,-115,-2738,0,0⟩) (.leaf ⟨4443,-33,-2675,0,0⟩) (.leaf ⟨4441,-56,-2788,0,0⟩) (.leaf ⟨4442,27,-2724,0,0⟩)) (.branch (.leaf ⟨4445,49,-2609,0,0⟩) (.leaf ⟨4446,132,-2540,0,0⟩) (.leaf ⟨4444,111,-2657,0,0⟩) (.leaf ⟨4445,195,-2586,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232110 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4384,-2031,-3300,6162,-1946⟩) (.leaf ⟨4387,-1976,-3321,6089,-1878⟩) (.leaf ⟨4383,-2007,-3337,6115,-1899⟩) (.leaf ⟨4386,-1950,-3359,6041,-1832⟩)) (.branch (.leaf ⟨4390,-1919,-3341,6015,-1811⟩) (.leaf ⟨4392,-1860,-3358,5942,-1750⟩) (.leaf ⟨4388,-1892,-3379,5968,-1769⟩) (.leaf ⟨4391,-1833,-3397,5890,-1705⟩)) (.branch (.leaf ⟨4381,-1981,-3371,6070,-1857⟩) (.leaf ⟨4384,-1924,-3394,5994,-1790⟩) (.leaf ⟨4380,-1956,-3402,6021,-1814⟩) (.leaf ⟨4383,-1898,-3426,5944,-1748⟩)) (.branch (.leaf ⟨4387,-1865,-3415,5917,-1726⟩) (.leaf ⟨4389,-1805,-3434,5841,-1665⟩) (.leaf ⟨4385,-1838,-3447,5868,-1687⟩) (.leaf ⟨4388,-1776,-3467,5788,-1625⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232111 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4395,-1800,-3372,5864,-1687⟩) (.leaf ⟨4397,-1738,-3385,5788,-1630⟩) (.leaf ⟨4393,-1772,-3413,5814,-1646⟩) (.leaf ⟨4396,-1709,-3426,5733,-1587⟩)) (.branch (.leaf ⟨4400,-1675,-3395,5707,-1571⟩) (.leaf ⟨4402,-1610,-3402,5628,-1518⟩) (.leaf ⟨4398,-1644,-3437,5654,-1532⟩) (.leaf ⟨4401,-1578,-3445,5570,-1476⟩)) (.branch (.leaf ⟨4392,-1743,-3450,5760,-1604⟩) (.leaf ⟨4395,-1679,-3464,5678,-1545⟩) (.leaf ⟨4391,-1713,-3484,5705,-1564⟩) (.leaf ⟨4393,-1648,-3499,5624,-1509⟩)) (.branch (.leaf ⟨4397,-1613,-3475,5597,-1491⟩) (.leaf ⟨4399,-1546,-3484,5514,-1439⟩) (.leaf ⟨4396,-1582,-3511,5539,-1452⟩) (.leaf ⟨4398,-1514,-3520,5455,-1401⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232112 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4378,-1929,-3431,5975,-1775⟩) (.leaf ⟨4381,-1871,-3455,5896,-1710⟩) (.leaf ⟨4377,-1903,-3456,5925,-1735⟩) (.leaf ⟨4379,-1843,-3481,5847,-1674⟩)) (.branch (.leaf ⟨4384,-1810,-3477,5816,-1647⟩) (.leaf ⟨4386,-1748,-3497,5736,-1588⟩) (.leaf ⟨4382,-1782,-3504,5766,-1612⟩) (.leaf ⟨4385,-1718,-3525,5682,-1551⟩)) (.branch (.leaf ⟨4375,-1875,-3479,5877,-1700⟩) (.leaf ⟨4378,-1815,-3505,5795,-1637⟩) (.leaf ⟨4373,-1848,-3500,5829,-1666⟩) (.leaf ⟨4376,-1786,-3527,5745,-1604⟩)) (.branch (.leaf ⟨4380,-1753,-3529,5715,-1578⟩) (.leaf ⟨4383,-1688,-3550,5629,-1518⟩) (.leaf ⟨4379,-1723,-3551,5660,-1543⟩) (.leaf ⟨4382,-1658,-3573,5573,-1484⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232113 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4389,-1683,-3515,5653,-1529⟩) (.leaf ⟨4392,-1618,-3531,5567,-1471⟩) (.leaf ⟨4387,-1653,-3544,5599,-1495⟩) (.leaf ⟨4390,-1586,-3560,5512,-1438⟩)) (.branch (.leaf ⟨4394,-1550,-3544,5483,-1418⟩) (.leaf ⟨4397,-1481,-3554,5394,-1364⟩) (.leaf ⟨4393,-1518,-3574,5424,-1383⟩) (.leaf ⟨4395,-1448,-3585,5336,-1332⟩)) (.branch (.leaf ⟨4386,-1623,-3570,5542,-1460⟩) (.leaf ⟨4388,-1555,-3587,5457,-1406⟩) (.leaf ⟨4384,-1591,-3593,5488,-1429⟩) (.leaf ⟨4387,-1523,-3611,5397,-1373⟩)) (.branch (.leaf ⟨4391,-1485,-3601,5366,-1351⟩) (.leaf ⟨4393,-1414,-3613,5278,-1301⟩) (.leaf ⟨4389,-1452,-3626,5308,-1322⟩) (.leaf ⟨4392,-1380,-3639,5215,-1270⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232130 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4372,-1819,-3519,5776,-1632⟩) (.leaf ⟨4374,-1757,-3546,5694,-1572⟩) (.leaf ⟨4370,-1790,-3536,5726,-1601⟩) (.leaf ⟨4373,-1727,-3564,5640,-1540⟩)) (.branch (.leaf ⟨4377,-1693,-3571,5608,-1512⟩) (.leaf ⟨4380,-1627,-3594,5519,-1454⟩) (.leaf ⟨4375,-1663,-3590,5554,-1483⟩) (.leaf ⟨4378,-1596,-3613,5464,-1425⟩)) (.branch (.leaf ⟨4368,-1761,-3552,5676,-1571⟩) (.leaf ⟨4371,-1697,-3580,5588,-1511⟩) (.leaf ⟨4366,-1731,-3565,5624,-1543⟩) (.leaf ⟨4369,-1666,-3594,5534,-1484⟩)) (.branch (.leaf ⟨4374,-1632,-3606,5498,-1453⟩) (.leaf ⟨4376,-1564,-3630,5409,-1398⟩) (.leaf ⟨4372,-1600,-3621,5443,-1426⟩) (.leaf ⟨4375,-1531,-3646,5350,-1370⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232131 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4383,-1560,-3615,5429,-1397⟩) (.leaf ⟨4385,-1490,-3633,5340,-1344⟩) (.leaf ⟨4381,-1527,-3635,5373,-1369⟩) (.leaf ⟨4383,-1457,-3654,5282,-1317⟩)) (.branch (.leaf ⟨4388,-1418,-3649,5247,-1291⟩) (.leaf ⟨4390,-1345,-3663,5155,-1242⟩) (.leaf ⟨4386,-1384,-3670,5187,-1265⟩) (.leaf ⟨4389,-1310,-3685,5090,-1214⟩)) (.branch (.leaf ⟨4379,-1494,-3652,5315,-1343⟩) (.leaf ⟨4382,-1423,-3672,5220,-1289⟩) (.leaf ⟨4377,-1461,-3668,5257,-1317⟩) (.leaf ⟨4380,-1388,-3689,5161,-1264⟩)) (.branch (.leaf ⟨4384,-1349,-3689,5127,-1239⟩) (.leaf ⟨4387,-1274,-3704,5028,-1189⟩) (.leaf ⟨4383,-1314,-3707,5062,-1213⟩) (.leaf ⟨4385,-1238,-3722,4965,-1166⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232132 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4364,-1700,-3578,5572,-1517⟩) (.leaf ⟨4367,-1635,-3607,5481,-1458⟩) (.leaf ⟨4363,-1669,-3588,5516,-1490⟩) (.leaf ⟨4365,-1603,-3618,5426,-1434⟩)) (.branch (.leaf ⟨4370,-1568,-3634,5387,-1401⟩) (.leaf ⟨4373,-1498,-3659,5292,-1345⟩) (.leaf ⟨4368,-1535,-3646,5331,-1377⟩) (.leaf ⟨4371,-1464,-3672,5234,-1322⟩)) (.branch (.leaf ⟨4361,-1637,-3598,5462,-1466⟩) (.leaf ⟨4364,-1570,-3628,5368,-1408⟩) (.leaf ⟨4359,-1605,-3606,5408,-1443⟩) (.leaf ⟨4362,-1537,-3637,5311,-1386⟩)) (.branch (.leaf ⟨4366,-1501,-3656,5274,-1354⟩) (.leaf ⟨4369,-1430,-3683,5176,-1300⟩) (.leaf ⟨4365,-1467,-3666,5213,-1331⟩) (.leaf ⟨4367,-1395,-3692,5116,-1279⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232133 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4376,-1427,-3683,5196,-1291⟩) (.leaf ⟨4378,-1354,-3704,5100,-1241⟩) (.leaf ⟨4374,-1392,-3695,5136,-1269⟩) (.leaf ⟨4377,-1318,-3717,5036,-1217⟩)) (.branch (.leaf ⟨4381,-1278,-3722,5000,-1190⟩) (.leaf ⟨4384,-1201,-3738,4898,-1142⟩) (.leaf ⟨4379,-1242,-3736,4937,-1169⟩) (.leaf ⟨4382,-1163,-3753,4834,-1121⟩)) (.branch (.leaf ⟨4372,-1357,-3707,5075,-1247⟩) (.leaf ⟨4375,-1282,-3729,4974,-1196⟩) (.leaf ⟨4370,-1321,-3717,5014,-1227⟩) (.leaf ⟨4373,-1245,-3740,4910,-1177⟩)) (.branch (.leaf ⟨4377,-1204,-3749,4873,-1149⟩) (.leaf ⟨4380,-1125,-3766,4768,-1101⟩) (.leaf ⟨4376,-1166,-3760,4805,-1128⟩) (.leaf ⟨4378,-1086,-3778,4702,-1083⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232310 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4357,-1572,-3613,5353,-1421⟩) (.leaf ⟨4360,-1503,-3644,5254,-1365⟩) (.leaf ⟨4355,-1538,-3619,5296,-1401⟩) (.leaf ⟨4358,-1469,-3651,5196,-1345⟩)) (.branch (.leaf ⟨4363,-1432,-3674,5154,-1311⟩) (.leaf ⟨4366,-1359,-3701,5052,-1258⟩) (.leaf ⟨4361,-1397,-3681,5094,-1292⟩) (.leaf ⟨4364,-1323,-3708,4991,-1239⟩)) (.branch (.leaf ⟨4353,-1504,-3625,5239,-1381⟩) (.leaf ⟨4356,-1433,-3657,5137,-1327⟩) (.leaf ⟨4351,-1469,-3629,5181,-1363⟩) (.leaf ⟨4354,-1397,-3661,5077,-1309⟩)) (.branch (.leaf ⟨4359,-1361,-3687,5034,-1274⟩) (.leaf ⟨4362,-1286,-3715,4928,-1222⟩) (.leaf ⟨4357,-1324,-3692,4972,-1257⟩) (.leaf ⟨4360,-1248,-3720,4864,-1206⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232311 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4368,-1284,-3726,4952,-1208⟩) (.leaf ⟨4371,-1207,-3749,4846,-1158⟩) (.leaf ⟨4366,-1247,-3734,4888,-1190⟩) (.leaf ⟨4369,-1169,-3758,4781,-1141⟩)) (.branch (.leaf ⟨4374,-1128,-3770,4739,-1110⟩) (.leaf ⟨4376,-1046,-3788,4634,-1065⟩) (.leaf ⟨4372,-1088,-3779,4672,-1093⟩) (.leaf ⟨4375,-1006,-3798,4562,-1047⟩)) (.branch (.leaf ⟨4365,-1209,-3741,4821,-1172⟩) (.leaf ⟨4367,-1129,-3765,4715,-1125⟩) (.leaf ⟨4363,-1170,-3747,4755,-1156⟩) (.leaf ⟨4365,-1089,-3771,4648,-1110⟩)) (.branch (.leaf ⟨4370,-1048,-3786,4605,-1078⟩) (.leaf ⟨4373,-965,-3806,4492,-1032⟩) (.leaf ⟨4368,-1007,-3793,4536,-1063⟩) (.leaf ⟨4371,-922,-3813,4422,-1018⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232312 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4349,-1433,-3633,5122,-1346⟩) (.leaf ⟨4352,-1360,-3665,5017,-1293⟩) (.leaf ⟨4347,-1396,-3636,5062,-1329⟩) (.leaf ⟨4350,-1323,-3668,4955,-1277⟩)) (.branch (.leaf ⟨4355,-1286,-3696,4909,-1241⟩) (.leaf ⟨4358,-1209,-3725,4800,-1190⟩) (.leaf ⟨4353,-1247,-3700,4845,-1226⟩) (.leaf ⟨4356,-1169,-3729,4734,-1176⟩)) (.leaf ⟨4383,-1303,-3656,1880,286⟩) (.branch (.leaf ⟨4351,-1208,-3702,4781,-1212⟩) (.leaf ⟨4354,-1129,-3732,4668,-1163⟩) (.leaf ⟨4349,-1167,-3705,4715,-1199⟩) (.leaf ⟨4352,-1087,-3735,4600,-1150⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232313 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4361,-1130,-3752,4689,-1141⟩) (.leaf ⟨4363,-1048,-3777,4580,-1096⟩) (.leaf ⟨4359,-1089,-3756,4621,-1128⟩) (.leaf ⟨4361,-1007,-3781,4511,-1082⟩)) (.branch (.leaf ⟨4366,-965,-3799,4466,-1050⟩) (.leaf ⟨4369,-879,-3819,4350,-1005⟩) (.leaf ⟨4364,-922,-3804,4395,-1037⟩) (.leaf ⟨4367,-835,-3825,4277,-993⟩)) (.branch (.leaf ⟨4357,-1047,-3760,4553,-1115⟩) (.leaf ⟨4359,-964,-3785,4440,-1070⟩) (.leaf ⟨4355,-1005,-3763,4483,-1103⟩) (.leaf ⟨4357,-920,-3788,4369,-1059⟩)) (.branch (.leaf ⟨4362,-878,-3808,4322,-1026⟩) (.leaf ⟨4365,-790,-3829,4203,-982⟩) (.leaf ⟨4360,-833,-3812,4249,-1015⟩) (.leaf ⟨4363,-744,-3833,4128,-972⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233000 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4405,-1544,-3407,5544,-1464⟩) (.leaf ⟨4407,-1476,-3409,5461,-1416⟩) (.leaf ⟨4403,-1511,-3450,5487,-1426⟩) (.leaf ⟨4406,-1442,-3453,5400,-1375⟩)) (.branch (.leaf ⟨4409,-1407,-3408,5378,-1369⟩) (.leaf ⟨4411,-1337,-3404,5292,-1326⟩) (.leaf ⟨4408,-1372,-3453,5315,-1329⟩) (.leaf ⟨4410,-1300,-3450,5228,-1286⟩)) (.branch (.leaf ⟨4402,-1478,-3490,5427,-1386⟩) (.leaf ⟨4404,-1408,-3494,5342,-1339⟩) (.leaf ⟨4400,-1444,-3527,5369,-1351⟩) (.leaf ⟨4403,-1373,-3532,5279,-1301⟩)) (.branch (.leaf ⟨4406,-1336,-3494,5255,-1293⟩) (.leaf ⟨4409,-1263,-3492,5163,-1248⟩) (.leaf ⟨4405,-1300,-3533,5191,-1256⟩) (.leaf ⟨4407,-1226,-3531,5101,-1214⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233001 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4413,-1265,-3397,5206,-1284⟩) (.leaf ⟨4416,-1192,-3387,5115,-1243⟩) (.leaf ⟨4412,-1227,-3443,5140,-1245⟩) (.leaf ⟨4414,-1153,-3434,5051,-1207⟩)) (.branch (.leaf ⟨4418,-1118,-3374,5026,-1207⟩) (.leaf ⟨4420,-1043,-3358,4936,-1174⟩) (.leaf ⟨4416,-1078,-3422,4960,-1171⟩) (.leaf ⟨4418,-1001,-3406,4869,-1139⟩)) (.branch (.leaf ⟨4411,-1189,-3486,5074,-1207⟩) (.leaf ⟨4413,-1114,-3478,4983,-1169⟩) (.leaf ⟨4409,-1151,-3527,5010,-1174⟩) (.leaf ⟨4412,-1074,-3519,4914,-1134⟩)) (.branch (.leaf ⟨4415,-1037,-3466,4891,-1134⟩) (.leaf ⟨4417,-959,-3451,4798,-1102⟩) (.leaf ⟨4414,-996,-3507,4820,-1099⟩) (.leaf ⟨4416,-917,-3493,4725,-1067⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233002 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4399,-1410,-3562,5307,-1315⟩) (.leaf ⟨4401,-1338,-3567,5219,-1269⟩) (.leaf ⟨4397,-1376,-3593,5248,-1284⟩) (.leaf ⟨4400,-1302,-3599,5154,-1235⟩)) (.branch (.leaf ⟨4404,-1264,-3569,5126,-1222⟩) (.leaf ⟨4406,-1189,-3568,5034,-1179⟩) (.leaf ⟨4402,-1227,-3602,5063,-1191⟩) (.leaf ⟨4404,-1151,-3602,4970,-1149⟩)) (.branch (.leaf ⟨4396,-1341,-3622,5184,-1251⟩) (.leaf ⟨4398,-1267,-3629,5093,-1205⟩) (.leaf ⟨4394,-1306,-3649,5123,-1223⟩) (.leaf ⟨4397,-1230,-3656,5027,-1175⟩)) (.branch (.leaf ⟨4401,-1191,-3633,4996,-1159⟩) (.leaf ⟨4403,-1113,-3633,4902,-1118⟩) (.leaf ⟨4399,-1153,-3661,4932,-1132⟩) (.leaf ⟨4401,-1074,-3662,4836,-1091⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233003 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4408,-1112,-3564,4941,-1140⟩) (.leaf ⟨4410,-1034,-3557,4847,-1103⟩) (.leaf ⟨4407,-1073,-3599,4872,-1107⟩) (.leaf ⟨4409,-994,-3592,4777,-1071⟩)) (.branch (.leaf ⟨4412,-955,-3546,4752,-1068⟩) (.leaf ⟨4414,-875,-3532,4656,-1037⟩) (.leaf ⟨4411,-914,-3582,4680,-1037⟩) (.leaf ⟨4413,-832,-3569,4582,-1005⟩)) (.branch (.leaf ⟨4405,-1034,-3631,4806,-1079⟩) (.leaf ⟨4407,-954,-3625,4709,-1043⟩) (.leaf ⟨4404,-994,-3660,4735,-1050⟩) (.leaf ⟨4406,-913,-3655,4636,-1014⟩)) (.branch (.leaf ⟨4409,-872,-3616,4610,-1009⟩) (.leaf ⟨4411,-789,-3603,4511,-978⟩) (.leaf ⟨4408,-830,-3647,4536,-981⟩) (.leaf ⟨4410,-746,-3635,4435,-950⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233010 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4421,-967,-3339,4848,-1147⟩) (.leaf ⟨4423,-890,-3316,4756,-1121⟩) (.leaf ⟨4420,-924,-3387,4776,-1109⟩) (.leaf ⟨4422,-846,-3364,4682,-1082⟩)) (.branch (.leaf ⟨4425,-812,-3290,4662,-1097⟩) (.leaf ⟨4427,-734,-3260,4568,-1077⟩) (.leaf ⟨4424,-766,-3338,4587,-1059⟩) (.leaf ⟨4426,-686,-3309,4491,-1039⟩)) (.branch (.leaf ⟨4419,-881,-3432,4703,-1072⟩) (.leaf ⟨4421,-801,-3410,4608,-1046⟩) (.leaf ⟨4418,-837,-3475,4629,-1038⟩) (.leaf ⟨4420,-756,-3453,4532,-1012⟩)) (.branch (.leaf ⟨4423,-720,-3385,4511,-1023⟩) (.leaf ⟨4424,-639,-3356,4417,-1006⟩) (.leaf ⟨4421,-674,-3428,4438,-991⟩) (.leaf ⟨4423,-591,-3399,4339,-972⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233011 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4429,-654,-3227,4472,-1060⟩) (.leaf ⟨4430,-574,-3190,4380,-1049⟩) (.leaf ⟨4427,-605,-3276,4398,-1025⟩) (.leaf ⟨4429,-524,-3240,4300,-1011⟩)) (.branch (.leaf ⟨4432,-493,-3150,4283,-1039⟩) (.leaf ⟨4433,-412,-3107,0,0⟩) (.leaf ⟨4431,-442,-3200,4201,-1002⟩) (.leaf ⟨4432,-359,-3156,0,0⟩)) (.branch (.leaf ⟨4426,-557,-3323,4319,-989⟩) (.leaf ⟨4428,-474,-3286,4219,-976⟩) (.leaf ⟨4425,-507,-3367,4239,-955⟩) (.leaf ⟨4427,-423,-3331,4138,-942⟩)) (.branch (.leaf ⟨4429,-390,-3246,0,0⟩) (.leaf ⟨4431,-306,-3203,0,0⟩) (.leaf ⟨4428,-338,-3291,0,0⟩) (.leaf ⟨4430,-252,-3247,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233012 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4416,-793,-3515,4558,-1008⟩) (.leaf ⟨4418,-711,-3494,4460,-982⟩) (.leaf ⟨4415,-749,-3552,4483,-977⟩) (.leaf ⟨4417,-666,-3532,4383,-951⟩)) (.branch (.leaf ⟨4420,-628,-3469,4360,-959⟩) (.leaf ⟨4422,-543,-3441,4259,-939⟩) (.leaf ⟨4419,-581,-3508,4281,-928⟩) (.leaf ⟨4421,-495,-3480,4179,-909⟩)) (.branch (.leaf ⟨4413,-705,-3587,4410,-950⟩) (.leaf ⟨4415,-620,-3567,4308,-924⟩) (.leaf ⟨4412,-660,-3619,4333,-922⟩) (.leaf ⟨4414,-574,-3600,4230,-897⟩)) (.branch (.leaf ⟨4417,-534,-3544,4206,-902⟩) (.leaf ⟨4419,-447,-3516,4102,-883⟩) (.leaf ⟨4416,-486,-3577,4125,-875⟩) (.leaf ⟨4418,-398,-3550,4020,-856⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233013 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4424,-458,-3409,4158,-923⟩) (.leaf ⟨4425,-372,-3373,0,0⟩) (.leaf ⟨4422,-409,-3448,4080,-895⟩) (.leaf ⟨4424,-321,-3412,0,0⟩)) (.branch (.leaf ⟨4427,-286,-3333,0,0⟩) (.leaf ⟨4428,-199,-3289,0,0⟩) (.leaf ⟨4426,-234,-3373,0,0⟩) (.leaf ⟨4427,-145,-3329,0,0⟩)) (.branch (.leaf ⟨4421,-359,-3485,0,0⟩) (.leaf ⟨4423,-270,-3449,0,0⟩) (.leaf ⟨4419,-309,-3519,0,0⟩) (.leaf ⟨4421,-219,-3484,0,0⟩)) (.branch (.leaf ⟨4424,-181,-3410,0,0⟩) (.leaf ⟨4426,-91,-3367,0,0⟩) (.leaf ⟨4423,-128,-3445,0,0⟩) (.leaf ⟨4424,-37,-3402,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233020 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4393,-1270,-3674,5058,-1193⟩) (.leaf ⟨4395,-1194,-3682,4963,-1148⟩) (.leaf ⟨4391,-1234,-3696,4995,-1168⟩) (.leaf ⟨4394,-1156,-3705,4895,-1121⟩)) (.branch (.leaf ⟨4397,-1115,-3687,4867,-1106⟩) (.leaf ⟨4400,-1035,-3689,4766,-1063⟩) (.leaf ⟨4396,-1077,-3711,4798,-1079⟩) (.leaf ⟨4398,-996,-3713,4698,-1039⟩)) (.branch (.leaf ⟨4389,-1197,-3716,4932,-1143⟩) (.leaf ⟨4392,-1118,-3726,4830,-1097⟩) (.leaf ⟨4388,-1160,-3735,4864,-1118⟩) (.leaf ⟨4390,-1080,-3745,4764,-1075⟩)) (.branch (.leaf ⟨4394,-1038,-3732,4731,-1056⟩) (.leaf ⟨4397,-956,-3736,4626,-1014⟩) (.leaf ⟨4393,-998,-3752,4660,-1031⟩) (.leaf ⟨4395,-915,-3756,4557,-992⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233021 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4402,-954,-3688,4667,-1025⟩) (.leaf ⟨4404,-871,-3683,4566,-989⟩) (.leaf ⟨4400,-913,-3713,4598,-1001⟩) (.leaf ⟨4403,-829,-3709,4492,-964⟩)) (.branch (.leaf ⟨4406,-787,-3676,4465,-956⟩) (.leaf ⟨4408,-702,-3664,4362,-926⟩) (.leaf ⟨4405,-744,-3702,4389,-931⟩) (.leaf ⟨4407,-657,-3692,4285,-901⟩)) (.branch (.leaf ⟨4399,-872,-3736,4524,-977⟩) (.leaf ⟨4401,-787,-3733,4421,-942⟩) (.leaf ⟨4397,-830,-3757,4453,-956⟩) (.leaf ⟨4399,-744,-3755,4348,-921⟩)) (.branch (.leaf ⟨4403,-701,-3727,4316,-910⟩) (.leaf ⟨4405,-613,-3717,4210,-880⟩) (.leaf ⟨4402,-656,-3749,4238,-887⟩) (.leaf ⟨4404,-567,-3740,4131,-858⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233022 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4386,-1122,-3752,4798,-1097⟩) (.leaf ⟨4389,-1041,-3763,4694,-1052⟩) (.leaf ⟨4384,-1083,-3767,4732,-1076⟩) (.leaf ⟨4387,-1001,-3778,4626,-1032⟩)) (.branch (.leaf ⟨4391,-958,-3770,4591,-1011⟩) (.leaf ⟨4393,-874,-3775,4487,-972⟩) (.leaf ⟨4389,-918,-3787,4521,-992⟩) (.leaf ⟨4392,-832,-3792,4412,-951⟩)) (.branch (.leaf ⟨4383,-1044,-3781,4661,-1055⟩) (.leaf ⟨4385,-961,-3793,4557,-1013⟩) (.leaf ⟨4381,-1004,-3793,4593,-1037⟩) (.leaf ⟨4383,-920,-3805,4487,-996⟩)) (.branch (.leaf ⟨4387,-876,-3802,4451,-974⟩) (.leaf ⟨4390,-789,-3808,4340,-934⟩) (.leaf ⟨4386,-834,-3815,4375,-955⟩) (.leaf ⟨4388,-746,-3821,4266,-918⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233023 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4396,-788,-3777,4378,-934⟩) (.leaf ⟨4398,-701,-3775,4271,-900⟩) (.leaf ⟨4394,-745,-3794,4305,-916⟩) (.leaf ⟨4396,-656,-3793,4196,-882⟩)) (.branch (.leaf ⟨4400,-612,-3770,4163,-868⟩) (.leaf ⟨4402,-521,-3761,4054,-839⟩) (.leaf ⟨4398,-566,-3789,4087,-851⟩) (.leaf ⟨4400,-474,-3781,3976,-822⟩)) (.branch (.leaf ⟨4392,-701,-3810,4231,-898⟩) (.leaf ⟨4394,-611,-3810,4121,-865⟩) (.leaf ⟨4390,-657,-3825,4156,-883⟩) (.leaf ⟨4393,-566,-3825,4041,-848⟩)) (.branch (.leaf ⟨4397,-520,-3806,4006,-833⟩) (.leaf ⟨4399,-427,-3798,3894,-804⟩) (.leaf ⟨4395,-473,-3821,3928,-818⟩) (.leaf ⟨4397,-379,-3814,3814,-790⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233030 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4411,-615,-3649,4255,-896⟩) (.leaf ⟨4412,-527,-3631,4154,-874⟩) (.leaf ⟨4409,-570,-3677,4179,-874⟩) (.leaf ⟨4411,-481,-3659,4073,-849⟩)) (.branch (.leaf ⟨4414,-439,-3608,4048,-852⟩) (.leaf ⟨4416,-349,-3582,0,0⟩) (.leaf ⟨4413,-390,-3637,3966,-828⟩) (.leaf ⟨4415,-299,-3612,0,0⟩)) (.branch (.leaf ⟨4407,-523,-3703,4103,-853⟩) (.leaf ⟨4409,-433,-3686,3995,-829⟩) (.leaf ⟨4406,-477,-3727,4022,-831⟩) (.leaf ⟨4408,-385,-3710,3913,-807⟩)) (.branch (.leaf ⟨4411,-342,-3664,0,0⟩) (.leaf ⟨4413,-249,-3639,0,0⟩) (.leaf ⟨4410,-292,-3689,0,0⟩) (.leaf ⟨4412,-199,-3664,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233031 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4418,-258,-3552,0,0⟩) (.leaf ⟨4420,-167,-3517,0,0⟩) (.leaf ⟨4416,-207,-3582,0,0⟩) (.leaf ⟨4418,-115,-3548,0,0⟩)) (.branch (.leaf ⟨4421,-75,-3478,0,0⟩) (.leaf ⟨4423,18,-3435,0,0⟩) (.leaf ⟨4420,-21,-3509,0,0⟩) (.leaf ⟨4422,73,-3467,0,0⟩)) (.branch (.leaf ⟨4415,-156,-3610,0,0⟩) (.leaf ⟨4417,-62,-3576,0,0⟩) (.leaf ⟨4413,-104,-3635,0,0⟩) (.leaf ⟨4415,-9,-3602,0,0⟩)) (.branch (.leaf ⟨4419,33,-3538,0,0⟩) (.leaf ⟨4421,128,-3496,0,0⟩) (.leaf ⟨4418,87,-3565,0,0⟩) (.leaf ⟨4420,184,-3523,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233032 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4404,-429,-3749,3944,-813⟩) (.leaf ⟨4406,-337,-3732,3833,-790⟩) (.leaf ⟨4402,-381,-3769,3865,-796⟩) (.leaf ⟨4404,-287,-3753,0,0⟩)) (.branch (.leaf ⟨4408,-243,-3712,0,0⟩) (.leaf ⟨4410,-148,-3688,0,0⟩) (.leaf ⟨4406,-192,-3733,0,0⟩) (.leaf ⟨4408,-96,-3709,0,0⟩)) (.branch (.leaf ⟨4401,-333,-3787,3781,-779⟩) (.leaf ⟨4403,-237,-3772,0,0⟩) (.leaf ⟨4399,-283,-3804,0,0⟩) (.leaf ⟨4401,-187,-3789,0,0⟩)) (.branch (.leaf ⟨4405,-141,-3753,0,0⟩) (.leaf ⟨4407,-43,-3729,0,0⟩) (.leaf ⟨4403,-89,-3770,0,0⟩) (.leaf ⟨4405,10,-3747,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233033 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4412,-52,-3659,0,0⟩) (.leaf ⟨4414,45,-3627,0,0⟩) (.leaf ⟨4410,1,-3681,0,0⟩) (.leaf ⟨4413,99,-3649,0,0⟩)) (.branch (.leaf ⟨4416,142,-3589,0,0⟩) (.leaf ⟨4419,240,-3548,0,0⟩) (.leaf ⟨4415,198,-3612,0,0⟩) (.leaf ⟨4418,297,-3571,0,0⟩)) (.branch (.leaf ⟨4409,55,-3702,0,0⟩) (.leaf ⟨4412,155,-3670,0,0⟩) (.leaf ⟨4408,110,-3720,0,0⟩) (.leaf ⟨4410,211,-3688,0,0⟩)) (.branch (.leaf ⟨4414,255,-3633,0,0⟩) (.leaf ⟨4417,355,-3592,0,0⟩) (.leaf ⟨4413,312,-3652,0,0⟩) (.leaf ⟨4415,414,-3612,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233100 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4435,-330,-3060,0,0⟩) (.leaf ⟨4436,-247,-3009,0,0⟩) (.leaf ⟨4434,-275,-3108,0,0⟩) (.leaf ⟨4435,-191,-3058,0,0⟩)) (.branch (.leaf ⟨4437,-164,-2955,0,0⟩) (.leaf ⟨4439,-80,-2897,0,0⟩) (.leaf ⟨4436,-107,-3003,0,0⟩) (.leaf ⟨4438,-22,-2945,0,0⟩)) (.branch (.leaf ⟨4432,-221,-3155,0,0⟩) (.leaf ⟨4434,-135,-3104,0,0⟩) (.leaf ⟨4431,-166,-3199,0,0⟩) (.leaf ⟨4433,-79,-3148,0,0⟩)) (.branch (.leaf ⟨4435,-50,-3049,0,0⟩) (.leaf ⟨4437,36,-2990,0,0⟩) (.leaf ⟨4434,8,-3092,0,0⟩) (.leaf ⟨4436,95,-3033,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233101 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4440,4,-2836,0,0⟩) (.leaf ⟨4442,88,-2771,0,0⟩) (.leaf ⟨4439,63,-2883,0,0⟩) (.leaf ⟨4441,149,-2817,0,0⟩)) (.branch (.leaf ⟨4443,173,-2703,0,0⟩) (.leaf ⟨4445,258,-2631,0,0⟩) (.leaf ⟨4443,235,-2748,0,0⟩) (.leaf ⟨4444,321,-2675,0,0⟩)) (.branch (.leaf ⟨4439,123,-2927,0,0⟩) (.leaf ⟨4440,210,-2861,0,0⟩) (.leaf ⟨4438,183,-2970,0,0⟩) (.leaf ⟨4440,271,-2903,0,0⟩)) (.branch (.leaf ⟨4442,297,-2791,0,0⟩) (.leaf ⟨4444,384,-2717,0,0⟩) (.leaf ⟨4441,359,-2832,0,0⟩) (.leaf ⟨4443,447,-2757,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233102 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4430,-111,-3242,0,0⟩) (.leaf ⟨4431,-23,-3190,0,0⟩) (.leaf ⟨4429,-56,-3281,0,0⟩) (.leaf ⟨4430,33,-3230,0,0⟩)) (.branch (.leaf ⟨4433,65,-3134,0,0⟩) (.leaf ⟨4435,154,-3075,0,0⟩) (.leaf ⟨4432,123,-3174,0,0⟩) (.leaf ⟨4434,213,-3114,0,0⟩)) (.branch (.leaf ⟨4427,-1,-3319,0,0⟩) (.leaf ⟨4429,90,-3267,0,0⟩) (.leaf ⟨4426,55,-3355,0,0⟩) (.leaf ⟨4429,147,-3303,0,0⟩)) (.branch (.leaf ⟨4432,181,-3211,0,0⟩) (.leaf ⟨4434,272,-3151,0,0⟩) (.leaf ⟨4431,239,-3247,0,0⟩) (.leaf ⟨4433,332,-3187,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233103 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4437,243,-3011,0,0⟩) (.leaf ⟨4439,332,-2943,0,0⟩) (.leaf ⟨4436,303,-3050,0,0⟩) (.leaf ⟨4438,394,-2982,0,0⟩)) (.branch (.leaf ⟨4440,422,-2872,0,0⟩) (.leaf ⟨4442,511,-2796,0,0⟩) (.leaf ⟨4440,484,-2909,0,0⟩) (.leaf ⟨4441,575,-2833,0,0⟩)) (.branch (.leaf ⟨4435,364,-3087,0,0⟩) (.leaf ⟨4437,456,-3018,0,0⟩) (.leaf ⟨4435,425,-3122,0,0⟩) (.leaf ⟨4436,518,-3053,0,0⟩)) (.branch (.leaf ⟨4439,547,-2945,0,0⟩) (.leaf ⟨4440,639,-2868,0,0⟩) (.leaf ⟨4438,611,-2980,0,0⟩) (.leaf ⟨4440,704,-2902,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233110 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4446,343,-2556,0,0⟩) (.leaf ⟨4448,429,-2477,0,0⟩) (.leaf ⟨4446,407,-2598,0,0⟩) (.leaf ⟨4447,494,-2518,0,0⟩)) (.branch (.leaf ⟨4449,515,-2395,0,0⟩) (.leaf ⟨4450,602,-2309,0,0⟩) (.leaf ⟨4448,581,-2434,0,0⟩) (.leaf ⟨4449,669,-2347,0,0⟩)) (.branch (.leaf ⟨4445,472,-2639,0,0⟩) (.leaf ⟨4446,559,-2558,0,0⟩) (.leaf ⟨4444,536,-2678,0,0⟩) (.leaf ⟨4446,625,-2596,0,0⟩)) (.branch (.leaf ⟨4448,647,-2473,0,0⟩) (.leaf ⟨4449,736,-2384,0,0⟩) (.leaf ⟨4447,714,-2510,0,0⟩) (.leaf ⟨4448,803,-2419,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233111 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.leaf ⟨4460,766,-2192,0,0⟩) (.leaf ⟨4462,942,-1997,0,0⟩) (.branch (.leaf ⟨4450,824,-2291,0,0⟩) (.leaf ⟨4451,913,-2195,0,0⟩) (.leaf ⟨4449,892,-2325,0,0⟩) (.leaf ⟨4450,981,-2228,0,0⟩)) (.leaf ⟨4461,1081,-2059,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233112 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4444,601,-2716,0,0⟩) (.leaf ⟨4445,691,-2633,0,0⟩) (.leaf ⟨4443,666,-2752,0,0⟩) (.leaf ⟨4444,757,-2668,0,0⟩)) (.branch (.leaf ⟨4446,780,-2545,0,0⟩) (.leaf ⟨4447,870,-2453,0,0⟩) (.leaf ⟨4445,847,-2579,0,0⟩) (.leaf ⟨4447,938,-2486,0,0⟩)) (.branch (.leaf ⟨4442,731,-2787,0,0⟩) (.leaf ⟨4443,823,-2701,0,0⟩) (.leaf ⟨4441,797,-2820,0,0⟩) (.leaf ⟨4443,889,-2733,0,0⟩)) (.branch (.leaf ⟨4445,915,-2612,0,0⟩) (.leaf ⟨4446,1006,-2518,0,0⟩) (.leaf ⟨4444,982,-2643,0,0⟩) (.leaf ⟨4445,1075,-2548,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233113 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4448,960,-2358,0,0⟩) (.leaf ⟨4449,1050,-2259,0,0⟩) (.leaf ⟨4448,1029,-2389,0,0⟩) (.leaf ⟨4449,1120,-2289,0,0⟩)) (.leaf ⟨4460,1220,-2116,0,0⟩) (.branch (.leaf ⟨4447,1098,-2420,0,0⟩) (.leaf ⟨4448,1189,-2317,0,0⟩) (.leaf ⟨4446,1167,-2448,0,0⟩) (.leaf ⟨4447,1259,-2345,0,0⟩)) (.branch (.leaf ⟨4449,1281,-2211,0,0⟩) (.leaf ⟨4450,1372,-2100,0,0⟩) (.leaf ⟨4448,1351,-2237,0,0⟩) (.leaf ⟨4449,1443,-2125,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233120 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4425,111,-3388,0,0⟩) (.leaf ⟨4428,204,-3337,0,0⟩) (.leaf ⟨4424,167,-3419,0,0⟩) (.leaf ⟨4427,262,-3368,0,0⟩)) (.branch (.leaf ⟨4430,298,-3281,0,0⟩) (.leaf ⟨4432,392,-3220,0,0⟩) (.leaf ⟨4429,357,-3312,0,0⟩) (.leaf ⟨4431,452,-3252,0,0⟩)) (.branch (.leaf ⟨4423,224,-3449,0,0⟩) (.leaf ⟨4426,320,-3397,0,0⟩) (.leaf ⟨4422,281,-3476,0,0⟩) (.leaf ⟨4425,378,-3425,0,0⟩)) (.branch (.leaf ⟨4428,416,-3342,0,0⟩) (.leaf ⟨4430,513,-3281,0,0⟩) (.leaf ⟨4427,476,-3369,0,0⟩) (.leaf ⟨4429,574,-3309,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233121 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4434,486,-3155,0,0⟩) (.leaf ⟨4435,580,-3086,0,0⟩) (.leaf ⟨4433,547,-3187,0,0⟩) (.leaf ⟨4435,643,-3117,0,0⟩)) (.branch (.leaf ⟨4437,674,-3012,0,0⟩) (.leaf ⟨4439,768,-2934,0,0⟩) (.leaf ⟨4436,738,-3043,0,0⟩) (.leaf ⟨4438,834,-2964,0,0⟩)) (.branch (.leaf ⟨4432,609,-3216,0,0⟩) (.leaf ⟨4434,706,-3146,0,0⟩) (.leaf ⟨4431,672,-3243,0,0⟩) (.leaf ⟨4433,770,-3173,0,0⟩)) (.branch (.leaf ⟨4435,803,-3072,0,0⟩) (.leaf ⟨4437,899,-2992,0,0⟩) (.leaf ⟨4434,867,-3098,0,0⟩) (.leaf ⟨4436,965,-3019,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233122 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4421,339,-3501,0,0⟩) (.leaf ⟨4424,438,-3450,0,0⟩) (.leaf ⟨4420,397,-3525,0,0⟩) (.leaf ⟨4422,497,-3474,0,0⟩)) (.branch (.leaf ⟨4426,537,-3395,0,0⟩) (.leaf ⟨4428,636,-3334,0,0⟩) (.leaf ⟨4425,597,-3418,0,0⟩) (.leaf ⟨4427,698,-3358,0,0⟩)) (.branch (.leaf ⟨4419,456,-3546,0,0⟩) (.leaf ⟨4421,558,-3496,0,0⟩) (.leaf ⟨4418,516,-3566,0,0⟩) (.leaf ⟨4420,619,-3516,0,0⟩)) (.branch (.leaf ⟨4423,659,-3440,0,0⟩) (.leaf ⟨4426,761,-3380,0,0⟩) (.leaf ⟨4422,721,-3460,0,0⟩) (.leaf ⟨4424,824,-3400,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233123 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4430,735,-3269,0,0⟩) (.leaf ⟨4432,834,-3199,0,0⟩) (.leaf ⟨4429,798,-3293,0,0⟩) (.leaf ⟨4430,898,-3222,0,0⟩)) (.branch (.leaf ⟨4433,933,-3124,0,0⟩) (.leaf ⟨4435,1031,-3044,0,0⟩) (.leaf ⟨4432,999,-3147,0,0⟩) (.leaf ⟨4434,1098,-3067,0,0⟩)) (.branch (.leaf ⟨4428,862,-3315,0,0⟩) (.leaf ⟨4429,964,-3244,0,0⟩) (.leaf ⟨4426,927,-3335,0,0⟩) (.leaf ⟨4428,1030,-3264,0,0⟩)) (.branch (.leaf ⟨4431,1065,-3169,0,0⟩) (.leaf ⟨4433,1166,-3088,0,0⟩) (.leaf ⟨4430,1132,-3189,0,0⟩) (.leaf ⟨4432,1234,-3108,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233130 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4440,862,-2851,0,0⟩) (.leaf ⟨4442,956,-2764,0,0⟩) (.leaf ⟨4439,929,-2881,0,0⟩) (.leaf ⟨4441,1024,-2793,0,0⟩)) (.branch (.leaf ⟨4443,1050,-2672,0,0⟩) (.leaf ⟨4444,1143,-2576,0,0⟩) (.leaf ⟨4442,1118,-2700,0,0⟩) (.leaf ⟨4443,1212,-2603,0,0⟩)) (.branch (.leaf ⟨4438,995,-2908,0,0⟩) (.leaf ⟨4440,1091,-2820,0,0⟩) (.leaf ⟨4437,1062,-2934,0,0⟩) (.leaf ⟨4439,1159,-2845,0,0⟩)) (.branch (.leaf ⟨4441,1187,-2726,0,0⟩) (.leaf ⟨4442,1282,-2628,0,0⟩) (.leaf ⟨4440,1256,-2751,0,0⟩) (.leaf ⟨4441,1351,-2652,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233131 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4445,1236,-2476,0,0⟩) (.leaf ⟨4446,1329,-2371,0,0⟩) (.leaf ⟨4444,1306,-2501,0,0⟩) (.leaf ⟨4445,1400,-2395,0,0⟩)) (.branch (.leaf ⟨4447,1422,-2261,0,0⟩) (.leaf ⟨4448,1514,-2148,0,0⟩) (.leaf ⟨4446,1493,-2285,0,0⟩) (.leaf ⟨4447,1586,-2170,0,0⟩)) (.branch (.leaf ⟨4444,1376,-2526,0,0⟩) (.leaf ⟨4445,1471,-2419,0,0⟩) (.leaf ⟨4443,1447,-2549,0,0⟩) (.leaf ⟨4444,1542,-2440,0,0⟩)) (.branch (.leaf ⟨4445,1564,-2307,0,0⟩) (.leaf ⟨4446,1657,-2190,0,0⟩) (.leaf ⟨4444,1636,-2327,0,0⟩) (.leaf ⟨4445,1730,-2210,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233132 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4436,1130,-2959,0,0⟩) (.leaf ⟨4438,1227,-2869,0,0⟩) (.leaf ⟨4435,1198,-2981,0,0⟩) (.leaf ⟨4437,1296,-2891,0,0⟩)) (.branch (.leaf ⟨4439,1325,-2774,0,0⟩) (.leaf ⟨4440,1422,-2675,0,0⟩) (.leaf ⟨4438,1395,-2796,0,0⟩) (.leaf ⟨4439,1492,-2695,0,0⟩)) (.branch (.leaf ⟨4434,1266,-3002,0,0⟩) (.leaf ⟨4436,1366,-2912,0,0⟩) (.leaf ⟨4433,1335,-3022,0,0⟩) (.leaf ⟨4435,1436,-2930,0,0⟩)) (.branch (.leaf ⟨4437,1465,-2816,0,0⟩) (.leaf ⟨4438,1563,-2715,0,0⟩) (.leaf ⟨4436,1536,-2834,0,0⟩) (.leaf ⟨4437,1635,-2732,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233133 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4442,1518,-2570,0,0⟩) (.leaf ⟨4443,1613,-2461,0,0⟩) (.leaf ⟨4441,1589,-2590,0,0⟩) (.leaf ⟨4442,1685,-2480,0,0⟩)) (.branch (.leaf ⟨4443,1708,-2347,0,0⟩) (.leaf ⟨4444,1802,-2228,0,0⟩) (.leaf ⟨4442,1781,-2364,0,0⟩) (.leaf ⟨4443,1875,-2244,0,0⟩)) (.branch (.leaf ⟨4439,1661,-2608,0,0⟩) (.leaf ⟨4440,1758,-2497,0,0⟩) (.leaf ⟨4438,1733,-2625,0,0⟩) (.leaf ⟨4439,1830,-2513,0,0⟩)) (.branch (.leaf ⟨4441,1853,-2381,0,0⟩) (.leaf ⟨4442,1948,-2259,0,0⟩) (.leaf ⟨4440,1927,-2396,0,0⟩) (.leaf ⟨4441,2022,-2273,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233200 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4379,-963,-3804,4524,-1021⟩) (.leaf ⟨4381,-878,-3817,4416,-980⟩) (.leaf ⟨4377,-921,-3814,4454,-1005⟩) (.leaf ⟨4380,-835,-3827,4340,-963⟩)) (.branch (.leaf ⟨4384,-791,-3827,4303,-939⟩) (.leaf ⟨4386,-702,-3834,4192,-902⟩) (.leaf ⟨4382,-747,-3838,4229,-925⟩) (.leaf ⟨4384,-657,-3845,4117,-888⟩)) (.branch (.leaf ⟨4375,-879,-3822,4382,-991⟩) (.leaf ⟨4378,-792,-3836,4267,-949⟩) (.leaf ⟨4373,-836,-3830,4310,-977⟩) (.leaf ⟨4376,-747,-3844,4193,-936⟩)) (.branch (.leaf ⟨4380,-702,-3847,4154,-911⟩) (.leaf ⟨4383,-611,-3855,4037,-873⟩) (.leaf ⟨4378,-656,-3856,4079,-899⟩) (.leaf ⟨4381,-564,-3864,3959,-861⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233201 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4389,-611,-3838,4076,-866⟩) (.leaf ⟨4391,-519,-3838,3963,-834⟩) (.leaf ⟨4387,-565,-3850,3999,-852⟩) (.leaf ⟨4389,-471,-3851,3885,-820⟩)) (.branch (.leaf ⟨4393,-425,-3835,3849,-804⟩) (.leaf ⟨4395,-330,-3829,3734,-776⟩) (.leaf ⟨4391,-376,-3848,3769,-791⟩) (.leaf ⟨4393,-280,-3842,3652,-764⟩)) (.branch (.leaf ⟨4385,-518,-3860,3921,-840⟩) (.leaf ⟨4387,-423,-3862,3805,-808⟩) (.leaf ⟨4383,-470,-3869,3842,-828⟩) (.leaf ⟨4385,-374,-3871,3724,-797⟩)) (.branch (.leaf ⟨4389,-327,-3860,3688,-779⟩) (.leaf ⟨4391,-229,-3854,0,0⟩) (.leaf ⟨4387,-276,-3870,3605,-769⟩) (.leaf ⟨4390,-177,-3864,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233202 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4371,-791,-3837,4236,-965⟩) (.leaf ⟨4374,-702,-3851,4118,-924⟩) (.leaf ⟨4369,-746,-3842,4162,-953⟩) (.leaf ⟨4372,-655,-3857,4041,-913⟩)) (.branch (.leaf ⟨4376,-610,-3863,4002,-887⟩) (.leaf ⟨4379,-516,-3872,3880,-851⟩) (.leaf ⟨4374,-562,-3870,3924,-877⟩) (.leaf ⟨4377,-467,-3879,3801,-841⟩)) (.branch (.leaf ⟨4367,-700,-3847,4086,-943⟩) (.leaf ⟨4370,-607,-3863,3964,-903⟩) (.leaf ⟨4365,-652,-3852,4009,-933⟩) (.leaf ⟨4368,-558,-3867,3885,-894⟩)) (.branch (.leaf ⟨4372,-513,-3875,3844,-867⟩) (.leaf ⟨4375,-417,-3885,3720,-832⟩) (.leaf ⟨4370,-463,-3880,3764,-859⟩) (.leaf ⟨4373,-365,-3890,3638,-824⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233203 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,-421,-3878,3762,-818⟩) (.leaf ⟨4383,-323,-3880,3643,-788⟩) (.leaf ⟨4379,-370,-3885,3681,-809⟩) (.leaf ⟨4381,-272,-3888,3560,-779⟩)) (.branch (.leaf ⟨4385,-224,-3879,3522,-759⟩) (.leaf ⟨4388,-124,-3874,0,0⟩) (.leaf ⟨4383,-172,-3887,0,0⟩) (.leaf ⟨4386,-70,-3882,0,0⟩)) (.branch (.leaf ⟨4377,-319,-3891,3598,-800⟩) (.leaf ⟨4379,-219,-3894,3476,-771⟩) (.leaf ⟨4375,-266,-3897,3515,-793⟩) (.leaf ⟨4377,-165,-3900,3391,-764⟩)) (.branch (.leaf ⟨4381,-118,-3894,0,0⟩) (.leaf ⟨4384,-15,-3890,0,0⟩) (.leaf ⟨4379,-62,-3900,0,0⟩) (.leaf ⟨4382,42,-3896,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233210 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4397,-233,-3819,0,0⟩) (.leaf ⟨4399,-135,-3804,0,0⟩) (.leaf ⟨4395,-182,-3832,0,0⟩) (.leaf ⟨4397,-83,-3818,0,0⟩)) (.branch (.leaf ⟨4401,-36,-3786,0,0⟩) (.leaf ⟨4404,64,-3764,0,0⟩) (.leaf ⟨4400,18,-3801,0,0⟩) (.leaf ⟨4402,119,-3779,0,0⟩)) (.branch (.leaf ⟨4394,-130,-3844,0,0⟩) (.leaf ⟨4396,-29,-3831,0,0⟩) (.leaf ⟨4392,-77,-3855,0,0⟩) (.leaf ⟨4394,25,-3842,0,0⟩)) (.branch (.leaf ⟨4398,72,-3814,0,0⟩) (.leaf ⟨4401,175,-3792,0,0⟩) (.leaf ⟨4397,128,-3825,0,0⟩) (.leaf ⟨4400,232,-3804,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233211 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4406,165,-3737,0,0⟩) (.leaf ⟨4409,267,-3706,0,0⟩) (.leaf ⟨4405,222,-3752,0,0⟩) (.leaf ⟨4408,325,-3721,0,0⟩)) (.branch (.leaf ⟨4412,370,-3670,0,0⟩) (.leaf ⟨4414,473,-3629,0,0⟩) (.leaf ⟨4411,429,-3686,0,0⟩) (.leaf ⟨4413,533,-3646,0,0⟩)) (.branch (.leaf ⟨4404,279,-3766,0,0⟩) (.leaf ⟨4407,383,-3735,0,0⟩) (.leaf ⟨4403,337,-3778,0,0⟩) (.leaf ⟨4405,443,-3748,0,0⟩)) (.branch (.leaf ⟨4409,488,-3700,0,0⟩) (.leaf ⟨4412,594,-3660,0,0⟩) (.leaf ⟨4408,549,-3713,0,0⟩) (.leaf ⟨4410,656,-3673,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233212 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4390,-22,-3865,0,0⟩) (.leaf ⟨4393,81,-3853,0,0⟩) (.leaf ⟨4388,33,-3874,0,0⟩) (.leaf ⟨4391,137,-3861,0,0⟩)) (.branch (.leaf ⟨4396,185,-3836,0,0⟩) (.leaf ⟨4398,290,-3815,0,0⟩) (.leaf ⟨4394,243,-3845,0,0⟩) (.leaf ⟨4397,350,-3824,0,0⟩)) (.branch (.leaf ⟨4387,90,-3881,0,0⟩) (.leaf ⟨4390,195,-3869,0,0⟩) (.leaf ⟨4385,148,-3888,0,0⟩) (.leaf ⟨4388,255,-3876,0,0⟩)) (.branch (.leaf ⟨4393,302,-3853,0,0⟩) (.leaf ⟨4396,410,-3833,0,0⟩) (.leaf ⟨4391,363,-3860,0,0⟩) (.leaf ⟨4394,472,-3840,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233213 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4401,397,-3789,0,0⟩) (.leaf ⟨4404,503,-3759,0,0⟩) (.leaf ⟨4400,457,-3799,0,0⟩) (.leaf ⟨4403,565,-3769,0,0⟩)) (.branch (.leaf ⟨4407,611,-3724,0,0⟩) (.leaf ⟨4409,719,-3685,0,0⟩) (.leaf ⟨4405,674,-3735,0,0⟩) (.leaf ⟨4408,783,-3695,0,0⟩)) (.branch (.leaf ⟨4399,519,-3808,0,0⟩) (.leaf ⟨4401,628,-3778,0,0⟩) (.leaf ⟨4397,582,-3815,0,0⟩) (.leaf ⟨4400,693,-3786,0,0⟩)) (.branch (.leaf ⟨4404,738,-3744,0,0⟩) (.leaf ⟨4406,849,-3704,0,0⟩) (.leaf ⟨4402,804,-3751,0,0⟩) (.leaf ⟨4405,915,-3712,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233300 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4417,577,-3584,0,0⟩) (.leaf ⟨4419,680,-3534,0,0⟩) (.leaf ⟨4415,638,-3600,0,0⟩) (.leaf ⟨4418,743,-3550,0,0⟩)) (.branch (.leaf ⟨4421,784,-3479,0,0⟩) (.leaf ⟨4423,888,-3419,0,0⟩) (.leaf ⟨4420,848,-3495,0,0⟩) (.leaf ⟨4422,953,-3435,0,0⟩)) (.branch (.leaf ⟨4414,700,-3615,0,0⟩) (.leaf ⟨4416,806,-3565,0,0⟩) (.leaf ⟨4413,763,-3629,0,0⟩) (.leaf ⟨4415,871,-3579,0,0⟩)) (.branch (.leaf ⟨4419,913,-3511,0,0⟩) (.leaf ⟨4421,1019,-3450,0,0⟩) (.leaf ⟨4417,978,-3524,0,0⟩) (.leaf ⟨4420,1086,-3464,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233301 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4425,992,-3353,0,0⟩) (.leaf ⟨4427,1096,-3283,0,0⟩) (.leaf ⟨4424,1058,-3370,0,0⟩) (.leaf ⟨4426,1163,-3299,0,0⟩)) (.branch (.leaf ⟨4429,1199,-3207,0,0⟩) (.leaf ⟨4431,1302,-3126,0,0⟩) (.leaf ⟨4428,1268,-3223,0,0⟩) (.leaf ⟨4429,1372,-3142,0,0⟩)) (.branch (.leaf ⟨4423,1125,-3385,0,0⟩) (.leaf ⟨4425,1231,-3314,0,0⟩) (.leaf ⟨4421,1193,-3399,0,0⟩) (.leaf ⟨4423,1300,-3328,0,0⟩)) (.branch (.leaf ⟨4426,1337,-3238,0,0⟩) (.leaf ⟨4428,1442,-3157,0,0⟩) (.leaf ⟨4425,1407,-3252,0,0⟩) (.leaf ⟨4427,1512,-3170,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233302 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4412,828,-3640,0,0⟩) (.leaf ⟨4414,936,-3591,0,0⟩) (.leaf ⟨4410,893,-3651,0,0⟩) (.leaf ⟨4413,1003,-3601,0,0⟩)) (.branch (.leaf ⟨4416,1045,-3536,0,0⟩) (.leaf ⟨4418,1154,-3476,0,0⟩) (.leaf ⟨4415,1113,-3547,0,0⟩) (.leaf ⟨4417,1222,-3487,0,0⟩)) (.branch (.leaf ⟨4409,960,-3660,0,0⟩) (.leaf ⟨4411,1071,-3611,0,0⟩) (.leaf ⟨4407,1027,-3668,0,0⟩) (.leaf ⟨4410,1139,-3619,0,0⟩)) (.branch (.leaf ⟨4413,1181,-3556,0,0⟩) (.leaf ⟨4415,1292,-3496,0,0⟩) (.leaf ⟨4412,1251,-3564,0,0⟩) (.leaf ⟨4414,1363,-3504,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233303 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4420,1262,-3411,0,0⟩) (.leaf ⟨4422,1370,-3340,0,0⟩) (.leaf ⟨4419,1332,-3421,0,0⟩) (.leaf ⟨4421,1441,-3350,0,0⟩)) (.branch (.leaf ⟨4424,1477,-3263,0,0⟩) (.leaf ⟨4426,1584,-3182,0,0⟩) (.leaf ⟨4423,1549,-3274,0,0⟩) (.leaf ⟨4424,1656,-3192,0,0⟩)) (.branch (.leaf ⟨4417,1402,-3430,0,0⟩) (.leaf ⟨4419,1512,-3359,0,0⟩) (.leaf ⟨4416,1474,-3438,0,0⟩) (.leaf ⟨4418,1585,-3367,0,0⟩)) (.branch (.leaf ⟨4421,1621,-3283,0,0⟩) (.leaf ⟨4423,1730,-3200,0,0⟩) (.leaf ⟨4420,1695,-3290,0,0⟩) (.leaf ⟨4421,1804,-3207,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233310 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4432,1405,-3039,0,0⟩) (.leaf ⟨4434,1506,-2948,0,0⟩) (.leaf ⟨4431,1475,-3055,0,0⟩) (.leaf ⟨4432,1577,-2963,0,0⟩)) (.branch (.leaf ⟨4435,1607,-2851,0,0⟩) (.leaf ⟨4436,1707,-2748,0,0⟩) (.leaf ⟨4434,1679,-2866,0,0⟩) (.leaf ⟨4435,1779,-2763,0,0⟩)) (.branch (.leaf ⟨4430,1546,-3070,0,0⟩) (.leaf ⟨4431,1649,-2977,0,0⟩) (.leaf ⟨4428,1617,-3083,0,0⟩) (.leaf ⟨4430,1721,-2990,0,0⟩)) (.branch (.leaf ⟨4432,1751,-2879,0,0⟩) (.leaf ⟨4434,1852,-2776,0,0⟩) (.leaf ⟨4431,1824,-2891,0,0⟩) (.leaf ⟨4432,1926,-2787,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233311 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4437,1806,-2641,0,0⟩) (.leaf ⟨4438,1904,-2528,0,0⟩) (.leaf ⟨4436,1879,-2654,0,0⟩) (.leaf ⟨4437,1977,-2541,0,0⟩)) (.branch (.leaf ⟨4439,2000,-2409,0,0⟩) (.leaf ⟨4440,2096,-2286,0,0⟩) (.leaf ⟨4438,2074,-2422,0,0⟩) (.leaf ⟨4439,2170,-2297,0,0⟩)) (.branch (.leaf ⟨4435,1953,-2667,0,0⟩) (.leaf ⟨4436,2051,-2552,0,0⟩) (.leaf ⟨4434,2027,-2678,0,0⟩) (.leaf ⟨4434,2126,-2562,0,0⟩)) (.branch (.leaf ⟨4437,2149,-2432,0,0⟩) (.leaf ⟨4437,2245,-2307,0,0⟩) (.leaf ⟨4435,2224,-2442,0,0⟩) (.leaf ⟨4436,2320,-2315,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233312 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4427,1690,-3094,0,0⟩) (.leaf ⟨4429,1794,-3001,0,0⟩) (.leaf ⟨4426,1763,-3104,0,0⟩) (.leaf ⟨4427,1868,-3010,0,0⟩)) (.branch (.leaf ⟨4430,1898,-2902,0,0⟩) (.leaf ⟨4431,2001,-2797,0,0⟩) (.leaf ⟨4429,1973,-2911,0,0⟩) (.leaf ⟨4430,2076,-2806,0,0⟩)) (.branch (.leaf ⟨4424,1837,-3112,0,0⟩) (.leaf ⟨4426,1943,-3018,0,0⟩) (.leaf ⟨4423,1912,-3119,0,0⟩) (.leaf ⟨4424,2018,-3025,0,0⟩)) (.branch (.leaf ⟨4427,2048,-2918,0,0⟩) (.leaf ⟨4428,2151,-2813,0,0⟩) (.leaf ⟨4426,2124,-2925,0,0⟩) (.leaf ⟨4427,2228,-2818,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233313 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4432,2102,-2687,0,0⟩) (.leaf ⟨4433,2201,-2571,0,0⟩) (.leaf ⟨4431,2177,-2695,0,0⟩) (.leaf ⟨4432,2277,-2578,0,0⟩)) (.branch (.leaf ⟨4434,2299,-2449,0,0⟩) (.leaf ⟨4435,2396,-2322,0,0⟩) (.leaf ⟨4433,2375,-2456,0,0⟩) (.leaf ⟨4433,2472,-2328,0,0⟩)) (.branch (.leaf ⟨4429,2253,-2701,0,0⟩) (.leaf ⟨4430,2353,-2584,0,0⟩) (.leaf ⟨4428,2330,-2706,0,0⟩) (.leaf ⟨4429,2430,-2589,0,0⟩)) (.branch (.leaf ⟨4431,2452,-2461,0,0⟩) (.leaf ⟨4432,2549,-2332,0,0⟩) (.leaf ⟨4430,2529,-2465,0,0⟩) (.leaf ⟨4431,2626,-2335,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233320 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.leaf ⟨4429,1188,-3654,0,0⟩) (.branch (.leaf ⟨4411,1322,-3571,0,0⟩) (.leaf ⟨4413,1435,-3510,0,0⟩) (.leaf ⟨4409,1395,-3576,0,0⟩) (.leaf ⟨4411,1508,-3516,0,0⟩)) (.leaf ⟨4427,1333,-3663,0,0⟩) (.branch (.leaf ⟨4407,1469,-3580,0,0⟩) (.leaf ⟨4410,1583,-3520,0,0⟩) (.leaf ⟨4406,1544,-3584,0,0⟩) (.leaf ⟨4408,1659,-3523,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233321 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4415,1547,-3445,0,0⟩) (.leaf ⟨4416,1659,-3373,0,0⟩) (.leaf ⟨4413,1621,-3450,0,0⟩) (.leaf ⟨4415,1734,-3378,0,0⟩)) (.branch (.leaf ⟨4418,1769,-3296,0,0⟩) (.leaf ⟨4420,1879,-3213,0,0⟩) (.leaf ⟨4417,1845,-3301,0,0⟩) (.leaf ⟨4418,1955,-3218,0,0⟩)) (.branch (.leaf ⟨4412,1697,-3454,0,0⟩) (.leaf ⟨4413,1810,-3382,0,0⟩) (.leaf ⟨4410,1774,-3457,0,0⟩) (.leaf ⟨4412,1887,-3385,0,0⟩)) (.branch (.leaf ⟨4415,1922,-3304,0,0⟩) (.leaf ⟨4417,2033,-3221,0,0⟩) (.leaf ⟨4414,2000,-3307,0,0⟩) (.leaf ⟨4415,2111,-3223,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233322 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.leaf ⟨4425,1485,-3668,0,0⟩) (.branch (.leaf ⟨4404,1621,-3586,0,0⟩) (.leaf ⟨4406,1737,-3525,0,0⟩) (.leaf ⟨4403,1699,-3587,0,0⟩) (.leaf ⟨4405,1816,-3526,0,0⟩)) (.branch (.leaf ⟨4397,1543,-3694,0,0⟩) (.leaf ⟨4399,1662,-3644,0,0⟩) (.leaf ⟨4395,1624,-3695,0,0⟩) (.leaf ⟨4397,1743,-3644,0,0⟩)) (.branch (.leaf ⟨4401,1779,-3588,0,0⟩) (.leaf ⟨4403,1897,-3526,0,0⟩) (.leaf ⟨4399,1861,-3588,0,0⟩) (.leaf ⟨4401,1979,-3526,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233323 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4408,1852,-3458,0,0⟩) (.leaf ⟨4410,1966,-3386,0,0⟩) (.leaf ⟨4407,1932,-3459,0,0⟩) (.leaf ⟨4409,2046,-3387,0,0⟩)) (.branch (.leaf ⟨4412,2079,-3308,0,0⟩) (.leaf ⟨4414,2191,-3224,0,0⟩) (.leaf ⟨4410,2160,-3308,0,0⟩) (.leaf ⟨4412,2272,-3223,0,0⟩)) (.branch (.leaf ⟨4405,2013,-3459,0,0⟩) (.leaf ⟨4407,2128,-3386,0,0⟩) (.leaf ⟨4403,2096,-3458,0,0⟩) (.leaf ⟨4405,2211,-3384,0,0⟩)) (.branch (.leaf ⟨4409,2242,-3307,0,0⟩) (.leaf ⟨4410,2354,-3222,0,0⟩) (.leaf ⟨4407,2325,-3305,0,0⟩) (.leaf ⟨4408,2438,-3220,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233330 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4421,1988,-3124,0,0⟩) (.leaf ⟨4423,2095,-3030,0,0⟩) (.leaf ⟨4420,2064,-3129,0,0⟩) (.leaf ⟨4421,2172,-3034,0,0⟩)) (.branch (.leaf ⟨4424,2201,-2929,0,0⟩) (.leaf ⟨4425,2305,-2823,0,0⟩) (.leaf ⟨4423,2278,-2933,0,0⟩) (.leaf ⟨4424,2383,-2826,0,0⟩)) (.branch (.leaf ⟨4418,2142,-3131,0,0⟩) (.leaf ⟨4420,2250,-3036,0,0⟩) (.leaf ⟨4417,2221,-3133,0,0⟩) (.leaf ⟨4418,2330,-3037,0,0⟩)) (.branch (.leaf ⟨4421,2357,-2935,0,0⟩) (.leaf ⟨4422,2462,-2827,0,0⟩) (.leaf ⟨4419,2436,-2935,0,0⟩) (.leaf ⟨4421,2541,-2827,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233331 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4426,2407,-2710,0,0⟩) (.leaf ⟨4427,2508,-2592,0,0⟩) (.leaf ⟨4425,2485,-2713,0,0⟩) (.leaf ⟨4426,2586,-2594,0,0⟩)) (.branch (.leaf ⟨4428,2607,-2467,0,0⟩) (.leaf ⟨4429,2703,-2337,0,0⟩) (.leaf ⟨4427,2685,-2468,0,0⟩) (.leaf ⟨4428,2781,-2337,0,0⟩)) (.branch (.leaf ⟨4423,2564,-2714,0,0⟩) (.leaf ⟨4424,2665,-2594,0,0⟩) (.leaf ⟨4422,2644,-2713,0,0⟩) (.leaf ⟨4423,2745,-2593,0,0⟩)) (.branch (.leaf ⟨4425,2764,-2468,0,0⟩) (.leaf ⟨4426,2860,-2337,0,0⟩) (.leaf ⟨4424,2843,-2467,0,0⟩) (.leaf ⟨4424,2939,-2334,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233332 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4415,2301,-3134,0,0⟩) (.leaf ⟨4417,2410,-3037,0,0⟩) (.leaf ⟨4413,2383,-3133,0,0⟩) (.leaf ⟨4415,2491,-3036,0,0⟩)) (.branch (.leaf ⟨4418,2517,-2935,0,0⟩) (.leaf ⟨4419,2622,-2827,0,0⟩) (.leaf ⟨4416,2598,-2933,0,0⟩) (.leaf ⟨4417,2703,-2824,0,0⟩)) (.branch (.leaf ⟨4412,2465,-3131,0,0⟩) (.leaf ⟨4413,2574,-3034,0,0⟩) (.leaf ⟨4410,2548,-3128,0,0⟩) (.leaf ⟨4411,2657,-3030,0,0⟩)) (.branch (.leaf ⟨4414,2681,-2931,0,0⟩) (.leaf ⟨4416,2785,-2821,0,0⟩) (.leaf ⟨4413,2764,-2927,0,0⟩) (.leaf ⟨4414,2869,-2817,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233333 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4420,2724,-2712,0,0⟩) (.leaf ⟨4421,2825,-2591,0,0⟩) (.leaf ⟨4418,2806,-2709,0,0⟩) (.leaf ⟨4419,2906,-2588,0,0⟩)) (.branch (.leaf ⟨4422,2923,-2464,0,0⟩) (.leaf ⟨4423,3018,-2331,0,0⟩) (.leaf ⟨4420,3003,-2460,0,0⟩) (.leaf ⟨4421,3098,-2327,0,0⟩)) (.branch (.leaf ⟨4417,2888,-2705,0,0⟩) (.leaf ⟨4418,2988,-2584,0,0⟩) (.leaf ⟨4415,2971,-2700,0,0⟩) (.leaf ⟨4416,3070,-2578,0,0⟩)) (.leaf ⟨4438,3173,-2386,-811,-1056⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.leaf ⟨4418,-1416,2265,5177,-4546⟩) (.leaf ⟨4430,-1946,1709,5160,-4830⟩) (.leaf ⟨4419,-1947,1670,5315,-4545⟩) (.leaf ⟨4427,-2420,1164,5311,-4825⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.leaf ⟨4437,-2425,1184,5154,-5133⟩) (.branch (.leaf ⟨4392,-2619,980,5107,-5382⟩) (.leaf ⟨4396,-2777,820,5111,-5549⟩) (.leaf ⟨4390,-2773,819,5195,-5377⟩) (.leaf ⟨4394,-2896,701,5202,-5541⟩)) (.branch (.leaf ⟨4378,-2613,970,5269,-5056⟩) (.leaf ⟨4383,-2768,816,5274,-5211⟩) (.leaf ⟨4376,-2761,811,5348,-5051⟩) (.leaf ⟨4381,-2880,702,5356,-5203⟩)) (.branch (.leaf ⟨4388,-2889,702,5282,-5369⟩) (.leaf ⟨4392,-2984,618,5293,-5531⟩) (.leaf ⟨4385,-2972,622,5368,-5360⟩) (.leaf ⟨4390,-3044,561,5383,-5520⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4350,-2198,1367,5412,-4480⟩) (.leaf ⟨4357,-2417,1137,5411,-4615⟩) (.leaf ⟨4348,-2415,1113,5477,-4478⟩) (.leaf ⟨4354,-2596,932,5479,-4611⟩)) (.branch (.leaf ⟨4363,-2603,948,5413,-4754⟩) (.leaf ⟨4368,-2752,805,5419,-4897⟩) (.leaf ⟨4360,-2741,797,5485,-4749⟩) (.leaf ⟨4365,-2852,700,5493,-4890⟩)) (.branch (.leaf ⟨4345,-2589,915,5540,-4475⟩) (.leaf ⟨4351,-2727,789,5546,-4607⟩) (.leaf ⟨4342,-2711,780,5603,-4470⟩) (.leaf ⟨4348,-2812,698,5612,-4601⟩)) (.branch (.leaf ⟨4357,-2834,699,5555,-4743⟩) (.leaf ⟨4363,-2917,634,5567,-4882⟩) (.leaf ⟨4354,-2891,638,5624,-4735⟩) (.leaf ⟨4360,-2953,591,5639,-4873⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020313 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4373,-2868,701,5427,-5044⟩) (.leaf ⟨4378,-2957,626,5438,-5195⟩) (.leaf ⟨4371,-2939,630,5505,-5035⟩) (.leaf ⟨4375,-3007,575,5519,-5184⟩)) (.branch (.leaf ⟨4383,-3028,568,5453,-5349⟩) (.leaf ⟨4387,-3084,520,5472,-5506⟩) (.leaf ⟨4380,-3062,530,5538,-5336⟩) (.leaf ⟨4385,-3108,490,5560,-5490⟩)) (.branch (.leaf ⟨4368,-2982,583,5582,-5026⟩) (.leaf ⟨4373,-3036,540,5600,-5172⟩) (.leaf ⟨4365,-3005,550,5658,-5015⟩) (.leaf ⟨4370,-3050,513,5679,-5159⟩)) (.branch (.leaf ⟨4378,-3081,502,5622,-5321⟩) (.leaf ⟨4382,-3120,466,5648,-5472⟩) (.leaf ⟨4375,-3089,479,5705,-5305⟩) (.leaf ⟨4380,-3123,445,5734,-5452⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020320 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.leaf ⟨4354,-261,3273,5692,-3612⟩) (.leaf ⟨4377,-2008,1387,5674,-3818⟩) (.branch (.leaf ⟨4258,-333,3192,5739,-3570⟩) (.leaf ⟨4277,-365,3308,5734,-3669⟩) (.leaf ⟨4263,-389,3176,5770,-3573⟩) (.leaf ⟨4278,-2241,1050,5770,-3670⟩)) (.branch (.leaf ⟨4290,-2234,1104,5733,-3770⟩) (.leaf ⟨4298,-2403,950,5735,-3875⟩) (.leaf ⟨4287,-2395,915,5774,-3771⟩) (.leaf ⟨4294,-2515,818,5780,-3874⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020321 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4312,-2219,1207,5645,-3986⟩) (.leaf ⟨4319,-2411,1021,5646,-4100⟩) (.leaf ⟨4309,-2408,985,5693,-3985⟩) (.leaf ⟨4316,-2555,855,5697,-4098⟩)) (.branch (.leaf ⟨4326,-2569,875,5650,-4218⟩) (.leaf ⟨4333,-2692,770,5656,-4340⟩) (.leaf ⟨4323,-2669,762,5705,-4215⟩) (.leaf ⟨4330,-2756,697,5715,-4335⟩)) (.branch (.leaf ⟨4306,-2538,835,5741,-3984⟩) (.leaf ⟨4313,-2641,755,5749,-4096⟩) (.leaf ⟨4302,-2607,749,5789,-3982⟩) (.leaf ⟨4309,-2713,685,5801,-4092⟩)) (.branch (.leaf ⟨4320,-2773,675,5760,-4211⟩) (.leaf ⟨4326,-2784,654,5773,-4330⟩) (.leaf ⟨4316,-2757,653,5814,-4206⟩) (.leaf ⟨4322,-2788,625,5831,-4324⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020322 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4266,-2244,998,5803,-3575⟩) (.leaf ⟨4275,-2381,884,5808,-3671⟩) (.leaf ⟨4262,-2359,858,5840,-3575⟩) (.leaf ⟨4271,-2497,761,5849,-3670⟩)) (.branch (.leaf ⟨4283,-2486,803,5816,-3770⟩) (.leaf ⟨4291,-2607,725,5826,-3873⟩) (.leaf ⟨4279,-2545,731,5860,-3768⟩) (.leaf ⟨4286,-2580,707,5873,-3870⟩)) (.branch (.leaf ⟨4258,-2405,785,5880,-3574⟩) (.leaf ⟨4266,-2469,745,5892,-3668⟩) (.leaf ⟨4254,-2420,742,5922,-3571⟩) (.leaf ⟨4262,-2468,713,5936,-3664⟩)) (.branch (.leaf ⟨4274,-2530,708,5905,-3765⟩) (.leaf ⟨4282,-2577,678,5920,-3865⟩) (.leaf ⟨4270,-2515,684,5951,-3760⟩) (.leaf ⟨4278,-2562,655,5968,-3860⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020323 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,-2653,694,5838,-3979⟩) (.leaf ⟨4305,-2698,663,5852,-4088⟩) (.leaf ⟨4294,-2637,671,5887,-3974⟩) (.leaf ⟨4301,-2682,640,5904,-4083⟩)) (.branch (.leaf ⟨4312,-2741,631,5869,-4201⟩) (.leaf ⟨4319,-2784,600,5888,-4317⟩) (.leaf ⟨4308,-2726,610,5924,-4194⟩) (.leaf ⟨4315,-2769,579,5945,-4309⟩)) (.branch (.leaf ⟨4289,-2621,649,5937,-3969⟩) (.leaf ⟨4297,-2667,618,5957,-4076⟩) (.leaf ⟨4285,-2607,626,5987,-3963⟩) (.leaf ⟨4293,-2652,596,6009,-4069⟩)) (.branch (.leaf ⟨4304,-2711,588,5978,-4186⟩) (.leaf ⟨4311,-2754,558,6002,-4300⟩) (.leaf ⟨4300,-2696,566,6033,-4178⟩) (.leaf ⟨4307,-2739,537,6059,-4290⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020330 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4339,-2786,697,5666,-4465⟩) (.leaf ⟨4345,-2860,643,5678,-4594⟩) (.leaf ⟨4336,-2824,648,5727,-4459⟩) (.leaf ⟨4342,-2881,607,5743,-4587⟩)) (.branch (.leaf ⟨4351,-2920,599,5693,-4727⟩) (.leaf ⟨4357,-3009,554,5711,-4863⟩) (.leaf ⟨4348,-2954,566,5761,-4718⟩) (.leaf ⟨4354,-2993,535,5783,-4852⟩)) (.branch (.leaf ⟨4332,-2837,616,5789,-4453⟩) (.leaf ⟨4339,-2899,579,5807,-4578⟩) (.leaf ⟨4329,-2842,590,5849,-4445⟩) (.leaf ⟨4335,-2883,558,5871,-4569⟩)) (.branch (.leaf ⟨4345,-2939,547,5829,-4707⟩) (.leaf ⟨4350,-2966,516,5853,-4839⟩) (.leaf ⟨4341,-2923,527,5895,-4696⟩) (.leaf ⟨4347,-2962,496,5923,-4826⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020331 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4362,-3013,525,5733,-5002⟩) (.leaf ⟨4367,-3053,491,5758,-5144⟩) (.leaf ⟨4359,-3031,503,5807,-4988⟩) (.leaf ⟨4364,-3048,472,5836,-5127⟩)) (.branch (.leaf ⟨4372,-3088,459,5787,-5287⟩) (.leaf ⟨4377,-3120,426,5820,-5430⟩) (.leaf ⟨4370,-3103,442,5868,-5266⟩) (.leaf ⟨4375,-3138,412,5905,-5405⟩)) (.branch (.leaf ⟨4356,-3015,484,5881,-4973⟩) (.leaf ⟨4362,-3052,454,5913,-5109⟩) (.leaf ⟨4353,-3000,466,5954,-4957⟩) (.leaf ⟨4359,-3037,436,5989,-5089⟩)) (.branch (.leaf ⟨4367,-3088,424,5948,-5244⟩) (.leaf ⟨4372,-3104,390,5988,-5379⟩) (.leaf ⟨4364,-3061,403,6027,-5221⟩) (.leaf ⟨4370,-3109,377,6071,-5350⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020332 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4325,-2826,569,5910,-4436⟩) (.leaf ⟨4332,-2867,538,5934,-4559⟩) (.leaf ⟨4322,-2811,548,5970,-4427⟩) (.leaf ⟨4328,-2852,518,5997,-4547⟩)) (.branch (.leaf ⟨4338,-2907,507,5961,-4684⟩) (.leaf ⟨4344,-2947,477,5992,-4811⟩) (.leaf ⟨4335,-2892,488,6027,-4670⟩) (.leaf ⟨4341,-2932,458,6060,-4795⟩)) (.branch (.leaf ⟨4318,-2796,528,6029,-4416⟩) (.leaf ⟨4325,-2837,498,6059,-4535⟩) (.leaf ⟨4315,-2781,507,6088,-4404⟩) (.leaf ⟨4322,-2822,477,6120,-4521⟩)) (.branch (.leaf ⟨4331,-2876,467,6091,-4656⟩) (.leaf ⟨4338,-2917,438,6127,-4777⟩) (.leaf ⟨4328,-2862,447,6155,-4640⟩) (.leaf ⟨4335,-2902,418,6194,-4759⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box020333 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4350,-2985,447,6026,-4939⟩) (.leaf ⟨4356,-3022,417,6064,-5068⟩) (.leaf ⟨4347,-2970,428,6097,-4920⟩) (.leaf ⟨4353,-3002,397,6138,-5045⟩)) (.branch (.leaf ⟨4362,-3059,388,6105,-5195⟩) (.leaf ⟨4368,-3095,359,6152,-5318⟩) (.leaf ⟨4359,-3035,366,6182,-5167⟩) (.leaf ⟨4365,-3064,335,6232,-5285⟩)) (.branch (.leaf ⟨4344,-2952,408,6167,-4900⟩) (.leaf ⟨4351,-2993,380,6211,-5020⟩) (.leaf ⟨4342,-2941,390,6237,-4877⟩) (.leaf ⟨4348,-2979,361,6283,-4994⟩)) (.branch (.leaf ⟨4357,-3030,351,6258,-5137⟩) (.leaf ⟨4363,-3067,324,6310,-5248⟩) (.leaf ⟨4354,-3004,326,6333,-5105⟩) (.leaf ⟨4361,-3053,305,6388,-5209⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021030 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,4386,-7401⟩) (.leaf ⟨4464,0,0,4462,-7732⟩) (.branch (.leaf ⟨4435,-3039,501,4570,-7291⟩) (.leaf ⟨4437,-3095,440,4605,-7465⟩) (.leaf ⟨4433,-3109,446,4706,-7261⟩) (.leaf ⟨4436,-3153,394,4747,-7425⟩)) (.branch (.leaf ⟨4439,-3138,388,4650,-7621⟩) (.leaf ⟨4441,-3170,343,4705,-7754⟩) (.leaf ⟨4438,-3186,350,4797,-7571⟩) (.leaf ⟨4440,-3210,310,4856,-7693⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021031 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4445,-3098,376,4453,-7984⟩) (.leaf ⟨4447,-3129,332,4519,-8083⟩) (.leaf ⟨4444,-3151,337,4612,-7926⟩) (.leaf ⟨4446,-3173,297,4680,-8014⟩)) (.branch (.leaf ⟨4448,-3150,293,4591,-8153⟩) (.leaf ⟨4450,-3163,258,4671,-8190⟩) (.leaf ⟨4447,-3187,262,4755,-8073⟩) (.leaf ⟨4449,-3195,230,4836,-8101⟩)) (.branch (.leaf ⟨4443,-3193,303,4769,-7860⟩) (.leaf ⟨4445,-3208,268,4840,-7937⟩) (.leaf ⟨4442,-3226,274,4923,-7788⟩) (.leaf ⟨4444,-3236,241,4996,-7853⟩)) (.branch (.leaf ⟨4446,-3217,235,4916,-7986⟩) (.leaf ⟨4448,-3219,205,4998,-8005⟩) (.leaf ⟨4446,-3239,211,5075,-7889⟩) (.leaf ⟨4447,-3238,182,5155,-7900⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021032 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4432,-3165,402,4842,-7225⟩) (.leaf ⟨4434,-3199,357,4888,-7381⟩) (.leaf ⟨4431,-3208,365,4977,-7184⟩) (.leaf ⟨4433,-3234,326,5027,-7329⟩)) (.branch (.leaf ⟨4437,-3224,318,4943,-7515⟩) (.leaf ⟨4439,-3241,281,5005,-7625⟩) (.leaf ⟨4436,-3252,290,5086,-7451⟩) (.leaf ⟨4438,-3264,256,5152,-7550⟩)) (.branch (.leaf ⟨4429,-3240,335,5111,-7138⟩) (.leaf ⟨4432,-3260,299,5166,-7271⟩) (.leaf ⟨4428,-3264,309,5243,-7085⟩) (.leaf ⟨4431,-3279,275,5302,-7206⟩)) (.branch (.leaf ⟨4434,-3273,265,5227,-7383⟩) (.leaf ⟨4437,-3281,233,5297,-7467⟩) (.leaf ⟨4433,-3288,243,5367,-7305⟩) (.leaf ⟨4436,-3292,212,5438,-7376⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021033 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4441,-3252,248,5075,-7708⟩) (.leaf ⟨4443,-3257,217,5150,-7761⟩) (.leaf ⟨4440,-3271,225,5224,-7620⟩) (.leaf ⟨4442,-3271,195,5300,-7662⟩)) (.branch (.leaf ⟨4445,-3256,188,5229,-7786⟩) (.leaf ⟨4447,-3250,160,5309,-7785⟩) (.leaf ⟨4444,-3267,166,5379,-7675⟩) (.leaf ⟨4446,-3258,138,5458,-7664⟩)) (.branch (.leaf ⟨4439,-3283,203,5370,-7524⟩) (.leaf ⟨4441,-3281,173,5447,-7554⟩) (.leaf ⟨4438,-3291,182,5513,-7421⟩) (.leaf ⟨4440,-3285,152,5590,-7438⟩)) (.branch (.leaf ⟨4443,-3273,145,5525,-7557⟩) (.leaf ⟨4445,-3261,117,5602,-7536⟩) (.leaf ⟨4443,-3275,124,5667,-7426⟩) (.leaf ⟨4445,-3260,96,5742,-7396⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4451,-3170,227,4755,-8202⟩) (.leaf ⟨4452,-3171,199,4840,-8189⟩) (.leaf ⟨4450,-3196,201,4920,-8105⟩) (.leaf ⟨4452,-3192,175,5004,-8082⟩)) (.branch (.leaf ⟨4454,-3165,173,4926,-8153⟩) (.leaf ⟨4455,-3155,150,5009,-8106⟩) (.leaf ⟨4453,-3183,150,5087,-8044⟩) (.leaf ⟨4454,-3168,128,5166,-7994⟩)) (.branch (.leaf ⟨4450,-3216,178,5081,-7997⟩) (.leaf ⟨4451,-3208,152,5163,-7971⟩) (.leaf ⟨4449,-3230,155,5237,-7884⟩) (.leaf ⟨4451,-3218,130,5317,-7848⟩)) (.branch (.leaf ⟨4453,-3195,128,5243,-7925⟩) (.leaf ⟨4454,-3177,106,5319,-7871⟩) (.leaf ⟨4452,-3202,107,5394,-7801⟩) (.leaf ⟨4454,-3181,85,5466,-7740⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1152,1216⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,5205,-7933⟩) (.leaf ⟨4464,0,0,5335,-7815⟩) (.branch (.leaf ⟨4455,-3155,86,5390,-7810⟩) (.leaf ⟨4457,-3128,67,5455,-7743⟩) (.leaf ⟨4455,-3155,65,5532,-7678⟩) (.leaf ⟨4456,-3126,46,5591,-7615⟩)) (.branch (.leaf ⟨4458,-3098,51,5512,-7682⟩) (.leaf ⟨4459,-3063,37,5564,-7625⟩) (.leaf ⟨4458,-3092,30,5644,-7550⟩) (.leaf ⟨4459,-3054,16,5690,-7495⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4448,-3240,134,5389,-7764⟩) (.leaf ⟨4450,-3224,109,5466,-7722⟩) (.leaf ⟨4448,-3244,112,5536,-7632⟩) (.leaf ⟨4450,-3226,87,5610,-7584⟩)) (.branch (.leaf ⟨4452,-3205,85,5539,-7666⟩) (.leaf ⟨4453,-3180,63,5606,-7606⟩) (.leaf ⟨4451,-3203,64,5678,-7527⟩) (.leaf ⟨4453,-3176,41,5741,-7461⟩)) (.branch (.leaf ⟨4447,-3244,91,5677,-7496⟩) (.leaf ⟨4449,-3223,65,5747,-7441⟩) (.leaf ⟨4447,-3240,69,5813,-7348⟩) (.leaf ⟨4448,-3217,43,5878,-7291⟩)) (.branch (.leaf ⟨4451,-3198,41,5811,-7377⟩) (.leaf ⟨4452,-3168,19,5869,-7312⟩) (.leaf ⟨4450,-3189,18,5937,-7223⟩) (.leaf ⟨4452,-3156,-5,5989,-7151⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1216,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4455,-3152,43,5668,-7539⟩) (.leaf ⟨4456,-3119,25,5722,-7475⟩) (.leaf ⟨4454,-3145,21,5797,-7396⟩) (.leaf ⟨4456,-3109,2,5846,-7328⟩)) (.branch (.leaf ⟨4457,-3082,8,5769,-7416⟩) (.leaf ⟨4459,-3042,-6,5809,-7359⟩) (.leaf ⟨4457,-3069,-15,5887,-7270⟩) (.leaf ⟨4459,-3026,-30,5921,-7215⟩)) (.branch (.leaf ⟨4454,-3134,-2,5919,-7242⟩) (.leaf ⟨4456,-3095,-22,5962,-7174⟩) (.leaf ⟨4454,-3119,-27,6034,-7080⟩) (.leaf ⟨4456,-3078,-47,6071,-7013⟩)) (.branch (.leaf ⟨4457,-3053,-39,5998,-7117⟩) (.leaf ⟨4459,-3006,-54,6026,-7065⟩) (.leaf ⟨4457,-3033,-64,6101,-6958⟩) (.leaf ⟨4459,-2983,-80,6123,-6907⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021200 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4400,-2901,700,5119,-5719⟩) (.leaf ⟨4404,-2997,610,5131,-5893⟩) (.leaf ⟨4398,-2992,614,5214,-5709⟩) (.leaf ⟨4402,-3066,547,5230,-5879⟩)) (.branch (.leaf ⟨4408,-3072,540,5147,-6068⟩) (.leaf ⟨4411,-3131,484,5169,-6244⟩) (.leaf ⟨4406,-3125,493,5250,-6051⟩) (.leaf ⟨4409,-3171,446,5276,-6222⟩)) (.branch (.leaf ⟨4396,-3057,554,5308,-5697⟩) (.leaf ⟨4400,-3115,501,5328,-5863⟩) (.leaf ⟨4394,-3101,511,5402,-5682⟩) (.leaf ⟨4398,-3148,467,5426,-5845⟩)) (.branch (.leaf ⟨4404,-3162,457,5353,-6031⟩) (.leaf ⟨4407,-3199,417,5383,-6197⟩) (.leaf ⟨4402,-3186,428,5455,-6007⟩) (.leaf ⟨4406,-3217,392,5489,-6167⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021201 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4415,-3177,436,5196,-6417⟩) (.leaf ⟨4418,-3214,394,5230,-6586⟩) (.leaf ⟨4413,-3209,405,5308,-6389⟩) (.leaf ⟨4416,-3238,368,5346,-6551⟩)) (.branch (.leaf ⟨4421,-3243,356,5271,-6746⟩) (.leaf ⟨4424,-3265,320,5319,-6894⟩) (.leaf ⟨4419,-3261,332,5391,-6703⟩) (.leaf ⟨4422,-3279,298,5444,-6841⟩)) (.branch (.leaf ⟨4411,-3230,380,5419,-6358⟩) (.leaf ⟨4414,-3254,345,5462,-6512⟩) (.leaf ⟨4409,-3243,358,5530,-6322⟩) (.leaf ⟨4413,-3263,324,5576,-6467⟩)) (.branch (.leaf ⟨4418,-3273,311,5511,-6653⟩) (.leaf ⟨4421,-3287,278,5567,-6780⟩) (.leaf ⟨4416,-3279,291,5630,-6599⟩) (.leaf ⟨4419,-3290,259,5689,-6715⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021202 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4392,-3130,478,5495,-5664⟩) (.leaf ⟨4396,-3168,441,5523,-5823⟩) (.leaf ⟨4389,-3146,453,5587,-5645⟩) (.leaf ⟨4393,-3179,418,5619,-5800⟩)) (.branch (.leaf ⟨4400,-3200,405,5556,-5981⟩) (.leaf ⟨4404,-3227,371,5594,-6134⟩) (.leaf ⟨4398,-3207,385,5656,-5951⟩) (.leaf ⟨4402,-3231,352,5698,-6098⟩)) (.branch (.leaf ⟨4387,-3154,432,5678,-5623⟩) (.leaf ⟨4391,-3183,399,5714,-5773⟩) (.leaf ⟨4384,-3154,413,5768,-5599⟩) (.leaf ⟨4389,-3181,380,5808,-5743⟩)) (.branch (.leaf ⟨4396,-3208,366,5755,-5918⟩) (.leaf ⟨4400,-3230,334,5801,-6057⟩) (.leaf ⟨4393,-3205,348,5852,-5882⟩) (.leaf ⟨4398,-3225,316,5902,-6013⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021203 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4407,-3249,338,5638,-6282⟩) (.leaf ⟨4411,-3267,305,5689,-6417⟩) (.leaf ⟨4406,-3250,319,5747,-6236⟩) (.leaf ⟨4409,-3265,287,5801,-6363⟩)) (.branch (.leaf ⟨4415,-3280,272,5746,-6538⟩) (.leaf ⟨4418,-3288,240,5809,-6641⟩) (.leaf ⟨4413,-3276,254,5861,-6472⟩) (.leaf ⟨4417,-3283,221,5926,-6560⟩)) (.branch (.leaf ⟨4404,-3247,301,5853,-6187⟩) (.leaf ⟨4408,-3260,268,5911,-6301⟩) (.leaf ⟨4402,-3241,283,5957,-6132⟩) (.leaf ⟨4406,-3252,249,6018,-6235⟩)) (.branch (.leaf ⟨4411,-3269,235,5973,-6399⟩) (.leaf ⟨4415,-3274,201,6040,-6473⟩) (.leaf ⟨4410,-3259,215,6083,-6318⟩) (.leaf ⟨4414,-3262,180,6152,-6377⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021210 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4427,-3281,286,5374,-7025⟩) (.leaf ⟨4429,-3291,254,5436,-7136⟩) (.leaf ⟨4425,-3291,266,5503,-6960⟩) (.leaf ⟨4428,-3298,233,5568,-7057⟩)) (.branch (.leaf ⟨4432,-3297,222,5504,-7220⟩) (.leaf ⟨4435,-3298,191,5577,-7277⟩) (.leaf ⟨4431,-3301,202,5638,-7127⟩) (.leaf ⟨4434,-3299,171,5712,-7170⟩)) (.branch (.leaf ⟨4424,-3296,246,5630,-6887⟩) (.leaf ⟨4427,-3300,214,5697,-6970⟩) (.leaf ⟨4423,-3296,226,5754,-6807⟩) (.leaf ⟨4426,-3298,194,5824,-6875⟩)) (.branch (.leaf ⟨4430,-3300,182,5769,-7026⟩) (.leaf ⟨4433,-3296,150,5843,-7055⟩) (.leaf ⟨4429,-3296,162,5897,-6917⟩) (.leaf ⟨4432,-3289,129,5970,-6931⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021211 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4437,-3294,161,5652,-7309⟩) (.leaf ⟨4439,-3285,131,5728,-7314⟩) (.leaf ⟨4436,-3292,140,5787,-7188⟩) (.leaf ⟨4439,-3281,110,5862,-7177⟩)) (.branch (.leaf ⟨4442,-3272,102,5803,-7291⟩) (.leaf ⟨4444,-3255,74,5875,-7251⟩) (.leaf ⟨4441,-3266,80,5934,-7147⟩) (.leaf ⟨4443,-3246,51,6002,-7098⟩)) (.branch (.leaf ⟨4435,-3287,119,5917,-7059⟩) (.leaf ⟨4438,-3274,88,5990,-7036⟩) (.leaf ⟨4434,-3278,97,6043,-6922⟩) (.leaf ⟨4437,-3262,64,6112,-6886⟩)) (.branch (.leaf ⟨4440,-3256,57,6059,-6995⟩) (.leaf ⟨4443,-3233,26,6123,-6933⟩) (.leaf ⟨4439,-3242,32,6177,-6834⟩) (.leaf ⟨4442,-3217,0,6236,-6764⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021212 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4421,-3293,207,5876,-6721⟩) (.leaf ⟨4424,-3292,174,5947,-6775⟩) (.leaf ⟨4420,-3285,187,5995,-6625⟩) (.leaf ⟨4423,-3283,153,6066,-6664⟩)) (.branch (.leaf ⟨4428,-3288,140,6020,-6799⟩) (.leaf ⟨4430,-3279,107,6092,-6801⟩) (.leaf ⟨4426,-3276,118,6138,-6675⟩) (.leaf ⟨4429,-3265,83,6209,-6660⟩)) (.branch (.leaf ⟨4419,-3274,166,6111,-6521⟩) (.leaf ⟨4422,-3270,130,6182,-6544⟩) (.leaf ⟨4417,-3260,143,6222,-6412⟩) (.leaf ⟨4421,-3254,106,6292,-6416⟩)) (.branch (.leaf ⟨4425,-3261,94,6252,-6540⟩) (.leaf ⟨4428,-3248,57,6320,-6510⟩) (.leaf ⟨4424,-3243,67,6360,-6396⟩) (.leaf ⟨4427,-3228,28,6424,-6351⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021213 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4433,-3265,73,6162,-6775⟩) (.leaf ⟨4436,-3247,39,6228,-6727⟩) (.leaf ⟨4432,-3250,47,6276,-6620⟩) (.leaf ⟨4435,-3229,12,6338,-6560⟩)) (.branch (.leaf ⟨4439,-3225,5,6289,-6661⟩) (.leaf ⟨4441,-3198,-28,6342,-6586⟩) (.leaf ⟨4438,-3205,-24,6393,-6484⟩) (.leaf ⟨4441,-3175,-59,6440,-6397⟩)) (.branch (.leaf ⟨4431,-3230,19,6383,-6457⟩) (.leaf ⟨4435,-3208,-18,6440,-6381⟩) (.leaf ⟨4431,-3208,-12,6483,-6281⟩) (.leaf ⟨4434,-3183,-52,6533,-6198⟩)) (.branch (.leaf ⟨4438,-3181,-56,6489,-6295⟩) (.leaf ⟨4441,-3149,-93,6529,-6200⟩) (.leaf ⟨4438,-3154,-92,6576,-6098⟩) (.leaf ⟨4441,-3120,-131,6609,-5996⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021220 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4382,-3150,394,5858,-5571⟩) (.leaf ⟨4387,-3176,363,5901,-5710⟩) (.leaf ⟨4380,-3142,377,5946,-5542⟩) (.leaf ⟨4385,-3167,345,5992,-5673⟩)) (.branch (.leaf ⟨4391,-3198,330,5948,-5842⟩) (.leaf ⟨4396,-3216,298,6002,-5963⟩) (.leaf ⟨4389,-3188,312,6043,-5798⟩) (.leaf ⟨4394,-3205,279,6100,-5910⟩)) (.branch (.leaf ⟨4378,-3158,365,6033,-5509⟩) (.leaf ⟨4383,-3191,337,6082,-5634⟩) (.leaf ⟨4375,-3119,341,6118,-5474⟩) (.leaf ⟨4380,-3143,308,6171,-5591⟩)) (.branch (.leaf ⟨4387,-3176,294,6136,-5749⟩) (.leaf ⟨4392,-3192,259,6196,-5851⟩) (.leaf ⟨4385,-3162,274,6228,-5697⟩) (.leaf ⟨4390,-3176,238,6290,-5787⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021221 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4400,-3231,264,6060,-6072⟩) (.leaf ⟨4404,-3241,230,6123,-6163⟩) (.leaf ⟨4398,-3218,244,6161,-6007⟩) (.leaf ⟨4403,-3227,208,6226,-6083⟩)) (.branch (.leaf ⟨4408,-3246,194,6190,-6232⟩) (.leaf ⟨4412,-3247,157,6259,-6276⟩) (.leaf ⟨4407,-3230,171,6294,-6137⟩) (.leaf ⟨4411,-3229,132,6363,-6164⟩)) (.branch (.leaf ⟨4397,-3203,223,6259,-5934⟩) (.leaf ⟨4401,-3210,185,6326,-5998⟩) (.leaf ⟨4395,-3186,200,6355,-5857⟩) (.leaf ⟨4399,-3190,160,6422,-5906⟩)) (.branch (.leaf ⟨4405,-3211,146,6394,-6036⟩) (.leaf ⟨4409,-3208,104,6462,-6046⟩) (.leaf ⟨4404,-3190,117,6490,-5925⟩) (.leaf ⟨4408,-3184,72,6556,-5918⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021222 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4373,-3105,322,6203,-5436⟩) (.leaf ⟨4378,-3128,288,6258,-5545⟩) (.leaf ⟨4371,-3090,302,6285,-5395⟩) (.leaf ⟨4376,-3111,267,6343,-5494⟩)) (.branch (.leaf ⟨4383,-3145,253,6318,-5640⟩) (.leaf ⟨4388,-3158,215,6381,-5718⟩) (.leaf ⟨4381,-3127,229,6405,-5579⟩) (.leaf ⟨4386,-3137,188,6470,-5643⟩)) (.branch (.leaf ⟨4369,-3102,296,6367,-5350⟩) (.leaf ⟨4374,-3092,243,6427,-5440⟩) (.leaf ⟨4366,-3054,256,6446,-5303⟩) (.leaf ⟨4372,-3071,216,6508,-5381⟩)) (.branch (.leaf ⟨4379,-3105,202,6490,-5512⟩) (.leaf ⟨4384,-3113,158,6555,-5563⟩) (.leaf ⟨4377,-3081,171,6572,-5440⟩) (.leaf ⟨4382,-3087,122,6637,-5476⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021223 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4393,-3165,174,6447,-5774⟩) (.leaf ⟨4398,-3167,131,6514,-5804⟩) (.leaf ⟨4391,-3142,144,6536,-5684⟩) (.leaf ⟨4396,-3142,97,6602,-5698⟩)) (.branch (.leaf ⟨4402,-3165,84,6580,-5809⟩) (.leaf ⟨4406,-3157,36,6644,-5785⟩) (.leaf ⟨4400,-3137,47,6666,-5685⟩) (.leaf ⟨4404,-3127,-7,6725,-5644⟩)) (.branch (.leaf ⟨4389,-3116,110,6621,-5588⟩) (.leaf ⟨4394,-3113,58,6685,-5584⟩) (.leaf ⟨4387,-3086,69,6701,-5485⟩) (.leaf ⟨4392,-3081,10,6763,-5464⟩)) (.branch (.leaf ⟨4398,-3106,2,6746,-5554⟩) (.leaf ⟨4404,-3093,-58,6800,-5488⟩) (.leaf ⟨4397,-3071,-52,6819,-5412⟩) (.leaf ⟨4403,-3055,-118,6867,-5328⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021230 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4416,-3243,118,6329,-6291⟩) (.leaf ⟨4419,-3235,79,6397,-6282⟩) (.leaf ⟨4415,-3223,91,6431,-6163⟩) (.leaf ⟨4418,-3213,49,6497,-6137⟩)) (.branch (.leaf ⟨4423,-3222,38,6462,-6243⟩) (.leaf ⟨4426,-3205,-4,6522,-6184⟩) (.leaf ⟨4422,-3198,5,6558,-6082⟩) (.leaf ⟨4426,-3178,-40,6612,-6004⟩)) (.branch (.leaf ⟨4413,-3200,60,6528,-6028⟩) (.leaf ⟨4417,-3188,15,6590,-5983⟩) (.leaf ⟨4412,-3174,25,6618,-5883⟩) (.leaf ⟨4416,-3159,-24,6676,-5821⟩)) (.branch (.leaf ⟨4421,-3170,-32,6645,-5912⟩) (.leaf ⟨4425,-3148,-81,6693,-5821⟩) (.leaf ⟨4420,-3139,-75,6725,-5735⟩) (.leaf ⟨4425,-3114,-127,6766,-5626⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021231 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4430,-3182,-46,6574,-6101⟩) (.leaf ⟨4434,-3155,-89,6619,-6002⟩) (.leaf ⟨4430,-3153,-85,6658,-5908⟩) (.leaf ⟨4434,-3124,-131,6695,-5799⟩)) (.branch (.leaf ⟨4437,-3123,-132,6654,-5899⟩) (.leaf ⟨4441,-3087,-174,6679,-5785⟩) (.leaf ⟨4437,-3090,-176,6722,-5688⟩) (.leaf ⟨4440,-3050,-221,6740,-5574⟩)) (.branch (.leaf ⟨4429,-3121,-129,6732,-5714⟩) (.leaf ⟨4433,-3089,-178,6761,-5595⟩) (.leaf ⟨4429,-3085,-180,6797,-5508⟩) (.leaf ⟨4433,-3050,-233,6818,-5381⟩)) (.branch (.leaf ⟨4437,-3052,-227,6780,-5471⟩) (.leaf ⟨4440,-3010,-275,6790,-5352⟩) (.leaf ⟨4437,-3011,-285,6828,-5250⟩) (.leaf ⟨4440,-2967,-336,6829,-5126⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021232 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4410,-3145,-16,6702,-5733⟩) (.leaf ⟨4415,-3127,-69,6754,-5651⟩) (.leaf ⟨4410,-3112,-63,6779,-5567⟩) (.leaf ⟨4415,-3092,-122,6823,-5469⟩)) (.branch (.leaf ⟨4420,-3105,-125,6796,-5546⟩) (.leaf ⟨4425,-3078,-181,6829,-5424⟩) (.leaf ⟨4420,-3067,-183,6858,-5350⟩) (.leaf ⟨4424,-3037,-244,6882,-5222⟩)) (.branch (.leaf ⟨4409,-3075,-120,6847,-5398⟩) (.leaf ⟨4414,-3053,-185,6884,-5285⟩) (.leaf ⟨4409,-3035,-188,6906,-5218⟩) (.leaf ⟨4414,-3010,-260,6935,-5091⟩)) (.branch (.leaf ⟨4419,-3025,-251,6910,-5154⟩) (.leaf ⟨4424,-2992,-318,6925,-5011⟩) (.leaf ⟨4419,-2979,-333,6952,-4948⟩) (.leaf ⟨4424,-2944,-406,6957,-4796⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021233 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4429,-3045,-238,6851,-5296⟩) (.leaf ⟨4433,-3008,-295,6863,-5161⟩) (.leaf ⟨4429,-3002,-306,6895,-5080⟩) (.leaf ⟨4433,-2962,-367,6898,-4938⟩)) (.branch (.leaf ⟨4437,-2966,-351,6864,-5025⟩) (.leaf ⟨4440,-2919,-405,6856,-4897⟩) (.leaf ⟨4437,-2918,-427,6890,-4797⟩) (.leaf ⟨4440,-2868,-484,6873,-4666⟩)) (.branch (.leaf ⟨4428,-2955,-385,6929,-4865⟩) (.leaf ⟨4433,-2913,-451,6921,-4713⟩) (.leaf ⟨4428,-2904,-478,6951,-4644⟩) (.leaf ⟨4432,-2859,-548,6935,-4492⟩)) (.branch (.leaf ⟨4436,-2865,-514,6905,-4574⟩) (.leaf ⟨4440,-2812,-575,6878,-4435⟩) (.leaf ⟨4436,-2808,-615,6908,-4345⟩) (.leaf ⟨4440,-2753,-679,6872,-4204⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021300 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4446,-3233,46,5942,-7196⟩) (.leaf ⟨4448,-3206,19,6003,-7129⟩) (.leaf ⟨4445,-3221,22,6064,-7035⟩) (.leaf ⟨4447,-3193,-6,6120,-6964⟩)) (.branch (.leaf ⟨4450,-3176,-6,6057,-7057⟩) (.leaf ⟨4452,-3141,-30,6103,-6983⟩) (.leaf ⟨4450,-3159,-32,6168,-6884⟩) (.leaf ⟨4452,-3122,-57,6208,-6807⟩)) (.branch (.leaf ⟨4445,-3207,-3,6180,-6863⟩) (.leaf ⟨4447,-3175,-32,6230,-6786⟩) (.leaf ⟨4445,-3188,-31,6288,-6683⟩) (.leaf ⟨4447,-3154,-61,6332,-6601⟩)) (.branch (.leaf ⟨4450,-3139,-60,6272,-6702⟩) (.leaf ⟨4452,-3099,-86,6305,-6625⟩) (.leaf ⟨4450,-3116,-90,6367,-6514⟩) (.leaf ⟨4452,-3073,-118,6394,-6435⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021301 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4454,-3101,-53,6141,-6911⟩) (.leaf ⟨4456,-3057,-73,6172,-6845⟩) (.leaf ⟨4454,-3079,-81,6241,-6735⟩) (.leaf ⟨4456,-3033,-102,6265,-6669⟩)) (.branch (.leaf ⟨4457,-3009,-92,6196,-6791⟩) (.leaf ⟨4459,-2956,-107,6212,-6743⟩) (.leaf ⟨4457,-2982,-121,6282,-6617⟩) (.leaf ⟨4459,-2926,-137,6292,-6571⟩)) (.branch (.leaf ⟨4454,-3054,-110,6331,-6552⟩) (.leaf ⟨4456,-3005,-133,6349,-6487⟩) (.leaf ⟨4454,-3026,-143,6413,-6362⟩) (.leaf ⟨4456,-2974,-166,6424,-6297⟩)) (.branch (.leaf ⟨4458,-2951,-152,6360,-6431⟩) (.leaf ⟨4459,-2893,-169,6364,-6393⟩) (.leaf ⟨4458,-2917,-187,6428,-6244⟩) (.leaf ⟨4459,-2856,-204,6426,-6208⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021302 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4444,-3166,-61,6388,-6499⟩) (.leaf ⟨4447,-3130,-93,6425,-6408⟩) (.leaf ⟨4444,-3141,-94,6479,-6304⟩) (.leaf ⟨4447,-3103,-127,6509,-6209⟩)) (.branch (.leaf ⟨4449,-3090,-123,6453,-6323⟩) (.leaf ⟨4452,-3044,-152,6473,-6238⟩) (.leaf ⟨4449,-3059,-159,6530,-6121⟩) (.leaf ⟨4452,-3011,-189,6543,-6034⟩)) (.branch (.leaf ⟨4444,-3113,-130,6561,-6101⟩) (.leaf ⟨4447,-3072,-165,6583,-6002⟩) (.leaf ⟨4444,-3081,-170,6633,-5892⟩) (.leaf ⟨4447,-3037,-207,6648,-5789⟩)) (.branch (.leaf ⟨4449,-3026,-199,6598,-5913⟩) (.leaf ⟨4452,-2975,-231,6603,-5825⟩) (.leaf ⟨4449,-2989,-243,6655,-5698⟩) (.leaf ⟨4452,-2936,-276,6653,-5610⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021303 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4454,-2994,-178,6485,-6165⟩) (.leaf ⟨4456,-2939,-203,6490,-6101⟩) (.leaf ⟨4454,-2959,-217,6548,-5961⟩) (.leaf ⟨4456,-2901,-242,6546,-5899⟩)) (.branch (.leaf ⟨4458,-2880,-224,6487,-6050⟩) (.leaf ⟨4459,-2816,-242,6479,-6017⟩) (.leaf ⟨4458,-2839,-264,6536,-5850⟩) (.leaf ⟨4460,-2772,-283,6521,-5814⟩)) (.branch (.leaf ⟨4454,-2920,-260,6601,-5752⟩) (.leaf ⟨4456,-2860,-286,6591,-5692⟩) (.leaf ⟨4454,-2877,-307,6643,-5538⟩) (.leaf ⟨4456,-2814,-334,6627,-5478⟩)) (.branch (.leaf ⟨4458,-2795,-309,6575,-5644⟩) (.leaf ⟨4460,-2725,-328,6553,-5611⟩) (.leaf ⟨4458,-2747,-357,6604,-5433⟩) (.leaf ⟨4460,-2674,-377,6575,-5403⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021310 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4460,-2900,-120,6222,-6711⟩) (.leaf ⟨4461,-2839,-130,6226,-6692⟩) (.leaf ⟨4460,-2867,-151,6297,-6542⟩) (.leaf ⟨4462,-2803,-161,6294,-6522⟩)) (.branch (.leaf ⟨4463,-2773,-137,6225,-6682⟩) (.leaf ⟨4464,-2704,-140,6219,-6691⟩) (.leaf ⟨4463,-2734,-167,6288,-6521⟩) (.leaf ⟨4464,-2662,-169,6277,-6535⟩)) (.branch (.leaf ⟨4461,-2830,-183,6361,-6362⟩) (.leaf ⟨4462,-2763,-193,6354,-6351⟩) (.leaf ⟨4461,-2791,-218,6417,-6181⟩) (.leaf ⟨4462,-2720,-228,6404,-6173⟩)) (.branch (.leaf ⟨4463,-2692,-199,6342,-6354⟩) (.leaf ⟨4464,-2616,-202,6326,-6372⟩) (.leaf ⟨4463,-2646,-234,6387,-6180⟩) (.leaf ⟨4464,-2567,-236,6365,-6202⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021311 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1280,1344⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,-2631,-138,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,6200,-6784⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021312 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4461,-2747,-256,6464,-5993⟩) (.leaf ⟨4462,-2674,-266,6445,-5989⟩) (.leaf ⟨4461,-2701,-298,6501,-5799⟩) (.leaf ⟨4463,-2624,-308,6475,-5793⟩)) (.branch (.leaf ⟨4464,-2596,-272,6420,-5994⟩) (.leaf ⟨4464,0,0,6395,-6026⟩) (.leaf ⟨4464,-2543,-313,6446,-5808⟩) (.leaf ⟨4464,0,0,6415,-5843⟩)) (.branch (.leaf ⟨4461,-2650,-342,6527,-5599⟩) (.leaf ⟨4463,-2571,-353,6495,-5596⟩) (.leaf ⟨4462,-2596,-391,6541,-5388⟩) (.leaf ⟨4463,-2514,-401,6505,-5394⟩)) (.branch (.leaf ⟨4464,-2487,-358,6460,-5615⟩) (.leaf ⟨4464,0,0,6424,-5655⟩) (.leaf ⟨4464,-2427,-405,6464,-5417⟩) (.leaf ⟨4464,0,0,6423,-5461⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021313 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1344,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,6386,-5711⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,6379,-5521⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021320 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4444,-3045,-215,6696,-5676⟩) (.leaf ⟨4447,-2999,-254,6703,-5571⟩) (.leaf ⟨4444,-3006,-265,6748,-5455⟩) (.leaf ⟨4447,-2958,-307,6747,-5348⟩)) (.branch (.leaf ⟨4449,-2948,-292,6702,-5478⟩) (.leaf ⟨4452,-2892,-327,6692,-5390⟩) (.leaf ⟨4449,-2904,-346,6738,-5254⟩) (.leaf ⟨4452,-2845,-383,6720,-5165⟩)) (.branch (.leaf ⟨4444,-2964,-321,6789,-5230⟩) (.leaf ⟨4447,-2912,-365,6779,-5120⟩) (.leaf ⟨4444,-2917,-385,6819,-5001⟩) (.leaf ⟨4447,-2863,-431,6801,-4890⟩)) (.branch (.leaf ⟨4450,-2856,-407,6761,-5020⟩) (.leaf ⟨4452,-2794,-445,6737,-4937⟩) (.leaf ⟨4450,-2804,-475,6775,-4789⟩) (.leaf ⟨4452,-2740,-514,6743,-4706⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021321 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4454,-2831,-358,6675,-5318⟩) (.leaf ⟨4457,-2765,-387,6650,-5255⟩) (.leaf ⟨4454,-2781,-416,6696,-5095⟩) (.leaf ⟨4457,-2713,-445,6664,-5032⟩)) (.branch (.leaf ⟨4459,-2695,-411,6620,-5211⟩) (.leaf ⟨4460,-2619,-430,6586,-5189⟩) (.leaf ⟨4459,-2639,-469,6627,-4991⟩) (.leaf ⟨4461,-2561,-489,6585,-4966⟩)) (.branch (.leaf ⟨4455,-2728,-479,6704,-4862⟩) (.leaf ⟨4457,-2656,-508,6666,-4807⟩) (.leaf ⟨4455,-2670,-549,6702,-4632⟩) (.leaf ⟨4457,-2596,-579,6657,-4579⟩)) (.branch (.leaf ⟨4459,-2580,-533,6622,-4768⟩) (.leaf ⟨4461,-2498,-552,6574,-4745⟩) (.leaf ⟨4459,-2517,-603,6607,-4542⟩) (.leaf ⟨4461,-2432,-622,6552,-4521⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021322 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4444,-2867,-457,6838,-4770⟩) (.leaf ⟨4447,-2810,-506,6812,-4657⟩) (.leaf ⟨4444,-2813,-539,6845,-4537⟩) (.leaf ⟨4447,-2753,-589,6811,-4424⟩)) (.branch (.leaf ⟨4450,-2748,-551,6777,-4556⟩) (.leaf ⟨4452,-2681,-591,6737,-4474⟩) (.leaf ⟨4450,-2688,-636,6768,-4323⟩) (.leaf ⟨4453,-2619,-677,6719,-4236⟩)) (.branch (.leaf ⟨4444,-2755,-632,6842,-4305⟩) (.leaf ⟨4447,-2692,-684,6799,-4191⟩) (.leaf ⟨4444,-2693,-737,6827,-4073⟩) (.leaf ⟨4447,-2627,-790,6775,-3960⟩)) (.branch (.leaf ⟨4450,-2625,-731,6748,-4090⟩) (.leaf ⟨4453,-2552,-772,6691,-4004⟩) (.leaf ⟨4450,-2557,-837,6717,-3860⟩) (.leaf ⟨4453,-2482,-877,6652,-3774⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021323 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4455,-2609,-626,6689,-4401⟩) (.leaf ⟨4457,-2532,-656,6637,-4349⟩) (.leaf ⟨4455,-2544,-712,6665,-4169⟩) (.leaf ⟨4457,-2464,-741,6606,-4119⟩)) (.branch (.leaf ⟨4459,-2450,-680,6580,-4314⟩) (.leaf ⟨4461,-2362,-698,6518,-4295⟩) (.leaf ⟨4459,-2379,-764,6542,-4086⟩) (.leaf ⟨4461,-2288,-781,6473,-4069⟩)) (.branch (.leaf ⟨4455,-2474,-807,6630,-3939⟩) (.leaf ⟨4457,-2391,-835,6563,-3890⟩) (.leaf ⟨4455,-2401,-911,6584,-3710⟩) (.leaf ⟨4457,-2316,-937,6510,-3662⟩)) (.branch (.leaf ⟨4459,-2304,-856,6493,-3858⟩) (.leaf ⟨4461,-2211,-870,6418,-3843⟩) (.leaf ⟨4459,-2225,-956,6433,-3632⟩) (.leaf ⟨4461,-2129,-967,6351,-3619⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021330 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4462,-2539,-445,6546,-5177⟩) (.leaf ⟨4463,-2453,-454,6504,-5187⟩) (.leaf ⟨4462,-2477,-503,6540,-4963⟩) (.leaf ⟨4464,-2389,-511,6490,-4970⟩)) (.branch (.leaf ⟨4464,0,0,6458,-5214⟩) (.leaf ⟨4464,0,0,6411,-5262⟩) (.leaf ⟨4464,0,0,6440,-5006⟩) (.leaf ⟨4464,0,0,6388,-5058⟩)) (.branch (.leaf ⟨4462,-2412,-566,6523,-4744⟩) (.leaf ⟨4464,-2320,-573,6467,-4755⟩) (.leaf ⟨4463,-2343,-635,6492,-4517⟩) (.leaf ⟨4464,-2248,-640,6432,-4537⟩)) (.branch (.leaf ⟨4464,0,0,6411,-4794⟩) (.leaf ⟨4464,0,0,6354,-4850⟩) (.leaf ⟨4464,0,0,6371,-4580⟩) (.leaf ⟨4464,0,0,6308,-4639⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021331 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,6362,-5326⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,6334,-5127⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,6295,-4923⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,6244,-4715⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021332 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4463,-2270,-709,6453,-4294⟩) (.leaf ⟨4464,-2173,-713,6386,-4317⟩) (.leaf ⟨4463,-2193,-790,6402,-4070⟩) (.leaf ⟨4464,-2093,-791,6329,-4095⟩)) (.branch (.leaf ⟨4464,0,0,6320,-4362⟩) (.leaf ⟨4464,0,0,6251,-4425⟩) (.leaf ⟨4464,0,0,6257,-4143⟩) (.leaf ⟨4464,0,0,6183,-4209⟩)) (.branch (.leaf ⟨4463,-2113,-877,6340,-3846⟩) (.leaf ⟨4464,-2010,-875,6261,-3873⟩) (.leaf ⟨4463,-2028,-970,6267,-3624⟩) (.leaf ⟨4464,-1923,-965,6183,-3652⟩)) (.branch (.leaf ⟨4464,0,0,6183,-3924⟩) (.leaf ⟨4464,0,0,6104,-3993⟩) (.leaf ⟨4464,0,0,6099,-3705⟩) (.leaf ⟨4464,0,0,6014,-3776⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021333 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,6182,-4505⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,6108,-4292⟩) (.leaf ⟨4464,0,0,6032,-4392⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,6024,-4079⟩) (.leaf ⟨4464,0,0,5942,-4182⟩) (.leaf ⟨4464,0,0,5928,-3865⟩) (.leaf ⟨4464,0,0,5842,-3971⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022010 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.leaf ⟨4254,-418,2370,5919,-2970⟩) (.branch (.leaf ⟨4171,-442,2503,5908,-3077⟩) (.leaf ⟨4191,-474,2591,5914,-3151⟩) (.leaf ⟨4176,-485,2487,5945,-3074⟩) (.leaf ⟨4196,-519,2574,5952,-3148⟩)) (.branch (.outside) (.leaf ⟨4161,-495,2387,5973,-3000⟩) (.outside) (.leaf ⟨4166,-535,2371,6008,-2997⟩)) (.branch (.leaf ⟨4181,-528,2470,5981,-3071⟩) (.leaf ⟨4193,-2132,795,5989,-3144⟩) (.leaf ⟨4178,-2070,792,6016,-3066⟩) (.leaf ⟨4188,-2121,770,6026,-3139⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022011 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4210,-508,2682,5921,-3229⟩) (.leaf ⟨4222,-2235,816,5930,-3309⟩) (.leaf ⟨4208,-2195,797,5960,-3225⟩) (.leaf ⟨4217,-2245,772,5970,-3304⟩)) (.branch (.leaf ⟨4231,-2299,778,5940,-3391⟩) (.leaf ⟨4240,-2357,745,5952,-3477⟩) (.leaf ⟨4227,-2295,747,5982,-3387⟩) (.leaf ⟨4235,-2344,720,5995,-3472⟩)) (.branch (.leaf ⟨4203,-2183,772,5999,-3220⟩) (.leaf ⟨4212,-2233,747,6010,-3299⟩) (.leaf ⟨4198,-2171,747,6037,-3214⟩) (.leaf ⟨4207,-2220,722,6050,-3292⟩)) (.branch (.leaf ⟨4222,-2282,722,6023,-3380⟩) (.leaf ⟨4231,-2331,696,6038,-3465⟩) (.leaf ⟨4217,-2269,698,6065,-3373⟩) (.leaf ⟨4226,-2318,672,6081,-3457⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022012 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨4173,-2059,767,6052,-3062⟩) (.leaf ⟨4183,-2109,745,6063,-3133⟩) (.leaf ⟨4168,-2048,742,6087,-3056⟩) (.leaf ⟨4178,-2098,720,6099,-3127⟩)) (.outside) (.branch (.leaf ⟨4163,-2038,717,6121,-3050⟩) (.leaf ⟨4173,-2087,696,6135,-3120⟩) (.leaf ⟨4158,-2027,693,6156,-3043⟩) (.leaf ⟨4168,-2076,671,6171,-3112⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022013 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4193,-2159,722,6076,-3208⟩) (.leaf ⟨4203,-2208,698,6090,-3285⟩) (.leaf ⟨4188,-2147,697,6113,-3201⟩) (.leaf ⟨4198,-2196,674,6129,-3277⟩)) (.branch (.leaf ⟨4212,-2257,673,6106,-3365⟩) (.leaf ⟨4221,-2305,648,6123,-3449⟩) (.leaf ⟨4207,-2244,649,6146,-3357⟩) (.leaf ⟨4217,-2292,624,6165,-3439⟩)) (.branch (.leaf ⟨4183,-2136,673,6151,-3193⟩) (.leaf ⟨4193,-2184,649,6168,-3269⟩) (.leaf ⟨4178,-2124,649,6188,-3184⟩) (.leaf ⟨4188,-2172,625,6206,-3259⟩)) (.branch (.leaf ⟨4203,-2232,625,6187,-3347⟩) (.leaf ⟨4212,-2279,600,6207,-3429⟩) (.leaf ⟨4198,-2220,601,6226,-3337⟩) (.leaf ⟨4208,-2267,577,6249,-3418⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022030 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4163,-2065,647,6206,-3104⟩) (.outside) (.leaf ⟨4159,-2054,623,6241,-3095⟩)) (.outside) (.branch (.outside) (.leaf ⟨4154,-2043,599,6275,-3085⟩) (.outside) (.leaf ⟨4150,-2032,576,6309,-3075⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022031 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4174,-2113,625,6224,-3175⟩) (.leaf ⟨4184,-2161,602,6244,-3249⟩) (.leaf ⟨4169,-2102,601,6260,-3165⟩) (.leaf ⟨4180,-2149,578,6282,-3239⟩)) (.branch (.leaf ⟨4194,-2208,578,6266,-3326⟩) (.leaf ⟨4204,-2255,554,6289,-3406⟩) (.leaf ⟨4190,-2196,554,6305,-3314⟩) (.leaf ⟨4200,-2242,530,6330,-3393⟩)) (.branch (.leaf ⟨4165,-2090,577,6296,-3155⟩) (.leaf ⟨4175,-2137,555,6319,-3227⟩) (.leaf ⟨4160,-2079,554,6331,-3144⟩) (.leaf ⟨4171,-2126,531,6355,-3215⟩)) (.branch (.leaf ⟨4185,-2184,531,6343,-3302⟩) (.leaf ⟨4195,-2230,507,6370,-3380⟩) (.leaf ⟨4181,-2172,508,6381,-3289⟩) (.leaf ⟨4191,-2218,484,6409,-3366⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022032 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4145,-2022,552,6343,-3064⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022033 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4156,-2068,530,6366,-3132⟩) (.leaf ⟨4166,-2114,508,6391,-3202⟩) (.leaf ⟨4152,-2057,507,6400,-3119⟩) (.leaf ⟨4162,-2103,485,6427,-3189⟩)) (.branch (.leaf ⟨4177,-2160,485,6419,-3275⟩) (.leaf ⟨4187,-2206,461,6448,-3351⟩) (.leaf ⟨4173,-2149,462,6456,-3261⟩) (.leaf ⟨4183,-2194,439,6486,-3335⟩)) (.branch (.leaf ⟨4147,-2046,484,6434,-3106⟩) (.leaf ⟨4158,-2092,462,6462,-3175⟩) (.leaf ⟨4143,-2035,462,6467,-3092⟩) (.leaf ⟨4154,-2081,439,6497,-3160⟩)) (.branch (.leaf ⟨4169,-2137,439,6492,-3246⟩) (.leaf ⟨4180,-2183,415,6524,-3319⟩) (.leaf ⟨4165,-2126,414,6528,-3230⟩) (.leaf ⟨4176,-2173,381,6561,-3302⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022100 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4249,-2406,717,5965,-3567⟩) (.leaf ⟨4257,-2454,689,5981,-3659⟩) (.leaf ⟨4244,-2392,693,6010,-3561⟩) (.leaf ⟨4253,-2440,666,6026,-3652⟩)) (.branch (.leaf ⟨4265,-2501,661,5998,-3754⟩) (.leaf ⟨4273,-2547,632,6017,-3853⟩) (.leaf ⟨4261,-2487,638,6045,-3747⟩) (.leaf ⟨4269,-2533,609,6066,-3845⟩)) (.branch (.leaf ⟨4240,-2379,669,6054,-3553⟩) (.leaf ⟨4248,-2426,642,6072,-3644⟩) (.leaf ⟨4235,-2366,646,6098,-3545⟩) (.leaf ⟨4244,-2413,619,6118,-3635⟩)) (.branch (.leaf ⟨4257,-2473,615,6092,-3738⟩) (.leaf ⟨4265,-2519,587,6115,-3835⟩) (.leaf ⟨4252,-2459,592,6140,-3728⟩) (.leaf ⟨4261,-2505,564,6164,-3825⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022101 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4281,-2593,603,6038,-3955⟩) (.leaf ⟨4289,-2637,574,6061,-4060⟩) (.leaf ⟨4277,-2578,581,6089,-3946⟩) (.leaf ⟨4285,-2623,552,6114,-4050⟩)) (.branch (.leaf ⟨4296,-2681,545,6087,-4168⟩) (.leaf ⟨4304,-2724,515,6116,-4279⟩) (.leaf ⟨4293,-2666,523,6142,-4157⟩) (.leaf ⟨4300,-2709,494,6172,-4266⟩)) (.branch (.leaf ⟨4273,-2564,558,6139,-3936⟩) (.leaf ⟨4281,-2608,530,6166,-4039⟩) (.leaf ⟨4269,-2550,536,6190,-3924⟩) (.leaf ⟨4277,-2594,508,6218,-4027⟩)) (.branch (.leaf ⟨4289,-2652,501,6196,-4145⟩) (.leaf ⟨4297,-2695,473,6228,-4253⟩) (.leaf ⟨4286,-2638,480,6250,-4131⟩) (.leaf ⟨4294,-2681,451,6284,-4238⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022102 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4231,-2352,622,6142,-3535⟩) (.leaf ⟨4239,-2399,595,6164,-3625⟩) (.leaf ⟨4226,-2339,598,6186,-3525⟩) (.leaf ⟨4235,-2386,572,6209,-3613⟩)) (.branch (.leaf ⟨4248,-2445,569,6187,-3717⟩) (.leaf ⟨4257,-2491,541,6212,-3813⟩) (.leaf ⟨4244,-2432,546,6234,-3705⟩) (.leaf ⟨4253,-2477,519,6261,-3800⟩)) (.branch (.leaf ⟨4222,-2326,575,6230,-3514⟩) (.leaf ⟨4231,-2373,549,6254,-3601⟩) (.leaf ⟨4218,-2314,552,6272,-3502⟩) (.leaf ⟨4227,-2360,526,6298,-3588⟩)) (.branch (.leaf ⟨4240,-2419,523,6280,-3692⟩) (.leaf ⟨4249,-2464,496,6309,-3786⟩) (.leaf ⟨4236,-2405,500,6326,-3678⟩) (.leaf ⟨4245,-2450,474,6357,-3771⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022103 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4265,-2536,514,6240,-3912⟩) (.leaf ⟨4274,-2580,486,6270,-4013⟩) (.leaf ⟨4262,-2522,492,6290,-3898⟩) (.leaf ⟨4270,-2566,464,6322,-3999⟩)) (.branch (.leaf ⟨4282,-2624,458,6303,-4117⟩) (.leaf ⟨4290,-2667,430,6339,-4223⟩) (.leaf ⟨4279,-2610,436,6357,-4101⟩) (.leaf ⟨4287,-2653,409,6395,-4206⟩)) (.branch (.leaf ⟨4258,-2508,469,6340,-3883⟩) (.leaf ⟨4267,-2553,442,6374,-3983⟩) (.leaf ⟨4254,-2495,447,6389,-3867⟩) (.leaf ⟨4263,-2539,420,6424,-3966⟩)) (.branch (.leaf ⟨4275,-2596,415,6410,-4085⟩) (.leaf ⟨4284,-2639,387,6449,-4188⟩) (.leaf ⟨4272,-2582,393,6462,-4067⟩) (.leaf ⟨4281,-2625,366,6503,-4169⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022110 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4311,-2766,486,6147,-4392⟩) (.leaf ⟨4318,-2807,457,6181,-4507⟩) (.leaf ⟨4308,-2751,465,6205,-4378⟩) (.leaf ⟨4315,-2793,436,6242,-4491⟩)) (.branch (.leaf ⟨4325,-2848,428,6219,-4623⟩) (.leaf ⟨4332,-2888,399,6260,-4739⟩) (.leaf ⟨4322,-2834,407,6282,-4605⟩) (.leaf ⟨4329,-2873,379,6325,-4718⟩)) (.branch (.leaf ⟨4305,-2737,444,6264,-4363⟩) (.leaf ⟨4312,-2779,416,6302,-4474⟩) (.leaf ⟨4301,-2723,423,6321,-4347⟩) (.leaf ⟨4309,-2764,395,6362,-4456⟩)) (.branch (.leaf ⟨4319,-2819,387,6344,-4586⟩) (.leaf ⟨4327,-2859,359,6390,-4696⟩) (.leaf ⟨4317,-2805,367,6406,-4565⟩) (.leaf ⟨4324,-2845,339,6454,-4672⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022111 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4339,-2927,370,6305,-4854⟩) (.leaf ⟨4346,-2965,342,6354,-4965⟩) (.leaf ⟨4336,-2908,348,6373,-4829⟩) (.leaf ⟨4343,-2951,323,6424,-4935⟩)) (.branch (.leaf ⟨4352,-2988,305,6407,-5071⟩) (.leaf ⟨4358,-3013,269,6463,-5168⟩) (.leaf ⟨4350,-2989,296,6479,-5034⟩) (.leaf ⟨4356,-2992,242,6538,-5122⟩)) (.branch (.leaf ⟨4334,-2899,331,6440,-4802⟩) (.leaf ⟨4341,-2937,304,6493,-4903⟩) (.leaf ⟨4331,-2874,302,6505,-4774⟩) (.leaf ⟨4338,-2902,264,6561,-4869⟩)) (.branch (.leaf ⟨4347,-2948,253,6550,-4995⟩) (.leaf ⟨4353,-2967,209,6610,-5075⟩) (.leaf ⟨4344,-2924,219,6619,-4954⟩) (.leaf ⟨4351,-2939,167,6680,-5023⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022112 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,-2709,402,6379,-4330⟩) (.leaf ⟨4306,-2750,374,6421,-4437⟩) (.leaf ⟨4295,-2695,381,6435,-4312⟩) (.leaf ⟨4303,-2737,354,6480,-4417⟩)) (.branch (.leaf ⟨4314,-2791,347,6467,-4543⟩) (.leaf ⟨4321,-2824,311,6517,-4647⟩) (.leaf ⟨4311,-2778,326,6528,-4521⟩) (.leaf ⟨4318,-2804,283,6579,-4620⟩)) (.branch (.leaf ⟨4292,-2681,360,6492,-4292⟩) (.leaf ⟨4300,-2723,333,6538,-4396⟩) (.leaf ⟨4289,-2668,339,6548,-4272⟩) (.leaf ⟨4297,-2700,297,6595,-4373⟩)) (.branch (.leaf ⟨4308,-2753,290,6587,-4496⟩) (.leaf ⟨4315,-2781,244,6640,-4592⟩) (.leaf ⟨4305,-2729,250,6646,-4471⟩) (.leaf ⟨4312,-2752,187,6701,-4562⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022113 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4328,-2854,274,6570,-4744⟩) (.leaf ⟨4335,-2878,229,6627,-4833⟩) (.leaf ⟨4325,-2830,237,6634,-4713⟩) (.leaf ⟨4332,-2850,182,6692,-4794⟩)) (.branch (.leaf ⟨4342,-2896,175,6687,-4909⟩) (.leaf ⟨4348,-2907,111,6748,-4968⟩) (.leaf ⟨4338,-2863,113,6752,-4862⟩) (.leaf ⟨4344,-2870,30,6814,-4911⟩)) (.branch (.leaf ⟨4322,-2802,186,6697,-4679⟩) (.leaf ⟨4328,-2817,112,6756,-4754⟩) (.leaf ⟨4318,-2769,105,6758,-4644⟩) (.leaf ⟨4324,-2782,0,6817,-4711⟩)) (.branch (.leaf ⟨4334,-2826,19,6816,-4813⟩) (.leaf ⟨4343,-2832,-91,6877,-4846⟩) (.leaf ⟨4334,-2792,-127,6878,-4756⟩) (.leaf ⟨4344,-2800,-273,6936,-4774⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022120 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4214,-2301,529,6315,-3489⟩) (.leaf ⟨4223,-2347,503,6342,-3575⟩) (.leaf ⟨4209,-2288,506,6357,-3475⟩) (.leaf ⟨4219,-2334,481,6386,-3560⟩)) (.branch (.leaf ⟨4232,-2392,478,6372,-3663⟩) (.leaf ⟨4242,-2437,451,6404,-3755⟩) (.leaf ⟨4229,-2379,455,6417,-3648⟩) (.leaf ⟨4238,-2424,429,6451,-3739⟩)) (.branch (.leaf ⟨4205,-2276,483,6398,-3461⟩) (.leaf ⟨4215,-2322,458,6429,-3544⟩) (.leaf ⟨4202,-2264,460,6439,-3446⟩) (.leaf ⟨4212,-2309,435,6471,-3528⟩)) (.branch (.leaf ⟨4225,-2367,432,6462,-3631⟩) (.leaf ⟨4235,-2411,407,6497,-3721⟩) (.leaf ⟨4221,-2354,410,6505,-3614⟩) (.leaf ⟨4231,-2398,383,6542,-3703⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022121 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4251,-2482,425,6438,-3851⟩) (.leaf ⟨4260,-2526,398,6475,-3948⟩) (.leaf ⟨4247,-2468,403,6486,-3833⟩) (.leaf ⟨4257,-2512,375,6525,-3929⟩)) (.branch (.leaf ⟨4269,-2569,372,6514,-4048⟩) (.leaf ⟨4278,-2612,345,6557,-4149⟩) (.leaf ⟨4266,-2556,350,6566,-4028⟩) (.leaf ⟨4274,-2591,306,6610,-4128⟩)) (.branch (.leaf ⟨4244,-2455,380,6534,-3814⟩) (.leaf ⟨4253,-2499,355,6574,-3910⟩) (.leaf ⟨4241,-2443,359,6581,-3794⟩) (.leaf ⟨4250,-2486,333,6623,-3889⟩)) (.branch (.leaf ⟨4262,-2536,308,6617,-4007⟩) (.leaf ⟨4270,-2569,248,6663,-4106⟩) (.leaf ⟨4258,-2516,236,6667,-3985⟩) (.leaf ⟨4265,-2551,128,6715,-4083⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022122 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4198,-2252,437,6479,-3430⟩) (.leaf ⟨4208,-2297,412,6513,-3511⟩) (.leaf ⟨4194,-2239,414,6519,-3413⟩) (.leaf ⟨4204,-2284,387,6554,-3493⟩)) (.branch (.leaf ⟨4218,-2341,386,6549,-3596⟩) (.leaf ⟨4227,-2384,352,6587,-3683⟩) (.leaf ⟨4214,-2329,366,6592,-3577⟩) (.leaf ⟨4223,-2372,287,6631,-3663⟩)) (.branch (.leaf ⟨4190,-2228,386,6558,-3396⟩) (.leaf ⟨4200,-2274,341,6595,-3475⟩) (.leaf ⟨4185,-2223,325,6597,-3378⟩) (.leaf ⟨4194,-2279,228,6635,-3456⟩)) (.branch (.leaf ⟨4209,-2323,263,6634,-3557⟩) (.leaf ⟨4217,-2377,140,6675,-3642⟩) (.leaf ⟨4202,-2343,87,6675,-3537⟩) (.leaf ⟨4215,-2410,-92,6718,-3621⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022123 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4236,-2425,300,6628,-3774⟩) (.leaf ⟨4245,-2465,216,6671,-3867⟩) (.leaf ⟨4231,-2418,184,6674,-3753⟩) (.leaf ⟨4238,-2470,36,6719,-3845⟩)) (.branch (.leaf ⟨4252,-2508,88,6717,-3963⟩) (.leaf ⟨4262,-2555,-81,6766,-4058⟩) (.leaf ⟨4252,-2526,-150,6766,-3939⟩) (.leaf ⟨4264,-2546,238,6817,-4033⟩)) (.branch (.leaf ⟨4225,-2438,-26,6719,-3731⟩) (.leaf ⟨4241,-2448,268,6766,-3821⟩) (.leaf ⟨4228,-2392,272,6764,-3708⟩) (.leaf ⟨4238,-2435,246,6812,-3797⟩)) (.branch (.leaf ⟨4251,-2491,243,6815,-3914⟩) (.leaf ⟨4261,-2534,217,6867,-4006⟩) (.leaf ⟨4249,-2478,221,6862,-3888⟩) (.leaf ⟨4259,-2521,196,6916,-3979⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022130 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4286,-2654,318,6603,-4250⟩) (.leaf ⟨4294,-2677,253,6652,-4349⟩) (.leaf ⟨4282,-2623,252,6658,-4227⟩) (.leaf ⟨4289,-2650,174,6708,-4324⟩)) (.branch (.leaf ⟨4301,-2701,184,6705,-4444⟩) (.leaf ⟨4307,-2721,90,6760,-4531⟩) (.leaf ⟨4296,-2673,66,6762,-4416⟩) (.leaf ⟨4304,-2697,-74,6819,-4498⟩)) (.branch (.leaf ⟨4277,-2599,157,6712,-4204⟩) (.leaf ⟨4284,-2629,30,6764,-4298⟩) (.leaf ⟨4272,-2589,-20,6765,-4179⟩) (.leaf ⟨4286,-2629,-202,6818,-4270⟩)) (.branch (.leaf ⟨4295,-2660,-132,6819,-4385⟩) (.leaf ⟨4308,-2752,198,6876,-4459⟩) (.leaf ⟨4297,-2698,203,6874,-4352⟩) (.leaf ⟨4306,-2740,178,6931,-4421⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022131 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4314,-2738,-30,6818,-4606⟩) (.leaf ⟨4325,-2754,-177,6878,-4662⟩) (.leaf ⟨4316,-2720,-242,6877,-4563⟩) (.leaf ⟨4327,-2846,167,6935,-4607⟩)) (.branch (.leaf ⟨4336,-2768,-343,6936,-4692⟩) (.leaf ⟨4345,-2937,137,6992,-4696⟩) (.leaf ⟨4335,-2885,142,6992,-4628⟩) (.leaf ⟨4343,-2924,117,7044,-4617⟩)) (.branch (.leaf ⟨4316,-2793,172,6934,-4517⟩) (.leaf ⟨4325,-2833,147,6991,-4552⟩) (.leaf ⟨4314,-2780,152,6989,-4470⟩) (.leaf ⟨4323,-2821,127,7043,-4494⟩)) (.branch (.leaf ⟨4333,-2873,122,7044,-4559⟩) (.leaf ⟨4342,-2912,98,7091,-4532⟩) (.leaf ⟨4332,-2861,103,7092,-4485⟩) (.leaf ⟨4341,-2900,78,7133,-4442⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022132 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4276,-2602,234,6818,-4152⟩) (.leaf ⟨4285,-2644,208,6872,-4240⟩) (.leaf ⟨4273,-2589,213,6870,-4124⟩) (.leaf ⟨4283,-2631,187,6925,-4209⟩)) (.branch (.leaf ⟨4294,-2686,182,6928,-4318⟩) (.leaf ⟨4304,-2727,157,6985,-4380⟩) (.leaf ⟨4292,-2673,162,6982,-4282⟩) (.leaf ⟨4302,-2714,136,7038,-4336⟩)) (.branch (.leaf ⟨4271,-2576,192,6921,-4096⟩) (.leaf ⟨4281,-2618,166,6977,-4177⟩) (.leaf ⟨4269,-2563,170,6971,-4066⟩) (.leaf ⟨4278,-2606,145,7028,-4143⟩)) (.branch (.leaf ⟨4290,-2660,141,7033,-4244⟩) (.leaf ⟨4300,-2702,116,7088,-4289⟩) (.leaf ⟨4288,-2648,120,7084,-4204⟩) (.leaf ⟨4298,-2689,95,7136,-4239⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022133 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4313,-2768,132,7041,-4419⟩) (.leaf ⟨4322,-2808,107,7092,-4429⟩) (.leaf ⟨4311,-2755,111,7091,-4365⟩) (.leaf ⟨4320,-2796,87,7138,-4362⟩)) (.branch (.leaf ⟨4331,-2849,83,7136,-4406⟩) (.leaf ⟨4339,-2888,59,7170,-4348⟩) (.leaf ⟨4329,-2836,63,7176,-4323⟩) (.leaf ⟨4338,-2877,39,7200,-4247⟩)) (.branch (.leaf ⟨4309,-2743,91,7138,-4307⟩) (.leaf ⟨4319,-2784,66,7179,-4289⟩) (.leaf ⟨4308,-2731,70,7181,-4243⟩) (.leaf ⟨4317,-2772,46,7216,-4212⟩)) (.branch (.leaf ⟨4328,-2824,42,7209,-4234⟩) (.leaf ⟨4337,-2865,19,7223,-4142⟩) (.leaf ⟨4327,-2813,22,7236,-4140⟩) (.leaf ⟨4336,-2853,-1,7240,-4034⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022300 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4180,-2243,183,6635,-3359⟩) (.leaf ⟨4188,-2313,27,6674,-3436⟩) (.leaf ⟨4175,-2286,-34,6673,-3339⟩) (.leaf ⟨4190,-2236,302,6713,-3415⟩)) (.branch (.leaf ⟨4204,-2292,299,6716,-3516⟩) (.leaf ⟨4215,-2336,275,6761,-3598⟩) (.leaf ⟨4201,-2280,277,6757,-3494⟩) (.leaf ⟨4212,-2323,253,6802,-3575⟩)) (.branch (.leaf ⟨4176,-2180,304,6709,-3319⟩) (.leaf ⟨4187,-2224,280,6752,-3394⟩) (.leaf ⟨4172,-2168,282,6746,-3298⟩) (.leaf ⟨4184,-2212,258,6789,-3372⟩)) (.branch (.leaf ⟨4198,-2267,256,6796,-3471⟩) (.leaf ⟨4209,-2311,231,6844,-3551⟩) (.leaf ⟨4195,-2255,234,6835,-3448⟩) (.leaf ⟨4206,-2299,209,6884,-3526⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022301 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4225,-2379,250,6808,-3684⟩) (.leaf ⟨4236,-2422,225,6857,-3772⟩) (.leaf ⟨4222,-2367,228,6851,-3659⟩) (.leaf ⟨4233,-2410,203,6902,-3746⟩)) (.branch (.leaf ⟨4246,-2465,200,6910,-3862⟩) (.leaf ⟨4256,-2508,174,6964,-3951⟩) (.leaf ⟨4243,-2453,178,6956,-3834⟩) (.leaf ⟨4254,-2496,153,7012,-3921⟩)) (.branch (.leaf ⟨4219,-2354,206,6894,-3634⟩) (.leaf ⟨4230,-2397,182,6946,-3719⟩) (.leaf ⟨4217,-2342,185,6936,-3608⟩) (.leaf ⟨4227,-2385,160,6990,-3692⟩)) (.branch (.leaf ⟨4241,-2440,157,7001,-3806⟩) (.leaf ⟨4251,-2483,132,7058,-3891⟩) (.leaf ⟨4238,-2428,135,7046,-3777⟩) (.leaf ⟨4249,-2471,110,7104,-3859⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022302 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4169,-2156,260,6781,-3277⟩) (.leaf ⟨4180,-2200,236,6826,-3349⟩) (.leaf ⟨4166,-2144,238,6816,-3255⟩) (.leaf ⟨4177,-2188,214,6863,-3326⟩)) (.branch (.leaf ⟨4192,-2243,212,6874,-3424⟩) (.leaf ⟨4203,-2286,188,6924,-3501⟩) (.leaf ⟨4188,-2231,190,6911,-3399⟩) (.leaf ⟨4200,-2274,166,6963,-3475⟩)) (.branch (.leaf ⟨4162,-2133,216,6851,-3232⟩) (.leaf ⟨4174,-2176,193,6898,-3301⟩) (.leaf ⟨4159,-2121,195,6884,-3209⟩) (.leaf ⟨4171,-2164,171,6933,-3277⟩)) (.branch (.leaf ⟨4185,-2219,169,6948,-3373⟩) (.leaf ⟨4197,-2262,145,7001,-3448⟩) (.leaf ⟨4183,-2207,147,6985,-3347⟩) (.leaf ⟨4194,-2250,123,7039,-3421⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022303 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4214,-2330,163,6977,-3581⟩) (.leaf ⟨4225,-2373,139,7032,-3664⟩) (.leaf ⟨4211,-2317,142,7017,-3554⟩) (.leaf ⟨4222,-2360,117,7074,-3635⟩)) (.branch (.leaf ⟨4236,-2416,114,7090,-3747⟩) (.leaf ⟨4247,-2458,89,7149,-3826⟩) (.leaf ⟨4233,-2403,92,7133,-3716⟩) (.leaf ⟨4245,-2446,68,7193,-3792⟩)) (.branch (.leaf ⟨4208,-2305,120,7057,-3525⟩) (.leaf ⟨4220,-2348,96,7115,-3605⟩) (.leaf ⟨4206,-2293,99,7096,-3496⟩) (.leaf ⟨4217,-2336,74,7156,-3574⟩)) (.branch (.leaf ⟨4231,-2391,71,7176,-3684⟩) (.leaf ⟨4242,-2434,46,7235,-3756⟩) (.leaf ⟨4229,-2378,50,7217,-3651⟩) (.leaf ⟨4240,-2421,25,7276,-3719⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4266,-2551,149,7020,-4034⟩) (.leaf ⟨4276,-2593,124,7077,-4107⟩) (.leaf ⟨4264,-2538,128,7069,-4002⟩) (.leaf ⟨4274,-2581,103,7125,-4069⟩)) (.branch (.leaf ⟨4286,-2635,99,7132,-4160⟩) (.leaf ⟨4296,-2677,74,7181,-4186⟩) (.leaf ⟨4284,-2623,78,7178,-4114⟩) (.leaf ⟨4295,-2665,53,7223,-4127⟩)) (.branch (.leaf ⟨4262,-2526,107,7116,-3968⟩) (.leaf ⟨4272,-2568,82,7172,-4029⟩) (.leaf ⟨4260,-2513,85,7162,-3932⟩) (.leaf ⟨4270,-2556,61,7216,-3986⟩)) (.branch (.leaf ⟨4283,-2610,57,7221,-4064⟩) (.leaf ⟨4293,-2652,32,7261,-4065⟩) (.leaf ⟨4281,-2598,36,7262,-4010⟩) (.leaf ⟨4291,-2640,12,7294,-3998⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4306,-2718,50,7221,-4176⟩) (.leaf ⟨4316,-2760,26,7247,-4128⟩) (.leaf ⟨4305,-2706,29,7256,-4104⟩) (.leaf ⟨4315,-2748,5,7273,-4040⟩)) (.branch (.leaf ⟨4326,-2801,2,7257,-4041⟩) (.leaf ⟨4336,-2841,-22,7248,-3920⟩) (.leaf ⟨4325,-2789,-19,7271,-3939⟩) (.leaf ⟨4336,-2830,-42,7249,-3804⟩)) (.branch (.leaf ⟨4303,-2694,8,7285,-4027⟩) (.leaf ⟨4314,-2736,-16,7291,-3948⟩) (.leaf ⟨4303,-2682,-13,7308,-3943⟩) (.leaf ⟨4314,-2724,-37,7303,-3850⟩)) (.branch (.leaf ⟨4325,-2777,-39,7277,-3832⟩) (.leaf ⟨4337,-2818,-63,7242,-3685⟩) (.leaf ⟨4326,-2766,-60,7275,-3721⟩) (.leaf ⟨4337,-2807,-83,7228,-3569⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4258,-2501,64,7206,-3894⟩) (.leaf ⟨4268,-2543,39,7258,-3940⟩) (.leaf ⟨4256,-2489,43,7249,-3854⟩) (.leaf ⟨4267,-2531,18,7297,-3890⟩)) (.branch (.leaf ⟨4279,-2586,15,7298,-3953⟩) (.leaf ⟨4291,-2628,-10,7322,-3925⟩) (.leaf ⟨4278,-2574,-6,7330,-3890⟩) (.leaf ⟨4290,-2616,-31,7344,-3847⟩)) (.branch (.leaf ⟨4254,-2476,22,7289,-3812⟩) (.leaf ⟨4265,-2519,-3,7332,-3837⟩) (.leaf ⟨4252,-2464,0,7327,-3766⟩) (.leaf ⟨4265,-2507,-24,7363,-3779⟩)) (.branch (.leaf ⟨4278,-2561,-28,7357,-3822⟩) (.leaf ⟨4290,-2604,-52,7359,-3764⟩) (.leaf ⟨4278,-2549,-49,7377,-3748⟩) (.leaf ⟨4290,-2592,-73,7367,-3677⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022313 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4302,-2670,-34,7325,-3856⟩) (.leaf ⟨4314,-2712,-57,7307,-3749⟩) (.leaf ⟨4302,-2658,-55,7335,-3764⟩) (.leaf ⟨4314,-2700,-78,7304,-3646⟩)) (.branch (.leaf ⟨4326,-2754,-81,7266,-3611⟩) (.leaf ⟨4336,-2698,-2433,7209,-3456⟩) (.leaf ⟨4325,-2666,-2341,7252,-3503⟩) (.leaf ⟨4332,-2656,-2446,7188,-3352⟩)) (.branch (.leaf ⟨4303,-2646,-76,7336,-3667⟩) (.leaf ⟨4312,-2622,-2243,7296,-3545⟩) (.leaf ⟨4299,-2573,-2145,7335,-3575⟩) (.leaf ⟨4307,-2578,-2251,7285,-3449⟩)) (.branch (.leaf ⟨4320,-2619,-2349,7237,-3404⟩) (.leaf ⟨4328,-2610,-2455,7162,-3251⟩) (.leaf ⟨4315,-2570,-2354,7217,-3307⟩) (.leaf ⟨4323,-2562,-2460,7134,-3155⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022320 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4156,-2109,173,6918,-3185⟩) (.leaf ⟨4168,-2152,150,6968,-3251⟩) (.leaf ⟨4153,-2098,152,6950,-3160⟩) (.leaf ⟨4165,-2140,128,7001,-3225⟩)) (.branch (.leaf ⟨4180,-2195,126,7020,-3321⟩) (.leaf ⟨4191,-2238,102,7076,-3392⟩) (.leaf ⟨4177,-2183,105,7055,-3293⟩) (.leaf ⟨4189,-2226,80,7112,-3364⟩)) (.branch (.leaf ⟨4150,-2086,131,6982,-3135⟩) (.leaf ⟨4162,-2128,107,7034,-3199⟩) (.leaf ⟨4147,-2074,110,7013,-3109⟩) (.leaf ⟨4159,-2116,86,7066,-3172⟩)) (.branch (.leaf ⟨4174,-2171,83,7089,-3265⟩) (.leaf ⟨4186,-2213,59,7148,-3334⟩) (.leaf ⟨4171,-2159,62,7123,-3236⟩) (.leaf ⟨4183,-2201,38,7182,-3304⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022321 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4203,-2281,77,7134,-3467⟩) (.leaf ⟨4215,-2323,53,7195,-3543⟩) (.leaf ⟨4201,-2268,56,7172,-3436⟩) (.leaf ⟨4213,-2311,31,7234,-3510⟩)) (.branch (.leaf ⟨4227,-2366,28,7257,-3616⟩) (.leaf ⟨4238,-2409,4,7315,-3679⟩) (.leaf ⟨4225,-2354,7,7296,-3581⟩) (.leaf ⟨4238,-2396,-18,7352,-3637⟩)) (.branch (.leaf ⟨4198,-2256,35,7209,-3405⟩) (.leaf ⟨4210,-2299,10,7272,-3477⟩) (.leaf ⟨4196,-2244,13,7245,-3374⟩) (.leaf ⟨4209,-2286,-11,7309,-3443⟩)) (.branch (.leaf ⟨4223,-2341,-15,7333,-3544⟩) (.leaf ⟨4237,-2384,-39,7386,-3592⟩) (.leaf ⟨4223,-2329,-36,7369,-3505⟩) (.leaf ⟨4234,-2332,-1673,7416,-3544⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022322 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4143,-2062,89,7043,-3083⟩) (.leaf ⟨4156,-2105,65,7098,-3144⟩) (.leaf ⟨4141,-2051,68,7073,-3056⟩) (.leaf ⟨4153,-2093,44,7129,-3115⟩)) (.branch (.leaf ⟨4168,-2147,41,7156,-3207⟩) (.leaf ⟨4181,-2189,17,7216,-3273⟩) (.leaf ⟨4166,-2135,20,7188,-3177⟩) (.leaf ⟨4179,-2177,-5,7249,-3242⟩)) (.branch (.leaf ⟨4138,-2039,47,7102,-3028⟩) (.leaf ⟨4150,-2081,23,7159,-3086⟩) (.leaf ⟨4135,-2027,26,7130,-3000⟩) (.leaf ⟨4148,-2069,2,7188,-3057⟩)) (.branch (.leaf ⟨4163,-2123,-1,7219,-3147⟩) (.leaf ⟨4178,-2165,-26,7282,-3210⟩) (.leaf ⟨4163,-2110,-22,7249,-3116⟩) (.leaf ⟨4173,-2107,-1360,7314,-3177⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022323 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4194,-2232,-8,7280,-3341⟩) (.leaf ⟨4208,-2274,-32,7344,-3408⟩) (.leaf ⟨4193,-2219,-29,7314,-3308⟩) (.leaf ⟨4204,-2218,-1510,7379,-3372⟩)) (.branch (.leaf ⟨4219,-2275,-1590,7403,-3465⟩) (.leaf ⟨4228,-2287,-1679,7442,-3492⟩) (.leaf ⟨4213,-2231,-1596,7433,-3421⟩) (.leaf ⟨4223,-2242,-1684,7463,-3436⟩)) (.branch (.leaf ⟨4188,-2162,-1433,7348,-3274⟩) (.leaf ⟨4198,-2176,-1516,7411,-3335⟩) (.leaf ⟨4183,-2121,-1440,7380,-3239⟩) (.leaf ⟨4193,-2134,-1522,7442,-3295⟩)) (.branch (.leaf ⟨4208,-2188,-1602,7460,-3374⟩) (.leaf ⟨4218,-2198,-1689,7477,-3374⟩) (.leaf ⟨4203,-2145,-1607,7481,-3322⟩) (.leaf ⟨4212,-2154,-1693,7482,-3306⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022330 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4251,-2452,-21,7362,-3717⟩) (.leaf ⟨4265,-2494,-46,7389,-3715⟩) (.leaf ⟨4251,-2439,-42,7392,-3663⟩) (.leaf ⟨4263,-2448,-1850,7409,-3647⟩)) (.branch (.leaf ⟨4277,-2507,-1943,7391,-3670⟩) (.leaf ⟨4285,-2515,-2045,7371,-3592⟩) (.leaf ⟨4271,-2457,-1948,7402,-3593⟩) (.leaf ⟨4280,-2464,-2048,7370,-3504⟩)) (.branch (.leaf ⟨4248,-2390,-1760,7418,-3606⟩) (.leaf ⟨4257,-2400,-1854,7425,-3578⟩) (.leaf ⟨4243,-2343,-1765,7439,-3545⟩) (.leaf ⟨4252,-2352,-1859,7433,-3503⟩)) (.branch (.leaf ⟨4266,-2408,-1951,7405,-3511⟩) (.leaf ⟨4275,-2414,-2050,7362,-3416⟩) (.leaf ⟨4261,-2359,-1955,7401,-3427⟩) (.leaf ⟨4270,-2364,-2053,7348,-3327⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022331 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4294,-2521,-2148,7329,-3483⟩) (.leaf ⟨4302,-2524,-2253,7269,-3355⟩) (.leaf ⟨4289,-2469,-2150,7317,-3391⟩) (.leaf ⟨4297,-2471,-2254,7248,-3262⟩)) (.branch (.leaf ⟨4310,-2519,-2357,7192,-3213⟩) (.leaf ⟨4318,-2512,-2463,7101,-3063⟩) (.leaf ⟨4305,-2468,-2358,7163,-3121⟩) (.leaf ⟨4314,-2469,-2468,7064,-2974⟩)) (.branch (.leaf ⟨4284,-2418,-2151,7300,-3300⟩) (.leaf ⟨4292,-2419,-2254,7223,-3172⟩) (.leaf ⟨4278,-2367,-2152,7280,-3213⟩) (.leaf ⟨4287,-2368,-2254,7194,-3085⟩)) (.branch (.leaf ⟨4300,-2416,-2358,7131,-3034⟩) (.leaf ⟨4309,-2415,-2466,7025,-2892⟩) (.leaf ⟨4295,-2364,-2357,7095,-2951⟩) (.leaf ⟨4304,-2362,-2463,6984,-2814⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022332 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4238,-2297,-1770,7453,-3478⟩) (.leaf ⟨4247,-2305,-1863,7434,-3424⟩) (.leaf ⟨4232,-2251,-1774,7460,-3407⟩) (.leaf ⟨4241,-2258,-1866,7429,-3343⟩)) (.branch (.leaf ⟨4256,-2311,-1957,7391,-3341⟩) (.leaf ⟨4265,-2315,-2054,7330,-3240⟩) (.leaf ⟨4251,-2264,-1960,7375,-3255⟩) (.leaf ⟨4259,-2267,-2055,7308,-3156⟩)) (.branch (.leaf ⟨4227,-2206,-1778,7459,-3331⟩) (.leaf ⟨4236,-2212,-1869,7416,-3260⟩) (.leaf ⟨4222,-2161,-1781,7450,-3252⟩) (.leaf ⟨4231,-2167,-1871,7397,-3176⟩)) (.branch (.leaf ⟨4245,-2216,-1961,7355,-3171⟩) (.leaf ⟨4254,-2218,-2056,7282,-3074⟩) (.leaf ⟨4240,-2170,-1963,7330,-3089⟩) (.leaf ⟨4249,-2171,-2056,7254,-2996⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022333 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4273,-2317,-2153,7254,-3127⟩) (.leaf ⟨4282,-2316,-2254,7162,-3002⟩) (.leaf ⟨4268,-2267,-2153,7226,-3045⟩) (.leaf ⟨4277,-2266,-2253,7127,-2923⟩)) (.branch (.leaf ⟨4291,-2314,-2356,7056,-2871⟩) (.leaf ⟨4299,-2309,-2461,6941,-2741⟩) (.leaf ⟨4286,-2262,-2354,7015,-2797⟩) (.leaf ⟨4294,-2256,-2457,6896,-2673⟩)) (.branch (.leaf ⟨4263,-2218,-2153,7195,-2967⟩) (.leaf ⟨4272,-2216,-2251,7090,-2849⟩) (.leaf ⟨4258,-2170,-2152,7163,-2893⟩) (.leaf ⟨4267,-2167,-2249,7051,-2778⟩)) (.branch (.leaf ⟨4281,-2211,-2351,6973,-2728⟩) (.leaf ⟨4289,-2204,-2453,6849,-2609⟩) (.leaf ⟨4276,-2161,-2348,6929,-2663⟩) (.leaf ⟨4284,-2153,-2449,6802,-2551⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023000 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4364,-3033,229,6524,-5251⟩) (.leaf ⟨4370,-3046,184,6587,-5317⟩) (.leaf ⟨4362,-3008,197,6599,-5196⟩) (.leaf ⟨4367,-3019,146,6662,-5251⟩)) (.branch (.leaf ⟨4375,-3054,135,6651,-5363⟩) (.leaf ⟨4380,-3056,79,6715,-5383⟩) (.leaf ⟨4373,-3023,89,6726,-5280⟩) (.leaf ⟨4378,-3023,26,6789,-5284⟩)) (.branch (.leaf ⟨4359,-2980,157,6672,-5137⟩) (.leaf ⟨4365,-2987,98,6735,-5178⟩) (.leaf ⟨4356,-2948,105,6742,-5074⟩) (.leaf ⟨4362,-2952,34,6805,-5101⟩)) (.branch (.leaf ⟨4370,-2989,31,6798,-5194⟩) (.leaf ⟨4376,-2985,-44,6857,-5178⟩) (.leaf ⟨4368,-2950,-46,6865,-5099⟩) (.leaf ⟨4376,-2943,-136,6920,-5061⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023001 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4385,-3053,19,6777,-5375⟩) (.leaf ⟨4391,-3045,-47,6834,-5333⟩) (.leaf ⟨4384,-3017,-44,6847,-5255⟩) (.leaf ⟨4390,-3006,-120,6899,-5195⟩)) (.branch (.leaf ⟨4397,-3032,-118,6885,-5260⟩) (.leaf ⟨4403,-3014,-193,6926,-5158⟩) (.leaf ⟨4396,-2990,-201,6943,-5104⟩) (.leaf ⟨4402,-2969,-286,6976,-4986⟩)) (.branch (.leaf ⟨4383,-2976,-126,6911,-5129⟩) (.leaf ⟨4390,-2962,-214,6957,-5046⟩) (.leaf ⟨4383,-2932,-234,6968,-4992⟩) (.leaf ⟨4390,-2916,-337,7006,-4892⟩)) (.branch (.leaf ⟨4396,-2944,-308,6992,-4938⟩) (.leaf ⟨4402,-2920,-404,7016,-4805⟩) (.leaf ⟨4396,-2895,-445,7032,-4767⟩) (.leaf ⟨4402,-2870,-553,7046,-4620⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023002 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4353,-2912,34,6810,-5008⟩) (.leaf ⟨4360,-2913,-54,6871,-5017⟩) (.leaf ⟨4351,-2873,-68,6874,-4934⟩) (.leaf ⟨4360,-2872,-180,6932,-4924⟩)) (.branch (.leaf ⟨4368,-2908,-153,6927,-4994⟩) (.leaf ⟨4376,-2900,-262,6977,-4937⟩) (.leaf ⟨4368,-2866,-303,6983,-4883⟩) (.leaf ⟨4376,-2857,-434,7026,-4807⟩)) (.branch (.leaf ⟨4352,-2835,-219,6935,-4851⟩) (.leaf ⟨4361,-2834,-359,6988,-4823⟩) (.leaf ⟨4353,-2805,-432,6991,-4762⟩) (.leaf ⟨4362,-3025,107,7038,-4715⟩)) (.branch (.leaf ⟨4369,-2830,-507,7033,-4762⟩) (.leaf ⟨4377,-2821,-658,7068,-4667⟩) (.leaf ⟨4369,-3062,84,7076,-4638⟩) (.leaf ⟨4377,-3099,61,7102,-4526⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023003 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4383,-2887,-379,7017,-4850⟩) (.leaf ⟨4390,-2869,-499,7046,-4732⟩) (.leaf ⟨4384,-2844,-569,7058,-4698⟩) (.leaf ⟨4391,-2825,-704,7077,-4564⟩)) (.branch (.leaf ⟨4396,-2847,-620,7063,-4592⟩) (.leaf ⟨4403,-2820,-739,7066,-4429⟩) (.leaf ⟨4397,-2802,-835,7083,-4411⟩) (.leaf ⟨4403,-2773,-960,7076,-4241⟩)) (.branch (.leaf ⟨4385,-3146,57,7090,-4541⟩) (.leaf ⟨4392,-3181,36,7098,-4392⟩) (.leaf ⟨4384,-3135,39,7114,-4388⟩) (.leaf ⟨4391,-3171,18,7112,-4227⟩)) (.branch (.leaf ⟨4398,-2762,-1085,7093,-4228⟩) (.leaf ⟨4404,-2730,-1211,7075,-4051⟩) (.leaf ⟨4399,-3206,-3,7094,-4046⟩) (.leaf ⟨4405,-2694,-1480,7064,-3863⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023010 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4408,-2991,-271,6957,-5037⟩) (.leaf ⟨4414,-2963,-351,6975,-4892⟩) (.leaf ⟨4408,-2943,-374,6997,-4846⟩) (.leaf ⟨4414,-2913,-462,7006,-4690⟩)) (.branch (.leaf ⟨4419,-2930,-431,6983,-4739⟩) (.leaf ⟨4424,-2892,-510,6978,-4579⟩) (.leaf ⟨4419,-2877,-550,7003,-4529⟩) (.leaf ⟨4424,-2836,-635,6988,-4362⟩)) (.branch (.leaf ⟨4408,-2892,-502,7027,-4653⟩) (.leaf ⟨4414,-2859,-599,7025,-4487⟩) (.leaf ⟨4408,-2840,-661,7047,-4457⟩) (.leaf ⟨4414,-2804,-765,7035,-4283⟩)) (.branch (.leaf ⟨4419,-2821,-693,7012,-4318⟩) (.leaf ⟨4424,-2778,-783,6987,-4147⟩) (.leaf ⟨4419,-2764,-864,7011,-4109⟩) (.leaf ⟨4424,-2718,-956,6975,-3935⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023011 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4428,-2849,-588,6962,-4422⟩) (.leaf ⟨4432,-2801,-662,6936,-4267⟩) (.leaf ⟨4428,-2791,-717,6962,-4201⟩) (.leaf ⟨4432,-2740,-794,6927,-4043⟩)) (.branch (.leaf ⟨4436,-2748,-732,6900,-4117⟩) (.leaf ⟨4440,-2690,-797,6855,-3976⟩) (.leaf ⟨4437,-2684,-866,6880,-3887⟩) (.leaf ⟨4440,-2624,-931,6827,-3751⟩)) (.branch (.leaf ⟨4428,-2730,-868,6952,-3983⟩) (.leaf ⟨4433,-2676,-947,6905,-3818⟩) (.leaf ⟨4428,-2667,-1042,6931,-3769⟩) (.leaf ⟨4433,-2611,-1120,6875,-3604⟩)) (.branch (.leaf ⟨4437,-2618,-1018,6850,-3667⟩) (.leaf ⟨4440,-2554,-1083,6789,-3531⟩) (.leaf ⟨4437,-2550,-1189,6811,-3453⟩) (.leaf ⟨4440,-2483,-1251,6742,-3318⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023012 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4409,-2787,-853,7055,-4257⟩) (.leaf ⟨4414,-2750,-961,7033,-4081⟩) (.leaf ⟨4409,-2738,-1077,7054,-4062⟩) (.leaf ⟨4415,-2697,-1186,7020,-3877⟩)) (.branch (.leaf ⟨4419,-2707,-1062,6999,-3903⟩) (.leaf ⟨4424,-2658,-1154,6954,-3727⟩) (.leaf ⟨4420,-2651,-1285,6976,-3697⟩) (.leaf ⟨4424,-2600,-1373,6922,-3525⟩)) (.branch (.leaf ⟨4410,-2693,-1327,7042,-3866⟩) (.leaf ⟨4415,-2649,-1431,6999,-3683⟩) (.leaf ⟨4410,-2653,-1589,7022,-3679⟩) (.leaf ⟨4416,-2605,-1687,6967,-3491⟩)) (.branch (.leaf ⟨4420,-2599,-1525,6945,-3502⟩) (.leaf ⟨4425,-2544,-1607,6880,-3326⟩) (.leaf ⟨4420,-2551,-1772,6905,-3314⟩) (.leaf ⟨4425,-2491,-1847,6832,-3140⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023013 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4429,-2604,-1238,6898,-3555⟩) (.leaf ⟨4433,-2545,-1312,6834,-3396⟩) (.leaf ⟨4429,-2542,-1452,6857,-3354⟩) (.leaf ⟨4433,-2479,-1521,6785,-3196⟩)) (.branch (.leaf ⟨4437,-2480,-1378,6763,-3246⟩) (.leaf ⟨4440,-2410,-1434,6685,-3112⟩) (.leaf ⟨4437,-2411,-1580,6705,-3048⟩) (.leaf ⟨4440,-2338,-1630,6620,-2915⟩)) (.branch (.leaf ⟨4429,-2482,-1679,6808,-3161⟩) (.leaf ⟨4433,-2416,-1741,6728,-3004⟩) (.leaf ⟨4429,-2426,-1911,6752,-2977⟩) (.leaf ⟨4433,-2354,-1965,6663,-2823⟩)) (.branch (.leaf ⟨4436,-2343,-1792,6642,-2863⟩) (.leaf ⟨4440,-2266,-1834,6547,-2727⟩) (.leaf ⟨4436,-2277,-2008,6570,-2683⟩) (.leaf ⟨4440,-2195,-2042,6468,-2550⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023020 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4353,-2975,112,7042,-4668⟩) (.leaf ⟨4361,-3013,89,7083,-4606⟩) (.leaf ⟨4351,-2963,93,7088,-4573⟩) (.leaf ⟨4359,-3001,70,7121,-4494⟩)) (.branch (.leaf ⟨4368,-3051,66,7112,-4512⟩) (.leaf ⟨4376,-3088,43,7128,-4384⟩) (.leaf ⟨4367,-3039,47,7141,-4381⟩) (.leaf ⟨4375,-3076,24,7146,-4239⟩)) (.branch (.leaf ⟨4350,-2951,74,7128,-4471⟩) (.leaf ⟨4358,-2990,51,7152,-4375⟩) (.leaf ⟨4349,-2939,55,7162,-4364⟩) (.leaf ⟨4357,-2978,31,7176,-4252⟩)) (.branch (.leaf ⟨4367,-3028,28,7161,-4244⟩) (.leaf ⟨4375,-3066,6,7155,-4089⟩) (.leaf ⟨4366,-3017,9,7174,-4107⟩) (.leaf ⟨4375,-3055,-13,7155,-3938⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023021 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4383,-3124,21,7130,-4233⟩) (.leaf ⟨4391,-3160,0,7115,-4058⟩) (.leaf ⟨4383,-3113,3,7135,-4073⟩) (.leaf ⟨4391,-3150,-18,7109,-3891⟩)) (.branch (.leaf ⟨4399,-3196,-20,7085,-3870⟩) (.leaf ⟨4406,-2664,-1751,7043,-3679⟩) (.leaf ⟨4399,-3186,-38,7068,-3698⟩) (.leaf ⟨4406,-2639,-2008,7016,-3505⟩)) (.branch (.leaf ⟨4383,-3103,-16,7132,-3914⟩) (.leaf ⟨4392,-3140,-36,7093,-3722⟩) (.leaf ⟨4383,-3092,-34,7121,-3757⟩) (.leaf ⟨4392,-3130,-55,7070,-3562⟩)) (.branch (.leaf ⟨4400,-3176,-56,7041,-3527⟩) (.leaf ⟨4406,-2616,-2242,6980,-3338⟩) (.leaf ⟨4400,-2648,-2358,7008,-3367⟩) (.leaf ⟨4405,-2595,-2444,6939,-3182⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023022 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4348,-2928,35,7188,-4252⟩) (.leaf ⟨4357,-2967,12,7191,-4122⟩) (.leaf ⟨4347,-2916,15,7208,-4136⟩) (.leaf ⟨4356,-2956,-7,7199,-3994⟩)) (.branch (.leaf ⟨4366,-3006,-10,7177,-3966⟩) (.leaf ⟨4375,-3044,-32,7146,-3789⟩) (.leaf ⟨4366,-2995,-30,7172,-3825⟩) (.leaf ⟨4375,-3033,-51,7130,-3643⟩)) (.branch (.leaf ⟨4346,-2905,-4,7221,-4017⟩) (.leaf ⟨4356,-2944,-27,7199,-3861⟩) (.leaf ⟨4347,-2893,-24,7223,-3891⟩) (.leaf ⟨4357,-2933,-47,7189,-3727⟩)) (.branch (.leaf ⟨4366,-2984,-49,7160,-3686⟩) (.leaf ⟨4376,-3023,-71,7104,-3497⟩) (.leaf ⟨4367,-2973,-69,7138,-3546⟩) (.leaf ⟨4376,-3012,-90,7073,-3359⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023023 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4384,-3082,-53,7099,-3600⟩) (.leaf ⟨4393,-3120,-73,7038,-3404⟩) (.leaf ⟨4385,-3072,-72,7070,-3448⟩) (.leaf ⟨4393,-2666,-2590,7001,-3256⟩)) (.branch (.leaf ⟨4400,-2631,-2533,6968,-3213⟩) (.leaf ⟨4404,-2573,-2613,6892,-3035⟩) (.leaf ⟨4398,-2611,-2674,6925,-3074⟩) (.leaf ⟨4403,-2549,-2752,6839,-2895⟩)) (.branch (.leaf ⟨4385,-3061,-91,7036,-3306⟩) (.leaf ⟨4391,-2646,-2705,6960,-3122⟩) (.leaf ⟨4384,-2677,-2707,6997,-3172⟩) (.leaf ⟨4389,-2623,-2794,6915,-2994⟩)) (.branch (.leaf ⟨4396,-2588,-2787,6876,-2943⟩) (.leaf ⟨4401,-2523,-2864,6783,-2768⟩) (.leaf ⟨4394,-2562,-2877,6823,-2819⟩) (.leaf ⟨4399,-2493,-2954,6723,-2649⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023030 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4411,-2618,-1851,6991,-3494⟩) (.leaf ⟨4416,-2566,-1940,6929,-3310⟩) (.leaf ⟨4411,-2588,-2099,6954,-3320⟩) (.leaf ⟨4416,-2531,-2179,6882,-3138⟩)) (.branch (.leaf ⟨4420,-2507,-2017,6858,-3135⟩) (.leaf ⟨4425,-2443,-2083,6776,-2963⟩) (.leaf ⟨4420,-2467,-2249,6803,-2965⟩) (.leaf ⟨4424,-2397,-2308,6715,-2800⟩)) (.branch (.leaf ⟨4411,-2561,-2324,6909,-3154⟩) (.leaf ⟨4415,-2499,-2397,6831,-2978⟩) (.leaf ⟨4410,-2535,-2520,6860,-3001⟩) (.leaf ⟨4415,-2467,-2588,6771,-2825⟩)) (.branch (.leaf ⟨4420,-2430,-2460,6742,-2805⟩) (.leaf ⟨4424,-2354,-2513,6646,-2643⟩) (.leaf ⟨4419,-2393,-2647,6677,-2658⟩) (.leaf ⟨4423,-2313,-2697,6574,-2499⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023031 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4429,-2372,-2139,6688,-2802⟩) (.leaf ⟨4432,-2296,-2185,6594,-2655⟩) (.leaf ⟨4428,-2321,-2357,6619,-2642⟩) (.leaf ⟨4432,-2240,-2396,6516,-2494⟩)) (.branch (.leaf ⟨4436,-2214,-2221,6491,-2514⟩) (.leaf ⟨4439,-2127,-2248,6384,-2387⟩) (.leaf ⟨4435,-2153,-2426,6409,-2359⟩) (.leaf ⟨4439,-2060,-2447,6293,-2231⟩)) (.branch (.leaf ⟨4428,-2273,-2558,6543,-2488⟩) (.leaf ⟨4431,-2186,-2592,6435,-2347⟩) (.leaf ⟨4427,-2227,-2738,6464,-2348⟩) (.leaf ⟨4430,-2134,-2770,6350,-2210⟩)) (.branch (.leaf ⟨4435,-2094,-2618,6319,-2211⟩) (.leaf ⟨4438,-1996,-2634,6198,-2089⟩) (.leaf ⟨4434,-2036,-2793,6227,-2077⟩) (.leaf ⟨4437,-1933,-2806,6100,-1957⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023032 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4409,-2508,-2686,6805,-2856⟩) (.leaf ⟨4414,-2436,-2751,6709,-2684⟩) (.leaf ⟨4408,-2480,-2823,6744,-2721⟩) (.leaf ⟨4412,-2404,-2887,6643,-2556⟩)) (.branch (.leaf ⟨4418,-2358,-2807,6607,-2521⟩) (.leaf ⟨4422,-2272,-2856,6497,-2366⟩) (.leaf ⟨4416,-2321,-2943,6534,-2397⟩) (.leaf ⟨4420,-2231,-2992,6418,-2245⟩)) (.branch (.leaf ⟨4406,-2450,-2935,6681,-2598⟩) (.leaf ⟨4410,-2370,-2999,6573,-2437⟩) (.leaf ⟨4404,-2417,-3025,6614,-2483⟩) (.leaf ⟨4408,-2333,-3091,6500,-2326⟩)) (.branch (.leaf ⟨4415,-2283,-3057,6456,-2279⟩) (.leaf ⟨4419,-2189,-3107,6333,-2131⟩) (.leaf ⟨4413,-2243,-3151,6376,-2172⟩) (.leaf ⟨4417,-2145,-3203,6247,-2028⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023033 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1728,1792⟩⟩ :=
  covered_branch box0230330 box0230331 box0230332 box0230333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023100 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4444,-2627,-856,6801,-3845⟩) (.leaf ⟨4447,-2559,-909,6742,-3732⟩) (.leaf ⟨4444,-2558,-990,6765,-3620⟩) (.leaf ⟨4447,-2487,-1041,6697,-3508⟩)) (.branch (.leaf ⟨4450,-2486,-955,6675,-3632⟩) (.leaf ⟨4453,-2407,-993,6603,-3548⟩) (.leaf ⟨4450,-2411,-1085,6623,-3409⟩) (.leaf ⟨4453,-2330,-1121,6543,-3326⟩)) (.branch (.leaf ⟨4444,-2486,-1139,6719,-3401⟩) (.leaf ⟨4447,-2412,-1187,6643,-3290⟩) (.leaf ⟨4444,-2411,-1303,6663,-3189⟩) (.leaf ⟨4447,-2334,-1347,6580,-3079⟩)) (.branch (.leaf ⟨4450,-2333,-1228,6562,-3192⟩) (.leaf ⟨4453,-2249,-1260,6474,-3110⟩) (.leaf ⟨4450,-2253,-1382,6491,-2983⟩) (.leaf ⟨4452,-2166,-1409,6399,-2906⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023101 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4455,-2324,-1025,6527,-3485⟩) (.leaf ⟨4457,-2236,-1048,6447,-3438⟩) (.leaf ⟨4455,-2244,-1149,6461,-3264⟩) (.leaf ⟨4457,-2153,-1169,6374,-3218⟩)) (.branch (.leaf ⟨4459,-2142,-1064,6363,-3409⟩) (.leaf ⟨4461,-2044,-1072,6275,-3397⟩) (.leaf ⟨4459,-2057,-1180,6283,-3190⟩) (.leaf ⟨4461,-1955,-1183,6188,-3179⟩)) (.branch (.leaf ⟨4455,-2160,-1283,6385,-3049⟩) (.leaf ⟨4457,-2066,-1298,6291,-3004⟩) (.leaf ⟨4455,-2074,-1427,6300,-2841⟩) (.leaf ⟨4457,-1977,-1436,6199,-2797⟩)) (.branch (.leaf ⟨4459,-1967,-1305,6193,-2976⟩) (.leaf ⟨4461,-1864,-1302,6092,-2966⟩) (.leaf ⟨4459,-1875,-1437,6095,-2770⟩) (.leaf ⟨4461,-1769,-1428,5988,-2760⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023102 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4444,-2336,-1481,6599,-2985⟩) (.leaf ⟨4447,-2255,-1519,6508,-2876⟩) (.leaf ⟨4443,-2259,-1670,6528,-2794⟩) (.leaf ⟨4446,-2176,-1701,6430,-2687⟩)) (.branch (.leaf ⟨4450,-2170,-1548,6412,-2781⟩) (.leaf ⟨4452,-2080,-1568,6313,-2706⟩) (.leaf ⟨4449,-2087,-1723,6327,-2593⟩) (.leaf ⟨4452,-1994,-1735,6219,-2514⟩)) (.branch (.leaf ⟨4443,-2183,-1867,6448,-2609⟩) (.leaf ⟨4446,-2096,-1890,6343,-2502⟩) (.leaf ⟨4443,-2108,-2066,6362,-2433⟩) (.leaf ⟨4446,-2016,-2082,6250,-2328⟩)) (.branch (.leaf ⟨4449,-2003,-1904,6233,-2410⟩) (.leaf ⟨4451,-1906,-1908,6121,-2336⟩) (.leaf ⟨4448,-1919,-2088,6135,-2241⟩) (.leaf ⟨4451,-1818,-2085,6014,-2164⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023103 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4455,-1985,-1580,6207,-2641⟩) (.leaf ⟨4457,-1886,-1582,6099,-2597⟩) (.leaf ⟨4454,-1895,-1739,6109,-2454⟩) (.leaf ⟨4456,-1792,-1734,5995,-2411⟩)) (.branch (.leaf ⟨4459,-1781,-1576,5989,-2570⟩) (.leaf ⟨4460,-1671,-1560,5878,-2566⟩) (.leaf ⟨4458,-1684,-1720,5878,-2384⟩) (.leaf ⟨4460,-1572,-1698,5758,-2375⟩)) (.branch (.leaf ⟨4454,-1804,-1904,6001,-2273⟩) (.leaf ⟨4456,-1697,-1892,5881,-2229⟩) (.leaf ⟨4453,-1712,-2073,5891,-2105⟩) (.leaf ⟨4455,-1602,-2052,5764,-2062⟩)) (.branch (.leaf ⟨4458,-1586,-1870,5757,-2203⟩) (.leaf ⟨4459,-1470,-1839,5634,-2198⟩) (.leaf ⟨4457,-1487,-2022,5633,-2036⟩) (.branch (.leaf ⟨4447,-1423,-1957,5605,-2123⟩) (.leaf ⟨4448,-1363,-1936,5539,-2123⟩) (.leaf ⟨4446,-1372,-2031,5541,-2043⟩) (.leaf ⟨4447,-1311,-2008,5474,-2043⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023110 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4463,-1941,-1071,6184,-3403⟩) (.leaf ⟨4464,-1832,-1061,6093,-3434⟩) (.leaf ⟨4463,-1849,-1178,6091,-3187⟩) (.leaf ⟨4464,-1738,-1163,5994,-3218⟩)) (.branch (.leaf ⟨4464,0,0,6004,-3488⟩) (.leaf ⟨4464,0,0,5914,-3561⟩) (.leaf ⟨4464,0,0,5899,-3274⟩) (.leaf ⟨4464,0,0,5803,-3348⟩)) (.branch (.leaf ⟨4463,-1755,-1291,5989,-2975⟩) (.leaf ⟨4464,-1641,-1271,5886,-3007⟩) (.leaf ⟨4462,-1657,-1411,5881,-2774⟩) (.leaf ⟨4464,-1541,-1384,5769,-2801⟩)) (.branch (.leaf ⟨4464,0,0,5785,-3063⟩) (.leaf ⟨4464,0,0,5683,-3139⟩) (.leaf ⟨4464,0,0,5662,-2858⟩) (.leaf ⟨4464,0,0,5554,-2934⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023111 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,5822,-3652⟩) (.leaf ⟨4464,0,0,5730,-3761⟩) (.leaf ⟨4464,0,0,5706,-3441⟩) (.leaf ⟨4464,0,0,5608,-3552⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,5580,-3233⟩) (.leaf ⟨4464,0,0,5477,-3346⟩) (.leaf ⟨4464,0,0,5445,-3029⟩) (.leaf ⟨4464,0,0,5336,-3143⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023112 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4462,-1557,-1536,5762,-2575⟩) (.leaf ⟨4463,-1438,-1502,5646,-2608⟩) (.leaf ⟨4462,-1454,-1666,5635,-2384⟩) (.leaf ⟨4463,-1332,-1625,5513,-2416⟩)) (.branch (.leaf ⟨4464,-1313,-1459,5530,-2659⟩) (.leaf ⟨4464,0,0,5416,-2735⟩) (.leaf ⟨4464,-1205,-1574,5391,-2467⟩) (.leaf ⟨4464,0,0,5270,-2543⟩)) (.branch (.leaf ⟨4461,-1350,-1799,5505,-2206⟩) (.leaf ⟨4462,-1225,-1750,5377,-2238⟩) (.branch (.leaf ⟨4449,-1301,-1914,5473,-2127⟩) (.leaf ⟨4450,-1239,-1888,5406,-2136⟩) (.leaf ⟨4449,-1248,-1983,5402,-2042⟩) (.leaf ⟨4450,-1185,-1956,5334,-2051⟩)) (.branch (.leaf ⟨4451,-1175,-1861,5339,-2149⟩) (.leaf ⟨4453,-1110,-1831,5267,-2162⟩) (.leaf ⟨4451,-1120,-1926,5265,-2064⟩) (.leaf ⟨4452,-1055,-1894,5196,-2082⟩))) (.branch (.leaf ⟨4463,-1095,-1692,5248,-2289⟩) (.leaf ⟨4464,-961,-1624,5118,-2359⟩) (.branch (.leaf ⟨4454,-1044,-1799,5199,-2185⟩) (.leaf ⟨4455,-977,-1764,0,0⟩) (.leaf ⟨4453,-988,-1860,0,0⟩) (.leaf ⟨4454,-920,-1823,0,0⟩)) (.branch (.leaf ⟨4455,-909,-1727,0,0⟩) (.leaf ⟨4456,-840,-1687,0,0⟩) (.leaf ⟨4455,-851,-1784,0,0⟩) (.leaf ⟨4456,-781,-1743,0,0⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023113 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,5301,-2831⟩) (.leaf ⟨4464,0,0,5187,-2945⟩) (.leaf ⟨4464,0,0,5150,-2639⟩) (.leaf ⟨4464,0,0,5029,-2753⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,4991,-2454⟩) (.leaf ⟨4464,0,0,4865,-2568⟩) (.leaf ⟨4464,-704,-1649,4826,-2277⟩) (.leaf ⟨4464,-558,-1553,4693,-2391⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,-407,-1447,0,0⟩) (.leaf ⟨4464,-252,-1329,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4442,-2035,-2265,6271,-2272⟩) (.leaf ⟨4445,-1938,-2273,6153,-2169⟩) (.leaf ⟨4442,-1963,-2458,6173,-2118⟩) (.leaf ⟨4444,-1861,-2459,6051,-2020⟩)) (.branch (.leaf ⟨4448,-1837,-2272,6029,-2079⟩) (.leaf ⟨4450,-1731,-2261,5904,-2006⟩) (.leaf ⟨4447,-1755,-2452,5921,-1931⟩) (.branch (.leaf ⟨4431,-1693,-2396,5902,-1985⟩) (.leaf ⟨4433,-1637,-2386,5834,-1949⟩) (.leaf ⟨4431,-1651,-2483,5843,-1910⟩) (.leaf ⟨4433,-1594,-2471,5773,-1874⟩))) (.branch (.leaf ⟨4441,-1893,-2640,6072,-1978⟩) (.leaf ⟨4443,-1786,-2637,5944,-1881⟩) (.branch (.leaf ⟨4416,-1869,-2769,6090,-1990⟩) (.leaf ⟨4418,-1814,-2769,6023,-1937⟩) (.leaf ⟨4415,-1836,-2850,6039,-1927⟩) (.leaf ⟨4417,-1780,-2850,5970,-1874⟩)) (.branch (.leaf ⟨4420,-1759,-2766,5954,-1886⟩) (.leaf ⟨4422,-1702,-2761,5885,-1838⟩) (.leaf ⟨4419,-1723,-2846,5900,-1824⟩) (.leaf ⟨4421,-1665,-2841,5829,-1776⟩))) (.branch (.branch (.leaf ⟨4426,-1722,-2586,5925,-1924⟩) (.leaf ⟨4428,-1666,-2578,5856,-1881⟩) (.leaf ⟨4425,-1683,-2671,5870,-1857⟩) (.leaf ⟨4427,-1625,-2662,5799,-1815⟩)) (.branch (.leaf ⟨4430,-1608,-2567,5786,-1842⟩) (.leaf ⟨4432,-1550,-2555,5714,-1806⟩) (.leaf ⟨4429,-1566,-2650,5728,-1776⟩) (.leaf ⟨4431,-1507,-2636,5655,-1741⟩)) (.branch (.leaf ⟨4424,-1644,-2753,5814,-1793⟩) (.leaf ⟨4426,-1585,-2743,5742,-1751⟩) (.leaf ⟨4423,-1605,-2833,5757,-1732⟩) (.leaf ⟨4425,-1545,-2822,5683,-1690⟩)) (.branch (.leaf ⟨4428,-1525,-2731,5668,-1713⟩) (.leaf ⟨4430,-1464,-2716,5594,-1678⟩) (.leaf ⟨4427,-1483,-2808,5608,-1652⟩) (.leaf ⟨4429,-1421,-2793,5532,-1617⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1664,1728⟩⟩ :=
  covered_branch box0231210 box0231211 box0231212 box0231213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1728,1792⟩⟩ :=
  covered_branch box0231220 box0231221 box0231222 box0231223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1728,1792⟩⟩ :=
  covered_branch box0231230 box0231231 box0231232 box0231233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023130 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1664,1728⟩⟩ :=
  covered_branch box0231300 box0231301 box0231302 box0231303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023131 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4456,-651,-1752,0,0⟩) (.leaf ⟨4457,-578,-1703,0,0⟩) (.leaf ⟨4456,-591,-1805,0,0⟩) (.leaf ⟨4456,-517,-1754,0,0⟩)) (.leaf ⟨4463,-436,-1649,4520,-2227⟩) (.branch (.leaf ⟨4455,-530,-1859,0,0⟩) (.leaf ⟨4456,-456,-1806,0,0⟩) (.leaf ⟨4455,-470,-1912,0,0⟩) (.leaf ⟨4455,-395,-1857,0,0⟩)) (.branch (.leaf ⟨4457,-381,-1750,0,0⟩) (.leaf ⟨4457,-304,-1692,0,0⟩) (.leaf ⟨4456,-319,-1799,0,0⟩) (.leaf ⟨4457,-242,-1739,0,0⟩))) (.branch (.leaf ⟨4464,-282,-1534,0,0⟩) (.leaf ⟨4463,-125,-1408,0,0⟩) (.leaf ⟨4462,-156,-1621,0,0⟩) (.leaf ⟨4462,3,-1486,0,0⟩)) (.branch (.branch (.leaf ⟨4454,-409,-1966,0,0⟩) (.leaf ⟨4455,-333,-1908,0,0⟩) (.leaf ⟨4453,-347,-2019,0,0⟩) (.leaf ⟨4454,-271,-1959,0,0⟩)) (.branch (.leaf ⟨4455,-256,-1848,0,0⟩) (.leaf ⟨4456,-179,-1786,0,0⟩) (.leaf ⟨4455,-194,-1897,0,0⟩) (.leaf ⟨4455,-115,-1833,0,0⟩)) (.branch (.leaf ⟨4453,-286,-2071,0,0⟩) (.leaf ⟨4453,-209,-2010,0,0⟩) (.leaf ⟨4452,-224,-2124,0,0⟩) (.leaf ⟨4453,-146,-2060,0,0⟩)) (.branch (.leaf ⟨4454,-131,-1946,0,0⟩) (.leaf ⟨4455,-52,-1879,0,0⟩) (.leaf ⟨4453,-67,-1994,0,0⟩) (.leaf ⟨4454,12,-1925,0,0⟩))) (.branch (.leaf ⟨4461,-28,-1709,0,0⟩) (.leaf ⟨4463,133,-1564,0,0⟩) (.leaf ⟨4461,101,-1795,0,0⟩) (.leaf ⟨4463,265,-1642,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023132 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1728,1792⟩⟩ :=
  covered_branch box0231320 box0231321 box0231322 box0231323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023133 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4451,-162,-2175,0,0⟩) (.leaf ⟨4452,-83,-2110,0,0⟩) (.leaf ⟨4450,-99,-2226,0,0⟩) (.leaf ⟨4451,-20,-2159,0,0⟩)) (.branch (.leaf ⟨4453,-3,-2042,0,0⟩) (.leaf ⟨4454,77,-1971,0,0⟩) (.leaf ⟨4452,60,-2089,0,0⟩) (.leaf ⟨4453,142,-2016,0,0⟩)) (.branch (.leaf ⟨4450,-37,-2276,0,0⟩) (.leaf ⟨4451,44,-2207,0,0⟩) (.leaf ⟨4449,26,-2326,0,0⟩) (.leaf ⟨4450,107,-2255,0,0⟩)) (.branch (.leaf ⟨4452,125,-2135,0,0⟩) (.leaf ⟨4453,207,-2060,0,0⟩) (.leaf ⟨4452,189,-2181,0,0⟩) (.leaf ⟨4453,272,-2104,0,0⟩))) (.branch (.leaf ⟨4461,232,-1880,0,0⟩) (.leaf ⟨4463,398,-1718,0,0⟩) (.leaf ⟨4461,364,-1962,0,0⟩) (.leaf ⟨4463,532,-1792,0,0⟩)) (.branch (.branch (.leaf ⟨4449,89,-2374,0,0⟩) (.leaf ⟨4450,171,-2301,0,0⟩) (.leaf ⟨4448,152,-2421,0,0⟩) (.leaf ⟨4449,235,-2347,0,0⟩)) (.branch (.leaf ⟨4451,254,-2226,0,0⟩) (.leaf ⟨4452,337,-2147,0,0⟩) (.leaf ⟨4451,319,-2270,0,0⟩) (.leaf ⟨4452,403,-2189,0,0⟩)) (.branch (.leaf ⟨4447,216,-2468,0,0⟩) (.leaf ⟨4449,300,-2392,0,0⟩) (.leaf ⟨4447,279,-2512,0,0⟩) (.leaf ⟨4448,364,-2435,0,0⟩)) (.branch (.leaf ⟨4450,384,-2313,0,0⟩) (.leaf ⟨4451,469,-2230,0,0⟩) (.leaf ⟨4449,450,-2354,0,0⟩) (.leaf ⟨4451,535,-2270,0,0⟩))) (.branch (.leaf ⟨4461,497,-2042,0,0⟩) (.leaf ⟨4462,668,-1863,0,0⟩) (.leaf ⟨4461,631,-2119,0,0⟩) (.leaf ⟨4462,804,-1932,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023200 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4347,-2882,-45,7219,-3767⟩) (.leaf ⟨4357,-2922,-67,7173,-3596⟩) (.leaf ⟨4347,-2871,-65,7208,-3643⟩) (.leaf ⟨4358,-2911,-87,7149,-3466⟩)) (.branch (.leaf ⟨4367,-2962,-89,7111,-3414⟩) (.leaf ⟨4375,-2700,-2686,7038,-3230⟩) (.leaf ⟨4367,-2716,-2645,7078,-3286⟩) (.leaf ⟨4373,-2673,-2740,6999,-3110⟩)) (.branch (.leaf ⟨4347,-2859,-85,7189,-3521⟩) (.leaf ⟨4358,-2900,-107,7120,-3343⟩) (.leaf ⟨4347,-2717,-2516,7165,-3402⟩) (.leaf ⟨4354,-2689,-2617,7091,-3234⟩)) (.branch (.leaf ⟨4364,-2686,-2686,7044,-3171⟩) (.leaf ⟨4370,-2642,-2781,6957,-2999⟩) (.leaf ⟨4360,-2653,-2716,7007,-3064⟩) (.leaf ⟨4366,-2608,-2812,6913,-2896⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023201 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,-2652,-2777,6956,-3052⟩) (.leaf ⟨4387,-2596,-2864,6865,-2875⟩) (.leaf ⟨4379,-2623,-2831,6909,-2935⟩) (.leaf ⟨4384,-2564,-2919,6812,-2765⟩)) (.branch (.leaf ⟨4392,-2532,-2947,6766,-2704⟩) (.leaf ⟨4397,-2460,-3025,6659,-2538⟩) (.leaf ⟨4389,-2498,-3003,6707,-2599⟩) (.leaf ⟨4394,-2424,-3083,6593,-2437⟩)) (.branch (.leaf ⟨4376,-2590,-2873,6860,-2828⟩) (.leaf ⟨4381,-2530,-2962,6756,-2663⟩) (.leaf ⟨4372,-2554,-2905,6809,-2730⟩) (.leaf ⟨4378,-2492,-2995,6697,-2567⟩)) (.branch (.leaf ⟨4387,-2461,-3047,6642,-2499⟩) (.leaf ⟨4392,-2385,-3128,6522,-2342⟩) (.leaf ⟨4383,-2421,-3082,6579,-2410⟩) (.leaf ⟨4389,-2343,-3164,6451,-2256⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023202 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4344,-2679,-2537,7138,-3293⟩) (.leaf ⟨4350,-2652,-2639,7057,-3129⟩) (.leaf ⟨4339,-2638,-2551,7110,-3192⟩) (.leaf ⟨4346,-2612,-2654,7020,-3029⟩)) (.branch (.leaf ⟨4357,-2616,-2738,6964,-2961⟩) (.leaf ⟨4363,-2570,-2835,6863,-2797⟩) (.leaf ⟨4353,-2575,-2755,6920,-2866⟩) (.leaf ⟨4359,-2529,-2853,6812,-2707⟩)) (.branch (.leaf ⟨4335,-2594,-2561,7076,-3093⟩) (.leaf ⟨4342,-2568,-2664,6979,-2934⟩) (.leaf ⟨4331,-2547,-2566,7039,-2999⟩) (.leaf ⟨4338,-2522,-2671,6935,-2845⟩)) (.branch (.leaf ⟨4349,-2533,-2766,6873,-2776⟩) (.leaf ⟨4356,-2486,-2865,6757,-2621⟩) (.leaf ⟨4345,-2487,-2773,6822,-2693⟩) (.leaf ⟨4352,-2441,-2873,6701,-2543⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023203 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4369,-2515,-2930,6753,-2636⟩) (.leaf ⟨4375,-2451,-3021,6635,-2478⟩) (.leaf ⟨4365,-2474,-2948,6697,-2551⟩) (.leaf ⟨4371,-2409,-3040,6573,-2398⟩)) (.branch (.leaf ⟨4380,-2379,-3108,6511,-2326⟩) (.leaf ⟨4385,-2299,-3193,6379,-2178⟩) (.leaf ⟨4377,-2335,-3129,6440,-2249⟩) (.leaf ⟨4382,-2252,-3214,2995,326⟩)) (.branch (.leaf ⟨4362,-2430,-2961,6635,-2470⟩) (.leaf ⟨4368,-2363,-3054,6505,-2322⟩) (.leaf ⟨4358,-2384,-2970,6574,-2397⟩) (.leaf ⟨4364,-2316,-3064,6438,-2254⟩)) (.branch (.leaf ⟨4373,-2288,-3144,6369,-2179⟩) (.leaf ⟨4379,-2203,-3231,2941,250⟩) (.leaf ⟨4370,-2239,-3155,3036,71⟩) (.leaf ⟨4375,-2153,-3243,2889,175⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023210 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4402,-2381,-3099,6543,-2377⟩) (.leaf ⟨4406,-2294,-3166,6423,-2224⟩) (.leaf ⟨4399,-2342,-3158,6472,-2280⟩) (.leaf ⟨4404,-2253,-3227,6343,-2129⟩)) (.branch (.leaf ⟨4410,-2200,-3228,6295,-2076⟩) (.branch (.leaf ⟨4379,-2137,-3251,6299,-2085⟩) (.leaf ⟨4382,-2085,-3277,6230,-2013⟩) (.leaf ⟨4377,-2114,-3287,6258,-2039⟩) (.leaf ⟨4380,-2061,-3313,6187,-1968⟩)) (.branch (.leaf ⟨4370,-2192,-3261,6352,-2137⟩) (.leaf ⟨4373,-2142,-3292,6284,-2064⟩) (.leaf ⟨4368,-2169,-3290,6312,-2092⟩) (.leaf ⟨4371,-2119,-3321,6242,-2020⟩)) (.branch (.leaf ⟨4376,-2090,-3320,6213,-1992⟩) (.leaf ⟨4379,-2037,-3347,6141,-1922⟩) (.leaf ⟨4374,-2066,-3350,6170,-1950⟩) (.leaf ⟨4377,-2012,-3377,6097,-1881⟩))) (.branch (.leaf ⟨4396,-2300,-3205,6397,-2192⟩) (.leaf ⟨4401,-2208,-3277,2845,796⟩) (.leaf ⟨4394,-2256,-3243,6317,-2108⟩) (.leaf ⟨4398,-2162,-3317,2787,711⟩)) (.branch (.branch (.leaf ⟨4367,-2146,-3315,6269,-2047⟩) (.leaf ⟨4370,-2095,-3347,6198,-1976⟩) (.leaf ⟨4365,-2122,-3338,6228,-2007⟩) (.leaf ⟨4368,-2070,-3370,6155,-1937⟩)) (.branch (.leaf ⟨4373,-2042,-3376,6124,-1907⟩) (.leaf ⟨4375,-1986,-3404,6052,-1841⟩) (.leaf ⟨4371,-2016,-3401,6080,-1868⟩) (.leaf ⟨4374,-1960,-3429,6004,-1801⟩)) (.branch (.leaf ⟨4363,-2098,-3359,6186,-1968⟩) (.leaf ⟨4366,-2045,-3392,6112,-1899⟩) (.leaf ⟨4362,-2073,-3378,6141,-1928⟩) (.leaf ⟨4365,-2020,-3411,6065,-1860⟩)) (.branch (.leaf ⟨4369,-1991,-3423,6035,-1831⟩) (.leaf ⟨4372,-1934,-3452,5957,-1765⟩) (.leaf ⟨4367,-1964,-3442,5990,-1795⟩) (.leaf ⟨4370,-1907,-3472,5910,-1730⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023211 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1792,1856⟩⟩ :=
  covered_branch box0232110 box0232111 box0232112 box0232113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023212 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4390,-2210,-3273,2895,515⟩) (.leaf ⟨4395,-2113,-3349,2730,626⟩) (.leaf ⟨4387,-2161,-3296,2840,435⟩) (.leaf ⟨4392,-2062,-3374,2676,542⟩)) (.branch (.branch (.leaf ⟨4360,-2048,-3394,6098,-1893⟩) (.leaf ⟨4363,-1994,-3428,6020,-1825⟩) (.leaf ⟨4358,-2022,-3409,6054,-1858⟩) (.leaf ⟨4361,-1967,-3443,5975,-1792⟩)) (.branch (.leaf ⟨4366,-1938,-3460,5941,-1759⟩) (.leaf ⟨4369,-1879,-3491,5860,-1695⟩) (.leaf ⟨4364,-1910,-3476,5894,-1727⟩) (.leaf ⟨4367,-1851,-3507,5811,-1663⟩)) (.branch (.leaf ⟨4356,-1995,-3422,6010,-1826⟩) (.leaf ⟨4359,-1940,-3457,5929,-1760⟩) (.leaf ⟨4354,-1968,-3434,5965,-1794⟩) (.leaf ⟨4357,-1912,-3469,5882,-1730⟩)) (.branch (.leaf ⟨4362,-1882,-3490,5847,-1696⟩) (.leaf ⟨4365,-1823,-3522,5762,-1633⟩) (.leaf ⟨4360,-1854,-3503,5798,-1666⟩) (.leaf ⟨4363,-1793,-3535,5712,-1604⟩))) (.branch (.leaf ⟨4384,-2110,-3314,2787,355⟩) (.leaf ⟨4388,-2008,-3393,2624,459⟩) (.leaf ⟨4380,-2057,-3327,2735,276⟩) (.leaf ⟨4385,-1953,-3407,2574,376⟩)) (.branch (.branch (.leaf ⟨4352,-1940,-3444,5919,-1764⟩) (.leaf ⟨4355,-1884,-3480,5835,-1701⟩) (.leaf ⟨4350,-1912,-3453,5873,-1736⟩) (.leaf ⟨4353,-1855,-3489,5787,-1673⟩)) (.branch (.leaf ⟨4358,-1825,-3514,5749,-1638⟩) (.leaf ⟨4361,-1763,-3547,5662,-1577⟩) (.leaf ⟨4357,-1795,-3524,5697,-1609⟩) (.leaf ⟨4360,-1733,-3557,5608,-1549⟩)) (.leaf ⟨4389,-1840,-3483,2405,473⟩) (.branch (.leaf ⟨4355,-1765,-3532,5646,-1584⟩) (.leaf ⟨4358,-1702,-3566,5555,-1524⟩) (.leaf ⟨4353,-1734,-3540,5595,-1559⟩) (.leaf ⟨4356,-1670,-3574,5503,-1500⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023213 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1856,1920⟩⟩ :=
  covered_branch box0232130 box0232131 box0232132 box0232133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023220 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4326,-2498,-2569,6999,-2912⟩) (.leaf ⟨4334,-2475,-2674,6888,-2762⟩) (.leaf ⟨4321,-2447,-2570,6958,-2830⟩) (.leaf ⟨4329,-2425,-2676,6841,-2685⟩)) (.branch (.leaf ⟨4341,-2440,-2778,6770,-2615⟩) (.leaf ⟨4347,-2394,-2878,6645,-2472⟩) (.leaf ⟨4336,-2392,-2779,6717,-2544⟩) (.leaf ⟨4343,-2346,-2880,6585,-2404⟩)) (.branch (.leaf ⟨4317,-2410,-2575,6912,-2751⟩) (.leaf ⟨4324,-2375,-2675,6792,-2614⟩) (.leaf ⟨4312,-2355,-2571,6866,-2679⟩) (.leaf ⟨4320,-2323,-2672,6739,-2546⟩)) (.branch (.leaf ⟨4332,-2342,-2779,6661,-2476⟩) (.leaf ⟨4339,-2295,-2880,6523,-2342⟩) (.leaf ⟨4327,-2290,-2776,6605,-2415⟩) (.leaf ⟨4335,-2244,-2878,3230,-488⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023221 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4354,-2336,-2976,6510,-2329⟩) (.leaf ⟨4360,-2267,-3070,3123,-101⟩) (.leaf ⟨4350,-2287,-2978,3204,-267⟩) (.leaf ⟨4356,-2217,-3073,3073,-168⟩)) (.branch (.leaf ⟨4366,-2188,-3162,2984,0⟩) (.leaf ⟨4371,-2100,-3251,2839,100⟩) (.leaf ⟨4362,-2136,-3166,2935,-70⟩) (.leaf ⟨4367,-2045,-3255,2790,26⟩)) (.branch (.leaf ⟨4346,-2236,-2978,3155,-331⟩) (.leaf ⟨4352,-2164,-3074,3024,-235⟩) (.leaf ⟨4341,-2184,-2977,3107,-394⟩) (.leaf ⟨4348,-2110,-3073,2978,-302⟩)) (.branch (.leaf ⟨4358,-2082,-3167,2887,-141⟩) (.leaf ⟨4363,-1988,-3257,2744,-48⟩) (.leaf ⟨4354,-2025,-3166,2842,-211⟩) (.leaf ⟨4359,-1930,-3257,2699,-122⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023222 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4307,-2301,-2567,6818,-2612⟩) (.leaf ⟨4315,-2271,-2669,6686,-2485⟩) (.leaf ⟨4302,-2240,-2560,6768,-2550⟩) (.leaf ⟨4311,-2237,-2669,6630,-2427⟩)) (.branch (.leaf ⟨4323,-2238,-2772,3301,-640⟩) (.leaf ⟨4330,-2192,-2874,3184,-548⟩) (.leaf ⟨4318,-2186,-2768,3255,-697⟩) (.leaf ⟨4326,-2138,-2869,3139,-608⟩)) (.branch (.leaf ⟨4298,-2195,-2557,6716,-2491⟩) (.leaf ⟨4306,-2183,-2663,3321,-840⟩) (.leaf ⟨4293,-2143,-2552,6664,-2438⟩) (.leaf ⟨4301,-2114,-2653,3278,-893⟩)) (.branch (.leaf ⟨4314,-2133,-2762,3211,-753⟩) (.leaf ⟨4321,-2083,-2863,3096,-667⟩) (.leaf ⟨4309,-2079,-2755,3169,-809⟩) (.leaf ⟨4317,-2028,-2856,3054,-726⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023223 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4337,-2130,-2973,3061,-457⟩) (.leaf ⟨4343,-2055,-3069,2933,-368⟩) (.leaf ⟨4333,-2075,-2968,3017,-520⟩) (.leaf ⟨4339,-1998,-3064,2889,-434⟩)) (.branch (.leaf ⟨4349,-1967,-3163,2797,-280⟩) (.leaf ⟨4355,-1869,-3255,2655,-194⟩) (.leaf ⟨4345,-1908,-3159,2755,-349⟩) (.leaf ⟨4351,-1806,-3251,2614,-267⟩)) (.branch (.leaf ⟨4328,-2018,-2962,2974,-582⟩) (.leaf ⟨4335,-1938,-3058,2847,-499⟩) (.leaf ⟨4324,-1960,-2954,2933,-644⟩) (.leaf ⟨4330,-1877,-3051,2807,-564⟩)) (.branch (.leaf ⟨4341,-1845,-3153,2714,-418⟩) (.leaf ⟨4346,-1741,-3246,2574,-338⟩) (.leaf ⟨4336,-1781,-3147,2674,-486⟩) (.leaf ⟨4342,-1672,-3240,2536,-409⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023230 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4376,-2002,-3336,2686,198⟩) (.leaf ⟨4381,-1895,-3418,2526,293⟩) (.leaf ⟨4372,-1945,-3342,2639,120⟩) (.leaf ⟨4377,-1835,-3424,2480,212⟩)) (.branch (.leaf ⟨4386,-1779,-3495,2358,386⟩) (.branch (.leaf ⟨4351,-1702,-3546,5543,-1536⟩) (.leaf ⟨4354,-1638,-3581,5449,-1478⟩) (.leaf ⟨4349,-1670,-3552,5491,-1514⟩) (.leaf ⟨4352,-1605,-3586,5394,-1457⟩)) (.leaf ⟨4382,-1716,-3503,2313,301⟩) (.leaf ⟨4386,-1588,-3576,2139,387⟩)) (.branch (.leaf ⟨4368,-1885,-3345,2593,42⟩) (.leaf ⟨4373,-1773,-3428,2435,131⟩) (.leaf ⟨4364,-1824,-3345,2549,-34⟩) (.leaf ⟨4369,-1708,-3430,2393,50⟩)) (.branch (.leaf ⟨4378,-1651,-3508,2270,216⟩) (.leaf ⟨4383,-1519,-3582,2098,299⟩) (.leaf ⟨4374,-1583,-3510,2229,132⟩) (.leaf ⟨4378,-1448,-3586,2058,211⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023231 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1920,1984⟩⟩ :=
  covered_branch box0232310 box0232311 box0232312 box0232313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023232 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4360,-1760,-3343,2507,-111⟩) (.leaf ⟨4365,-1641,-3429,2352,-29⟩) (.leaf ⟨4356,-1694,-3340,2467,-186⟩) (.leaf ⟨4361,-1571,-3427,2313,-108⟩)) (.branch (.leaf ⟨4370,-1512,-3510,2190,49⟩) (.leaf ⟨4374,-1373,-3587,2020,124⟩) (.leaf ⟨4366,-1438,-3509,2152,-33⟩) (.leaf ⟨4370,-1294,-3587,1985,38⟩)) (.branch (.leaf ⟨4351,-1625,-3336,2428,-261⟩) (.leaf ⟨4356,-1498,-3423,2275,-187⟩) (.leaf ⟨4347,-1552,-3331,2391,-335⟩) (.leaf ⟨4352,-1421,-3419,2240,-264⟩)) (.branch (.leaf ⟨4361,-1360,-3507,2116,-115⟩) (.leaf ⟨4365,-1211,-3586,1951,-47⟩) (.leaf ⟨4356,-1278,-3504,2082,-196⟩) (.leaf ⟨4361,-1124,-3584,1918,-131⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023233 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4378,-1223,-3658,1844,196⟩) (.leaf ⟨4382,-1064,-3723,1660,263⟩) (.leaf ⟨4374,-1140,-3659,1810,106⟩) (.leaf ⟨4378,-976,-3725,1629,170⟩)) (.branch (.branch (.leaf ⟨4352,-961,-3765,4416,-1094⟩) (.leaf ⟨4355,-875,-3791,4296,-1049⟩) (.leaf ⟨4350,-916,-3767,4344,-1084⟩) (.leaf ⟨4353,-829,-3793,4222,-1039⟩)) (.branch (.leaf ⟨4358,-787,-3815,4174,-1005⟩) (.leaf ⟨4361,-696,-3836,4051,-963⟩) (.leaf ⟨4356,-739,-3818,4099,-996⟩) (.leaf ⟨4358,-647,-3839,3978,-957⟩)) (.leaf ⟨4381,-802,-3783,1440,230⟩) (.leaf ⟨4385,-619,-3832,1244,284⟩)) (.branch (.leaf ⟨4370,-1052,-3659,1778,18⟩) (.leaf ⟨4373,-883,-3726,1598,78⟩) (.leaf ⟨4365,-959,-3658,1748,-70⟩) (.leaf ⟨4369,-784,-3726,1570,-13⟩)) (.branch (.leaf ⟨4377,-703,-3785,1412,134⟩) (.leaf ⟨4380,-514,-3835,1219,185⟩) (.leaf ⟨4372,-598,-3787,1386,40⟩) (.leaf ⟨4375,-403,-3838,1195,87⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023300 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1792,1856⟩⟩ :=
  covered_branch box0233000 box0233001 box0233002 box0233003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023301 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1792,1856⟩⟩ :=
  covered_branch box0233010 box0233011 box0233012 box0233013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023302 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1856,1920⟩⟩ :=
  covered_branch box0233020 box0233021 box0233022 box0233023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023303 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1856,1920⟩⟩ :=
  covered_branch box0233030 box0233031 box0233032 box0233033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023310 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1792,1856⟩⟩ :=
  covered_branch box0233100 box0233101 box0233102 box0233103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023311 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1792,1856⟩⟩ :=
  covered_branch box0233110 box0233111 box0233112 box0233113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023312 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1856,1920⟩⟩ :=
  covered_branch box0233120 box0233121 box0233122 box0233123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023313 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1856,1920⟩⟩ :=
  covered_branch box0233130 box0233131 box0233132 box0233133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023320 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1920,1984⟩⟩ :=
  covered_branch box0233200 box0233201 box0233202 box0233203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023321 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1920,1984⟩⟩ :=
  covered_branch box0233210 box0233211 box0233212 box0233213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023322 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4363,-603,-3855,3931,-925⟩) (.leaf ⟨4366,-508,-3871,3805,-886⟩) (.leaf ⟨4361,-553,-3858,3852,-917⟩) (.leaf ⟨4364,-457,-3875,3725,-879⟩)) (.branch (.leaf ⟨4368,-412,-3885,3683,-852⟩) (.leaf ⟨4370,-313,-3895,3559,-819⟩) (.leaf ⟨4366,-359,-3888,3600,-845⟩) (.leaf ⟨4368,-259,-3899,3475,-813⟩)) (.leaf ⟨4388,-427,-3871,1040,334⟩) (.leaf ⟨4390,-226,-3899,829,377⟩)) (.branch (.leaf ⟨4397,-133,-3906,629,526⟩) (.branch (.leaf ⟨4377,-5,-3905,0,0⟩) (.leaf ⟨4380,100,-3902,0,0⟩) (.leaf ⟨4376,53,-3910,0,0⟩) (.leaf ⟨4379,160,-3906,0,0⟩)) (.leaf ⟨4393,-18,-3914,611,414⟩) (.leaf ⟨4399,197,-3915,385,444⟩)) (.branch (.leaf ⟨4383,-316,-3875,1018,231⟩) (.leaf ⟨4385,-109,-3904,810,271⟩) (.leaf ⟨4378,-198,-3879,997,130⟩) (.leaf ⟨4380,15,-3908,793,166⟩)) (.branch (.leaf ⟨4390,105,-3919,595,304⟩) (.leaf ⟨4397,325,-3921,373,331⟩) (.leaf ⟨4388,235,-3924,581,196⟩) (.leaf ⟨4395,461,-3926,363,219⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023323 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4384,207,-3894,0,0⟩) (.leaf ⟨4387,315,-3882,0,0⟩) (.leaf ⟨4382,268,-3899,0,0⟩) (.leaf ⟨4385,378,-3888,0,0⟩)) (.branch (.leaf ⟨4390,425,-3866,0,0⟩) (.leaf ⟨4393,535,-3846,0,0⟩) (.leaf ⟨4388,488,-3872,0,0⟩) (.leaf ⟨4391,600,-3852,0,0⟩)) (.branch (.leaf ⟨4381,331,-3903,0,0⟩) (.leaf ⟨4384,441,-3892,0,0⟩) (.leaf ⟨4379,395,-3907,0,0⟩) (.leaf ⟨4382,507,-3896,0,0⟩)) (.branch (.leaf ⟨4387,553,-3876,0,0⟩) (.leaf ⟨4390,666,-3856,0,0⟩) (.leaf ⟨4385,620,-3880,0,0⟩) (.leaf ⟨4388,734,-3860,0,0⟩))) (.branch (.branch (.leaf ⟨4396,646,-3822,0,0⟩) (.leaf ⟨4398,758,-3792,0,0⟩) (.leaf ⟨4394,712,-3827,0,0⟩) (.leaf ⟨4397,825,-3798,0,0⟩)) (.leaf ⟨4425,961,-3742,0,0⟩) (.leaf ⟨4418,872,-3820,0,0⟩) (.leaf ⟨4423,1102,-3751,0,0⟩)) (.branch (.leaf ⟨4404,551,-3907,144,350⟩) (.branch (.leaf ⟨4384,689,-3884,0,0⟩) (.leaf ⟨4387,804,-3864,0,0⟩) (.leaf ⟨4382,759,-3886,0,0⟩) (.leaf ⟨4385,876,-3866,0,0⟩)) (.leaf ⟨4402,693,-3912,137,234⟩) (.leaf ⟨4408,928,-3880,0,0⟩)) (.branch (.leaf ⟨4416,1015,-3826,0,0⟩) (.leaf ⟨4421,1250,-3757,0,0⟩) (.leaf ⟨4414,1166,-3830,0,0⟩) (.leaf ⟨4419,1404,-3760,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023330 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1920,1984⟩⟩ :=
  covered_branch box0233300 box0233301 box0233302 box0233303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023331 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1920,1984⟩⟩ :=
  covered_branch box0233310 box0233311 box0233312 box0233313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023332 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1984,2048⟩⟩ :=
  covered_branch box0233320 box0233321 box0233322 box0233323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023333 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1984,2048⟩⟩ :=
  covered_branch box0233330 box0233331 box0233332 box0233333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032020 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4463,37,-1270,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032021 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4463,1713,53,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032022 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4463,841,-1671,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4463,979,-1732,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032023 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4463,1852,58,0,0⟩) (.leaf ⟨4463,1797,-220,0,0⟩) (.leaf ⟨4462,1990,64,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4463,1746,-502,0,0⟩) (.leaf ⟨4463,1701,-787,0,0⟩) (.leaf ⟨4463,1886,-513,0,0⟩)) (.branch (.leaf ⟨4462,1936,-223,0,0⟩) (.leaf ⟨4462,2128,73,0,0⟩) (.leaf ⟨4462,2075,-223,0,0⟩) (.leaf ⟨4461,2266,83,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032200 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4463,1119,-1789,0,0⟩) (.leaf ⟨4463,1297,-1565,0,0⟩) (.leaf ⟨4462,1260,-1842,0,0⟩) (.leaf ⟨4462,1439,-1611,0,0⟩)) (.branch (.leaf ⟨4463,1477,-1328,0,0⟩) (.leaf ⟨4463,1659,-1075,0,0⟩) (.leaf ⟨4462,1619,-1364,0,0⟩) (.leaf ⟨4462,1801,-1102,0,0⟩)) (.branch (.leaf ⟨4461,1401,-1892,0,0⟩) (.leaf ⟨4462,1582,-1653,0,0⟩) (.leaf ⟨4460,1544,-1938,0,0⟩) (.leaf ⟨4461,1725,-1691,0,0⟩)) (.branch (.leaf ⟨4462,1763,-1397,0,0⟩) (.leaf ⟨4461,1943,-1125,0,0⟩) (.leaf ⟨4461,1906,-1427,0,0⟩) (.leaf ⟨4460,2087,-1146,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032201 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4463,1842,-806,0,0⟩) (.leaf ⟨4462,2027,-522,0,0⟩) (.leaf ⟨4462,1983,-823,0,0⟩) (.leaf ⟨4461,2167,-529,0,0⟩)) (.branch (.leaf ⟨4461,2213,-222,0,0⟩) (.leaf ⟨4460,2402,96,0,0⟩) (.leaf ⟨4460,2351,-218,0,0⟩) (.leaf ⟨4459,2537,111,0,0⟩)) (.branch (.leaf ⟨4461,2125,-838,0,0⟩) (.leaf ⟨4460,2306,-533,0,0⟩) (.leaf ⟨4460,2267,-849,0,0⟩) (.leaf ⟨4459,2446,-535,0,0⟩)) (.branch (.leaf ⟨4458,2489,-211,0,0⟩) (.leaf ⟨4458,2672,128,0,0⟩) (.leaf ⟨4457,2625,-203,0,0⟩) (.leaf ⟨4457,2804,147,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032202 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4459,1688,-1979,0,0⟩) (.leaf ⟨4460,1870,-1725,0,0⟩) (.leaf ⟨4458,1832,-2016,0,0⟩) (.leaf ⟨4458,2016,-1754,0,0⟩)) (.branch (.leaf ⟨4459,2051,-1453,0,0⟩) (.leaf ⟨4459,2230,-1164,0,0⟩) (.leaf ⟨4458,2196,-1475,0,0⟩) (.leaf ⟨4458,2374,-1178,0,0⟩)) (.branch (.branch (.leaf ⟨4445,1895,-2104,0,0⟩) (.leaf ⟨4445,1988,-1975,0,0⟩) (.leaf ⟨4444,1969,-2119,0,0⟩) (.leaf ⟨4444,2061,-1989,0,0⟩)) (.leaf ⟨4457,2162,-1780,0,0⟩) (.branch (.leaf ⟨4443,2042,-2133,0,0⟩) (.leaf ⟨4443,2135,-2002,0,0⟩) (.leaf ⟨4442,2116,-2146,0,0⟩) (.leaf ⟨4442,2209,-2013,0,0⟩)) (.branch (.leaf ⟨4444,2227,-1866,0,0⟩) (.leaf ⟨4444,2318,-1725,0,0⟩) (.leaf ⟨4443,2301,-1876,0,0⟩) (.leaf ⟨4443,2392,-1733,0,0⟩))) (.branch (.leaf ⟨4457,2342,-1493,0,0⟩) (.leaf ⟨4456,2519,-1188,0,0⟩) (.leaf ⟨4455,2489,-1507,0,0⟩) (.leaf ⟨4455,2663,-1195,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032203 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4458,2408,-857,0,0⟩) (.leaf ⟨4457,2585,-533,0,0⟩) (.leaf ⟨4457,2550,-863,0,0⟩) (.leaf ⟨4456,2724,-529,0,0⟩)) (.branch (.leaf ⟨4456,2761,-192,0,0⟩) (.leaf ⟨4455,2936,168,0,0⟩) (.leaf ⟨4454,2896,-178,0,0⟩) (.leaf ⟨4454,3066,191,0,0⟩)) (.branch (.leaf ⟨4455,2692,-865,0,0⟩) (.leaf ⟨4454,2862,-523,0,0⟩) (.leaf ⟨4454,2834,-864,0,0⟩) (.leaf ⟨4452,3000,-513,0,0⟩)) (.branch (.leaf ⟨4452,3030,-162,0,0⟩) (.leaf ⟨4452,3194,217,0,0⟩) (.leaf ⟨4451,3162,-144,0,0⟩) (.leaf ⟨4451,3320,244,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032210 : BoxCovered ⟨⟨-1792,-1664⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4461,2593,432,0,0⟩) (.leaf ⟨4462,2785,786,0,0⟩) (.leaf ⟨4460,2725,457,0,0⟩) (.leaf ⟨4461,2914,823,0,0⟩)) (.branch (.leaf ⟨4462,2980,1159,0,0⟩) (.leaf ⟨4462,3177,1552,0,0⟩) (.leaf ⟨4461,3104,1208,0,0⟩) (.leaf ⟨4461,3296,1613,0,0⟩)) (.branch (.leaf ⟨4459,2855,485,0,0⟩) (.leaf ⟨4460,3040,862,0,0⟩) (.leaf ⟨4458,2984,515,0,0⟩) (.leaf ⟨4458,3163,903,0,0⟩)) (.branch (.leaf ⟨4460,3225,1258,0,0⟩) (.leaf ⟨4460,3411,1675,0,0⟩) (.leaf ⟨4459,3342,1310,0,0⟩) (.leaf ⟨4459,3521,1738,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032211 : BoxCovered ⟨⟨-1664,-1536⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4462,3376,1966,0,0⟩) (.leaf ⟨4461,3576,2400,0,0⟩) (.leaf ⟨4461,3489,2039,0,0⟩) (.leaf ⟨4460,3683,2485,0,0⟩)) (.leaf ⟨4464,0,0,-143,-6435⟩) (.branch (.leaf ⟨4460,3597,2112,0,0⟩) (.leaf ⟨4459,3784,2569,0,0⟩) (.leaf ⟨4459,3700,2186,0,0⟩) (.leaf ⟨4458,3878,2654,0,0⟩)) (.leaf ⟨4464,0,0,-661,-6277⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032212 : BoxCovered ⟨⟨-1792,-1664⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4456,3110,547,0,0⟩) (.leaf ⟨4457,3283,945,0,0⟩) (.leaf ⟨4455,3234,580,0,0⟩) (.leaf ⟨4456,3400,988,0,0⟩)) (.branch (.leaf ⟨4458,3455,1362,0,0⟩) (.leaf ⟨4458,3627,1801,0,0⟩) (.leaf ⟨4456,3565,1416,0,0⟩) (.leaf ⟨4456,3728,1864,0,0⟩)) (.branch (.leaf ⟨4454,3355,615,0,0⟩) (.leaf ⟨4454,3514,1032,0,0⟩) (.leaf ⟨4452,3474,651,0,0⟩) (.leaf ⟨4453,3625,1078,0,0⟩)) (.branch (.leaf ⟨4455,3670,1470,0,0⟩) (.leaf ⟨4455,3823,1928,0,0⟩) (.leaf ⟨4453,3771,1524,0,0⟩) (.leaf ⟨4453,3914,1991,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032213 : BoxCovered ⟨⟨-1664,-1536⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4457,3797,2260,0,0⟩) (.leaf ⟨4456,3965,2738,0,0⟩) (.leaf ⟨4456,3888,2333,0,0⟩) (.leaf ⟨4455,4045,2821,0,0⟩)) (.branch (.leaf ⟨4455,4128,3231,0,0⟩) (.leaf ⟨4454,4283,3729,0,0⟩) (.leaf ⟨4454,4197,3322,0,0⟩) (.leaf ⟨4452,4337,3824,0,0⟩)) (.branch (.leaf ⟨4454,3973,2406,0,0⟩) (.leaf ⟨4453,4119,2902,0,0⟩) (.leaf ⟨4453,4053,2478,0,0⟩) (.leaf ⟨4452,4186,2981,0,0⟩)) (.branch (.leaf ⟨4452,4257,3410,0,0⟩) (.leaf ⟨4450,4383,3915,0,0⟩) (.leaf ⟨4450,4310,3495,0,0⟩) (.leaf ⟨4448,4420,4000,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032220 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4441,2190,-2157,0,0⟩) (.leaf ⟨4441,2283,-2023,0,0⟩) (.leaf ⟨4439,2265,-2167,0,0⟩) (.leaf ⟨4440,2358,-2032,0,0⟩)) (.leaf ⟨4454,2458,-1817,312,-1376⟩) (.branch (.leaf ⟨4438,2340,-2176,0,0⟩) (.leaf ⟨4439,2433,-2040,0,0⟩) (.leaf ⟨4437,2415,-2183,0,0⟩) (.leaf ⟨4437,2508,-2046,0,0⟩)) (.leaf ⟨4452,2607,-1828,75,-1355⟩)) (.branch (.leaf ⟨4453,2636,-1517,0,0⟩) (.leaf ⟨4453,2808,-1198,0,0⟩) (.leaf ⟨4452,2784,-1523,-141,-1543⟩) (.leaf ⟨4451,2953,-1197,0,0⟩)) (.branch (.leaf ⟨4450,2575,-2123,62,-1174⟩) (.leaf ⟨4450,2758,-1835,-162,-1339⟩) (.leaf ⟨4448,2728,-2129,-171,-1166⟩) (.leaf ⟨4448,2909,-1836,-397,-1330⟩)) (.branch (.leaf ⟨4449,2932,-1524,-375,-1529⟩) (.leaf ⟨4449,3099,-1193,-587,-1738⟩) (.leaf ⟨4447,3081,-1521,-612,-1517⟩) (.leaf ⟨4447,3244,-1184,-827,-1724⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032221 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4452,2975,-859,0,0⟩) (.leaf ⟨4451,3137,-501,0,0⟩) (.leaf ⟨4450,3116,-851,0,0⟩) (.leaf ⟨4448,3273,-486,0,0⟩)) (.branch (.leaf ⟨4449,3293,-124,0,0⟩) (.leaf ⟨4449,3444,273,0,0⟩) (.leaf ⟨4446,3423,-101,0,0⟩) (.leaf ⟨4447,3566,303,0,0⟩)) (.branch (.leaf ⟨4448,3257,-840,0,0⟩) (.leaf ⟨4446,3408,-468,0,0⟩) (.leaf ⟨4446,3397,-826,-1029,-1955⟩) (.leaf ⟨4444,3542,-448,0,0⟩)) (.branch (.leaf ⟨4444,3551,-76,0,0⟩) (.leaf ⟨4445,3686,336,0,0⟩) (.leaf ⟨4442,3677,-49,0,0⟩) (.leaf ⟨4443,3804,369,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032222 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4446,2882,-2130,-402,-1164⟩) (.leaf ⟨4446,3061,-1834,-630,-1326⟩) (.leaf ⟨4443,3038,-2126,-623,-1169⟩) (.leaf ⟨4443,3215,-1826,-852,-1330⟩)) (.branch (.leaf ⟨4445,3230,-1514,-847,-1512⟩) (.leaf ⟨4444,3389,-1172,-1057,-1718⟩) (.leaf ⟨4442,3380,-1503,-1071,-1514⟩) (.leaf ⟨4442,3534,-1157,-1289,-1716⟩)) (.branch (.leaf ⟨4441,3196,-2118,-842,-1178⟩) (.leaf ⟨4440,3369,-1814,-1068,-1341⟩) (.leaf ⟨4438,3355,-2104,-1048,-1196⟩) (.leaf ⟨4437,3525,-1798,-1275,-1357⟩)) (.branch (.leaf ⟨4440,3530,-1488,-1293,-1520⟩) (.leaf ⟨4439,3678,-1138,-1507,-1722⟩) (.leaf ⟨4437,3681,-1468,-1501,-1535⟩) (.leaf ⟨4436,3823,-1115,-1716,-1735⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032223 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4443,3537,-809,-1261,-1947⟩) (.leaf ⟨4441,3674,-425,0,0⟩) (.leaf ⟨4440,3676,-789,-1488,-1945⟩) (.leaf ⟨4439,3806,-399,-1686,-2193⟩)) (.branch (.leaf ⟨4439,3802,-20,0,0⟩) (.leaf ⟨4441,3919,404,0,0⟩) (.leaf ⟨4436,3924,10,0,0⟩) (.leaf ⟨4438,4031,440,-2061,-2754⟩)) (.branch (.leaf ⟨4438,3814,-765,-1714,-1946⟩) (.leaf ⟨4436,3936,-372,-1907,-2193⟩) (.leaf ⟨4435,3951,-739,-1924,-1955⟩) (.leaf ⟨4433,4064,-342,-2119,-2199⟩)) (.branch (.leaf ⟨4434,4045,42,-2091,-2462⟩) (.leaf ⟨4436,4141,476,-2290,-2744⟩) (.leaf ⟨4431,4164,76,-2304,-2464⟩) (.leaf ⟨4433,4249,514,-2503,-2742⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032230 : BoxCovered ⟨⟨-1792,-1664⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4450,3590,689,0,0⟩) (.leaf ⟨4451,3732,1124,0,0⟩) (.leaf ⟨4448,3704,727,0,0⟩) (.leaf ⟨4449,3835,1170,0,0⟩)) (.branch (.leaf ⟨4451,3868,1579,0,0⟩) (.leaf ⟨4451,4000,2054,0,0⟩) (.leaf ⟨4450,3961,1633,0,0⟩) (.leaf ⟨4449,4080,2115,0,0⟩)) (.branch (.leaf ⟨4446,3814,767,0,0⟩) (.leaf ⟨4447,3935,1217,0,0⟩) (.leaf ⟨4444,3922,807,0,0⟩) (.leaf ⟨4445,4031,1264,0,0⟩)) (.branch (.leaf ⟨4448,4049,1687,0,0⟩) (.leaf ⟨4447,4155,2176,0,0⟩) (.leaf ⟨4445,4132,1740,0,0⟩) (.leaf ⟨4445,4225,2234,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032231 : BoxCovered ⟨⟨-1664,-1536⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4451,4126,2548,0,0⟩) (.leaf ⟨4450,4245,3058,0,0⟩) (.leaf ⟨4449,4193,2616,0,0⟩) (.leaf ⟨4448,4298,3132,0,0⟩)) (.branch (.leaf ⟨4448,4355,3576,0,0⟩) (.leaf ⟨4446,4448,4080,0,0⟩) (.leaf ⟨4446,4392,3653,0,0⟩) (.leaf ⟨4444,4468,4154,0,0⟩)) (.branch (.leaf ⟨4447,4254,2683,0,0⟩) (.leaf ⟨4445,4344,3203,0,0⟩) (.leaf ⟨4444,4309,2746,0,0⟩) (.leaf ⟨4443,4383,3271,0,0⟩)) (.branch (.leaf ⟨4444,4421,3726,0,0⟩) (.leaf ⟨4441,4480,4221,0,0⟩) (.leaf ⟨4441,4444,3793,0,0⟩) (.leaf ⟨4438,4486,4282,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032232 : BoxCovered ⟨⟨-1792,-1664⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4442,4026,848,-2013,-3082⟩) (.leaf ⟨4443,4123,1310,-2186,-3419⟩) (.leaf ⟨4440,4127,889,-2249,-3062⟩) (.leaf ⟨4440,4212,1356,-2416,-3398⟩)) (.branch (.leaf ⟨4443,4211,1792,-2343,-3783⟩) (.leaf ⟨4443,4290,2291,-2490,-4168⟩) (.leaf ⟨4441,4286,1842,-2579,-3754⟩) (.leaf ⟨4440,4350,2346,-2719,-4137⟩)) (.branch (.leaf ⟨4437,4225,930,-2473,-3051⟩) (.leaf ⟨4438,4297,1401,-2646,-3380⟩) (.leaf ⟨4434,4320,971,-2687,-3045⟩) (.leaf ⟨4435,4378,1446,-2860,-3369⟩)) (.branch (.leaf ⟨4438,4357,1891,-2802,-3733⟩) (.leaf ⟨4438,4405,2398,-2948,-4109⟩) (.leaf ⟨4435,4423,1938,-3016,-3717⟩) (.leaf ⟨4435,4455,2447,-3162,-4087⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032233 : BoxCovered ⟨⟨-1664,-1536⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4442,4359,2807,-2621,-4578⟩) (.leaf ⟨4441,4416,3334,0,0⟩) (.leaf ⟨4439,4403,2865,-2849,-4542⟩) (.leaf ⟨4438,4443,3393,-2969,-4968⟩)) (.branch (.leaf ⟨4438,4460,3856,0,0⟩) (.leaf ⟨4435,4484,4335,0,0⟩) (.leaf ⟨4436,4469,3913,0,0⟩) (.leaf ⟨4432,4477,4381,0,0⟩)) (.branch (.leaf ⟨4437,4441,2919,-3077,-4508⟩) (.leaf ⟨4435,4464,3448,-3188,-4931⟩) (.leaf ⟨4434,4475,2970,-3290,-4480⟩) (.leaf ⟨4432,4481,3499,-3400,-4896⟩)) (.branch (.leaf ⟨4433,4473,3965,0,0⟩) (.leaf ⟨4429,4464,4421,0,0⟩) (.leaf ⟨4429,4472,4010,0,0⟩) (.leaf ⟨4426,4447,4453,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00200 : BoxCovered ⟨⟨-4096,-3840⟩,⟨512,640⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3942,1740,1144,4322,-1289⟩) (.leaf ⟨3971,1861,1236,4180,-1362⟩) (.leaf ⟨3949,1695,1201,4359,-1360⟩) (.leaf ⟨3979,1812,1298,4220,-1436⟩)) (.branch (.leaf ⟨4001,1993,1336,4030,-1441⟩) (.leaf ⟨4032,2134,1445,3871,-1528⟩) (.leaf ⟨4008,1939,1403,4073,-1519⟩) (.leaf ⟨4038,2075,1517,3919,-1609⟩)) (.branch (.leaf ⟨3956,1647,1257,4399,-1430⟩) (.leaf ⟨3986,1761,1358,4263,-1510⟩) (.leaf ⟨3963,1598,1311,4440,-1500⟩) (.leaf ⟨3992,1707,1416,4309,-1585⟩)) (.branch (.leaf ⟨4016,1883,1467,4120,-1596⟩) (.leaf ⟨4046,2014,1587,3968,-1689⟩) (.leaf ⟨4023,1825,1530,4169,-1672⟩) (.leaf ⟨4053,1951,1654,4021,-1768⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00201 : BoxCovered ⟨⟨-3840,-3584⟩,⟨512,640⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4063,2286,1564,3704,-1623⟩) (.leaf ⟨4095,2450,1694,3527,-1727⟩) (.leaf ⟨4070,2222,1642,3755,-1708⟩) (.leaf ⟨4102,2381,1778,3583,-1817⟩)) (.branch (.leaf ⟨4128,2628,1836,3340,-1840⟩) (.leaf ⟨4160,2819,1992,3141,-1964⟩) (.leaf ⟨4134,2552,1927,3401,-1936⟩) (.leaf ⟨4167,2736,2089,3207,-2065⟩)) (.branch (.leaf ⟨4077,2156,1717,3809,-1792⟩) (.leaf ⟨4109,2308,1859,3642,-1905⟩) (.leaf ⟨4084,2087,1789,3866,-1874⟩) (.leaf ⟨4115,2233,1936,3703,-1990⟩)) (.branch (.leaf ⟨4141,2473,2014,3464,-2028⟩) (.leaf ⟨4173,2649,2183,3277,-2164⟩) (.leaf ⟨4147,2390,2097,3531,-2119⟩) (.leaf ⟨4180,2559,2273,3349,-2259⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00202 : BoxCovered ⟨⟨-4096,-3840⟩,⟨640,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3970,1547,1362,4485,-1571⟩) (.leaf ⟨3999,1652,1471,4358,-1660⟩) (.leaf ⟨3976,1494,1412,4533,-1644⟩) (.leaf ⟨4006,1594,1524,4412,-1740⟩)) (.branch (.leaf ⟨4029,1764,1589,4221,-1749⟩) (.leaf ⟨4060,1885,1718,4077,-1846⟩) (.leaf ⟨4036,1701,1646,4278,-1828⟩) (.leaf ⟨4067,1817,1779,4136,-1925⟩)) (.branch (.leaf ⟨3982,1439,1459,4586,-1722⟩) (.leaf ⟨4012,1535,1575,4472,-1826⟩) (.outside) (.leaf ⟨4019,1474,1623,4543,-1927⟩)) (.branch (.leaf ⟨4043,1637,1700,4340,-1912⟩) (.leaf ⟨4073,1746,1837,4199,-2005⟩) (.leaf ⟨4049,1570,1752,4409,-2002⟩) (.leaf ⟨4079,1674,1892,4269,-2089⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00203 : BoxCovered ⟨⟨-3840,-3584⟩,⟨640,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4090,2015,1858,3925,-1954⟩) (.leaf ⟨4121,2154,2010,3767,-2074⟩) (.leaf ⟨4097,1941,1923,3988,-2034⟩) (.leaf ⟨4128,2073,2081,3834,-2156⟩)) (.branch (.leaf ⟨4154,2305,2177,3600,-2206⟩) (.leaf ⟨4186,2466,2359,3424,-2351⟩) (.leaf ⟨4160,2216,2253,3672,-2291⟩) (.leaf ⟨4193,2370,2440,3502,-2440⟩)) (.branch (.leaf ⟨4104,1864,1986,4054,-2113⟩) (.leaf ⟨4135,1990,2148,3904,-2237⟩) (.leaf ⟨4110,1785,2045,4125,-2194⟩) (.leaf ⟨4141,1904,2212,3978,-2316⟩)) (.branch (.leaf ⟨4166,2125,2325,3747,-2374⟩) (.leaf ⟨4198,2270,2517,3583,-2526⟩) (.leaf ⟨4173,2032,2393,3826,-2455⟩) (.leaf ⟨4204,2168,2590,3667,-2610⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00210 : BoxCovered ⟨⟨-3584,-3328⟩,⟨512,640⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4193,3026,2161,2930,-2100⟩) (.leaf ⟨4225,3247,2346,2705,-2248⟩) (.leaf ⟨4199,2935,2267,3002,-2207⟩) (.leaf ⟨4232,3148,2460,2784,-2362⟩)) (.branch (.leaf ⟨4257,3481,2545,2465,-2410⟩) (.leaf ⟨4289,3713,2749,2210,-2587⟩) (.leaf ⟨4264,3373,2668,2552,-2531⟩) (.leaf ⟨4295,3597,2883,2305,-2717⟩)) (.branch (.leaf ⟨4206,2840,2368,3078,-2311⟩) (.leaf ⟨4238,3044,2569,2867,-2473⟩) (.leaf ⟨4213,2742,2465,3157,-2412⟩) (.leaf ⟨4245,2937,2674,2953,-2579⟩)) (.branch (.leaf ⟨4271,3260,2786,2642,-2649⟩) (.leaf ⟨4302,3474,3011,2404,-2842⟩) (.leaf ⟨4277,3142,2899,2736,-2763⟩) (.leaf ⟨4308,3346,3132,2507,-2963⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00211 : BoxCovered ⟨⟨-3328,-3072⟩,⟨512,640⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4318,3910,2934,1937,-2781⟩) (.leaf ⟨4343,4024,3056,1646,-2994⟩) (.leaf ⟨4325,3788,3080,2041,-2920⟩) (.leaf ⟨4349,3903,3217,1760,-3142⟩)) (.leaf ⟨4464,0,0,1236,-3437⟩) (.branch (.leaf ⟨4331,3659,3219,2150,-3053⟩) (.leaf ⟨4356,3771,3369,1879,-3285⟩) (.leaf ⟨4338,3522,3350,2262,-3182⟩) (.leaf ⟨4363,3630,3512,2003,-3422⟩)) (.branch (.leaf ⟨4376,3792,3424,1590,-3539⟩) (.leaf ⟨4393,3755,3388,1282,-3818⟩) (.leaf ⟨4383,3649,3579,1726,-3685⟩) (.leaf ⟨4399,3609,3553,1431,-3973⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00212 : BoxCovered ⟨⟨-3584,-3328⟩,⟨640,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4219,2639,2557,3238,-2509⟩) (.leaf ⟨4251,2825,2773,3042,-2683⟩) (.leaf ⟨4225,2534,2645,3323,-2603⟩) (.leaf ⟨4257,2710,2867,3134,-2782⟩)) (.branch (.leaf ⟨4283,3020,3006,2834,-2872⟩) (.leaf ⟨4315,3213,3247,2613,-3079⟩) (.leaf ⟨4289,2894,3107,2934,-2977⟩) (.leaf ⟨4321,3075,3355,2723,-3190⟩)) (.branch (.leaf ⟨4231,2426,2728,3411,-2694⟩) (.leaf ⟨4263,2591,2956,3229,-2877⟩) (.leaf ⟨4237,2314,2806,3501,-2781⟩) (.leaf ⟨4270,2470,3040,3327,-2968⟩)) (.branch (.leaf ⟨4296,2764,3202,3038,-3077⟩) (.leaf ⟨4327,2933,3456,2836,-3296⟩) (.leaf ⟨4301,2630,3291,3145,-3173⟩) (.leaf ⟨4333,2786,3550,2952,-3398⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00213 : BoxCovered ⟨⟨-3328,-3072⟩,⟨640,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4344,3379,3473,2379,-3305⟩) (.leaf ⟨4369,3479,3644,2130,-3553⟩) (.leaf ⟨4350,3229,3588,2499,-3423⟩) (.leaf ⟨4375,3321,3766,2262,-3678⟩)) (.branch (.leaf ⟨4389,3494,3721,1866,-3824⟩) (.leaf ⟨4405,3449,3704,1585,-4122⟩) (.leaf ⟨4395,3330,3851,2010,-3957⟩) (.leaf ⟨4411,3278,3841,1743,-4263⟩)) (.branch (.leaf ⟨4356,3074,3695,2623,-3536⟩) (.leaf ⟨4381,3154,3878,2397,-3797⟩) (.leaf ⟨4362,2914,3792,2749,-3643⟩) (.leaf ⟨4387,2981,3978,2535,-3910⟩)) (.branch (.leaf ⟨4401,3155,3967,2158,-4083⟩) (.leaf ⟨4417,3096,3962,1905,-4397⟩) (.leaf ⟨4406,2972,4070,2310,-4203⟩) (.leaf ⟨4422,2903,4067,2071,-4523⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00220 : BoxCovered ⟨⟨-4096,-3840⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨4025,1411,1668,4634,-2057⟩) (.outside) (.leaf ⟨4031,1347,1711,4769,-2257⟩)) (.branch (.leaf ⟨4055,1502,1801,4490,-2104⟩) (.leaf ⟨4086,1600,1944,4346,-2177⟩) (.leaf ⟨4061,1432,1846,4584,-2222⟩) (.leaf ⟨4092,1524,1993,4432,-2274⟩)) (.branch (.outside) (.leaf ⟨4036,1281,1751,4909,-2450⟩) (.outside) (.leaf ⟨4041,1214,1789,4987,-2523⟩)) (.branch (.leaf ⟨4067,1361,1889,4695,-2359⟩) (.leaf ⟨4098,1447,2039,4532,-2383⟩) (.leaf ⟨4072,1289,1929,4828,-2520⟩) (.leaf ⟨4103,1368,2082,4648,-2506⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00221 : BoxCovered ⟨⟨-3840,-3584⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4117,1705,2101,4202,-2276⟩) (.leaf ⟨4148,1817,2271,4057,-2396⟩) (.leaf ⟨4123,1622,2153,4286,-2362⟩) (.leaf ⟨4154,1727,2327,4141,-2476⟩)) (.branch (.leaf ⟨4179,1936,2457,3908,-2535⟩) (.leaf ⟨4211,2064,2659,3754,-2691⟩) (.leaf ⟨4185,1838,2517,3995,-2613⟩) (.leaf ⟨4217,1958,2723,3845,-2769⟩)) (.branch (.leaf ⟨4129,1538,2202,4380,-2454⟩) (.leaf ⟨4160,1635,2379,4233,-2559⟩) (.leaf ⟨4134,1452,2247,4486,-2553⟩) (.leaf ⟨4166,1542,2428,4333,-2644⟩)) (.branch (.leaf ⟨4192,1739,2572,4087,-2691⟩) (.leaf ⟨4223,1849,2782,3940,-2846⟩) (.leaf ⟨4197,1637,2623,4185,-2768⟩) (.leaf ⟨4229,1739,2836,4040,-2920⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00222 : BoxCovered ⟨⟨-4096,-3840⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨4047,1146,1823,5123,-2682⟩) (.outside) (.leaf ⟨4051,1077,1855,5335,-2938⟩)) (.branch (.leaf ⟨4077,1215,1966,4989,-2715⟩) (.leaf ⟨4109,1288,2121,4783,-2647⟩) (.leaf ⟨4082,1140,2000,5184,-2954⟩) (.leaf ⟨4114,1207,2157,4940,-2806⟩)) (.branch (.outside) (.leaf ⟨4056,1007,1884,5496,-3093⟩) (.outside) (.leaf ⟨4061,937,1911,5653,-3228⟩)) (.branch (.leaf ⟨4087,1064,2031,5387,-3190⟩) (.leaf ⟨4118,1124,2190,5118,-2982⟩) (.leaf ⟨4092,988,2059,5605,-3443⟩) (.leaf ⟨4123,1041,2219,5310,-3164⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00223 : BoxCovered ⟨⟨-3840,-3584⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4140,1365,2289,4606,-2661⟩) (.leaf ⟨4171,1448,2472,4444,-2733⟩) (.leaf ⟨4145,1277,2327,4743,-2779⟩) (.leaf ⟨4177,1352,2512,4568,-2827⟩)) (.branch (.leaf ⟨4203,1535,2670,4292,-2847⟩) (.leaf ⟨4235,1627,2886,4145,-2993⟩) (.leaf ⟨4208,1430,2713,4407,-2926⟩) (.leaf ⟨4240,1513,2931,4257,-3064⟩)) (.branch (.leaf ⟨4150,1188,2362,4896,-2906⟩) (.leaf ⟨4182,1255,2549,4705,-2924⟩) (.leaf ⟨4154,1098,2392,5067,-3040⟩) (.leaf ⟨4186,1157,2581,4857,-3025⟩)) (.branch (.leaf ⟨4213,1325,2751,4533,-3005⟩) (.leaf ⟨4245,1399,2971,4377,-3133⟩) (.leaf ⟨4218,1219,2785,4670,-3084⟩) (.leaf ⟨4250,1283,3006,4504,-3200⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00230 : BoxCovered ⟨⟨-3584,-3328⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4243,2201,2879,3595,-2864⟩) (.leaf ⟨4275,2345,3118,3428,-3055⟩) (.leaf ⟨4249,2084,2947,3691,-2945⟩) (.leaf ⟨4281,2218,3190,3532,-3139⟩)) (.branch (.leaf ⟨4307,2494,3373,3254,-3265⟩) (.leaf ⟨4339,2636,3636,3071,-3494⟩) (.leaf ⟨4313,2354,3450,3366,-3352⟩) (.leaf ⟨4344,2482,3715,3193,-3585⟩)) (.branch (.leaf ⟨4255,1966,3010,3791,-3022⟩) (.leaf ⟨4286,2088,3257,3638,-3218⟩) (.leaf ⟨4261,1845,3068,3895,-3096⟩) (.leaf ⟨4292,1956,3318,3748,-3293⟩)) (.branch (.leaf ⟨4318,2212,3519,3481,-3434⟩) (.leaf ⟨4349,2324,3785,3317,-3671⟩) (.leaf ⟨4324,2066,3582,3598,-3512⟩) (.leaf ⟨4355,2163,3847,3444,-3751⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00231 : BoxCovered ⟨⟨-3328,-3072⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4368,2748,3881,2879,-3744⟩) (.leaf ⟨4392,2801,4066,2677,-4017⟩) (.leaf ⟨4373,2578,3959,3012,-3839⟩) (.leaf ⟨4397,2614,4143,2822,-4117⟩)) (.branch (.leaf ⟨4411,2779,4158,2464,-4315⟩) (.leaf ⟨4428,2700,4155,2241,-4642⟩) (.leaf ⟨4417,2579,4231,2622,-4421⟩) (.leaf ⟨4432,2486,4224,2413,-4753⟩)) (.branch (.leaf ⟨4378,2403,4028,3147,-3929⟩) (.leaf ⟨4402,2421,4205,2969,-4212⟩) (.leaf ⟨4383,2222,4085,3284,-4013⟩) (.leaf ⟨4407,2222,4254,3118,-4299⟩)) (.branch (.leaf ⟨4421,2370,4288,2782,-4520⟩) (.leaf ⟨4436,2263,4273,2588,-4856⟩) (.leaf ⟨4425,2154,4326,2945,-4611⟩) (.leaf ⟨4440,2031,4301,2766,-4951⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00232 : BoxCovered ⟨⟨-3584,-3328⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4266,1723,3120,4002,-3167⟩) (.leaf ⟨4298,1823,3372,3861,-3364⟩) (.leaf ⟨4272,1600,3167,4115,-3234⟩) (.leaf ⟨4303,1687,3421,3977,-3432⟩)) (.branch (.leaf ⟨4330,1919,3637,3718,-3585⟩) (.leaf ⟨4360,1998,3900,3573,-3827⟩) (.leaf ⟨4335,1768,3685,3841,-3653⟩) (.leaf ⟨4365,1829,3943,3704,-3897⟩)) (.branch (.leaf ⟨4277,1474,3209,4232,-3299⟩) (.leaf ⟨4309,1549,3463,4097,-3494⟩) (.leaf ⟨4282,1348,3245,4355,-3359⟩) (.leaf ⟨4314,1409,3498,4221,-3553⟩)) (.branch (.leaf ⟨4340,1615,3724,3967,-3716⟩) (.leaf ⟨4370,1655,3974,3838,-3961⟩) (.leaf ⟨4345,1458,3754,4095,-3774⟩) (.leaf ⟨4374,1477,3992,3974,-4020⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00233 : BoxCovered ⟨⟨-3328,-3072⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4388,2037,4130,3424,-4092⟩) (.leaf ⟨4411,2016,4287,3269,-4381⟩) (.leaf ⟨4392,1847,4161,3565,-4164⟩) (.leaf ⟨4414,1804,4302,3423,-4455⟩)) (.branch (.leaf ⟨4429,1929,4345,3110,-4695⟩) (.leaf ⟨4443,1787,4305,2945,-5039⟩) (.leaf ⟨4432,1695,4343,3277,-4773⟩) (.leaf ⟨4444,1532,4282,3127,-5118⟩)) (.branch (.leaf ⟨4396,1651,4177,3709,-4230⟩) (.leaf ⟨4417,1583,4298,3578,-4523⟩) (.leaf ⟨4399,1447,4176,3854,-4290⟩) (.leaf ⟨4419,1354,4272,3735,-4585⟩)) (.branch (.leaf ⟨4433,1452,4315,3445,-4842⟩) (.leaf ⟨4445,1264,4228,3310,-5190⟩) (.leaf ⟨4434,1195,4259,3615,-4905⟩) (.leaf ⟨4444,979,4138,3494,-5253⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4440,2590,4080,2005,-4999⟩) (.leaf ⟨4451,2470,3964,1758,-5390⟩) (.leaf ⟨4445,2362,4144,2194,-5115⟩) (.leaf ⟨4454,2222,4016,1965,-5512⟩)) (.branch (.leaf ⟨4459,2340,3821,1500,-5817⟩) (.leaf ⟨4464,0,0,1233,-6284⟩) (.leaf ⟨4462,2067,3857,1728,-5945⟩) (.leaf ⟨4464,0,0,1483,-6416⟩)) (.branch (.leaf ⟨4448,2123,4184,2386,-5223⟩) (.leaf ⟨4457,1960,4042,2175,-5624⟩) (.leaf ⟨4451,1871,4198,2580,-5322⟩) (.leaf ⟨4459,1685,4037,2387,-5726⟩)) (.branch (.leaf ⟨4463,1777,3860,1958,-6061⟩) (.leaf ⟨4464,0,0,1737,-6536⟩) (.leaf ⟨4464,0,0,2191,-6166⟩) (.leaf ⟨4464,0,0,1993,-6643⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,961,-6788⟩) (.leaf ⟨4464,0,0,699,-7315⟩) (.leaf ⟨4464,0,0,1238,-6923⟩) (.leaf ⟨4464,0,0,1006,-7450⟩)) (.branch (.leaf ⟨4464,0,0,473,-7829⟩) (.leaf ⟨4464,0,0,320,-8266⟩) (.leaf ⟨4464,0,0,814,-7958⟩) (.leaf ⟨4464,0,0,694,-8386⟩)) (.branch (.leaf ⟨4464,0,0,1518,-7044⟩) (.leaf ⟨4464,0,0,1316,-7568⟩) (.leaf ⟨4464,0,0,1800,-7150⟩) (.leaf ⟨4464,0,0,1629,-7669⟩)) (.branch (.leaf ⟨4464,0,0,1157,-8068⟩) (.leaf ⟨4462,57,2279,1070,-8485⟩) (.leaf ⟨4461,39,2465,1502,-8160⟩) (.leaf ⟨4464,0,0,1449,-8558⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4452,1606,4183,2776,-5412⟩) (.leaf ⟨4459,1392,3997,2602,-5819⟩) (.leaf ⟨4453,1326,4136,2973,-5494⟩) (.leaf ⟨4458,1079,3916,2818,-5902⟩)) (.branch (.leaf ⟨4463,1139,3753,2426,-6261⟩) (.leaf ⟨4464,0,0,2251,-6738⟩) (.leaf ⟨4461,783,3627,2662,-6345⟩) (.leaf ⟨4460,425,3267,2510,-6820⟩)) (.branch (.leaf ⟨4452,1028,4050,3173,-5567⟩) (.leaf ⟨4456,742,3787,3035,-5976⟩) (.leaf ⟨4450,707,3917,3373,-5631⟩) (.leaf ⟨4451,374,3600,3254,-6039⟩)) (.branch (.leaf ⟨4456,397,3443,2900,-6418⟩) (.leaf ⟨4454,-17,3018,2771,-6890⟩) (.leaf ⟨4450,-26,3190,3138,-6480⟩) (.leaf ⟨4458,-493,2699,3033,-6947⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4463,461,3081,2085,-7242⟩) (.leaf ⟨4459,18,2651,1943,-7755⟩) (.leaf ⟨4456,-2,2837,2371,-7321⟩) (.leaf ⟨4463,-486,2356,2260,-7821⟩)) (.branch (.leaf ⟨4464,-475,2184,1850,-8229⟩) (.leaf ⟨4464,0,0,1828,-8610⟩) (.leaf ⟨4464,0,0,2198,-8278⟩) (.leaf ⟨4464,0,0,2205,-8637⟩)) (.branch (.leaf ⟨4461,-492,2529,2659,-7382⟩) (.leaf ⟨4464,0,0,2578,-7869⟩) (.leaf ⟨4464,0,0,2948,-7428⟩) (.leaf ⟨4464,0,0,2895,-7899⟩)) (.branch (.leaf ⟨4464,0,0,2546,-8306⟩) (.leaf ⟨4464,0,0,2581,-8640⟩) (.leaf ⟨4464,0,0,2893,-8312⟩) (.leaf ⟨4464,0,0,2954,-8618⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00330 : BoxCovered ⟨⟨-2560,-2304⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,267,-8572⟩) (.leaf ⟨4464,0,0,318,-8730⟩) (.leaf ⟨4463,62,2094,672,-8681⟩) (.leaf ⟨4464,0,0,749,-8825⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,1079,-8763⟩) (.leaf ⟨4464,0,0,1178,-8893⟩) (.leaf ⟨4464,0,0,1484,-8820⟩) (.leaf ⟨4464,0,0,1604,-8934⟩)) (.branch (.leaf ⟨4464,0,0,1353,-8898⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,1791,-8926⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00331 : BoxCovered ⟨⟨-2304,-2048⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00332 : BoxCovered ⟨⟨-2560,-2304⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,1889,-8852⟩) (.leaf ⟨4464,0,0,2026,-8948⟩) (.leaf ⟨4464,0,0,2290,-8857⟩) (.leaf ⟨4464,0,0,2442,-8935⟩)) (.branch (.leaf ⟨4464,0,0,2220,-8926⟩) (.leaf ⟨4464,0,0,2449,-8826⟩) (.leaf ⟨4464,0,0,2641,-8899⟩) (.leaf ⟨4464,0,0,2866,-8792⟩)) (.branch (.leaf ⟨4464,0,0,2686,-8836⟩) (.leaf ⟨4464,0,0,2850,-8894⟩) (.leaf ⟨4464,0,0,3077,-8787⟩) (.leaf ⟨4464,0,0,3250,-8824⟩)) (.branch (.leaf ⟨4464,0,0,3052,-8845⟩) (.leaf ⟨4464,0,0,3269,-8732⟩) (.leaf ⟨4464,0,0,3450,-8764⟩) (.leaf ⟨4464,0,0,3658,-8646⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00333 : BoxCovered ⟨⟨-2304,-2048⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,3486,-8592⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,3859,-8509⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02000 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨4096,911,2083,5806,-3649⟩) (.leaf ⟨4127,958,2245,5513,-3344⟩) (.leaf ⟨4100,833,2105,5991,-3802⟩) (.leaf ⟨4131,873,2267,5722,-3516⟩)) (.outside) (.branch (.leaf ⟨4103,755,2123,6167,-3902⟩) (.leaf ⟨4135,789,2286,5935,-3672⟩) (.leaf ⟨4106,676,2138,6341,-3972⟩) (.leaf ⟨4138,704,2302,6149,-3804⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02001 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4159,1007,2419,5253,-3175⟩) (.leaf ⟨4191,1059,2609,5023,-3125⟩) (.leaf ⟨4163,916,2443,5453,-3308⟩) (.leaf ⟨4195,959,2633,5202,-3223⟩)) (.branch (.leaf ⟨4223,1112,2815,4817,-3161⟩) (.leaf ⟨4254,1166,3037,4638,-3263⟩) (.leaf ⟨4227,1004,2839,4975,-3234⟩) (.leaf ⟨4258,1048,3062,4780,-3322⟩)) (.branch (.leaf ⟨4166,824,2462,5664,-3432⟩) (.leaf ⟨4198,860,2653,5392,-3314⟩) (.leaf ⟨4170,731,2478,5879,-3537⟩) (.leaf ⟨4202,759,2669,5587,-3389⟩)) (.branch (.leaf ⟨4230,895,2860,5141,-3300⟩) (.leaf ⟨4262,929,3081,4926,-3373⟩) (.leaf ⟨4234,785,2875,5310,-3354⟩) (.leaf ⟨4266,808,3094,5074,-3415⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02002 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨4109,597,2151,6515,-4029⟩) (.leaf ⟨4141,618,2314,6361,-3901⟩) (.leaf ⟨4111,518,2160,6532,-4064⟩) (.leaf ⟨4143,532,2323,6569,-3954⟩)) (.outside) (.branch (.leaf ⟨4113,438,2165,6487,-4078⟩) (.leaf ⟨4145,445,2327,6709,-3934⟩) (.outside) (.leaf ⟨4148,355,2328,6629,-3837⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02003 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4173,639,2490,6095,-3614⟩) (.leaf ⟨4205,658,2681,5780,-3444⟩) (.leaf ⟨4175,545,2498,6300,-3653⟩) (.leaf ⟨4208,555,2687,5961,-3470⟩)) (.branch (.leaf ⟨4237,674,2884,5476,-3393⟩) (.leaf ⟨4270,683,3099,5219,-3445⟩) (.leaf ⟨4241,559,2887,5631,-3412⟩) (.leaf ⟨4273,553,3094,5355,-3463⟩)) (.branch (.leaf ⟨4178,449,2502,6477,-3644⟩) (.leaf ⟨4211,448,2687,6116,-3464⟩) (.leaf ⟨4180,349,2499,6595,-3586⟩) (.leaf ⟨4213,335,2678,6233,-3427⟩)) (.branch (.leaf ⟨4243,439,2881,5764,-3411⟩) (.leaf ⟨4275,413,3076,5475,-3468⟩) (.leaf ⟨4245,308,2861,5868,-3391⟩) (.leaf ⟨4276,257,3037,5574,-3462⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4286,1219,3275,4483,-3416⟩) (.leaf ⟨4318,1267,3525,4348,-3606⟩) (.leaf ⟨4291,1089,3298,4615,-3466⟩) (.leaf ⟨4322,1121,3543,4478,-3654⟩)) (.branch (.leaf ⟨4349,1297,3774,4225,-3827⟩) (.leaf ⟨4377,1293,3996,4111,-4073⟩) (.leaf ⟨4353,1130,3781,4358,-3873⟩) (.leaf ⟨4380,1100,3981,4250,-4120⟩)) (.branch (.leaf ⟨4295,957,3314,4751,-3510⟩) (.leaf ⟨4326,971,3551,4609,-3695⟩) (.leaf ⟨4299,820,3322,4887,-3547⟩) (.leaf ⟨4330,814,3546,4742,-3730⟩)) (.branch (.leaf ⟨4356,957,3772,4492,-3914⟩) (.leaf ⟨4382,897,3944,4390,-4161⟩) (.leaf ⟨4358,773,3743,4627,-3949⟩) (.leaf ⟨4383,680,3880,4531,-4196⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4402,1235,4155,4001,-4344⟩) (.leaf ⟨4421,1113,4218,3893,-4639⟩) (.leaf ⟨4403,1013,4109,4149,-4391⟩) (.leaf ⟨4420,857,4133,4052,-4687⟩)) (.branch (.leaf ⟨4434,924,4169,3786,-4960⟩) (.leaf ⟨4442,672,4004,3679,-5309⟩) (.leaf ⟨4431,632,4036,3957,-5008⟩) (.leaf ⟨4437,337,3814,3865,-5356⟩)) (.branch (.leaf ⟨4403,776,4033,4298,-4433⟩) (.leaf ⟨4418,582,4007,4212,-4728⟩) (.leaf ⟨4401,519,3919,4447,-4467⟩) (.leaf ⟨4413,280,3831,4371,-4762⟩)) (.branch (.leaf ⟨4426,313,3851,4129,-5049⟩) (.leaf ⟨4430,-36,3557,4051,-5396⟩) (.leaf ⟨4420,-44,3598,4301,-5082⟩) (.leaf ⟨4437,-455,3217,4238,-5426⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4302,678,3317,5020,-3575⟩) (.leaf ⟨4332,648,3523,4872,-3758⟩) (.leaf ⟨4304,527,3298,5147,-3594⟩) (.leaf ⟨4333,467,3477,4998,-3779⟩)) (.branch (.leaf ⟨4359,575,3689,4760,-3977⟩) (.leaf ⟨4381,443,3779,4671,-4224⟩) (.leaf ⟨4358,357,3601,4891,-3999⟩) (.leaf ⟨4377,177,3629,4809,-4247⟩)) (.branch (.leaf ⟨4305,360,3257,5264,-3605⟩) (.leaf ⟨4332,265,3399,5118,-3793⟩) (.leaf ⟨4304,171,3185,5366,-3609⟩) (.leaf ⟨4328,31,3276,5229,-3803⟩)) (.branch (.leaf ⟨4354,108,3466,5018,-4016⟩) (.leaf ⟨4377,-131,3416,4945,-4263⟩) (.leaf ⟨4359,-184,3267,5139,-4027⟩) (.leaf ⟨4389,-495,3116,5078,-4274⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4396,234,3755,4596,-4495⟩) (.leaf ⟨4408,-61,3588,4531,-4790⟩) (.leaf ⟨4393,-90,3525,4744,-4517⟩) (.leaf ⟨4417,-452,3261,4691,-4810⟩)) (.branch (.leaf ⟨4428,-449,3262,4474,-5107⟩) (.leaf ⟨4443,-926,2784,4425,-5449⟩) (.leaf ⟨4435,-912,2829,4646,-5125⟩) (.leaf ⟨4446,-1440,2264,4611,-5462⟩)) (.branch (.leaf ⟨4404,-467,3211,4891,-4532⟩) (.leaf ⟨4424,-905,2832,4849,-4823⟩) (.leaf ⟨4413,-910,2792,5036,-4542⟩) (.leaf ⟨4429,-1415,2301,5006,-4829⟩)) (.branch (.leaf ⟨4439,-1424,2300,4818,-5135⟩) (.leaf ⟨4447,-1962,1702,4796,-5468⟩) (.leaf ⟨4439,-1952,1719,4987,-5137⟩) (.leaf ⟨4445,-2429,1187,4979,-5465⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02020 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4149,260,2322,6514,-3736⟩) (.outside) (.leaf ⟨4150,151,2306,6401,-3643⟩)) (.outside) (.branch (.outside) (.leaf ⟨4151,-27,2251,6291,-3557⟩) (.outside) (.leaf ⟨4155,32,2309,6185,-3478⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02021 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4182,241,2487,6616,-3498⟩) (.leaf ⟨4214,209,2656,6301,-3365⟩) (.leaf ⟨4182,112,2459,6549,-3408⟩) (.leaf ⟨4213,58,2611,6318,-3291⟩)) (.branch (.leaf ⟨4245,158,2821,5935,-3358⟩) (.leaf ⟨4274,77,2968,5648,-3449⟩) (.leaf ⟨4245,-19,2752,5964,-3319⟩) (.leaf ⟨4284,-138,2858,5695,-3433⟩)) (.branch (.leaf ⟨4186,-52,2403,6443,-3327⟩) (.leaf ⟨4221,72,2675,6288,-3216⟩) (.leaf ⟨4189,6,2478,6328,-3255⟩) (.leaf ⟨4226,-23,2661,6218,-3151⟩)) (.branch (.leaf ⟨4255,45,2875,5957,-3281⟩) (.leaf ⟨4289,13,3090,5721,-3421⟩) (.leaf ⟨4264,-58,2858,5922,-3253⟩) (.leaf ⟨4302,-98,3071,5734,-3415⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02022 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4164,-49,2296,6081,-3405⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4201,-81,2463,6213,-3189⟩) (.leaf ⟨4239,-118,2643,6120,-3105⟩) (.leaf ⟨4214,-167,2444,6100,-3129⟩) (.leaf ⟨4253,-210,2622,6002,-3085⟩)) (.branch (.leaf ⟨4278,-159,2838,5872,-3242⟩) (.leaf ⟨4316,-207,3047,5745,-3418⟩) (.leaf ⟨4291,-259,2814,5828,-3248⟩) (.leaf ⟨4330,-315,3020,5769,-3428⟩)) (.branch (.leaf ⟨4228,-252,2423,5991,-3075⟩) (.leaf ⟨4266,-302,2598,5886,-3095⟩) (.leaf ⟨4241,-336,2398,5885,-3026⟩) (.leaf ⟨4280,-392,2570,5860,-3115⟩)) (.branch (.leaf ⟨4305,-358,2786,5822,-3263⟩) (.branch (.leaf ⟨4229,-378,2944,5803,-3392⟩) (.leaf ⟨4249,-411,3050,5801,-3482⟩) (.leaf ⟨4234,-430,2928,5829,-3395⟩) (.leaf ⟨4254,-2243,949,5833,-3484⟩)) (.branch (.leaf ⟨4201,-415,2715,5852,-3230⟩) (.leaf ⟨4220,-447,2811,5856,-3312⟩) (.leaf ⟨4205,-462,2699,5884,-3231⟩) (.leaf ⟨4225,-496,2794,5891,-3311⟩)) (.branch (.leaf ⟨4239,-481,2911,5862,-3396⟩) (.leaf ⟨4250,-2385,794,5870,-3484⟩) (.leaf ⟨4236,-2285,825,5900,-3395⟩) (.leaf ⟨4245,-2371,769,5910,-3481⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4304,-51,3070,5453,-3608⟩) (.leaf ⟨4340,-248,3091,5331,-3808⟩) (.leaf ⟨4321,-321,2895,5525,-3605⟩) (.leaf ⟨4355,-590,2821,5425,-3811⟩)) (.branch (.leaf ⟨4373,-536,2984,5256,-4034⟩) (.leaf ⟨4399,-928,2710,5208,-4280⟩) (.leaf ⟨4384,-961,2592,5366,-4038⟩) (.leaf ⟨4405,-1430,2191,5333,-4283⟩)) (.branch (.leaf ⟨4326,-24,3322,5584,-3605⟩) (.leaf ⟨4364,-67,3572,5511,-3813⟩) (.leaf ⟨4340,-143,3299,5638,-3607⟩) (.leaf ⟨4375,-1498,1948,5593,-3816⟩)) (.branch (.leaf ⟨4391,-1457,2084,5472,-4039⟩) (.leaf ⟨4407,-1958,1601,5454,-4282⟩) (.leaf ⟨4393,-1978,1505,5574,-4039⟩) (.branch (.leaf ⟨4332,-2206,1297,5538,-4222⟩) (.leaf ⟨4339,-2414,1085,5538,-4346⟩) (.leaf ⟨4329,-2413,1054,5594,-4221⟩) (.leaf ⟨4336,-2580,895,5597,-4343⟩)))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.leaf ⟨4445,356,3727,3574,-5686⟩) (.leaf ⟨4445,-31,3343,3473,-6093⟩) (.leaf ⟨4438,-33,3469,3776,-5732⟩) (.leaf ⟨4451,-478,3008,3693,-6136⟩)) (.branch (.leaf ⟨4455,-488,2861,3378,-6529⟩) (.leaf ⟨4462,-994,2314,3297,-6989⟩) (.leaf ⟨4459,-983,2459,3619,-6567⟩) (.leaf ⟨4464,0,0,3560,-7018⟩)) (.branch (.leaf ⟨4445,-466,3129,3978,-5769⟩) (.leaf ⟨4455,-965,2591,3913,-6169⟩) (.leaf ⟨4450,-945,2702,4181,-5796⟩) (.leaf ⟨4458,-1478,2108,4134,-6191⟩)) (.branch (.leaf ⟨4462,-1493,2002,3860,-6593⟩) (.leaf ⟨4464,0,0,3823,-7032⟩) (.leaf ⟨4463,-1988,1532,4100,-6606⟩) (.leaf ⟨4464,0,0,4086,-7031⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02101 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,3237,-7459⟩) (.leaf ⟨4464,0,0,3212,-7909⟩) (.leaf ⟨4464,0,0,3526,-7472⟩) (.leaf ⟨4464,0,0,3528,-7899⟩)) (.branch (.leaf ⟨4464,0,0,3238,-8295⟩) (.leaf ⟨4464,0,0,3322,-8570⟩) (.leaf ⟨4464,0,0,3580,-8254⟩) (.leaf ⟨4464,0,0,3685,-8494⟩)) (.branch (.leaf ⟨4464,0,0,3814,-7468⟩) (.leaf ⟨4464,0,0,3843,-7867⟩) (.leaf ⟨4464,0,0,4101,-7445⟩) (.leaf ⟨4464,0,0,4154,-7812⟩)) (.branch (.leaf ⟨4464,0,0,3918,-8187⟩) (.leaf ⟨4464,0,0,4041,-8391⟩) (.leaf ⟨4464,0,0,4251,-8093⟩) (.leaf ⟨4464,0,0,4388,-8258⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4453,-1459,2198,4384,-5814⟩) (.leaf ⟨4458,-1983,1603,4354,-6202⟩) (.leaf ⟨4453,-1974,1661,4585,-5822⟩) (.leaf ⟨4458,-2430,1148,4573,-6201⟩)) (.branch (.leaf ⟨4462,-2422,1113,4340,-6606⟩) (.leaf ⟨4464,0,0,4348,-7013⟩) (.leaf ⟨4461,-2761,796,4579,-6592⟩) (.branch (.leaf ⟨4430,-2874,671,4525,-6908⟩) (.leaf ⟨4432,-2966,577,4543,-7104⟩) (.leaf ⟨4429,-2979,583,4651,-6892⟩) (.leaf ⟨4431,-3052,507,4675,-7081⟩))) (.branch (.leaf ⟨4452,-2432,1174,4786,-5821⟩) (.leaf ⟨4456,-2774,809,4791,-6189⟩) (.branch (.leaf ⟨4405,-2622,978,4927,-5733⟩) (.leaf ⟨4408,-2778,816,4931,-5912⟩) (.leaf ⟨4403,-2778,819,5023,-5727⟩) (.leaf ⟨4406,-2902,697,5031,-5904⟩)) (.branch (.leaf ⟨4412,-2902,693,4939,-6094⟩) (.leaf ⟨4415,-2999,600,4951,-6278⟩) (.leaf ⟨4410,-2999,605,5043,-6082⟩) (.leaf ⟨4413,-3075,534,5060,-6262⟩))) (.branch (.branch (.leaf ⟨4422,-2893,684,4741,-6491⟩) (.leaf ⟨4424,-2988,589,4755,-6684⟩) (.leaf ⟨4420,-2995,594,4855,-6478⟩) (.leaf ⟨4423,-3070,520,4875,-6665⟩)) (.branch (.leaf ⟨4427,-3063,514,4776,-6872⟩) (.leaf ⟨4430,-3120,453,4805,-7054⟩) (.leaf ⟨4426,-3128,460,4901,-6847⟩) (.leaf ⟨4428,-3173,410,4935,-7022⟩)) (.branch (.leaf ⟨4418,-3074,527,4969,-6462⟩) (.leaf ⟨4421,-3133,468,4994,-6643⟩) (.leaf ⟨4416,-3134,476,5083,-6441⟩) (.leaf ⟨4420,-3180,427,5112,-6616⟩)) (.branch (.leaf ⟨4424,-3178,418,5025,-6819⟩) (.leaf ⟨4427,-3214,374,5064,-6985⟩) (.leaf ⟨4422,-3216,384,5148,-6785⟩) (.leaf ⟨4425,-3244,345,5192,-6943⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02103 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1152,1280⟩⟩ :=
  covered_branch box021030 box021031 box021032 box021033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,3461,-8710⟩) (.leaf ⟨4464,0,0,3639,-8727⟩) (.leaf ⟨4464,0,0,3836,-8605⟩) (.leaf ⟨4464,0,0,4016,-8600⟩)) (.branch (.leaf ⟨4464,0,0,3835,-8654⟩) (.leaf ⟨4464,0,0,4031,-8534⟩) (.leaf ⟨4464,0,0,4205,-8517⟩) (.leaf ⟨4464,0,0,4387,-8395⟩)) (.branch (.leaf ⟨4464,0,0,4200,-8470⟩) (.leaf ⟨4464,0,0,4378,-8444⟩) (.leaf ⟨4464,0,0,4552,-8306⟩) (.leaf ⟨4464,0,0,4725,-8259⟩)) (.branch (.leaf ⟨4464,0,0,4557,-8351⟩) (.leaf ⟨4464,0,0,4724,-8229⟩) (.leaf ⟨4464,0,0,4892,-8157⟩) (.leaf ⟨4464,0,0,5040,-8036⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,4214,-8402⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,4552,-8269⟩) (.leaf ⟨4464,0,0,4695,-8166⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,4869,-8111⟩) (.leaf ⟨4464,0,0,4992,-8021⟩) (.leaf ⟨4464,0,0,5165,-7927⟩) (.leaf ⟨4464,0,0,5267,-7851⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1152,1280⟩⟩ :=
  covered_branch box021120 box021121 box021122 box021123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,5439,-7716⟩) (.leaf ⟨4464,0,0,5519,-7655⟩) (.leaf ⟨4464,0,0,5687,-7479⟩) (.leaf ⟨4464,0,0,5745,-7433⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,5784,-7438⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4460,-2997,-19,5842,-7315⟩) (.leaf ⟨4461,-2948,-28,5869,-7282⟩) (.leaf ⟨4460,-2978,-42,5949,-7174⟩) (.leaf ⟨4461,-2926,-51,5970,-7144⟩)) (.leaf ⟨4464,0,0,5945,-7184⟩) (.branch (.leaf ⟨4460,-2955,-66,6048,-7027⟩) (.leaf ⟨4461,-2900,-76,6064,-7000⟩) (.leaf ⟨4460,-2929,-92,6139,-6872⟩) (.leaf ⟨4461,-2871,-102,6149,-6850⟩)) (.branch (.leaf ⟨4462,-2842,-83,6074,-6987⟩) (.leaf ⟨4463,-2779,-86,0,0⟩) (.leaf ⟨4462,-2809,-109,6154,-6840⟩) (.leaf ⟨4463,-2743,-112,0,0⟩))) (.branch (.leaf ⟨4464,0,0,5964,-7208⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,6114,-6950⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1280,1408⟩⟩ :=
  covered_branch box021200 box021201 box021202 box021203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02121 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1280,1408⟩⟩ :=
  covered_branch box021210 box021211 box021212 box021213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02122 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1408,1536⟩⟩ :=
  covered_branch box021220 box021221 box021222 box021223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02123 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1408,1536⟩⟩ :=
  covered_branch box021230 box021231 box021232 box021233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02130 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1280,1408⟩⟩ :=
  covered_branch box021300 box021301 box021302 box021303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02131 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1280,1408⟩⟩ :=
  covered_branch box021310 box021311 box021312 box021313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02132 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1408,1536⟩⟩ :=
  covered_branch box021320 box021321 box021322 box021323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02133 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1408,1536⟩⟩ :=
  covered_branch box021330 box021331 box021332 box021333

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
  ⟨(.branch (.outside) (.branch (.branch (.leaf ⟨4139,-2025,438,6500,-3078⟩) (.leaf ⟨4150,-2072,411,6531,-3144⟩) (.outside) (.leaf ⟨4146,-2076,350,6564,-3128⟩)) (.branch (.leaf ⟨4161,-2122,370,6563,-3213⟩) (.leaf ⟨4171,-2178,298,6598,-3285⟩) (.leaf ⟨4156,-2140,260,6598,-3196⟩) (.leaf ⟨4165,-2211,130,6634,-3266⟩)) (.branch (.outside) (.leaf ⟨4141,-2107,213,6597,-3112⟩) (.outside) (.leaf ⟨4134,-2155,18,6630,-3094⟩)) (.branch (.leaf ⟨4150,-2183,73,6632,-3178⟩) (.leaf ⟨4164,-2259,-94,6670,-3247⟩) (.leaf ⟨4150,-2080,328,6666,-3160⟩) (.leaf ⟨4161,-2124,305,6705,-3228⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨4135,-2025,328,6661,-3076⟩) (.outside) (.outside)) (.branch (.leaf ⟨4146,-2069,306,6699,-3141⟩) (.leaf ⟨4158,-2113,283,6739,-3208⟩) (.leaf ⟨4143,-2058,284,6732,-3121⟩) (.leaf ⟨4154,-2101,261,6773,-3187⟩)) (.outside) (.branch (.leaf ⟨4139,-2046,262,6763,-3101⟩) (.leaf ⟨4151,-2090,240,6806,-3165⟩) (.leaf ⟨4135,-2035,241,6795,-3080⟩) (.leaf ⟨4147,-2078,218,6838,-3143⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02222 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1920,2048⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02223 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨4132,-2024,219,6825,-3058⟩) (.leaf ⟨4144,-2067,197,6870,-3120⟩) (.outside) (.leaf ⟨4141,-2055,175,6901,-3097⟩)) (.outside) (.branch (.outside) (.leaf ⟨4137,-2044,154,6932,-3073⟩) (.outside) (.leaf ⟨4134,-2032,133,6962,-3049⟩))) (.outside) (.outside)), by decide +kernel⟩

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
  covered_branch box022330 box022331 box022332 box022333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02300 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1536,1664⟩⟩ :=
  covered_branch box023000 box023001 box023002 box023003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02301 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1536,1664⟩⟩ :=
  covered_branch box023010 box023011 box023012 box023013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02302 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1664,1792⟩⟩ :=
  covered_branch box023020 box023021 box023022 box023023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02303 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1664,1792⟩⟩ :=
  covered_branch box023030 box023031 box023032 box023033

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02310 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1536,1664⟩⟩ :=
  covered_branch box023100 box023101 box023102 box023103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02311 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1536,1664⟩⟩ :=
  covered_branch box023110 box023111 box023112 box023113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02312 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1664,1792⟩⟩ :=
  covered_branch box023120 box023121 box023122 box023123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02313 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1664,1792⟩⟩ :=
  covered_branch box023130 box023131 box023132 box023133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1792,1920⟩⟩ :=
  covered_branch box023200 box023201 box023202 box023203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1792,1920⟩⟩ :=
  covered_branch box023210 box023211 box023212 box023213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1920,2048⟩⟩ :=
  covered_branch box023220 box023221 box023222 box023223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1920,2048⟩⟩ :=
  covered_branch box023230 box023231 box023232 box023233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02330 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1792,1920⟩⟩ :=
  covered_branch box023300 box023301 box023302 box023303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02331 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1792,1920⟩⟩ :=
  covered_branch box023310 box023311 box023312 box023313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02332 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1920,2048⟩⟩ :=
  covered_branch box023320 box023321 box023322 box023323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02333 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1920,2048⟩⟩ :=
  covered_branch box023330 box023331 box023332 box023333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03020 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03021 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03022 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03023 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1536,1664⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,-56,-999,0,0⟩) (.leaf ⟨4464,-92,-1200,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1536,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1664,1792⟩⟩ :=
  covered_branch box032020 box032021 box032022 box032023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1664,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4463,2187,366,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4463,2324,386,0,0⟩) (.leaf ⟨4463,2522,717,0,0⟩) (.leaf ⟨4462,2459,408,0,0⟩) (.leaf ⟨4462,2655,750,0,0⟩)) (.branch (.leaf ⟨4463,2724,1066,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4463,2853,1112,0,0⟩) (.leaf ⟨4463,3055,1493,0,0⟩))) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4463,3136,1824,0,0⟩) (.leaf ⟨4463,3345,2233,0,0⟩) (.leaf ⟨4463,3258,1895,0,0⟩) (.leaf ⟨4462,3464,2316,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03220 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1792,1920⟩⟩ :=
  covered_branch box032200 box032201 box032202 box032203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03221 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1792,1920⟩⟩ :=
  covered_branch box032210 box032211 box032212 box032213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03222 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1920,2048⟩⟩ :=
  covered_branch box032220 box032221 box032222 box032223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03223 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1920,2048⟩⟩ :=
  covered_branch box032230 box032231 box032232 box032233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03230 : BoxCovered ⟨⟨-1536,-1280⟩,⟨1792,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,-471,-7432⟩) (.leaf ⟨4464,0,0,-815,-8505⟩) (.leaf ⟨4464,0,0,-971,-7287⟩) (.leaf ⟨4464,0,0,-1290,-8372⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-1622,-9536⟩) (.leaf ⟨4464,0,0,-1971,-10784⟩)) (.branch (.leaf ⟨4464,0,0,-1465,-7142⟩) (.leaf ⟨4464,0,0,-1755,-8233⟩) (.branch (.leaf ⟨4448,4486,4387,0,0⟩) (.leaf ⟨4444,4556,4788,0,0⟩) (.leaf ⟨4445,4506,4464,0,0⟩) (.leaf ⟨4442,4557,4843,0,0⟩)) (.leaf ⟨4464,0,0,-2213,-8087⟩)) (.branch (.leaf ⟨4464,0,0,-2051,-9399⟩) (.leaf ⟨4462,4496,5733,-2345,-10648⟩) (.leaf ⟨4464,0,0,-2470,-9248⟩) (.leaf ⟨4457,4407,5680,-2689,-10494⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03231 : BoxCovered ⟨⟨-1280,-1024⟩,⟨1792,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4460,4437,6235,0,0⟩) (.leaf ⟨4460,4475,5985,0,0⟩) (.leaf ⟨4455,4345,6181,0,0⟩)) (.branch (.leaf ⟨4456,4274,6423,0,0⟩) (.leaf ⟨4453,4047,6580,0,0⟩) (.leaf ⟨4452,4194,6375,0,0⟩) (.leaf ⟨4449,3998,6549,0,0⟩)) (.branch (.leaf ⟨4455,4381,5927,0,0⟩) (.leaf ⟨4450,4251,6121,0,0⟩) (.leaf ⟨4450,4287,5867,0,0⟩) (.leaf ⟨4445,4156,6057,0,0⟩)) (.branch (.leaf ⟨4447,4106,6314,0,0⟩) (.leaf ⟨4445,3929,6498,0,0⟩) (.leaf ⟨4442,4013,6248,0,0⟩) (.leaf ⟨4440,3847,6434,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03232 : BoxCovered ⟨⟨-1536,-1280⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4443,4516,4532,0,0⟩) (.leaf ⟨4439,4550,4887,0,0⟩) (.leaf ⟨4440,4518,4591,0,0⟩) (.leaf ⟨4436,4535,4921,0,0⟩)) (.leaf ⟨4464,0,0,-2665,-7935⟩) (.branch (.leaf ⟨4438,4513,4642,0,0⟩) (.leaf ⟨4433,4515,4945,0,0⟩) (.leaf ⟨4435,4502,4683,0,0⟩) (.leaf ⟨4430,4489,4959,0,0⟩)) (.leaf ⟨4464,0,0,-3112,-7780⟩)) (.branch (.leaf ⟨4460,4431,5442,-2859,-9093⟩) (.leaf ⟨4451,4318,5623,-3020,-10323⟩) (.leaf ⟨4454,4347,5390,-3231,-8931⟩) (.leaf ⟨4446,4230,5564,-3352,-10134⟩)) (.branch (.branch (.leaf ⟨4432,4485,4716,0,0⟩) (.leaf ⟨4427,4461,4965,0,0⟩) (.leaf ⟨4428,4463,4740,0,0⟩) (.leaf ⟨4423,4429,4964,0,0⟩)) (.leaf ⟨4459,4375,5159,-3520,-7634⟩) (.branch (.leaf ⟨4425,4437,4756,0,0⟩) (.leaf ⟨4420,4395,4957,0,0⟩) (.leaf ⟨4421,4408,4764,0,0⟩) (.leaf ⟨4416,4360,4944,0,0⟩)) (.leaf ⟨4453,4298,5110,-3907,-7491⟩)) (.branch (.leaf ⟨4448,4264,5334,-3596,-8760⟩) (.leaf ⟨4440,4144,5503,-3674,-9933⟩) (.leaf ⟨4442,4182,5275,-3952,-8585⟩) (.leaf ⟨4433,4059,5441,-3984,-9724⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03233 : BoxCovered ⟨⟨-1280,-1024⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4445,4195,5805,-3197,-11611⟩) (.leaf ⟨4440,4063,5990,0,0⟩) (.leaf ⟨4439,4105,5741,-3471,-11390⟩) (.leaf ⟨4434,3971,5922,0,0⟩)) (.branch (.leaf ⟨4437,3920,6177,0,0⟩) (.leaf ⟨4435,3760,6363,0,0⟩) (.leaf ⟨4431,3828,6105,0,0⟩) (.leaf ⟨4430,3671,6288,0,0⟩)) (.branch (.leaf ⟨4433,4016,5676,-3743,-11151⟩) (.leaf ⟨4428,3881,5852,0,0⟩) (.leaf ⟨4427,3930,5610,-4012,-10898⟩) (.leaf ⟨4422,3793,5782,0,0⟩)) (.branch (.leaf ⟨4426,3737,6031,0,0⟩) (.leaf ⟨4425,3582,6211,0,0⟩) (.leaf ⟨4420,3648,5957,0,0⟩) (.leaf ⟨4419,3494,6133,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0000 : BoxCovered ⟨⟨-4096,-3584⟩,⟨0,256⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3939,2196,78,3933,-85⟩) (.leaf ⟨4002,2533,91,3573,-95⟩) (.leaf ⟨3958,2184,233,3942,-254⟩) (.leaf ⟨4020,2519,273,3585,-286⟩)) (.branch (.leaf ⟨4066,2929,107,3167,-108⟩) (.leaf ⟨4129,2947,72,2705,-123⟩) (.leaf ⟨4083,2912,321,3181,-324⟩) (.leaf ⟨4145,2942,217,2722,-369⟩)) (.branch (.leaf ⟨3977,2160,387,3962,-421⟩) (.leaf ⟨4039,2490,453,3608,-474⟩) (.leaf ⟨3998,2123,538,3991,-587⟩) (.leaf ⟨4060,2447,630,3643,-661⟩)) (.branch (.leaf ⟨4102,2877,532,3209,-538⟩) (.leaf ⟨4164,2934,362,2755,-613⟩) (.leaf ⟨4122,2825,740,3250,-748⟩) (.leaf ⟨4185,3270,871,2804,-853⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0001 : BoxCovered ⟨⟨-3584,-3072⟩,⟨0,256⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4185,3245,77,0,0⟩) (.leaf ⟨4235,3559,81,0,0⟩) (.leaf ⟨4199,3240,230,0,0⟩) (.leaf ⟨4248,3555,242,0,0⟩)) (.leaf ⟨4409,4059,173,0,0⟩) (.branch (.leaf ⟨4216,3232,383,2236,-704⟩) (.leaf ⟨4264,3547,404,0,0⟩) (.leaf ⟨4238,3220,537,2295,-979⟩) (.leaf ⟨4284,3536,565,0,0⟩)) (.branch (.leaf ⟨4307,3878,423,0,0⟩) (.leaf ⟨4345,4224,441,0,0⟩) (.leaf ⟨4325,3867,592,0,0⟩) (.leaf ⟨4361,4213,618,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0002 : BoxCovered ⟨⟨-4096,-3584⟩,⟨256,512⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4019,2075,685,4029,-750⟩) (.leaf ⟨4081,2390,802,3688,-843⟩) (.branch (.leaf ⟨3900,1963,762,4142,-845⟩) (.leaf ⟨3929,2104,824,3984,-895⟩) (.leaf ⟨3907,1932,829,4167,-922⟩) (.leaf ⟨3935,2070,897,4011,-975⟩)) (.leaf ⟨4102,2319,969,3745,-1022⟩)) (.branch (.leaf ⟨4143,2757,942,3304,-955⟩) (.leaf ⟨4206,3189,1109,2869,-1088⟩) (.leaf ⟨4165,2673,1137,3371,-1156⟩) (.leaf ⟨4228,3088,1338,2949,-1317⟩)) (.branch (.branch (.leaf ⟨3914,1898,895,4194,-997⟩) (.leaf ⟨3943,2034,968,4040,-1055⟩) (.leaf ⟨3921,1862,960,4223,-1073⟩) (.leaf ⟨3950,1995,1038,4072,-1133⟩)) (.branch (.leaf ⟨3973,2180,1047,3878,-1118⟩) (.leaf ⟨4005,2339,1134,3707,-1187⟩) (.leaf ⟨3980,2138,1122,3913,-1201⟩) (.leaf ⟨4012,2292,1215,3744,-1275⟩)) (.branch (.leaf ⟨3928,1824,1023,4254,-1146⟩) (.leaf ⟨3957,1953,1106,4106,-1211⟩) (.leaf ⟨3935,1783,1084,4287,-1218⟩) (.leaf ⟨3964,1908,1172,4142,-1287⟩)) (.branch (.leaf ⟨3987,2092,1196,3949,-1282⟩) (.leaf ⟨4018,2242,1294,3784,-1361⟩) (.leaf ⟨3994,2044,1267,3988,-1362⟩) (.leaf ⟨4025,2189,1371,3826,-1445⟩))) (.branch (.leaf ⟨4187,2574,1324,3451,-1351⟩) (.leaf ⟨4249,2969,1557,3044,-1537⟩) (.branch (.leaf ⟨4050,2404,1401,3609,-1447⟩) (.leaf ⟨4082,2579,1518,3424,-1540⟩) (.leaf ⟨4057,2347,1484,3655,-1536⟩) (.leaf ⟨4089,2517,1608,3474,-1635⟩)) (.branch (.leaf ⟨4114,2769,1646,3227,-1642⟩) (.leaf ⟨4147,2973,1786,3018,-1754⟩) (.leaf ⟨4121,2700,1743,3282,-1742⟩) (.leaf ⟨4153,2898,1890,3078,-1860⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0003 : BoxCovered ⟨⟨-3584,-3072⟩,⟨256,512⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4262,3203,691,2373,-1247⟩) (.leaf ⟨4307,3520,728,1805,-1439⟩) (.leaf ⟨4290,3182,846,2469,-1508⟩) (.leaf ⟨4333,3500,890,1920,-1738⟩)) (.branch (.leaf ⟨4347,3852,762,0,0⟩) (.leaf ⟨4381,4199,794,0,0⟩) (.leaf ⟨4371,3834,932,1289,-2016⟩) (.leaf ⟨4404,4181,971,558,-2351⟩)) (.branch (.leaf ⟨4313,3431,1836,2582,-1760⟩) (.leaf ⟨4362,3477,1054,2056,-2026⟩) (.branch (.leaf ⟨4180,3195,1938,2795,-1876⟩) (.leaf ⟨4212,3432,2105,2557,-2009⟩) (.leaf ⟨4186,3112,2052,2860,-1989⟩) (.leaf ⟨4218,3342,2228,2629,-2130⟩)) (.leaf ⟨4394,3450,1218,2211,-2300⟩)) (.branch (.leaf ⟨4398,3812,1103,1453,-2347⟩) (.leaf ⟨4429,4160,1148,758,-2735⟩) (.leaf ⟨4429,3787,1274,1640,-2661⟩) (.leaf ⟨4457,4137,1326,984,-3097⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0020 : BoxCovered ⟨⟨-4096,-3584⟩,⟨512,768⟩⟩ :=
  covered_branch box00200 box00201 box00202 box00203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0021 : BoxCovered ⟨⟨-3584,-3072⟩,⟨512,768⟩⟩ :=
  covered_branch box00210 box00211 box00212 box00213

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
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,534,-4017⟩) (.leaf ⟨4464,0,0,-271,-4722⟩) (.leaf ⟨4464,0,0,866,-4376⟩) (.leaf ⟨4464,0,0,134,-5134⟩)) (.branch (.leaf ⟨4464,0,0,-1187,-5577⟩) (.leaf ⟨4464,0,0,-2117,-6498⟩) (.leaf ⟨4464,0,0,-687,-6046⟩) (.leaf ⟨4464,0,0,-1492,-7017⟩)) (.branch (.leaf ⟨4464,0,0,1220,-4703⟩) (.leaf ⟨4464,0,0,564,-5504⟩) (.branch (.leaf ⟨4430,3013,3892,1638,-4741⟩) (.leaf ⟨4443,2928,3788,1355,-5118⟩) (.leaf ⟨4436,2807,3996,1820,-4874⟩) (.leaf ⟨4447,2705,3887,1555,-5258⟩)) (.branch (.leaf ⟨4453,2846,3668,1057,-5531⟩) (.leaf ⟨4461,2760,3539,744,-5984⟩) (.leaf ⟨4456,2600,3757,1277,-5680⟩) (.leaf ⟨4464,0,0,986,-6140⟩))) (.branch (.leaf ⟨4464,0,0,-157,-6461⟩) (.leaf ⟨4464,0,0,-832,-7464⟩) (.leaf ⟨4464,0,0,398,-6820⟩) (.leaf ⟨4464,0,0,-144,-7835⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0031 : BoxCovered ⟨⟨-2560,-2048⟩,⟨512,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-1971,-7662⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,-1170,-8113⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-346,-8468⟩) (.leaf ⟨4464,0,0,-131,-8578⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨768,1024⟩⟩ :=
  covered_branch box00320 box00321 box00322 box00323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0033 : BoxCovered ⟨⟨-2560,-2048⟩,⟨768,1024⟩⟩ :=
  covered_branch box00330 box00331 box00332 box00333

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
  covered_branch box02110 box02111 box02112 box02113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0212 : BoxCovered ⟨⟨-3072,-2560⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02120 box02121 box02122 box02123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0213 : BoxCovered ⟨⟨-2560,-2048⟩,⟨1280,1536⟩⟩ :=
  covered_branch box02130 box02131 box02132 box02133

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
theorem box0300 : BoxCovered ⟨⟨-2048,-1536⟩,⟨1024,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0301 : BoxCovered ⟨⟨-1536,-1024⟩,⟨1024,1280⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0302 : BoxCovered ⟨⟨-2048,-1536⟩,⟨1280,1536⟩⟩ :=
  covered_branch box03020 box03021 box03022 box03023

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0303 : BoxCovered ⟨⟨-1536,-1024⟩,⟨1280,1536⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0320 : BoxCovered ⟨⟨-2048,-1536⟩,⟨1536,1792⟩⟩ :=
  covered_branch box03200 box03201 box03202 box03203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0321 : BoxCovered ⟨⟨-1536,-1024⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0322 : BoxCovered ⟨⟨-2048,-1536⟩,⟨1792,2048⟩⟩ :=
  covered_branch box03220 box03221 box03222 box03223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0323 : BoxCovered ⟨⟨-1536,-1024⟩,⟨1792,2048⟩⟩ :=
  covered_branch box03230 box03231 box03232 box03233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box000 : BoxCovered ⟨⟨-4096,-3072⟩,⟨0,512⟩⟩ :=
  covered_branch box0000 box0001 box0002 box0003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box001 : BoxCovered ⟨⟨-3072,-2048⟩,⟨0,512⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4461,4780,188,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4378,4584,459,0,0⟩) (.leaf ⟨4405,4959,478,0,0⟩) (.leaf ⟨4393,4573,643,0,0⟩) (.leaf ⟨4419,4946,676,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4410,4559,826,0,0⟩) (.leaf ⟨4435,4907,945,0,0⟩) (.leaf ⟨4431,4541,1010,0,0⟩) (.leaf ⟨4453,4787,1372,0,0⟩)) (.branch (.leaf ⟨4455,5294,936,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4454,4354,2075,-47,-3206⟩) (.leaf ⟨4464,0,0,-983,-3783⟩) (.leaf ⟨4464,0,0,229,-3626⟩) (.leaf ⟨4464,0,0,-645,-4271⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-1650,-5057⟩) (.leaf ⟨4464,0,0,0,0⟩))) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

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
  covered_branch box0300 box0301 box0302 box0303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box031 : BoxCovered ⟨⟨-1024,0⟩,⟨1024,1536⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4450,-4095,2,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4460,-4092,7,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032 : BoxCovered ⟨⟨-2048,-1024⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0320 box0321 box0322 box0323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box033 : BoxCovered ⟨⟨-1024,0⟩,⟨1536,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4459,129,4481,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-4139,-19072⟩) (.leaf ⟨4464,0,0,-3552,-22660⟩)) (.branch (.leaf ⟨4454,-1515,3703,0,0⟩) (.leaf ⟨4442,-4107,41,0,0⟩) (.leaf ⟨4452,-1118,4331,0,0⟩) (.leaf ⟨4441,-4106,50,0,0⟩)) (.branch (.leaf ⟨4464,0,0,-4035,-18003⟩) (.leaf ⟨4464,0,0,-2724,-21127⟩) (.leaf ⟨4464,0,0,-3891,-16806⟩) (.leaf ⟨4464,0,0,-1662,-19238⟩)) (.branch (.leaf ⟨4448,-833,4809,0,0⟩) (.leaf ⟨4439,-4104,61,0,0⟩) (.leaf ⟨4444,-674,5134,0,0⟩) (.leaf ⟨4437,-4102,74,0,0⟩))) (.branch (.leaf ⟨4446,-4082,38,0,0⟩) (.leaf ⟨4429,-4063,14,0,0⟩) (.leaf ⟨4443,-4071,53,0,0⟩) (.leaf ⟨4424,-4047,20,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00 : BoxCovered ⟨⟨-4096,-2048⟩,⟨0,1024⟩⟩ :=
  covered_branch box000 box001 box002 box003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box01 : BoxCovered ⟨⟨-2048,0⟩,⟨0,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4457,-4096,0,0,0⟩) (.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩)), by decide +kernel⟩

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

end EHP.Certificates.SepticCriticalPairs.Full
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.Full.caps j := by unfold EHP.Certificates.SepticCriticalPairs.Full.caps; split <;> norm_num
  have inside : (⟨⟨-4096,0⟩,⟨0,2048⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.Full.box0
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.Full.caps, Finset.sum_range_succ] at h ⊢
  exact h

