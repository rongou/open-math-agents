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
theorem box1230 : BoxCovered ⟨⟨1024,1536⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4463,6484,8029,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1231 : BoxCovered ⟨⟨1536,2048⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4413,3388,9958,0,0⟩) (.leaf ⟨4388,3427,10805,0,0⟩) (.leaf ⟨4430,5024,9637,0,0⟩) (.leaf ⟨4416,-751,10906,0,0⟩)) (.branch (.leaf ⟨4381,-2113,10199,0,0⟩) (.leaf ⟨4344,-2724,9097,0,0⟩) (.leaf ⟨4378,-1569,9843,0,0⟩) (.leaf ⟨4342,-2209,8824,0,0⟩)) (.branch (.leaf ⟨4451,7166,9381,0,0⟩) (.leaf ⟨4413,-238,10445,0,0⟩) (.leaf ⟨4464,0,0,-10625,-11862⟩) (.leaf ⟨4419,226,9981,0,0⟩)) (.branch (.leaf ⟨4375,-1069,9477,0,0⟩) (.leaf ⟨4340,-1730,8537,0,0⟩) (.leaf ⟨4371,-612,9103,0,0⟩) (.leaf ⟨4337,-1288,8239,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1232 : BoxCovered ⟨⟨1024,1536⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-11649,-10139⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-11840,-9052⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4456,11957,78,0,0⟩)) (.branch (.leaf ⟨4464,0,0,-12117,-6938⟩) (.leaf ⟨4464,0,0,-11766,-8127⟩) (.leaf ⟨4464,0,0,-11873,-6067⟩) (.leaf ⟨4464,0,0,-11531,-7331⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1233 : BoxCovered ⟨⟨1536,2048⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,-10966,-10831⟩) (.leaf ⟨4434,643,9520,-9773,-11275⟩) (.leaf ⟨4464,0,0,-11046,-9905⟩) (.leaf ⟨4450,1017,9062,-9860,-10449⟩)) (.branch (.leaf ⟨4369,-194,8725,-8374,-11379⟩) (.leaf ⟨4333,-880,7934,-7044,-11211⟩) (.leaf ⟨4375,185,8346,-8475,-10642⟩) (.leaf ⟨4329,-505,7624,-7180,-10571⟩)) (.branch (.leaf ⟨4464,0,0,-10959,-9071⟩) (.leaf ⟨4456,9646,8436,-9800,-9682⟩) (.leaf ⟨4464,0,0,-10759,-8322⟩) (.leaf ⟨4438,9451,7466,-9645,-8976⟩)) (.branch (.leaf ⟨4392,529,7968,-8485,-9952⟩) (.leaf ⟨4326,-161,7311,-7255,-9968⟩) (.leaf ⟨4393,7549,7913,-8425,-9311⟩) (.leaf ⟨4333,153,6997,-7280,-9405⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1310 : BoxCovered ⟨⟨3072,3584⟩,⟨1024,1280⟩⟩ :=
  ⟨(.branch (.leaf ⟨4278,-4533,-129,0,0⟩) (.leaf ⟨4334,-5358,-104,0,0⟩) (.leaf ⟨4290,-4196,74,0,0⟩) (.branch (.leaf ⟨3910,-5097,432,0,0⟩) (.leaf ⟨3870,-4766,-111,0,0⟩) (.leaf ⟨3921,-4821,581,0,0⟩) (.leaf ⟨3859,-4512,61,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1311 : BoxCovered ⟨⟨3584,4096⟩,⟨1024,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3961,-4880,-1043,0,0⟩) (.leaf ⟨4005,-4375,-1535,0,0⟩) (.leaf ⟨3936,-4625,-816,0,0⟩) (.leaf ⟨3976,-4157,-1276,0,0⟩)) (.branch (.leaf ⟨4039,-3805,-1936,0,0⟩) (.outside) (.leaf ⟨4009,-3637,-1651,0,0⟩) (.outside)) (.branch (.leaf ⟨3910,-4385,-605,0,0⟩) (.leaf ⟨3949,-3953,-1038,0,0⟩) (.leaf ⟨3884,-4158,-409,0,0⟩) (.leaf ⟨3912,-5047,-249,0,0⟩)) (.branch (.leaf ⟨3979,-3478,-1393,0,0⟩) (.outside) (.leaf ⟨3951,-3326,-1158,0,0⟩) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1312 : BoxCovered ⟨⟨3072,3584⟩,⟨1280,1536⟩⟩ :=
  ⟨(.branch (.leaf ⟨4343,-3879,274,-152,-6473⟩) (.branch (.leaf ⟨3933,-4556,719,0,0⟩) (.leaf ⟨3873,-4269,221,0,0⟩) (.leaf ⟨3945,-4300,847,0,0⟩) (.leaf ⟨3886,-4036,368,0,0⟩)) (.branch (.leaf ⟨4043,-4430,2018,0,0⟩) (.leaf ⟨4003,-4259,1470,0,0⟩) (.leaf ⟨4052,-4150,2089,0,0⟩) (.leaf ⟨4013,-4000,1559,0,0⟩)) (.branch (.leaf ⟨3956,-4053,965,0,0⟩) (.leaf ⟨3899,-3812,503,0,0⟩) (.leaf ⟨3966,-3816,1071,0,0⟩) (.leaf ⟨3912,-3598,627,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1313 : BoxCovered ⟨⟨3584,4096⟩,⟨1280,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3858,-3942,-229,0,0⟩) (.leaf ⟨3865,-4739,3,0,0⟩) (.leaf ⟨3832,-3735,-62,0,0⟩) (.leaf ⟨3865,-3401,-437,0,0⟩)) (.branch (.leaf ⟨3915,-4240,-543,0,0⟩) (.outside) (.leaf ⟨3867,-4000,-298,0,0⟩) (.outside)) (.branch (.leaf ⟨3831,-3537,90,0,0⟩) (.leaf ⟨3837,-3232,-270,0,0⟩) (.leaf ⟨3847,-3347,229,0,0⟩) (.leaf ⟨3809,-3069,-118,0,0⟩)) (.branch (.leaf ⟨3821,-3768,-79,0,0⟩) (.outside) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1320 : BoxCovered ⟨⟨2048,2560⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4308,-3183,8065,0,0⟩) (.leaf ⟨4241,7,12354,0,0⟩) (.leaf ⟨4308,-2700,7860,0,0⟩) (.leaf ⟨4243,652,11624,0,0⟩)) (.branch (.leaf ⟨4223,-1278,10991,0,0⟩) (.leaf ⟨4206,-2264,9680,0,0⟩) (.leaf ⟨4193,-645,10423,0,0⟩) (.leaf ⟨4180,-1655,9245,0,0⟩)) (.branch (.leaf ⟨4306,-2248,7639,0,0⟩) (.leaf ⟨4243,1212,10897,0,0⟩) (.leaf ⟨4305,-1826,7406,0,0⟩) (.leaf ⟨4241,1691,10181,0,0⟩)) (.branch (.leaf ⟨4162,-83,9849,0,0⟩) (.leaf ⟨4152,-1105,8798,0,0⟩) (.leaf ⟨4158,412,9274,0,0⟩) (.leaf ⟨4123,-613,8345,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1321 : BoxCovered ⟨⟨2560,3072⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4180,-4003,4646,0,0⟩) (.leaf ⟨4151,-4038,3948,0,0⟩) (.leaf ⟨4169,-2427,8114,0,0⟩) (.leaf ⟨4155,-3708,3937,0,0⟩)) (.branch (.leaf ⟨4121,-4026,3303,0,0⟩) (.leaf ⟨4092,-3971,2704,0,0⟩) (.leaf ⟨4127,-3720,3314,0,0⟩) (.leaf ⟨4096,-3688,2736,0,0⟩)) (.branch (.leaf ⟨4144,-1900,7773,0,0⟩) (.leaf ⟨4136,-2502,6789,0,0⟩) (.leaf ⟨4118,-1420,7422,0,0⟩) (.leaf ⟨4113,-2042,6524,0,0⟩)) (.branch (.leaf ⟨4127,-2944,5855,0,0⟩) (.leaf ⟨4102,-3415,2757,-1669,-7395⟩) (.leaf ⟨4106,-2508,5664,-2083,-7855⟩) (.leaf ⟨4099,-2840,4848,-1926,-7340⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1322 : BoxCovered ⟨⟨2048,2560⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4302,-1433,7163,-5856,-10856⟩) (.leaf ⟨4238,2096,9480,0,0⟩) (.leaf ⟨4298,-1069,6913,-6044,-10320⟩) (.leaf ⟨4235,2434,8799,-5092,-9955⟩)) (.branch (.leaf ⟨4159,842,8705,0,0⟩) (.leaf ⟨4091,-175,7890,0,0⟩) (.leaf ⟨4159,1214,8146,-4316,-9524⟩) (.leaf ⟨4079,212,7437,0,0⟩)) (.branch (.leaf ⟨4293,-731,6657,-6180,-9810⟩) (.leaf ⟨4230,2711,8142,-5273,-9534⟩) (.leaf ⟨4283,4264,7837,-6273,-9328⟩) (.leaf ⟨4224,2932,7512,-5414,-9130⟩)) (.branch (.leaf ⟨4159,1531,7600,-4524,-9182⟩) (.leaf ⟨4081,551,6990,-3919,-8785⟩) (.leaf ⟨4157,1797,7070,-4696,-8850⟩) (.leaf ⟨4083,846,6552,-4109,-8518⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1323 : BoxCovered ⟨⟨2560,3072⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4090,-986,7065,0,0⟩) (.leaf ⟨4088,-1621,6250,-2599,-8258⟩) (.leaf ⟨4060,-597,6704,-3214,-8578⟩) (.leaf ⟨4061,-1238,5970,-2846,-8102⟩)) (.branch (.leaf ⟨4085,-2105,5461,-2340,-7752⟩) (.leaf ⟨4079,-2458,4706,-2165,-7276⟩) (.leaf ⟨4061,-1734,5249,-2575,-7642⟩) (.leaf ⟨4059,-2104,4554,-2387,-7203⟩)) (.branch (.leaf ⟨4028,-249,6344,-3439,-8366⟩) (.leaf ⟨4033,-891,5686,-3068,-7943⟩) (.leaf ⟨4003,60,5987,-3638,-8156⟩) (.leaf ⟨4003,-579,5401,-3268,-7781⟩)) (.branch (.leaf ⟨4036,-1395,5032,-2791,-7526⟩) (.leaf ⟨4037,-1778,4394,-2592,-7123⟩) (.leaf ⟨4009,-1086,4810,-2986,-7406⟩) (.leaf ⟨4012,-1478,4227,-2780,-7039⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1330 : BoxCovered ⟨⟨3072,3584⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4059,-3879,2150,0,0⟩) (.leaf ⟨4022,-3750,1637,0,0⟩) (.leaf ⟨4065,-3617,2200,0,0⟩) (.leaf ⟨4030,-3509,1705,0,0⟩)) (.branch (.leaf ⟨3977,-3587,1166,0,0⟩) (.leaf ⟨3924,-3391,738,0,0⟩) (.leaf ⟨3987,-3366,1251,0,0⟩) (.leaf ⟨3936,-3191,838,0,0⟩)) (.branch (.leaf ⟨4070,-3364,2240,-1603,-6888⟩) (.leaf ⟨4036,-3276,1763,-1592,-6427⟩) (.leaf ⟨4075,-3120,2270,-1838,-6865⟩) (.leaf ⟨4041,-3051,1811,-1806,-6428⟩)) (.branch (.leaf ⟨3996,-3153,1325,-1625,-6009⟩) (.leaf ⟨3947,-2999,928,-1693,-5630⟩) (.leaf ⟨4002,-2948,1390,-1820,-6030⟩) (.leaf ⟨3957,-2814,1007,-1869,-5667⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1331 : BoxCovered ⟨⟨3584,4096⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3862,-3164,355,0,0⟩) (.leaf ⟨3788,-2912,21,0,0⟩) (.leaf ⟨3876,-2988,469,0,0⟩) (.leaf ⟨3805,-2760,146,0,0⟩)) (.outside) (.branch (.leaf ⟨3890,-2818,572,-1788,-5288⟩) (.leaf ⟨3822,-2613,260,-1904,-4980⟩) (.leaf ⟨3903,-2654,664,-1947,-5337⟩) (.leaf ⟨3838,-2470,362,-2048,-5038⟩)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1332 : BoxCovered ⟨⟨3072,3584⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4071,-2699,3993,-2059,-6831⟩) (.leaf ⟨4045,-2835,1850,-2009,-6420⟩) (.leaf ⟨4052,-2366,3892,-2266,-6789⟩) (.leaf ⟨4041,-2532,3268,-2201,-6404⟩)) (.branch (.leaf ⟨4008,-2751,1445,-2005,-6042⟩) (.leaf ⟨3965,-2636,1076,-2038,-5695⟩) (.leaf ⟨4013,-2561,1490,-2182,-6046⟩) (.leaf ⟨3971,-2464,1136,-2200,-5716⟩)) (.branch (.leaf ⟨4033,-2055,3781,-2459,-6740⟩) (.leaf ⟨4024,-2241,3201,-2381,-6380⟩) (.leaf ⟨4012,-1768,3663,-2638,-6686⟩) (.leaf ⟨4007,-1970,3125,-2550,-6350⟩)) (.branch (.leaf ⟨4010,-2347,2658,-2349,-6043⟩) (.leaf ⟨3976,-2299,1186,-2355,-5730⟩) (.leaf ⟨3994,-2094,2618,-2507,-6034⟩) (.leaf ⟨3976,-2152,2148,-2501,-5739⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1333 : BoxCovered ⟨⟨3584,4096⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3913,-2495,745,-2101,-5379⟩) (.outside) (.leaf ⟨3923,-2342,817,-2249,-5413⟩) (.outside)) (.outside) (.branch (.leaf ⟨3930,-2194,879,-2391,-5441⟩) (.outside) (.outside) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box120 : BoxCovered ⟨⟨0,1024⟩,⟨1024,1536⟩⟩ :=
  ⟨(.leaf ⟨4464,0,0,0,0⟩), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box121 : BoxCovered ⟨⟨1024,2048⟩,⟨1024,1536⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-4689,-15419⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box122 : BoxCovered ⟨⟨0,1024⟩,⟨1536,2048⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box123 : BoxCovered ⟨⟨1024,2048⟩,⟨1536,2048⟩⟩ :=
  covered_branch box1230 box1231 box1232 box1233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box130 : BoxCovered ⟨⟨2048,3072⟩,⟨1024,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4386,-6009,2626,0,0⟩) (.leaf ⟨4359,-5607,1897,0,0⟩) (.leaf ⟨4441,-5619,2825,0,0⟩) (.leaf ⟨4410,-5255,2080,0,0⟩)) (.branch (.leaf ⟨4331,-5245,1220,0,0⟩) (.leaf ⟨4300,-4901,555,0,0⟩) (.leaf ⟨4384,-4910,1392,0,0⟩) (.leaf ⟨4349,-4569,729,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,-429,-11734⟩) (.leaf ⟨4464,0,0,-3085,-13500⟩) (.leaf ⟨4464,0,0,-1578,-11259⟩)) (.branch (.leaf ⟨4439,-4575,1558,57,-9515⟩) (.leaf ⟨4403,-4244,903,78,-7795⟩) (.branch (.leaf ⟨4170,-4755,4677,0,0⟩) (.leaf ⟨4140,-4731,3932,0,0⟩) (.leaf ⟨4175,-4372,4670,0,0⟩) (.leaf ⟨4145,-4379,3947,0,0⟩)) (.branch (.leaf ⟨4110,-4667,3244,0,0⟩) (.leaf ⟨4078,-4566,2608,0,0⟩) (.leaf ⟨4116,-4341,3280,0,0⟩) (.leaf ⟨4086,-4264,2662,0,0⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box131 : BoxCovered ⟨⟨3072,4096⟩,⟨1024,1536⟩⟩ :=
  covered_branch box1310 box1311 box1312 box1313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box132 : BoxCovered ⟨⟨2048,3072⟩,⟨1536,2048⟩⟩ :=
  covered_branch box1320 box1321 box1322 box1323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box133 : BoxCovered ⟨⟨3072,4096⟩,⟨1536,2048⟩⟩ :=
  covered_branch box1330 box1331 box1332 box1333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box10 : BoxCovered ⟨⟨0,2048⟩,⟨0,1024⟩⟩ :=
  ⟨(.branch (.leaf ⟨4423,-4096,0,0,0⟩) (.leaf ⟨4415,-4103,-10,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box11 : BoxCovered ⟨⟨2048,4096⟩,⟨0,1024⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4405,-4081,-161,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4241,-5892,873,0,0⟩) (.leaf ⟨4217,-5579,229,0,0⟩) (.leaf ⟨4285,-5574,1046,0,0⟩) (.leaf ⟨4256,-5239,385,0,0⟩))) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4279,-5279,-503,0,0⟩) (.leaf ⟨4444,-4875,-1372,0,0⟩) (.leaf ⟨4282,-4893,-325,0,0⟩) (.leaf ⟨4399,-5970,-480,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4148,-3405,-3110,0,0⟩) (.leaf ⟨4146,-2666,-3373,0,0⟩) (.leaf ⟨4128,-3242,-2783,0,0⟩) (.leaf ⟨4127,-2588,-3011,0,0⟩)) (.branch (.leaf ⟨4011,-5448,-1542,0,0⟩) (.leaf ⟨4063,-4865,-2122,0,0⟩) (.leaf ⟨3986,-5153,-1285,0,0⟩) (.leaf ⟨4034,-4610,-1816,0,0⟩)) (.branch (.leaf ⟨4101,-4179,-2597,0,0⟩) (.leaf ⟨4109,-2518,-2691,0,0⟩) (.leaf ⟨4070,-3985,-2250,0,0⟩) (.leaf ⟨4084,-3302,-2551,0,0⟩))))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box12 : BoxCovered ⟨⟨0,2048⟩,⟨1024,2048⟩⟩ :=
  covered_branch box120 box121 box122 box123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box13 : BoxCovered ⟨⟨2048,4096⟩,⟨1024,2048⟩⟩ :=
  covered_branch box130 box131 box132 box133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box1 : BoxCovered ⟨⟨0,4096⟩,⟨0,2048⟩⟩ :=
  covered_branch box10 box11 box12 box13

end EHP.Certificates.SepticCriticalPairs.Full
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.Full.caps j := by unfold EHP.Certificates.SepticCriticalPairs.Full.caps; split <;> norm_num
  have inside : (⟨⟨0,4096⟩,⟨0,2048⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.Full.box1
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.Full.caps, Finset.sum_range_succ] at h ⊢
  exact h

