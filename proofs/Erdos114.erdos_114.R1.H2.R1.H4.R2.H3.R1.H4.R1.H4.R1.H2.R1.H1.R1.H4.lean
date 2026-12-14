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
theorem box31200 : BoxCovered ⟨⟨2048,2304⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.leaf ⟨4156,3993,3024,-5929,-6311⟩) (.leaf ⟨4125,3278,3209,-4880,-4320⟩) (.leaf ⟨4136,3866,2672,-4861,-3846⟩) (.leaf ⟨4110,3208,2877,-4708,-4225⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31201 : BoxCovered ⟨⟨2304,2560⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.leaf ⟨4087,2615,3286,-5132,-6555⟩) (.leaf ⟨4043,2011,3275,-4789,-6575⟩) (.branch (.leaf ⟨3829,2752,3039,-5197,-6406⟩) (.leaf ⟨3806,2451,3064,-5027,-6437⟩) (.leaf ⟨3821,2732,2888,-5176,-6321⟩) (.leaf ⟨3799,2442,2919,-5014,-6356⟩)) (.branch (.leaf ⟨3783,2163,3069,-4866,-6454⟩) (.leaf ⟨3759,1890,3056,-4715,-6458⟩) (.leaf ⟨3777,2164,2931,-4860,-6378⟩) (.leaf ⟨3753,1899,2925,-4715,-6386⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31202 : BoxCovered ⟨⟨2048,2304⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.leaf ⟨4116,3731,2349,-4656,-3789⟩) (.branch (.leaf ⟨3853,3300,2600,-5482,-6113⟩) (.leaf ⟨3834,3000,2683,-5314,-6185⟩) (.leaf ⟨3844,3252,2451,-5441,-6030⟩) (.leaf ⟨3826,2964,2538,-5282,-6105⟩)) (.branch (.leaf ⟨3868,3771,2052,-5709,-5744⟩) (.leaf ⟨3852,3484,2193,-5552,-5857⟩) (.leaf ⟨3858,3694,1911,-5647,-5668⟩) (.leaf ⟨3842,3420,2054,-5500,-5782⟩)) (.branch (.leaf ⟨3835,3201,2308,-5398,-5952⟩) (.leaf ⟨3817,2925,2399,-5248,-6029⟩) (.leaf ⟨3825,3149,2171,-5355,-5878⟩) (.leaf ⟨3808,2885,2265,-5213,-5957⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31203 : BoxCovered ⟨⟨2304,2560⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3814,2710,2742,-5153,-6240⟩) (.leaf ⟨3793,2429,2780,-4999,-6279⟩) (.leaf ⟨3806,2684,2602,-5129,-6163⟩) (.leaf ⟨3786,2414,2645,-4982,-6206⟩)) (.branch (.leaf ⟨3771,2161,2798,-4852,-6305⟩) (.leaf ⟨3747,1904,2798,-4713,-6317⟩) (.leaf ⟨3764,2155,2668,-4841,-6235⟩) (.leaf ⟨3742,1907,2675,-4709,-6251⟩)) (.branch (.leaf ⟨3798,2657,2467,-5103,-6089⟩) (.leaf ⟨3778,2397,2515,-4963,-6136⟩) (.leaf ⟨3790,2627,2337,-5076,-6020⟩) (.leaf ⟨3771,2376,2390,-4943,-6069⟩)) (.branch (.leaf ⟨3758,2146,2544,-4829,-6168⟩) (.leaf ⟨3736,1906,2556,-4702,-6188⟩) (.leaf ⟨3751,2135,2423,-4815,-6104⟩) (.leaf ⟨3730,1903,2440,-4694,-6128⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31210 : BoxCovered ⟨⟨2560,2816⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.leaf ⟨3996,1470,3193,-4489,-6544⟩) (.leaf ⟨3942,993,3058,-4232,-6473⟩) (.branch (.leaf ⟨3735,1631,3027,-4573,-6450⟩) (.leaf ⟨3710,1386,2983,-4441,-6431⟩) (.leaf ⟨3729,1647,2903,-4579,-6383⟩) (.leaf ⟨3705,1410,2866,-4452,-6369⟩)) (.branch (.leaf ⟨3686,1157,2926,-4319,-6404⟩) (.leaf ⟨3661,942,2859,-4206,-6368⟩) (.leaf ⟨3680,1186,2817,-4334,-6346⟩) (.leaf ⟨3656,977,2756,-4225,-6315⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31211 : BoxCovered ⟨⟨2816,3072⟩,⟨2560,2688⟩⟩ :=
  ⟨(.branch (.leaf ⟨3882,579,2881,-4016,-6373⟩) (.leaf ⟨3814,227,2676,-3840,-6250⟩) (.branch (.leaf ⟨3635,742,2782,-4104,-6325⟩) (.leaf ⟨3608,556,2697,-4010,-6276⟩) (.leaf ⟨3631,781,2686,-4125,-6276⟩) (.leaf ⟨3605,599,2608,-4035,-6232⟩)) (.branch (.leaf ⟨3581,385,2605,-3926,-6221⟩) (.leaf ⟨3552,227,2507,-3850,-6163⟩) (.leaf ⟨3578,431,2523,-3953,-6182⟩) (.leaf ⟨3549,275,2432,-3879,-6128⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31212 : BoxCovered ⟨⟨2560,2816⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3724,1661,2782,-4582,-6318⟩) (.leaf ⟨3699,1430,2752,-4460,-6309⟩) (.leaf ⟨3718,1671,2665,-4583,-6256⟩) (.leaf ⟨3694,1446,2642,-4466,-6251⟩)) (.branch (.leaf ⟨3676,1212,2710,-4346,-6290⟩) (.leaf ⟨3651,1008,2656,-4241,-6263⟩) (.leaf ⟨3671,1235,2606,-4357,-6237⟩) (.leaf ⟨3646,1035,2558,-4256,-6214⟩)) (.branch (.leaf ⟨3713,1678,2552,-4582,-6197⟩) (.leaf ⟨3689,1460,2534,-4470,-6195⟩) (.leaf ⟨3708,1682,2442,-4580,-6140⟩) (.leaf ⟨3685,1471,2430,-4472,-6142⟩)) (.branch (.leaf ⟨3665,1254,2504,-4365,-6185⟩) (.leaf ⟨3642,1060,2463,-4268,-6166⟩) (.leaf ⟨3660,1270,2405,-4371,-6135⟩) (.leaf ⟨3637,1082,2370,-4278,-6121⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31213 : BoxCovered ⟨⟨2816,3072⟩,⟨2688,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3627,816,2593,-4145,-6230⟩) (.leaf ⟨3601,638,2521,-4057,-6189⟩) (.leaf ⟨3623,849,2502,-4163,-6184⟩) (.leaf ⟨3597,674,2436,-4078,-6148⟩)) (.branch (.leaf ⟨3575,473,2443,-3978,-6144⟩) (.leaf ⟨3547,320,2358,-3907,-6094⟩) (.leaf ⟨3572,512,2364,-4001,-6107⟩) (.leaf ⟨3545,362,2286,-3932,-6061⟩)) (.branch (.leaf ⟨3618,878,2412,-4178,-6141⟩) (.leaf ⟨3593,707,2353,-4096,-6109⟩) (.leaf ⟨3613,904,2325,-4192,-6099⟩) (.leaf ⟨3589,737,2272,-4113,-6070⟩)) (.branch (.leaf ⟨3569,549,2287,-4022,-6071⟩) (.leaf ⟨3542,401,2214,-3955,-6028⟩) (.leaf ⟨3565,582,2211,-4041,-6036⟩) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31220 : BoxCovered ⟨⟨2048,2304⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3847,3616,1777,-5585,-5596⟩) (.leaf ⟨3832,3354,1921,-5448,-5711⟩) (.leaf ⟨3837,3538,1648,-5524,-5530⟩) (.leaf ⟨3822,3289,1793,-5395,-5644⟩)) (.branch (.leaf ⟨3816,3096,2040,-5311,-5808⟩) (.leaf ⟨3799,2843,2137,-5177,-5889⟩) (.leaf ⟨3806,3042,1915,-5267,-5742⟩) (.leaf ⟨3790,2799,2014,-5140,-5824⟩)) (.branch (.leaf ⟨3826,3459,1528,-5462,-5467⟩) (.leaf ⟨3811,3222,1672,-5341,-5582⟩) (.leaf ⟨3815,3381,1412,-5400,-5409⟩) (.leaf ⟨3801,3155,1557,-5288,-5524⟩)) (.branch (.leaf ⟨3797,2986,1795,-5221,-5681⟩) (.leaf ⟨3781,2754,1896,-5103,-5764⟩) (.leaf ⟨3787,2930,1681,-5176,-5623⟩) (.leaf ⟨3772,2708,1783,-5065,-5707⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31221 : BoxCovered ⟨⟨2304,2560⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3782,2595,2213,-5047,-5954⟩) (.leaf ⟨3763,2354,2269,-4921,-6005⟩) (.leaf ⟨3773,2561,2093,-5017,-5892⟩) (.leaf ⟨3756,2330,2153,-4898,-5945⟩)) (.branch (.leaf ⟨3744,2121,2307,-4800,-6044⟩) (.leaf ⟨3723,1897,2329,-4685,-6070⟩) (.leaf ⟨3737,2105,2195,-4783,-5986⟩) (.leaf ⟨3717,1889,2221,-4674,-6015⟩)) (.branch (.leaf ⟨3765,2526,1978,-4987,-5833⟩) (.leaf ⟨3748,2303,2041,-4874,-5888⟩) (.leaf ⟨3756,2489,1867,-4955,-5777⟩) (.leaf ⟨3740,2276,1933,-4849,-5834⟩)) (.branch (.leaf ⟨3730,2088,2087,-4765,-5931⟩) (.leaf ⟨3710,1879,2117,-4661,-5963⟩) (.leaf ⟨3722,2068,1982,-4746,-5879⟩) (.leaf ⟨3704,1867,2016,-4647,-5914⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31222 : BoxCovered ⟨⟨2048,2304⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3804,3303,1302,-5339,-5356⟩) (.leaf ⟨3791,3088,1447,-5235,-5470⟩) (.leaf ⟨3793,3225,1197,-5279,-5306⟩) (.leaf ⟨3780,3021,1342,-5182,-5419⟩)) (.branch (.leaf ⟨3777,2873,1571,-5130,-5569⟩) (.leaf ⟨3762,2661,1675,-5026,-5653⟩) (.leaf ⟨3767,2816,1467,-5084,-5518⟩) (.leaf ⟨3753,2613,1573,-4987,-5603⟩)) (.branch (.leaf ⟨3782,3147,1098,-5218,-5259⟩) (.leaf ⟨3769,2953,1242,-5129,-5372⟩) (.leaf ⟨3771,3071,1004,-5159,-5217⟩) (.leaf ⟨3759,2886,1147,-5076,-5329⟩)) (.branch (.leaf ⟨3757,2758,1367,-5038,-5471⟩) (.leaf ⟨3743,2564,1474,-4947,-5556⟩) (.leaf ⟨3746,2701,1272,-4992,-5427⟩) (.leaf ⟨3733,2515,1379,-4908,-5513⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31223 : BoxCovered ⟨⟨2304,2560⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3747,2451,1762,-4923,-5725⟩) (.leaf ⟨3731,2246,1830,-4823,-5783⟩) (.leaf ⟨3738,2412,1660,-4891,-5675⟩) (.leaf ⟨3723,2216,1730,-4796,-5735⟩)) (.branch (.leaf ⟨3714,2046,1882,-4726,-5830⟩) (.leaf ⟨3697,1853,1919,-4632,-5867⟩) (.leaf ⟨3707,2023,1786,-4705,-5784⟩) (.leaf ⟨3690,1837,1826,-4616,-5822⟩)) (.branch (.leaf ⟨3729,2372,1563,-4857,-5629⟩) (.leaf ⟨3714,2184,1635,-4769,-5690⟩) (.leaf ⟨3720,2332,1469,-4824,-5586⟩) (.leaf ⟨3706,2151,1544,-4741,-5648⟩)) (.branch (.leaf ⟨3699,1999,1692,-4683,-5740⟩) (.leaf ⟨3682,1819,1736,-4599,-5780⟩) (.leaf ⟨3690,1973,1603,-4660,-5699⟩) (.leaf ⟨3674,1800,1649,-4582,-5740⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31230 : BoxCovered ⟨⟨2560,2816⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3702,1683,2335,-4575,-6086⟩) (.leaf ⟨3679,1478,2329,-4472,-6091⟩) (.leaf ⟨3696,1682,2232,-4569,-6034⟩) (.leaf ⟨3674,1484,2230,-4471,-6043⟩)) (.branch (.leaf ⟨3656,1284,2310,-4376,-6088⟩) (.leaf ⟨3632,1100,2280,-4286,-6077⟩) (.leaf ⟨3651,1295,2216,-4379,-6042⟩) (.leaf ⟨3628,1116,2192,-4293,-6034⟩)) (.branch (.leaf ⟨3690,1679,2132,-4562,-5984⟩) (.leaf ⟨3669,1487,2135,-4468,-5996⟩) (.leaf ⟨3684,1673,2036,-4553,-5937⟩) (.leaf ⟨3663,1487,2043,-4464,-5952⟩)) (.branch (.leaf ⟨3647,1304,2126,-4380,-5999⟩) (.leaf ⟨3624,1130,2106,-4298,-5994⟩) (.leaf ⟨3642,1310,2038,-4380,-5957⟩) (.leaf ⟨3619,1141,2023,-4302,-5955⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31231 : BoxCovered ⟨⟨2816,3072⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3609,927,2240,-4204,-6058⟩) (.leaf ⟨3585,764,2192,-4128,-6033⟩) (.leaf ⟨3604,948,2157,-4214,-6019⟩) (.leaf ⟨3580,789,2115,-4141,-5998⟩)) (.branch (.leaf ⟨3561,612,2137,-4058,-6003⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3600,966,2077,-4222,-5982⟩) (.leaf ⟨3576,811,2039,-4152,-5964⟩) (.leaf ⟨3596,982,1998,-4229,-5946⟩) (.leaf ⟨3572,831,1965,-4162,-5931⟩)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31232 : BoxCovered ⟨⟨2560,2816⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3678,1666,1943,-4543,-5893⟩) (.leaf ⟨3658,1486,1953,-4458,-5909⟩) (.leaf ⟨3671,1656,1853,-4532,-5850⟩) (.leaf ⟨3652,1483,1867,-4452,-5869⟩)) (.branch (.leaf ⟨3637,1314,1953,-4379,-5918⟩) (.leaf ⟨3615,1150,1942,-4304,-5918⟩) (.leaf ⟨3631,1316,1870,-4376,-5880⟩) (.leaf ⟨3610,1157,1863,-4305,-5883⟩)) (.branch (.leaf ⟨3664,1645,1765,-4520,-5810⟩) (.leaf ⟨3646,1477,1783,-4444,-5831⟩) (.leaf ⟨3658,1633,1681,-4506,-5772⟩) (.leaf ⟨3640,1471,1702,-4435,-5795⟩)) (.branch (.leaf ⟨3626,1316,1790,-4372,-5844⟩) (.leaf ⟨3605,1162,1787,-4304,-5850⟩) (.leaf ⟨3620,1315,1712,-4367,-5810⟩) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31233 : BoxCovered ⟨⟨2816,3072⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3592,995,1921,-4234,-5912⟩) (.outside) (.outside) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32110 : BoxCovered ⟨⟨1536,1792⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.leaf ⟨4076,4011,-803,-3013,-2504⟩) (.leaf ⟨4003,3792,-248,-3266,-2841⟩) (.branch (.leaf ⟨3896,3831,-1011,-4958,-3740⟩) (.leaf ⟨3867,3752,-728,-5144,-3978⟩) (.leaf ⟨3888,3687,-1044,-4811,-3734⟩) (.leaf ⟨3859,3617,-770,-5025,-3971⟩)) (.branch (.leaf ⟨3837,3656,-463,-5212,-4188⟩) (.leaf ⟨3806,3546,-215,-5216,-4378⟩) (.leaf ⟨3830,3529,-512,-5110,-4178⟩) (.leaf ⟨3799,3428,-271,-5126,-4364⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32111 : BoxCovered ⟨⟨1792,2048⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.leaf ⟨3953,3507,83,-3452,-3170⟩) (.branch (.leaf ⟨3780,3337,517,-5241,-4916⟩) (.leaf ⟨3770,3171,722,-5173,-5054⟩) (.leaf ⟨3767,3244,418,-5170,-4885⟩) (.leaf ⟨3758,3088,628,-5108,-5020⟩)) (.branch (.leaf ⟨3776,3423,14,-5190,-4551⟩) (.leaf ⟨3762,3282,58,-5149,-4711⟩) (.leaf ⟨3768,3314,-48,-5108,-4533⟩) (.leaf ⟨3753,3189,159,-5073,-4689⟩)) (.branch (.leaf ⟨3754,3152,318,-5099,-4856⟩) (.leaf ⟨3746,3006,534,-5044,-4989⟩) (.leaf ⟨3741,3061,215,-5030,-4832⟩) (.leaf ⟨3733,2926,441,-4981,-4962⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32112 : BoxCovered ⟨⟨1536,1792⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3879,3549,-1073,-4662,-3729⟩) (.leaf ⟨3851,3486,-808,-4905,-3966⟩) (.leaf ⟨3871,3414,-1099,-4508,-3723⟩) (.leaf ⟨3843,3359,-841,-4783,-3962⟩)) (.branch (.leaf ⟨3822,3406,-557,-5010,-4171⟩) (.leaf ⟨3792,3313,-323,-5038,-4353⟩) (.leaf ⟨3815,3287,-599,-4910,-4165⟩) (.leaf ⟨3785,3202,-371,-4951,-4344⟩)) (.branch (.leaf ⟨3862,3284,-1120,-4353,-3718⟩) (.leaf ⟨3835,3235,-872,-4659,-3959⟩) (.leaf ⟨3854,3159,-1139,-4191,-3713⟩) (.leaf ⟨3827,3116,-898,-4532,-3956⟩)) (.branch (.leaf ⟨3807,3171,-636,-4811,-4161⟩) (.leaf ⟨3778,3093,-415,-4865,-4338⟩) (.leaf ⟨3800,3059,-670,-4710,-4159⟩) (.leaf ⟨3771,2988,-455,-4781,-4333⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32113 : BoxCovered ⟨⟨1792,2048⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3761,3208,-105,-5027,-4518⟩) (.leaf ⟨3741,3092,96,-5000,-4670⟩) (.leaf ⟨3755,3104,-159,-4949,-4506⟩) (.leaf ⟨3728,2996,38,-4928,-4654⟩)) (.branch (.leaf ⟨3728,2972,109,-4963,-4810⟩) (.leaf ⟨3721,2848,346,-4920,-4938⟩) (.leaf ⟨3714,2885,-2,-4897,-4791⟩) (.leaf ⟨3708,2770,249,-4859,-4916⟩)) (.branch (.leaf ⟨3748,3003,-208,-4872,-4496⟩) (.leaf ⟨3718,2903,-16,-4858,-4641⟩) (.leaf ⟨3742,2905,-254,-4797,-4489⟩) (.leaf ⟨3711,2812,-67,-4789,-4630⟩)) (.branch (.leaf ⟨3707,2794,161,-4832,-4774⟩) (.leaf ⟨3695,2695,149,-4800,-4897⟩) (.leaf ⟨3695,2710,106,-4769,-4761⟩) (.leaf ⟨3682,2620,46,-4742,-4881⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32130 : BoxCovered ⟨⟨1536,1792⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3845,3037,-1155,-4029,-3708⟩) (.leaf ⟨3819,3001,-922,-4401,-3953⟩) (.leaf ⟨3836,2920,-1168,-3866,-3703⟩) (.leaf ⟨3811,2889,-943,-4267,-3950⟩)) (.branch (.leaf ⟨3792,2950,-701,-4608,-4158⟩) (.leaf ⟨3764,2885,-492,-4696,-4331⟩) (.leaf ⟨3785,2844,-728,-4503,-4156⟩) (.leaf ⟨3757,2785,-526,-4612,-4330⟩)) (.branch (.leaf ⟨3828,2807,-1178,-3699,-3698⟩) (.leaf ⟨3803,2781,-960,-4129,-3947⟩) (.leaf ⟨3819,2697,-1186,-3539,-3697⟩) (.leaf ⟨3794,2676,-976,-3991,-3945⟩)) (.branch (.leaf ⟨3777,2741,-753,-4396,-4156⟩) (.leaf ⟨3750,2689,-556,-4526,-4329⟩) (.leaf ⟨3769,2642,-775,-4287,-4156⟩) (.leaf ⟨3742,2595,-584,-4441,-4330⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32131 : BoxCovered ⟨⟨1792,2048⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3735,2809,-297,-4723,-4484⟩) (.leaf ⟨3705,2723,-114,-4722,-4622⟩) (.leaf ⟨3728,2716,-336,-4650,-4480⟩) (.leaf ⟨3699,2636,-158,-4656,-4616⟩)) (.branch (.leaf ⟨3682,2628,55,-4707,-4750⟩) (.leaf ⟨3675,2526,210,-4685,-4867⟩) (.leaf ⟨3670,2548,7,-4647,-4741⟩) (.leaf ⟨3662,2452,159,-4629,-4856⟩)) (.branch (.leaf ⟨3722,2625,-372,-4578,-4479⟩) (.leaf ⟨3693,2551,-199,-4591,-4612⟩) (.leaf ⟨3715,2537,-405,-4506,-4479⟩) (.leaf ⟨3686,2469,-236,-4528,-4610⟩)) (.branch (.leaf ⟨3663,2469,-37,-4588,-4734⟩) (.leaf ⟨3650,2380,112,-4575,-4846⟩) (.leaf ⟨3657,2393,-79,-4530,-4729⟩) (.leaf ⟨3638,2309,67,-4522,-4839⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32132 : BoxCovered ⟨⟨1536,1792⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3810,2591,-1192,-3385,-3699⟩) (.leaf ⟨3786,2575,-988,-3852,-3943⟩) (.leaf ⟨3801,2489,-1195,-3239,-3706⟩) (.leaf ⟨3778,2477,-999,-3715,-3943⟩)) (.branch (.leaf ⟨3761,2545,-794,-4177,-4156⟩) (.leaf ⟨3735,2504,-609,-4354,-4332⟩) (.leaf ⟨3753,2452,-811,-4067,-4157⟩) (.leaf ⟨3728,2415,-632,-4267,-4334⟩)) (.branch (.leaf ⟨3792,2391,-1197,-3104,-3717⟩) (.leaf ⟨3769,2383,-1007,-3587,-3947⟩) (.leaf ⟨3779,1356,-2483,-2996,-3739⟩) (.leaf ⟨3760,2291,-1014,-3472,-3956⟩)) (.branch (.leaf ⟨3745,2362,-825,-3960,-4160⟩) (.leaf ⟨3720,2329,-652,-4184,-4338⟩) (.leaf ⟨3737,2274,-838,-3862,-4166⟩) (.leaf ⟨3713,2246,-670,-4105,-4345⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32133 : BoxCovered ⟨⟨1792,2048⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3708,2451,-435,-4434,-4480⟩) (.leaf ⟨3680,2389,-271,-4465,-4609⟩) (.leaf ⟨3701,2367,-462,-4363,-4482⟩) (.leaf ⟨3673,2310,-303,-4403,-4610⟩)) (.branch (.leaf ⟨3651,2318,-118,-4473,-4727⟩) (.leaf ⟨3626,2240,25,-4469,-4834⟩) (.leaf ⟨3645,2245,-154,-4417,-4725⟩) (.leaf ⟨3616,2172,-15,-4418,-4831⟩)) (.branch (.leaf ⟨3694,2286,-487,-4294,-4486⟩) (.leaf ⟨3667,2234,-332,-4342,-4613⟩) (.leaf ⟨3687,2208,-510,-4229,-4493⟩) (.leaf ⟨3660,2160,-359,-4286,-4618⟩)) (.branch (.leaf ⟨3639,2174,-187,-4362,-4726⟩) (.leaf ⟨3610,2106,-51,-4368,-4829⟩) (.leaf ⟨3633,2104,-218,-4310,-4729⟩) (.leaf ⟨3604,2042,-85,-4320,-4830⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32300 : BoxCovered ⟨⟨1024,1280⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.leaf ⟨3892,-426,-3171,-940,-3200⟩) (.leaf ⟨3868,87,-3071,-1284,-3251⟩) (.leaf ⟨3865,-449,-2918,-926,-3365⟩) (.leaf ⟨3832,21,-2838,-1249,-3407⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32301 : BoxCovered ⟨⟨1280,1536⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3746,468,-2994,-1606,-3289⟩) (.leaf ⟨3752,692,-2877,-1845,-3364⟩) (.leaf ⟨3729,416,-2884,-1571,-3361⟩) (.leaf ⟨3736,631,-2776,-1797,-3428⟩)) (.branch (.leaf ⟨3757,900,-2741,-2137,-3465⟩) (.leaf ⟨3761,1092,-2587,-2496,-3600⟩) (.leaf ⟨3741,831,-2650,-2078,-3520⟩) (.leaf ⟨3745,1016,-2508,-2429,-3644⟩)) (.branch (.leaf ⟨3713,368,-2778,-1539,-3432⟩) (.leaf ⟨3720,575,-2678,-1756,-3493⟩) (.leaf ⟨3696,324,-2676,-1511,-3502⟩) (.leaf ⟨3704,522,-2583,-1720,-3557⟩)) (.branch (.leaf ⟨3725,767,-2561,-2028,-3577⟩) (.leaf ⟨3730,945,-2430,-2374,-3692⟩) (.leaf ⟨3710,707,-2475,-1988,-3634⟩) (.leaf ⟨3714,879,-2352,-2340,-3744⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32302 : BoxCovered ⟨⟨1024,1280⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.leaf ⟨3838,-464,-2686,-916,-3522⟩) (.leaf ⟨3804,-35,-2624,-1219,-3555⟩) (.leaf ⟨3812,-473,-2474,-908,-3670⟩) (.branch (.leaf ⟨3649,-167,-2493,-1130,-3653⟩) (.leaf ⟨3641,26,-2451,-1280,-3675⟩) (.leaf ⟨3637,-184,-2397,-1120,-3723⟩) (.leaf ⟨3625,2,-2358,-1265,-3743⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32303 : BoxCovered ⟨⟨1280,1536⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3680,284,-2577,-1486,-3571⟩) (.leaf ⟨3688,474,-2492,-1691,-3621⟩) (.leaf ⟨3665,246,-2483,-1463,-3639⟩) (.leaf ⟨3672,429,-2403,-1669,-3686⟩)) (.branch (.leaf ⟨3694,652,-2391,-1961,-3694⟩) (.leaf ⟨3699,817,-2277,-2330,-3799⟩) (.leaf ⟨3679,600,-2309,-1952,-3755⟩) (.leaf ⟨3684,759,-2203,-2360,-3861⟩)) (.branch (.leaf ⟨3649,212,-2391,-1444,-3705⟩) (.leaf ⟨3657,387,-2318,-1658,-3750⟩) (.leaf ⟨3634,180,-2304,-1431,-3771⟩) (.leaf ⟨3642,349,-2235,-1676,-3815⟩)) (.branch (.leaf ⟨3664,552,-2231,-1980,-3819⟩) (.leaf ⟨3669,705,-2131,-2439,-3927⟩) (.leaf ⟨3649,507,-2154,-2070,-3888⟩) (.leaf ⟨3654,654,-2062,-2375,-3968⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32310 : BoxCovered ⟨⟨1536,1792⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3763,1267,-2418,-2912,-3769⟩) (.leaf ⟨3752,2203,-1018,-3369,-3970⟩) (.leaf ⟨3748,1184,-2351,-2842,-3803⟩) (.leaf ⟨3743,2117,-1021,-3291,-3992⟩)) (.branch (.leaf ⟨3729,2190,-848,-3778,-4178⟩) (.leaf ⟨3705,2165,-685,-4038,-4357⟩) (.leaf ⟨3721,2108,-857,-3713,-4197⟩) (.leaf ⟨3697,2087,-699,-3986,-4374⟩)) (.branch (.leaf ⟨3733,1107,-2284,-2795,-3844⟩) (.leaf ⟨3734,1253,-2125,-3241,-4023⟩) (.leaf ⟨3718,1035,-2217,-2776,-3890⟩) (.leaf ⟨3720,1177,-2070,-3238,-4067⟩)) (.branch (.leaf ⟨3712,2028,-863,-3675,-4224⟩) (.leaf ⟨3689,2011,-711,-3945,-4396⟩) (.leaf ⟨3704,1952,-869,-3653,-4256⟩) (.leaf ⟨3681,1938,-721,-3893,-4414⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32311 : BoxCovered ⟨⟨1792,2048⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3680,2131,-531,-4172,-4503⟩) (.leaf ⟨3654,2088,-384,-4234,-4626⟩) (.leaf ⟨3673,2057,-549,-4123,-4517⟩) (.leaf ⟨3647,2018,-407,-4183,-4636⟩)) (.branch (.leaf ⟨3627,2037,-246,-4261,-4734⟩) (.outside) (.leaf ⟨3620,1971,-273,-4208,-4738⟩) (.outside)) (.branch (.leaf ⟨3665,1985,-565,-4072,-4531⟩) (.leaf ⟨3640,1950,-427,-4124,-4642⟩) (.leaf ⟨3658,1915,-580,-3997,-4537⟩) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32312 : BoxCovered ⟨⟨1536,1792⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3703,968,-2151,-2796,-3945⟩) (.leaf ⟨3705,1105,-2013,-3263,-4116⟩) (.leaf ⟨3688,905,-2085,-2852,-4005⟩) (.leaf ⟨3691,1037,-1957,-3228,-4150⟩)) (.branch (.leaf ⟨3695,1878,-872,-3603,-4280⟩) (.leaf ⟨3673,1867,-730,-3789,-4416⟩) (.outside) (.outside)) (.branch (.leaf ⟨3673,846,-2021,-2816,-4044⟩) (.outside) (.outside) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32313 : BoxCovered ⟨⟨1792,2048⟩,⟨3712,3840⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33000 : BoxCovered ⟨⟨2048,2304⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3759,2999,897,-5100,-5178⟩) (.leaf ⟨3748,2819,1057,-5024,-5289⟩) (.leaf ⟨3748,2925,806,-5042,-5142⟩) (.leaf ⟨3737,2753,971,-4972,-5252⟩)) (.branch (.leaf ⟨3736,2643,1182,-4946,-5386⟩) (.leaf ⟨3724,2466,1289,-4868,-5472⟩) (.leaf ⟨3726,2585,1095,-4901,-5349⟩) (.leaf ⟨3714,2416,1203,-4828,-5434⟩)) (.branch (.leaf ⟨3736,2852,716,-4984,-5110⟩) (.leaf ⟨3726,2687,890,-4921,-5218⟩) (.leaf ⟨3725,2781,629,-4927,-5080⟩) (.leaf ⟨3715,2621,812,-4870,-5187⟩)) (.branch (.leaf ⟨3715,2527,1013,-4855,-5314⟩) (.leaf ⟨3704,2367,1121,-4789,-5399⟩) (.leaf ⟨3705,2470,935,-4810,-5283⟩) (.leaf ⟨3693,2317,1042,-4749,-5367⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33001 : BoxCovered ⟨⟨2304,2560⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3710,2290,1380,-4790,-5546⟩) (.leaf ⟨3697,2117,1456,-4712,-5608⟩) (.leaf ⟨3701,2249,1295,-4756,-5508⟩) (.leaf ⟨3688,2082,1372,-4684,-5571⟩)) (.branch (.leaf ⟨3682,1947,1517,-4637,-5661⟩) (.leaf ⟨3667,1780,1565,-4563,-5703⟩) (.leaf ⟨3674,1919,1435,-4613,-5624⟩) (.leaf ⟨3659,1759,1485,-4544,-5668⟩)) (.branch (.leaf ⟨3691,2206,1213,-4721,-5473⟩) (.leaf ⟨3679,2047,1291,-4654,-5537⟩) (.leaf ⟨3682,2164,1135,-4687,-5441⟩) (.leaf ⟨3669,2011,1214,-4625,-5505⟩)) (.branch (.leaf ⟨3665,1890,1355,-4588,-5591⟩) (.leaf ⟨3651,1737,1407,-4524,-5635⟩) (.leaf ⟨3656,1861,1279,-4564,-5559⟩) (.leaf ⟨3643,1713,1333,-4504,-5605⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33002 : BoxCovered ⟨⟨2048,2304⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3713,2711,541,-4872,-5054⟩) (.leaf ⟨3704,2556,739,-4820,-5159⟩) (.leaf ⟨3701,2642,454,-4817,-5030⟩) (.leaf ⟨3693,2492,669,-4770,-5134⟩)) (.branch (.leaf ⟨3694,2412,861,-4765,-5254⟩) (.leaf ⟨3683,2267,967,-4709,-5337⟩) (.leaf ⟨3683,2356,790,-4721,-5227⟩) (.leaf ⟨3673,2217,896,-4670,-5310⟩)) (.branch (.leaf ⟨3689,2575,366,-4763,-5009⟩) (.leaf ⟨3681,2446,542,-4721,-5111⟩) (.leaf ⟨3676,2509,277,-4710,-4991⟩) (.leaf ⟨3670,2387,461,-4673,-5091⟩)) (.branch (.leaf ⟨3672,2299,723,-4677,-5203⟩) (.leaf ⟨3662,2167,828,-4631,-5286⟩) (.leaf ⟨3662,2243,659,-4634,-5182⟩) (.leaf ⟨3652,2118,764,-4593,-5263⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33003 : BoxCovered ⟨⟨2304,2560⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3672,2121,1060,-4652,-5411⟩) (.leaf ⟨3660,1975,1140,-4595,-5475⟩) (.leaf ⟨3662,2078,989,-4618,-5384⟩) (.leaf ⟨3651,1939,1069,-4566,-5448⟩)) (.branch (.leaf ⟨3648,1831,1206,-4539,-5530⟩) (.leaf ⟨3634,1689,1261,-4483,-5576⟩) (.leaf ⟨3639,1801,1136,-4513,-5503⟩) (.leaf ⟨3626,1665,1192,-4462,-5550⟩)) (.branch (.leaf ⟨3652,2034,921,-4584,-5359⟩) (.leaf ⟨3641,1902,1001,-4536,-5423⟩) (.leaf ⟨3642,1991,856,-4550,-5336⟩) (.leaf ⟨3631,1864,936,-4506,-5400⟩)) (.branch (.leaf ⟨3629,1770,1069,-4488,-5478⟩) (.outside) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3010 : BoxCovered ⟨⟨1024,1536⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4461,12308,-757,-11263,-3881⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4460,12179,-1394,-10733,-3296⟩)) (.branch (.leaf ⟨4450,12774,1599,-11453,-5370⟩) (.leaf ⟨4456,12245,3836,-11182,-6646⟩) (.leaf ⟨4428,12428,986,-10951,-4798⟩) (.leaf ⟨4433,11793,3135,-10759,-6058⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4453,11753,-1890,-10127,-2849⟩) (.leaf ⟨4464,0,0,-8563,-995⟩) (.leaf ⟨4443,11156,-2288,-9489,-2505⟩)) (.branch (.leaf ⟨4402,11895,439,-10415,-4326⟩) (.leaf ⟨4405,11234,2473,-10307,-5553⟩) (.leaf ⟨4375,11258,-50,-9867,-3937⟩) (.leaf ⟨4375,10620,1862,-9843,-5120⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3011 : BoxCovered ⟨⟨1536,2048⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4445,10918,5538,-10466,-7654⟩) (.leaf ⟨4416,9178,6539,-9439,-8337⟩) (.leaf ⟨4420,10476,4715,-10130,-7061⟩) (.leaf ⟨4393,8859,5679,-9201,-7761⟩)) (.branch (.leaf ⟨4376,7422,7030,-8320,-8723⟩) (.leaf ⟨4325,5806,7200,-7265,-8884⟩) (.leaf ⟨4357,7253,6218,-8183,-8188⟩) (.leaf ⟨4311,5763,6463,-7217,-8403⟩)) (.branch (.leaf ⟨4393,9985,3949,-9770,-6538⟩) (.leaf ⟨4369,8512,4895,-8940,-7246⟩) (.leaf ⟨4365,9474,3252,-9398,-6080⟩) (.leaf ⟨4344,8148,4187,-8664,-6787⟩)) (.branch (.leaf ⟨4336,7052,5474,-8022,-7703⟩) (.leaf ⟨4295,5684,5781,-7142,-7961⟩) (.leaf ⟨4314,6826,4795,-7842,-7266⟩) (.leaf ⟨4278,5574,5151,-7045,-7558⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3012 : BoxCovered ⟨⟨1024,1536⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4464,0,0,-7834,-779⟩) (.leaf ⟨4432,10465,-2611,-8837,-2239⟩) (.leaf ⟨4461,8885,-4949,-7087,-631⟩) (.leaf ⟨4418,9726,-2879,-8181,-2037⟩)) (.branch (.leaf ⟨4364,10567,-485,-9325,-3608⟩) (.leaf ⟨4344,9986,1308,-9378,-4753⟩) (.leaf ⟨4351,9856,-872,-8780,-3341⟩) (.leaf ⟨4311,9353,813,-8919,-4443⟩)) (.branch (.leaf ⟨4443,8123,-5063,-6343,-548⟩) (.leaf ⟨4403,8968,-3103,-7528,-1883⟩) (.leaf ⟨4424,7341,-5144,-5604,-492⟩) (.leaf ⟨4387,8208,-3296,-6877,-1765⟩)) (.branch (.leaf ⟨4338,9145,-1213,-8235,-3127⟩) (.leaf ⟨4278,8733,376,-8470,-4185⟩) (.leaf ⟨4325,8446,-1514,-7694,-2954⟩) (.leaf ⟨4245,8132,-9,-8033,-3973⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3013 : BoxCovered ⟨⟨1536,2048⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4335,8959,2627,-9021,-5682⟩) (.leaf ⟨4318,7775,3550,-8381,-6382⟩) (.leaf ⟨4305,8449,2072,-8646,-5337⟩) (.leaf ⟨4291,7398,2979,-8094,-6025⟩)) (.branch (.leaf ⟨4291,6582,4178,-7649,-6873⟩) (.leaf ⟨4260,5439,4572,-6931,-7192⟩) (.leaf ⟨4269,6326,3620,-7447,-6523⟩) (.leaf ⟨4241,5285,4042,-6803,-6861⟩)) (.branch (.leaf ⟨4274,7950,1581,-8277,-5042⟩) (.leaf ⟨4264,7021,2470,-7807,-5713⟩) (.leaf ⟨4242,7465,1148,-7916,-4791⟩) (.leaf ⟨4235,6649,2016,-7524,-5442⟩)) (.branch (.leaf ⟨4246,6060,3114,-7239,-6212⟩) (.leaf ⟨4221,5115,3556,-6665,-6563⟩) (.leaf ⟨4221,5790,2659,-7029,-5937⟩) (.leaf ⟨4200,4934,3114,-6520,-6296⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3020 : BoxCovered ⟨⟨0,512⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.leaf ⟨4369,-3839,-72,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4340,-3759,-88,0,0⟩) (.branch (.leaf ⟨4368,-3823,-207,0,0⟩) (.leaf ⟨4378,-4474,-7059,0,0⟩) (.leaf ⟨4350,-6450,-5493,0,0⟩) (.leaf ⟨4361,-4978,-6776,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3021 : BoxCovered ⟨⟨512,1024⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4403,3136,-7925,0,0⟩) (.leaf ⟨4412,5080,-6770,0,0⟩) (.leaf ⟨4371,2380,-7784,0,0⟩) (.leaf ⟨4384,4280,-6726,0,0⟩)) (.branch (.leaf ⟨4365,-2565,-7861,0,0⟩) (.leaf ⟨4328,-472,-8060,0,0⟩) (.leaf ⟨4352,-3171,-7587,0,0⟩) (.leaf ⟨4319,-1184,-7846,0,0⟩)) (.branch (.leaf ⟨4337,1602,-7649,0,0⟩) (.leaf ⟨4354,3466,-6697,0,0⟩) (.leaf ⟨4300,810,-7532,0,0⟩) (.leaf ⟨4321,2642,-6694,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3022 : BoxCovered ⟨⟨0,512⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.leaf ⟨4305,-3663,-105,0,0⟩) (.branch (.leaf ⟨4328,-6890,-5189,0,0⟩) (.leaf ⟨4343,-5488,-6465,0,0⟩) (.leaf ⟨4303,-7254,-4839,0,0⟩) (.leaf ⟨4322,-5928,-6119,0,0⟩)) (.leaf ⟨4265,-3549,-123,0,0⟩) (.branch (.leaf ⟨4272,-7377,-4443,0,0⟩) (.leaf ⟨4295,-6157,-5710,0,0⟩) (.leaf ⟨4233,-7169,-4021,0,0⟩) (.leaf ⟨4259,-6084,-5236,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3023 : BoxCovered ⟨⟨512,1024⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4338,-3779,-7307,0,0⟩) (.leaf ⟨4311,-1893,-7638,0,0⟩) (.leaf ⟨4323,-4321,-6998,0,0⟩) (.leaf ⟨4301,-2543,-7409,0,0⟩)) (.branch (.leaf ⟨4259,22,-7432,0,0⟩) (.leaf ⟨4286,1817,-6719,0,0⟩) (.leaf ⟨4255,-720,-7322,0,0⟩) (.leaf ⟨4248,1021,-6749,0,0⟩)) (.branch (.leaf ⟨4301,-4678,-6616,0,0⟩) (.leaf ⟨4286,-3037,-7102,0,0⟩) (.leaf ⟨4270,-4764,-6137,0,0⟩) (.leaf ⟨4261,-3295,-6675,0,0⟩)) (.branch (.leaf ⟨4248,-1340,-7139,0,0⟩) (.leaf ⟨4207,309,-6724,0,0⟩) (.leaf ⟨4232,-1762,-6823,0,0⟩) (.leaf ⟨4181,-251,-6572,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3030 : BoxCovered ⟨⟨1024,1536⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4403,6551,-5208,-4875,-457⟩) (.leaf ⟨4369,7453,-3468,-6229,-1674⟩) (.leaf ⟨4380,5757,-5271,-4170,-440⟩) (.leaf ⟨4351,6708,-3631,-5583,-1600⟩)) (.branch (.leaf ⟨4312,7765,-1783,-7154,-2816⟩) (.leaf ⟨4235,7552,-348,-7601,-3793⟩) (.leaf ⟨4298,7101,-2029,-6616,-2705⟩) (.leaf ⟨4224,6994,-651,-7174,-3647⟩)) (.branch (.leaf ⟨4354,4959,-5347,0,0⟩) (.leaf ⟨4331,5969,-3797,-4944,-1539⟩) (.leaf ⟨4327,4156,-5451,0,0⟩) (.leaf ⟨4311,5234,-3982,-4319,-1489⟩)) (.branch (.leaf ⟨4284,6453,-2263,-6075,-2611⟩) (.leaf ⟨4213,6618,-714,-6751,-3528⟩) (.leaf ⟨4269,5816,-2500,-5530,-2529⟩) (.leaf ⟨4202,6138,-906,-6329,-3431⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3031 : BoxCovered ⟨⟨1536,2048⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4210,6996,767,-7567,-4579⟩) (.leaf ⟨4205,6284,1612,-7246,-5209⟩) (.leaf ⟨4177,6544,429,-7230,-4403⟩) (.leaf ⟨4176,5928,1253,-6975,-5008⟩)) (.branch (.leaf ⟨4196,5518,2249,-6818,-5696⟩) (.leaf ⟨4179,4746,2711,-6369,-6058⟩) (.leaf ⟨4169,5248,1881,-6609,-5485⟩) (.leaf ⟨4156,4551,2347,-4970,-3382⟩)) (.branch (.leaf ⟨4144,6108,128,-6906,-4258⟩) (.leaf ⟨4145,5581,934,-6712,-4838⟩) (.leaf ⟨4123,5737,-45,-6589,-4139⟩) (.leaf ⟨4114,5246,648,-6459,-4696⟩)) (.branch (.leaf ⟨4142,4980,1551,-6403,-5302⟩) (.leaf ⟨4133,4355,2015,-4725,-3353⟩) (.leaf ⟨4113,4718,1255,-4466,-2871⟩) (.leaf ⟨4108,4157,1716,-4496,-3342⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3032 : BoxCovered ⟨⟨1024,1536⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,3349,-5590,0,0⟩) (.leaf ⟨4289,4496,-4200,-3731,-1463⟩) (.leaf ⟨4266,2553,-5752,0,0⟩) (.leaf ⟨4267,3760,-4455,-3199,-1470⟩)) (.branch (.leaf ⟨4254,5184,-2756,-4980,-2453⟩) (.leaf ⟨4191,5688,-1064,-5902,-3349⟩) (.leaf ⟨4240,4552,-3046,-4428,-2382⟩) (.leaf ⟨4178,5265,-1192,-5470,-3277⟩)) (.branch (.leaf ⟨4232,1804,-5891,-1733,-980⟩) (.leaf ⟨4242,3040,-4722,-2749,-1529⟩) (.leaf ⟨4196,1155,-5931,-1519,-1221⟩) (.leaf ⟨4213,2371,-4940,-2391,-1640⟩)) (.branch (.leaf ⟨4224,3921,-3372,-3899,-2326⟩) (.leaf ⟨4166,4870,-1294,-3048,-1798⟩) (.leaf ⟨4207,3305,-3703,-2434,-1644⟩) (.leaf ⟨4153,4501,-1374,-2856,-1989⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3033 : BoxCovered ⟨⟨1536,2048⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4114,5352,-252,-6276,-4041⟩) (.leaf ⟨4081,4921,387,-6215,-4578⟩) (.leaf ⟨4105,4987,-428,-5966,-3962⟩) (.leaf ⟨4047,4606,144,-5982,-4482⟩)) (.branch (.leaf ⟨4085,4461,988,-4226,-2912⟩) (.leaf ⟨4082,3960,1449,-4284,-3347⟩) (.leaf ⟨4055,4212,745,-4006,-2964⟩) (.branch (.leaf ⟨3853,3931,1165,-5698,-5186⟩) (.leaf ⟨3839,3696,1359,-5581,-5335⟩) (.leaf ⟨3841,3828,1052,-5619,-5130⟩) (.leaf ⟨3828,3606,1244,-5511,-5278⟩))) (.branch (.leaf ⟨4096,4642,-577,-3388,-2212⟩) (.leaf ⟨4025,4300,-95,-5756,-4404⟩) (.leaf ⟨4086,4317,-701,-3190,-2359⟩) (.leaf ⟨4011,4057,-113,-3442,-2733⟩)) (.branch (.leaf ⟨4023,3970,520,-3805,-3026⟩) (.branch (.leaf ⟨3829,3728,929,-5541,-5079⟩) (.leaf ⟨3817,3516,1135,-5442,-5226⟩) (.leaf ⟨3817,3628,822,-5465,-5032⟩) (.leaf ⟨3805,3430,1020,-5373,-5177⟩)) (.leaf ⟨3989,3735,303,-3621,-3095⟩) (.branch (.leaf ⟨3805,3530,718,-5389,-4990⟩) (.leaf ⟨3794,3339,934,-5306,-5132⟩) (.leaf ⟨3792,3433,617,-5315,-4951⟩) (.leaf ⟨3782,3256,818,-5239,-5091⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3100 : BoxCovered ⟨⟨2048,2560⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4273,4364,7141,-6328,-8877⟩) (.leaf ⟨4216,3104,6912,-5519,-8748⟩) (.leaf ⟨4261,4420,6487,-6350,-8455⟩) (.leaf ⟨4206,3231,6341,-5593,-8386⟩)) (.branch (.leaf ⟨4154,2018,6560,-4836,-8532⟩) (.leaf ⟨4085,1099,6125,-4270,-8258⟩) (.leaf ⟨4149,2198,6071,-4946,-8228⟩) (.leaf ⟨4084,1313,5711,-4405,-8007⟩)) (.branch (.leaf ⟨4247,4435,5874,-6343,-8064⟩) (.leaf ⟨4197,3320,5802,-5639,-8047⟩) (.leaf ⟨4234,4418,5303,-6314,-7703⟩) (.leaf ⟨4187,3375,5294,-5661,-7730⟩)) (.branch (.leaf ⟨4142,2340,5603,-5030,-7939⟩) (.leaf ⟨4082,1494,5312,-4515,-7767⟩) (.leaf ⟨4134,2449,5158,-5091,-7667⟩) (.leaf ⟨4078,1642,4929,-4603,-7537⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3101 : BoxCovered ⟨⟨2560,3072⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4007,331,5636,-3810,-7949⟩) (.leaf ⟨3971,-299,5117,-3445,-7620⟩) (.leaf ⟨4011,568,5292,-3960,-7746⟩) (.leaf ⟨3939,-50,4835,-3602,-7460⟩)) (.branch (.leaf ⟨3980,-806,4585,-3163,-7284⟩) (.leaf ⟨3987,-1203,4056,-2953,-6951⟩) (.leaf ⟨3950,-553,4360,-3322,-7162⟩) (.leaf ⟨3960,-952,3881,-3110,-6861⟩)) (.branch (.leaf ⟨4013,773,4956,-4087,-7549⟩) (.leaf ⟨3937,170,4559,-3740,-7303⟩) (.leaf ⟨4014,949,4632,-4195,-7360⟩) (.leaf ⟨3942,363,4288,-3859,-7150⟩)) (.branch (.leaf ⟨3919,-326,4137,-3464,-7040⟩) (.leaf ⟨3931,-724,3705,-3252,-6770⟩) (.leaf ⟨3887,-123,3916,-3590,-6920⟩) (.leaf ⟨3901,-518,3528,-3381,-6679⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3102 : BoxCovered ⟨⟨2048,2560⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4221,4372,4773,-6264,-7370⟩) (.leaf ⟨4175,3400,4817,-5662,-7435⟩) (.leaf ⟨4206,4303,4281,-6198,-7066⟩) (.leaf ⟨4164,3399,4371,-5645,-7162⟩)) (.branch (.leaf ⟨4127,2529,4737,-5131,-7411⟩) (.leaf ⟨4072,1762,4563,-4672,-7320⟩) (.leaf ⟨4118,2582,4340,-5153,-7172⟩) (.leaf ⟨4066,1856,4214,-4723,-7114⟩)) (.branch (.leaf ⟨4190,4214,3827,-6118,-6789⟩) (.leaf ⟨4152,3376,3955,-5613,-6912⟩) (.leaf ⟨4173,4110,3409,-6028,-6538⟩) (.leaf ⟨4139,3335,3568,-5569,-6682⟩)) (.branch (.leaf ⟨4107,2612,3965,-5159,-6950⟩) (.leaf ⟨4060,1927,3883,-4759,-6922⟩) (.leaf ⟨4098,2622,3614,-5151,-6744⟩) (.leaf ⟨4052,1978,3570,-4780,-6742⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3103 : BoxCovered ⟨⟨2560,3072⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4013,1097,4318,-4284,-7178⟩) (.leaf ⟨3945,531,4025,-3962,-7002⟩) (.leaf ⟨4010,1222,4018,-4356,-7006⟩) (.leaf ⟨3947,676,3769,-4049,-6860⟩)) (.branch (.leaf ⟨3868,57,3698,-3701,-6802⟩) (.leaf ⟨3870,-333,3353,-3496,-6589⟩) (.leaf ⟨3874,215,3485,-3798,-6688⟩) (.leaf ⟨3840,-167,3179,-3599,-6500⟩)) (.branch (.leaf ⟨4006,1324,3730,-4414,-6842⟩) (.leaf ⟨3947,801,3522,-4122,-6724⟩) (.leaf ⟨4001,1406,3455,-4457,-6688⟩) (.leaf ⟨3945,905,3285,-4183,-6595⟩)) (.branch (.leaf ⟨3879,354,3277,-3882,-6578⟩) (.leaf ⟨3807,-19,3007,-3690,-6414⟩) (.leaf ⟨3881,475,3076,-3955,-6473⟩) (.leaf ⟨3809,112,2840,-3770,-6330⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3110 : BoxCovered ⟨⟨3072,3584⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3989,-1503,3538,-2804,-6627⟩) (.leaf ⟨3987,-1718,3040,-2707,-6316⟩) (.leaf ⟨3965,-1259,3408,-2956,-6565⟩) (.leaf ⟨3966,-1484,2949,-2853,-6278⟩)) (.branch (.leaf ⟨3978,-1858,2569,-2655,-6020⟩) (.leaf ⟨3962,-1934,2130,-2640,-5742⟩) (.leaf ⟨3961,-1638,2512,-2794,-6002⟩) (.leaf ⟨3947,-1729,2102,-2771,-5740⟩)) (.branch (.leaf ⟨3939,-1035,3274,-3096,-6501⟩) (.leaf ⟨3943,-1269,2853,-2989,-6236⟩) (.leaf ⟨3912,-831,3137,-3224,-6435⟩) (.leaf ⟨3919,-1070,2752,-3114,-6193⟩)) (.branch (.leaf ⟨3941,-1434,2449,-2924,-5980⟩) (.branch (.leaf ⟨3589,-1565,2171,-2868,-5798⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3598,-1253,2491,-3029,-6022⟩) (.leaf ⟨3587,-1324,2305,-3004,-5903⟩) (.leaf ⟨3589,-1161,2451,-3088,-6007⟩) (.leaf ⟨3578,-1234,2272,-3061,-5892⟩)) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3111 : BoxCovered ⟨⟨3584,4096⟩,⟨2048,2304⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3112 : BoxCovered ⟨⟨3072,3584⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3884,-646,3000,-3341,-6369⟩) (.leaf ⟨3893,-888,2648,-3229,-6148⟩) (.leaf ⟨3854,-477,2861,-3446,-6303⟩) (.branch (.leaf ⟨3578,-707,2650,-3333,-6165⟩) (.leaf ⟨3570,-814,2488,-3288,-6062⟩) (.leaf ⟨3569,-627,2593,-3384,-6140⟩) (.leaf ⟨3560,-735,2438,-3338,-6041⟩))) (.branch (.branch (.leaf ⟨3580,-1072,2411,-3144,-5991⟩) (.outside) (.leaf ⟨3571,-987,2369,-3199,-5975⟩) (.outside)) (.outside) (.branch (.leaf ⟨3561,-906,2327,-3251,-5959⟩) (.outside) (.outside) (.outside)) (.outside)) (.branch (.leaf ⟨3825,-326,2724,-3541,-6238⟩) (.branch (.leaf ⟨3559,-551,2535,-3432,-6114⟩) (.leaf ⟨3551,-659,2387,-3386,-6020⟩) (.leaf ⟨3549,-479,2478,-3478,-6089⟩) (.leaf ⟨3541,-587,2337,-3432,-6000⟩)) (.leaf ⟨3794,-189,2587,-3626,-6174⟩) (.branch (.leaf ⟨3539,-410,2420,-3521,-6064⟩) (.outside) (.leaf ⟨3528,-345,2363,-3563,-6040⟩) (.outside))) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3113 : BoxCovered ⟨⟨3584,4096⟩,⟨2304,2560⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3120 : BoxCovered ⟨⟨2048,2560⟩,⟨2560,2816⟩⟩ :=
  covered_branch box31200 box31201 box31202 box31203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3121 : BoxCovered ⟨⟨2560,3072⟩,⟨2560,2816⟩⟩ :=
  covered_branch box31210 box31211 box31212 box31213

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3122 : BoxCovered ⟨⟨2048,2560⟩,⟨2816,3072⟩⟩ :=
  covered_branch box31220 box31221 box31222 box31223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3123 : BoxCovered ⟨⟨2560,3072⟩,⟨2816,3072⟩⟩ :=
  covered_branch box31230 box31231 box31232 box31233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3200 : BoxCovered ⟨⟨0,512⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.leaf ⟨4218,-3418,-140,0,0⟩) (.branch (.leaf ⟨4188,-6728,-3610,0,0⟩) (.leaf ⟨4217,-5779,-4740,0,0⟩) (.leaf ⟨4145,-6205,-3234,0,0⟩) (.leaf ⟨4175,-5375,-4267,0,0⟩)) (.leaf ⟨4166,-3269,-157,2299,-3602⟩) (.branch (.leaf ⟨4100,-5688,-2900,0,0⟩) (.leaf ⟨4132,-4958,-3837,0,0⟩) (.leaf ⟨4056,-5209,-2604,0,0⟩) (.leaf ⟨4088,-4563,-3454,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3201 : BoxCovered ⟨⟨512,1024⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4231,-4622,-5602,0,0⟩) (.leaf ⟨4228,-3329,-6156,0,0⟩) (.leaf ⟨4190,-4361,-5070,0,0⟩) (.leaf ⟨4189,-3226,-5611,0,0⟩)) (.branch (.leaf ⟨4205,-1974,-6381,0,0⟩) (.leaf ⟨4164,-626,-6268,0,0⟩) (.leaf ⟨4172,-2034,-5874,0,0⟩) (.leaf ⟨4138,-843,-5854,0,0⟩)) (.branch (.leaf ⟨4150,-4065,-4576,0,0⟩) (.leaf ⟨4151,-3063,-5089,0,0⟩) (.leaf ⟨4108,-3772,-4130,0,0⟩) (.leaf ⟨4113,-2883,-4610,0,0⟩)) (.branch (.leaf ⟨4136,-2008,-5363,0,0⟩) (.leaf ⟨4106,-954,-5399,0,0⟩) (.leaf ⟨4102,-1945,-4883,0,0⟩) (.leaf ⟨4073,-1005,-4949,-595,-2149⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3202 : BoxCovered ⟨⟨0,512⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.leaf ⟨4109,-3104,-171,1893,-3825⟩) (.branch (.leaf ⟨4013,-4770,-2343,0,0⟩) (.leaf ⟨4046,-4199,-3112,0,0⟩) (.leaf ⟨3971,-4373,-2111,0,0⟩) (.leaf ⟨4005,-3866,-2809,0,0⟩)) (.leaf ⟨4034,-4242,-756,1564,-4028⟩) (.branch (.leaf ⟨3930,-4013,-1905,0,0⟩) (.leaf ⟨3965,-3562,-2539,0,0⟩) (.leaf ⟨3891,-3688,-1722,0,0⟩) (.leaf ⟨3926,-3285,-2298,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3203 : BoxCovered ⟨⟨512,1024⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4068,-3497,-3732,0,0⟩) (.leaf ⟨4075,-2704,-4178,0,0⟩) (.leaf ⟨4028,-3240,-3375,0,0⟩) (.leaf ⟨4037,-2533,-3790,283,-2733⟩)) (.branch (.leaf ⟨4068,-1866,-4443,-118,-2413⟩) (.leaf ⟨4044,-1024,-4527,-587,-2387⟩) (.leaf ⟨4033,-1783,-4045,-149,-2639⟩) (.leaf ⟨4013,-1024,-4139,-583,-2609⟩)) (.branch (.leaf ⟨3989,-3004,-3057,606,-3086⟩) (.leaf ⟨4000,-2371,-3442,221,-2938⟩) (.leaf ⟨3951,-2786,-2773,521,-3266⟩) (.leaf ⟨3964,-2219,-3129,163,-3129⟩)) (.branch (.leaf ⟨3998,-1697,-3684,-180,-2848⟩) (.leaf ⟨3981,-1013,-3785,-584,-2816⟩) (.leaf ⟨3964,-1612,-3360,-210,-3043⟩) (.leaf ⟨3950,-996,-3464,-587,-3009⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3210 : BoxCovered ⟨⟨1024,1536⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4155,651,-5816,-1365,-1476⟩) (.leaf ⟨4181,1794,-5036,-2114,-1792⟩) (.leaf ⟨4112,294,-5553,-1252,-1730⟩) (.leaf ⟨4143,1334,-4972,-1905,-1971⟩)) (.branch (.leaf ⟨4187,2730,-3975,-2281,-1871⟩) (.leaf ⟨4139,4156,-1434,-2686,-2175⟩) (.leaf ⟨4161,2225,-4120,-2148,-2087⟩) (.branch (.leaf ⟨3951,3930,-1627,-4097,-3133⟩) (.leaf ⟨3924,3891,-1311,-4609,-3461⟩) (.leaf ⟨3941,3771,-1639,-3895,-3126⟩) (.leaf ⟨3915,3740,-1334,-4429,-3453⟩))) (.branch (.leaf ⟨4067,56,-5201,-1167,-1976⟩) (.leaf ⟨4102,987,-4774,-1745,-2163⟩) (.leaf ⟨4033,-104,-4818,-1101,-2210⟩) (.leaf ⟨4061,730,-4498,-1620,-2358⟩)) (.branch (.branch (.leaf ⟨3959,1707,-4328,-2577,-2505⟩) (.leaf ⟨3956,2089,-3918,-3091,-2785⟩) (.leaf ⟨3942,1527,-4269,-2437,-2551⟩) (.leaf ⟨3940,1895,-3906,-2925,-2807⟩)) (.branch (.leaf ⟨3932,3618,-1648,-3691,-3120⟩) (.leaf ⟨3906,3593,-1354,-4247,-3446⟩) (.leaf ⟨3923,3471,-1653,-3493,-3117⟩) (.leaf ⟨3897,3452,-1369,-4063,-3439⟩)) (.branch (.leaf ⟨3924,1369,-4185,-2312,-2604⟩) (.leaf ⟨3924,1721,-3865,-2770,-2835⟩) (.leaf ⟨3906,1229,-4083,-2200,-2662⟩) (.leaf ⟨3907,1565,-3800,-2630,-2870⟩)) (.branch (.leaf ⟨3913,3329,-1656,-3304,-3119⟩) (.leaf ⟨3888,3316,-1382,-3878,-3432⟩) (.leaf ⟨3904,3192,-1656,-3120,-3124⟩) (.leaf ⟨3879,3184,-1392,-3694,-3427⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3211 : BoxCovered ⟨⟨1536,2048⟩,⟨3072,3328⟩⟩ :=
  covered_branch box32110 box32111 box32112 box32113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3212 : BoxCovered ⟨⟨1024,1536⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4003,-214,-4440,-1051,-2432⟩) (.leaf ⟨4019,536,-4193,-1522,-2550⟩) (.leaf ⟨3977,-293,-4083,-1012,-2641⟩) (.leaf ⟨3979,386,-3888,-1443,-2736⟩)) (.branch (.branch (.leaf ⟨3887,1105,-3969,-2101,-2724⟩) (.leaf ⟨3890,1425,-3718,-2501,-2910⟩) (.leaf ⟨3869,994,-3847,-2011,-2790⟩) (.leaf ⟨3872,1300,-3623,-2386,-2956⟩)) (.branch (.leaf ⟨3890,1719,-3427,-2963,-3141⟩) (.leaf ⟨3870,3057,-1399,-3512,-3424⟩) (.leaf ⟨3874,1581,-3364,-2821,-3166⟩) (.leaf ⟨3861,2935,-1403,-3337,-3424⟩)) (.branch (.leaf ⟨3851,895,-3722,-1931,-2858⟩) (.leaf ⟨3855,1187,-3521,-2280,-3006⟩) (.leaf ⟨3833,806,-3596,-1860,-2928⟩) (.leaf ⟨3837,1084,-3414,-2187,-3060⟩)) (.branch (.leaf ⟨3857,1456,-3288,-2693,-3196⟩) (.leaf ⟨3852,2817,-1406,-3168,-3429⟩) (.leaf ⟨3840,1342,-3203,-2575,-3232⟩) (.leaf ⟨3841,1577,-2964,-3017,-3441⟩))) (.branch (.leaf ⟨3949,-351,-3752,-982,-2839⟩) (.leaf ⟨3941,265,-3597,-1379,-2915⟩) (.leaf ⟨3920,-394,-3448,-959,-3025⟩) (.leaf ⟨3904,168,-3324,-1327,-3087⟩)) (.branch (.branch (.leaf ⟨3815,726,-3470,-1797,-3000⟩) (.leaf ⟨3820,992,-3305,-2101,-3117⟩) (.leaf ⟨3798,652,-3346,-1740,-3072⟩) (.leaf ⟨3803,907,-3195,-2025,-3176⟩)) (.branch (.leaf ⟨3824,1238,-3113,-2465,-3271⟩) (.leaf ⟨3825,1463,-2897,-2890,-3464⟩) (.leaf ⟨3807,1143,-3021,-2369,-3315⟩) (.leaf ⟨3809,1359,-2823,-2774,-3491⟩)) (.branch (.leaf ⟨3780,585,-3226,-1691,-3145⟩) (.leaf ⟨3786,829,-3087,-1958,-3237⟩) (.leaf ⟨3763,524,-3108,-1646,-3217⟩) (.leaf ⟨3769,758,-2981,-1898,-3300⟩)) (.branch (.leaf ⟨3790,1055,-2927,-2282,-3362⟩) (.leaf ⟨3793,1263,-2746,-2669,-3523⟩) (.leaf ⟨3774,975,-2833,-2204,-3412⟩) (.leaf ⟨3777,1174,-2667,-2576,-3559⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3213 : BoxCovered ⟨⟨1536,2048⟩,⟨3328,3584⟩⟩ :=
  covered_branch box32130 box32131 box32132 box32133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3220 : BoxCovered ⟨⟨0,512⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.leaf ⟨3957,-3569,-618,1296,-4215⟩) (.branch (.leaf ⟨3853,-3392,-1558,0,0⟩) (.leaf ⟨3889,-3033,-2083,753,-3602⟩) (.leaf ⟨3816,-3123,-1413,922,-3933⟩) (.leaf ⟨3852,-2802,-1891,663,-3745⟩)) (.leaf ⟨3885,-3016,-508,1076,-4390⟩) (.branch (.leaf ⟨3780,-2879,-1282,826,-4050⟩) (.leaf ⟨3817,-2591,-1718,580,-3879⟩) (.leaf ⟨3746,-2656,-1165,738,-4162⟩) (.leaf ⟨3784,-2398,-1563,505,-4006⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3221 : BoxCovered ⟨⟨512,1024⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3915,-2586,-2518,444,-3433⟩) (.leaf ⟨3929,-2076,-2848,110,-3306⟩) (.leaf ⟨3879,-2402,-2289,372,-3590⟩) (.leaf ⟨3896,-1943,-2596,59,-3472⟩)) (.branch (.leaf ⟨3932,-1530,-3067,-239,-3225⟩) (.leaf ⟨3919,-972,-3173,-592,-3191⟩) (.leaf ⟨3900,-1450,-2802,-267,-3396⟩) (.leaf ⟨3889,-945,-2908,-599,-3361⟩)) (.branch (.leaf ⟨3845,-2231,-2084,307,-3737⟩) (.leaf ⟨3863,-1819,-2368,12,-3628⟩) (.leaf ⟨3813,-2075,-1899,246,-3875⟩) (.leaf ⟨3832,-1703,-2163,-31,-3775⟩)) (.branch (.leaf ⟨3869,-1374,-2563,-295,-3556⟩) (.leaf ⟨3861,-916,-2668,-606,-3521⟩) (.leaf ⟨3839,-1300,-2346,-321,-3707⟩) (.leaf ⟨3832,-885,-2450,-615,-3672⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3222 : BoxCovered ⟨⟨0,512⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.leaf ⟨3819,-2561,-419,895,-4555⟩) (.branch (.leaf ⟨3713,-2453,-1060,658,-4269⟩) (.leaf ⟨3751,-2221,-1424,436,-4126⟩) (.leaf ⟨3681,-2268,-966,585,-4371⟩) (.leaf ⟨3720,-2059,-1299,372,-4240⟩)) (.leaf ⟨3757,-2183,-348,745,-4712⟩) (.branch (.leaf ⟨3650,-2099,-881,518,-4469⟩) (.leaf ⟨3691,-1910,-1186,315,-4350⟩) (.leaf ⟨3622,-1944,-805,457,-4564⟩) (.leaf ⟨3663,-1774,-1085,261,-4454⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3223 : BoxCovered ⟨⟨512,1024⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3781,-1930,-1733,191,-4006⟩) (.leaf ⟨3802,-1595,-1977,-72,-3913⟩) (.leaf ⟨3752,-1797,-1583,139,-4130⟩) (.leaf ⟨3773,-1494,-1809,-110,-4044⟩)) (.branch (.leaf ⟨3810,-1230,-2150,-346,-3849⟩) (.leaf ⟨3805,-853,-2251,-624,-3815⟩) (.leaf ⟨3782,-1164,-1972,-370,-3984⟩) (.leaf ⟨3778,-820,-2070,-634,-3951⟩)) (.branch (.leaf ⟨3723,-1674,-1448,92,-4248⟩) (.leaf ⟨3745,-1399,-1657,-145,-4169⟩) (.leaf ⟨3695,-1560,-1325,48,-4361⟩) (.leaf ⟨3718,-1312,-1520,-178,-4287⟩)) (.branch (.leaf ⟨3755,-1100,-1811,-392,-4112⟩) (.branch (.leaf ⟨3596,-876,-1927,-578,-4054⟩) (.leaf ⟨3593,-715,-1959,-705,-4044⟩) (.outside) (.outside)) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3230 : BoxCovered ⟨⟨1024,1536⟩,⟨3584,3840⟩⟩ :=
  covered_branch box32300 box32301 box32302 box32303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3231 : BoxCovered ⟨⟨1536,2048⟩,⟨3584,3840⟩⟩ :=
  covered_branch box32310 box32311 box32312 box32313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3232 : BoxCovered ⟨⟨1024,1536⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3641,-572,-2327,-833,-3774⟩) (.leaf ⟨3633,-382,-2324,-973,-3779⟩) (.leaf ⟨3627,-568,-2233,-833,-3843⟩) (.leaf ⟨3620,-388,-2232,-969,-3847⟩)) (.branch (.leaf ⟨3623,-198,-2304,-1111,-3791⟩) (.leaf ⟨3612,-20,-2269,-1251,-3809⟩) (.leaf ⟨3611,-211,-2216,-1104,-3858⟩) (.leaf ⟨3600,-41,-2184,-1238,-3875⟩)) (.branch (.leaf ⟨3614,-565,-2144,-832,-3911⟩) (.leaf ⟨3607,-392,-2145,-965,-3914⟩) (.leaf ⟨3601,-560,-2059,-833,-3976⟩) (.leaf ⟨3595,-395,-2061,-962,-3979⟩)) (.branch (.leaf ⟨3598,-223,-2131,-1097,-3923⟩) (.leaf ⟨3587,-59,-2102,-1227,-3939⟩) (.outside) (.outside))) (.branch (.branch (.leaf ⟨3618,151,-2219,-1433,-3836⟩) (.leaf ⟨3627,313,-2156,-1767,-3882⟩) (.leaf ⟨3604,123,-2138,-1458,-3900⟩) (.outside)) (.branch (.leaf ⟨3634,465,-2081,-1953,-3930⟩) (.outside) (.outside) (.outside)) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3233 : BoxCovered ⟨⟨1536,2048⟩,⟨3840,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3300 : BoxCovered ⟨⟨2048,2560⟩,⟨3072,3328⟩⟩ :=
  covered_branch box33000 box33001 box33002 box33003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3301 : BoxCovered ⟨⟨2560,3072⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3651,1619,1600,-4492,-5736⟩) (.leaf ⟨3633,1462,1624,-4425,-5761⟩) (.leaf ⟨3643,1603,1522,-4477,-5703⟩) (.leaf ⟨3626,1452,1549,-4414,-5729⟩)) (.branch (.leaf ⟨3614,1311,1637,-4360,-5778⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3636,1587,1447,-4462,-5671⟩) (.leaf ⟨3620,1441,1476,-4402,-5699⟩) (.leaf ⟨3628,1569,1374,-4446,-5642⟩) (.outside)) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3302 : BoxCovered ⟨⟨2048,2560⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3664,2444,186,-4657,-4975⟩) (.leaf ⟨3658,2330,380,-4626,-5073⟩) (.leaf ⟨3652,2380,93,-4606,-4961⟩) (.leaf ⟨3646,2273,299,-4579,-5058⟩)) (.branch (.leaf ⟨3651,2188,598,-4591,-5163⟩) (.leaf ⟨3641,2069,702,-4554,-5243⟩) (.leaf ⟨3639,2133,541,-4549,-5146⟩) (.leaf ⟨3631,2020,644,-4517,-5225⟩)) (.branch (.leaf ⟨3639,2315,1,-4556,-4950⟩) (.leaf ⟨3634,2217,218,-4534,-5045⟩) (.leaf ⟨3631,2219,201,-4507,-4940⟩) (.leaf ⟨3622,2161,136,-4489,-5033⟩)) (.branch (.leaf ⟨3628,2079,486,-4508,-5131⟩) (.leaf ⟨3620,1972,588,-4479,-5210⟩) (.leaf ⟨3617,2026,435,-4467,-5119⟩) (.leaf ⟨3609,1924,535,-4442,-5196⟩))) (.branch (.branch (.leaf ⟨3632,1948,794,-4516,-5315⟩) (.leaf ⟨3622,1827,874,-4476,-5379⟩) (.leaf ⟨3622,1906,735,-4482,-5297⟩) (.outside)) (.outside) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3619,2156,156,-4459,-4933⟩) (.leaf ⟨3610,2106,53,-4445,-5024⟩) (.leaf ⟨3607,2093,114,-4412,-4928⟩) (.leaf ⟨3601,2010,232,-4401,-5017⟩)) (.branch (.leaf ⟨3606,1973,386,-4427,-5108⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3594,2032,74,-4366,-4924⟩) (.outside) (.outside) (.outside)) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3303 : BoxCovered ⟨⟨2560,3072⟩,⟨3328,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box300 : BoxCovered ⟨⟨0,1024⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩))) (.branch (.leaf ⟨4409,-3954,-46,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4392,-3903,-58,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩) (.leaf ⟨4464,0,0,0,0⟩)) (.leaf ⟨4464,0,0,0,0⟩) (.branch (.leaf ⟨4456,4554,-8131,0,0⟩) (.leaf ⟨4460,6622,-6827,0,0⟩) (.leaf ⟨4431,3865,-8049,0,0⟩) (.leaf ⟨4437,5863,-6810,0,0⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box301 : BoxCovered ⟨⟨1024,2048⟩,⟨2048,2560⟩⟩ :=
  covered_branch box3010 box3011 box3012 box3013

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
  covered_branch box3100 box3101 box3102 box3103

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box311 : BoxCovered ⟨⟨3072,4096⟩,⟨2048,2560⟩⟩ :=
  covered_branch box3110 box3111 box3112 box3113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box312 : BoxCovered ⟨⟨2048,3072⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3120 box3121 box3122 box3123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box313 : BoxCovered ⟨⟨3072,4096⟩,⟨2560,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3762,-67,2452,-3702,-6113⟩) (.outside) (.branch (.leaf ⟨3522,83,2405,-3783,-6101⟩) (.leaf ⟨3501,-49,2300,-3725,-6035⟩) (.leaf ⟨3520,133,2337,-3814,-6070⟩) (.outside)) (.outside)) (.outside) (.branch (.branch (.leaf ⟨3519,180,2269,-3843,-6040⟩) (.outside) (.outside) (.outside)) (.outside) (.outside) (.outside)) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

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
theorem box330 : BoxCovered ⟨⟨2048,3072⟩,⟨3072,3584⟩⟩ :=
  covered_branch box3300 box3301 box3302 box3303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box331 : BoxCovered ⟨⟨3072,4096⟩,⟨3072,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box332 : BoxCovered ⟨⟨2048,3072⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box333 : BoxCovered ⟨⟨3072,4096⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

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
  covered_branch box330 box331 box332 box333

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3 : BoxCovered ⟨⟨0,4096⟩,⟨2048,4096⟩⟩ :=
  covered_branch box30 box31 box32 box33

end EHP.Certificates.SepticCriticalPairs.Full
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.Full.caps j := by unfold EHP.Certificates.SepticCriticalPairs.Full.caps; split <;> norm_num
  have inside : (⟨⟨0,4096⟩,⟨2048,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.Full.box3
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.Full.caps, Finset.sum_range_succ] at h ⊢
  exact h

