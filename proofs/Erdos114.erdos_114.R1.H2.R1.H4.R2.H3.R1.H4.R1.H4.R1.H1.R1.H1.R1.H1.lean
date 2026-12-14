import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
theorem box0232130 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.leaf ⟨4337,-1882,-2847,6822,-2635⟩) (.branch (.leaf ⟨4312,-1832,-2832,6831,-2669⟩) (.leaf ⟨4314,-1787,-2842,6768,-2611⟩) (.leaf ⟨4311,-1801,-2898,6778,-2594⟩) (.leaf ⟨4313,-1755,-2907,6713,-2538⟩)) (.branch (.leaf ⟨4304,-1861,-2933,6856,-2646⟩) (.leaf ⟨4307,-1816,-2946,6791,-2583⟩) (.leaf ⟨4303,-1833,-2988,6805,-2575⟩) (.leaf ⟨4306,-1787,-3002,6738,-2514⟩)) (.branch (.leaf ⟨4310,-1770,-2958,6724,-2523⟩) (.leaf ⟨4312,-1723,-2968,6658,-2468⟩) (.leaf ⟨4308,-1740,-3014,6672,-2458⟩) (.leaf ⟨4311,-1692,-3024,6602,-2401⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232131 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4317,-1741,-2849,6701,-2553⟩) (.leaf ⟨4320,-1694,-2854,6633,-2498⟩) (.leaf ⟨4316,-1708,-2914,6645,-2481⟩) (.leaf ⟨4319,-1659,-2919,6576,-2427⟩)) (.branch (.leaf ⟨4322,-1646,-2857,6567,-2448⟩) (.leaf ⟨4325,-1596,-2858,6497,-2399⟩) (.leaf ⟨4321,-1610,-2922,6508,-2379⟩) (.leaf ⟨4324,-1559,-2922,6436,-2330⟩)) (.branch (.leaf ⟨4315,-1675,-2975,6588,-2413⟩) (.leaf ⟨4318,-1625,-2980,6518,-2360⟩) (.leaf ⟨4314,-1643,-3031,6532,-2347⟩) (.leaf ⟨4317,-1592,-3036,6460,-2295⟩)) (.branch (.leaf ⟨4320,-1574,-2983,6449,-2312⟩) (.leaf ⟨4323,-1523,-2983,6376,-2265⟩) (.leaf ⟨4319,-1540,-3039,6389,-2249⟩) (.leaf ⟨4322,-1487,-3040,6315,-2202⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232132 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4301,-1806,-3039,6755,-2510⟩) (.leaf ⟨4304,-1759,-3053,6687,-2450⟩) (.leaf ⟨4300,-1779,-3086,6703,-2445⟩) (.leaf ⟨4303,-1731,-3100,6633,-2386⟩)) (.branch (.leaf ⟨4307,-1711,-3065,6617,-2392⟩) (.leaf ⟨4310,-1662,-3075,6547,-2337⟩) (.leaf ⟨4306,-1682,-3112,6563,-2330⟩) (.leaf ⟨4309,-1631,-3123,6491,-2276⟩)) (.branch (.leaf ⟨4299,-1752,-3128,6650,-2383⟩) (.leaf ⟨4302,-1703,-3143,6580,-2326⟩) (.leaf ⟨4298,-1725,-3167,6598,-2324⟩) (.leaf ⟨4301,-1676,-3182,6526,-2268⟩)) (.branch (.leaf ⟨4305,-1653,-3156,6508,-2271⟩) (.leaf ⟨4308,-1602,-3166,6435,-2219⟩) (.leaf ⟨4303,-1625,-3195,6456,-2217⟩) (.leaf ⟨4306,-1572,-3206,6381,-2166⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232133 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4313,-1611,-3083,6475,-2284⟩) (.leaf ⟨4315,-1559,-3088,6404,-2236⟩) (.leaf ⟨4312,-1580,-3131,6417,-2225⟩) (.leaf ⟨4314,-1527,-3137,6346,-2178⟩)) (.branch (.leaf ⟨4318,-1506,-3092,6329,-2188⟩) (.leaf ⟨4321,-1452,-3092,6254,-2143⟩) (.leaf ⟨4317,-1472,-3140,6270,-2131⟩) (.leaf ⟨4320,-1417,-3141,6193,-2086⟩)) (.branch (.leaf ⟨4310,-1549,-3175,6363,-2171⟩) (.leaf ⟨4313,-1495,-3181,6287,-2122⟩) (.leaf ⟨4309,-1518,-3215,6305,-2117⟩) (.leaf ⟨4312,-1463,-3222,6228,-2070⟩)) (.branch (.leaf ⟨4316,-1439,-3185,6210,-2076⟩) (.leaf ⟨4318,-1383,-3187,6134,-2035⟩) (.leaf ⟨4315,-1406,-3226,6150,-2025⟩) (.leaf ⟨4317,-1348,-3228,6073,-1984⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232230 : BoxCovered ⟨⟨-2944,-2880⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.leaf ⟨4276,-2128,-2896,7111,-2711⟩) (.branch (.leaf ⟨4235,-2096,-2953,7132,-2718⟩) (.leaf ⟨4239,-2065,-2991,7069,-2649⟩) (.leaf ⟨4233,-2076,-2961,7093,-2662⟩) (.leaf ⟨4237,-2045,-3000,7030,-2595⟩)) (.branch (.leaf ⟨4223,-2111,-2886,7180,-2744⟩) (.leaf ⟨4227,-2085,-2928,7118,-2675⟩) (.leaf ⟨4221,-2091,-2891,7142,-2689⟩) (.leaf ⟨4225,-2064,-2933,7080,-2622⟩)) (.branch (.leaf ⟨4231,-2056,-2968,7055,-2609⟩) (.leaf ⟨4235,-2025,-3008,6991,-2544⟩) (.leaf ⟨4229,-2035,-2974,7016,-2558⟩) (.leaf ⟨4233,-2004,-3014,6952,-2496⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232231 : BoxCovered ⟨⟨-2880,-2816⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4242,-2032,-3029,7007,-2584⟩) (.leaf ⟨4246,-1997,-3066,6941,-2519⟩) (.leaf ⟨4240,-2012,-3038,6967,-2532⟩) (.leaf ⟨4244,-1976,-3075,6901,-2470⟩)) (.branch (.leaf ⟨4250,-1960,-3101,6875,-2456⟩) (.leaf ⟨4253,-1921,-3135,6809,-2396⟩) (.leaf ⟨4248,-1939,-3111,6834,-2409⟩) (.leaf ⟨4252,-1900,-3145,6765,-2349⟩)) (.branch (.leaf ⟨4239,-1991,-3046,6926,-2482⟩) (.leaf ⟨4242,-1955,-3083,6861,-2423⟩) (.leaf ⟨4236,-1970,-3052,6888,-2437⟩) (.leaf ⟨4240,-1934,-3089,6821,-2378⟩)) (.branch (.leaf ⟨4246,-1918,-3119,6793,-2364⟩) (.leaf ⟨4250,-1878,-3153,6724,-2306⟩) (.leaf ⟨4244,-1896,-3125,6753,-2321⟩) (.leaf ⟨4248,-1855,-3160,6683,-2265⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232232 : BoxCovered ⟨⟨-2944,-2880⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4219,-2070,-2895,7105,-2636⟩) (.leaf ⟨4223,-2043,-2937,7042,-2572⟩) (.leaf ⟨4216,-2049,-2898,7069,-2587⟩) (.leaf ⟨4221,-2022,-2940,7004,-2524⟩)) (.branch (.leaf ⟨4227,-2014,-2978,6978,-2510⟩) (.leaf ⟨4231,-1983,-3018,6913,-2450⟩) (.leaf ⟨4225,-1993,-2982,6940,-2464⟩) (.leaf ⟨4229,-1961,-3022,6875,-2406⟩)) (.branch (.leaf ⟨4214,-2027,-2899,7032,-2538⟩) (.leaf ⟨4218,-2001,-2942,6969,-2479⟩) (.leaf ⟨4212,-2005,-2900,6995,-2493⟩) (.leaf ⟨4216,-1979,-2944,6932,-2436⟩)) (.branch (.leaf ⟨4222,-1971,-2984,6904,-2422⟩) (.leaf ⟨4226,-1940,-3025,6839,-2366⟩) (.leaf ⟨4220,-1950,-2985,6867,-2380⟩) (.leaf ⟨4224,-1918,-3026,6801,-2326⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232233 : BoxCovered ⟨⟨-2880,-2816⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4234,-1949,-3057,6849,-2393⟩) (.leaf ⟨4238,-1912,-3094,6782,-2336⟩) (.leaf ⟨4232,-1927,-3061,6810,-2351⟩) (.leaf ⟨4236,-1890,-3099,6742,-2296⟩)) (.branch (.leaf ⟨4242,-1874,-3131,6713,-2281⟩) (.leaf ⟨4246,-1833,-3166,6642,-2226⟩) (.leaf ⟨4240,-1851,-3135,6673,-2242⟩) (.leaf ⟨4244,-1810,-3170,6601,-2190⟩)) (.branch (.leaf ⟨4230,-1905,-3064,6772,-2311⟩) (.leaf ⟨4234,-1868,-3102,6703,-2258⟩) (.leaf ⟨4228,-1883,-3066,6734,-2273⟩) (.leaf ⟨4232,-1846,-3104,6664,-2222⟩)) (.branch (.leaf ⟨4238,-1829,-3138,6633,-2206⟩) (.leaf ⟨4242,-1787,-3174,6560,-2155⟩) (.leaf ⟨4236,-1806,-3141,6593,-2171⟩) (.leaf ⟨4240,-1764,-3176,6520,-2122⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232300 : BoxCovered ⟨⟨-2816,-2752⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4271,-2048,-3013,7083,-2781⟩) (.leaf ⟨4274,-2010,-3042,7021,-2710⟩) (.leaf ⟨4269,-2028,-3041,7041,-2717⟩) (.leaf ⟨4273,-1989,-3071,6976,-2645⟩)) (.branch (.leaf ⟨4277,-1970,-3070,6958,-2641⟩) (.leaf ⟨4281,-1929,-3096,6891,-2572⟩) (.leaf ⟨4276,-1949,-3099,6912,-2578⟩) (.leaf ⟨4279,-1907,-3125,6846,-2513⟩)) (.branch (.leaf ⟨4268,-2007,-3067,6996,-2653⟩) (.leaf ⟨4271,-1968,-3097,6933,-2585⟩) (.leaf ⟨4266,-1987,-3090,6954,-2594⟩) (.leaf ⟨4269,-1947,-3120,6889,-2528⟩)) (.branch (.leaf ⟨4274,-1927,-3125,6867,-2520⟩) (.leaf ⟨4278,-1884,-3152,6799,-2455⟩) (.leaf ⟨4273,-1905,-3148,6821,-2463⟩) (.leaf ⟨4276,-1862,-3176,6754,-2402⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232301 : BoxCovered ⟨⟨-2752,-2688⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4284,-1886,-3120,6825,-2508⟩) (.leaf ⟨4287,-1842,-3143,6758,-2445⟩) (.leaf ⟨4282,-1863,-3150,6779,-2451⟩) (.leaf ⟨4286,-1818,-3174,6708,-2388⟩)) (.branch (.leaf ⟨4290,-1796,-3165,6689,-2385⟩) (.leaf ⟨4293,-1748,-3184,6619,-2327⟩) (.leaf ⟨4289,-1771,-3195,6639,-2329⟩) (.leaf ⟨4292,-1723,-3215,6568,-2272⟩)) (.branch (.leaf ⟨4281,-1840,-3177,6731,-2394⟩) (.leaf ⟨4284,-1794,-3201,6661,-2335⟩) (.leaf ⟨4279,-1817,-3201,6685,-2342⟩) (.leaf ⟨4282,-1770,-3226,6614,-2285⟩)) (.branch (.leaf ⟨4287,-1746,-3223,6591,-2277⟩) (.leaf ⟨4290,-1697,-3244,6518,-2222⟩) (.leaf ⟨4286,-1722,-3248,6540,-2227⟩) (.leaf ⟨4289,-1671,-3269,6467,-2173⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232302 : BoxCovered ⟨⟨-2816,-2752⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4264,-1966,-3110,6911,-2537⟩) (.leaf ⟨4268,-1926,-3140,6844,-2472⟩) (.leaf ⟨4262,-1945,-3127,6869,-2484⟩) (.leaf ⟨4266,-1904,-3158,6800,-2420⟩)) (.branch (.leaf ⟨4271,-1883,-3169,6777,-2411⟩) (.leaf ⟨4274,-1839,-3197,6708,-2351⟩) (.leaf ⟨4269,-1861,-3187,6733,-2361⟩) (.leaf ⟨4273,-1816,-3215,6661,-2301⟩)) (.branch (.leaf ⟨4261,-1924,-3143,6824,-2431⟩) (.leaf ⟨4264,-1882,-3174,6757,-2371⟩) (.leaf ⟨4259,-1902,-3156,6782,-2383⟩) (.leaf ⟨4262,-1860,-3188,6714,-2324⟩)) (.branch (.leaf ⟨4268,-1838,-3204,6686,-2311⟩) (.leaf ⟨4271,-1793,-3232,6616,-2255⟩) (.leaf ⟨4266,-1816,-3218,6642,-2266⟩) (.leaf ⟨4269,-1770,-3246,6571,-2211⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232303 : BoxCovered ⟨⟨-2752,-2688⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4278,-1793,-3223,6636,-2291⟩) (.leaf ⟨4281,-1746,-3247,6565,-2235⟩) (.leaf ⟨4276,-1770,-3242,6590,-2244⟩) (.leaf ⟨4279,-1722,-3267,6518,-2190⟩)) (.branch (.leaf ⟨4284,-1697,-3270,6492,-2180⟩) (.leaf ⟨4287,-1646,-3292,6418,-2128⟩) (.leaf ⟨4282,-1672,-3290,6444,-2137⟩) (.leaf ⟨4286,-1620,-3312,6366,-2083⟩)) (.branch (.leaf ⟨4274,-1746,-3259,6544,-2200⟩) (.leaf ⟨4278,-1697,-3284,6469,-2145⟩) (.leaf ⟨4273,-1722,-3274,6496,-2156⟩) (.leaf ⟨4276,-1672,-3300,6422,-2104⟩)) (.branch (.leaf ⟨4281,-1646,-3308,6394,-2093⟩) (.leaf ⟨4284,-1594,-3330,6317,-2043⟩) (.leaf ⟨4279,-1621,-3324,6346,-2054⟩) (.leaf ⟨4282,-1568,-3346,6268,-2005⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232310 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4296,-1699,-3202,6548,-2270⟩) (.leaf ⟨4299,-1648,-3217,6475,-2216⟩) (.leaf ⟨4295,-1673,-3233,6495,-2217⟩) (.leaf ⟨4298,-1621,-3250,6421,-2164⟩)) (.branch (.leaf ⟨4302,-1596,-3231,6401,-2164⟩) (.leaf ⟨4305,-1543,-3243,6325,-2114⟩) (.leaf ⟨4301,-1568,-3264,6346,-2113⟩) (.leaf ⟨4304,-1513,-3276,6269,-2064⟩)) (.branch (.leaf ⟨4293,-1646,-3262,6445,-2168⟩) (.leaf ⟨4296,-1594,-3279,6370,-2117⟩) (.leaf ⟨4292,-1620,-3288,6392,-2120⟩) (.leaf ⟨4295,-1566,-3305,6316,-2070⟩)) (.branch (.leaf ⟨4299,-1540,-3294,6293,-2067⟩) (.leaf ⟨4302,-1484,-3306,6215,-2019⟩) (.leaf ⟨4298,-1512,-3320,6238,-2021⟩) (.leaf ⟨4301,-1455,-3334,6159,-1975⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232311 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4308,-1488,-3252,6248,-2066⟩) (.leaf ⟨4311,-1431,-3259,6169,-2020⟩) (.leaf ⟨4306,-1457,-3286,6193,-2019⟩) (.leaf ⟨4309,-1400,-3294,6113,-1974⟩)) (.branch (.leaf ⟨4313,-1374,-3264,6092,-1978⟩) (.leaf ⟨4316,-1315,-3267,6011,-1936⟩) (.leaf ⟨4312,-1341,-3299,6032,-1931⟩) (.leaf ⟨4315,-1281,-3302,5950,-1891⟩)) (.branch (.leaf ⟨4305,-1427,-3317,6135,-1973⟩) (.leaf ⟨4308,-1369,-3325,6054,-1929⟩) (.leaf ⟨4304,-1397,-3345,6078,-1930⟩) (.leaf ⟨4307,-1338,-3354,5995,-1887⟩)) (.branch (.leaf ⟨4311,-1309,-3331,5972,-1888⟩) (.leaf ⟨4313,-1248,-3335,5891,-1850⟩) (.leaf ⟨4309,-1277,-3360,5914,-1848⟩) (.leaf ⟨4312,-1214,-3364,5829,-1809⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232312 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4290,-1593,-3311,6342,-2077⟩) (.leaf ⟨4293,-1539,-3329,6264,-2028⟩) (.leaf ⟨4289,-1567,-3332,6289,-2034⟩) (.leaf ⟨4292,-1511,-3350,6210,-1986⟩)) (.branch (.leaf ⟨4296,-1483,-3345,6185,-1980⟩) (.leaf ⟨4299,-1426,-3359,6105,-1934⟩) (.leaf ⟨4295,-1455,-3367,6130,-1939⟩) (.leaf ⟨4298,-1396,-3381,6048,-1895⟩)) (.branch (.leaf ⟨4287,-1540,-3351,6239,-1995⟩) (.leaf ⟨4290,-1484,-3369,6159,-1948⟩) (.leaf ⟨4286,-1513,-3367,6186,-1956⟩) (.leaf ⟨4289,-1456,-3387,6105,-1910⟩)) (.branch (.leaf ⟨4293,-1426,-3386,6078,-1902⟩) (.leaf ⟨4296,-1367,-3401,5995,-1859⟩) (.leaf ⟨4292,-1398,-3404,6022,-1866⟩) (.leaf ⟨4295,-1337,-3419,5938,-1824⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232313 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4302,-1367,-3370,6023,-1891⟩) (.leaf ⟨4305,-1306,-3380,5939,-1849⟩) (.leaf ⟨4301,-1337,-3393,5965,-1852⟩) (.leaf ⟨4304,-1275,-3403,5880,-1811⟩)) (.branch (.leaf ⟨4308,-1244,-3387,5854,-1809⟩) (.leaf ⟨4311,-1181,-3391,5768,-1771⟩) (.leaf ⟨4306,-1212,-3411,5796,-1774⟩) (.leaf ⟨4309,-1148,-3416,5708,-1737⟩)) (.branch (.leaf ⟨4299,-1306,-3414,5910,-1817⟩) (.leaf ⟨4302,-1244,-3424,5824,-1777⟩) (.leaf ⟨4298,-1276,-3432,5852,-1783⟩) (.leaf ⟨4301,-1212,-3443,5764,-1744⟩)) (.branch (.leaf ⟨4305,-1180,-3432,5736,-1739⟩) (.leaf ⟨4308,-1114,-3438,5646,-1703⟩) (.leaf ⟨4303,-1147,-3452,5678,-1708⟩) (.leaf ⟨4306,-1081,-3458,5587,-1672⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232320 : BoxCovered ⟨⟨-2816,-2752⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4257,-1880,-3168,6740,-2337⟩) (.leaf ⟨4261,-1837,-3200,6669,-2279⟩) (.leaf ⟨4255,-1858,-3178,6697,-2293⟩) (.leaf ⟨4259,-1815,-3210,6626,-2236⟩)) (.branch (.leaf ⟨4264,-1793,-3230,6598,-2224⟩) (.leaf ⟨4267,-1746,-3259,6526,-2170⟩) (.leaf ⟨4262,-1769,-3241,6554,-2183⟩) (.leaf ⟨4266,-1722,-3270,6479,-2129⟩)) (.branch (.leaf ⟨4253,-1836,-3187,6655,-2251⟩) (.leaf ⟨4257,-1792,-3219,6583,-2197⟩) (.leaf ⟨4251,-1813,-3194,6613,-2212⟩) (.leaf ⟨4255,-1769,-3226,6540,-2159⟩)) (.branch (.leaf ⟨4260,-1746,-3250,6510,-2145⟩) (.leaf ⟨4264,-1698,-3280,6434,-2092⟩) (.leaf ⟨4259,-1722,-3258,6465,-2107⟩) (.leaf ⟨4262,-1674,-3288,6390,-2057⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232321 : BoxCovered ⟨⟨-2752,-2688⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4271,-1698,-3287,6450,-2116⟩) (.leaf ⟨4274,-1647,-3313,6375,-2066⟩) (.leaf ⟨4269,-1673,-3298,6404,-2079⟩) (.leaf ⟨4272,-1622,-3325,6328,-2029⟩)) (.branch (.leaf ⟨4277,-1595,-3338,6298,-2017⟩) (.leaf ⟨4281,-1541,-3361,6216,-1967⟩) (.leaf ⟨4276,-1569,-3350,6247,-1980⟩) (.leaf ⟨4279,-1514,-3373,6167,-1933⟩)) (.branch (.leaf ⟨4267,-1648,-3308,6359,-2043⟩) (.leaf ⟨4271,-1597,-3335,6279,-1993⟩) (.leaf ⟨4265,-1623,-3316,6313,-2009⟩) (.leaf ⟨4269,-1571,-3343,6232,-1961⟩)) (.branch (.leaf ⟨4274,-1543,-3360,6199,-1947⟩) (.leaf ⟨4277,-1488,-3384,6118,-1901⟩) (.leaf ⟨4272,-1517,-3369,6151,-1915⟩) (.leaf ⟨4276,-1460,-3393,6066,-1870⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232322 : BoxCovered ⟨⟨-2816,-2752⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4249,-1790,-3200,6572,-2175⟩) (.leaf ⟨4253,-1745,-3233,6497,-2123⟩) (.leaf ⟨4247,-1767,-3205,6530,-2139⟩) (.leaf ⟨4251,-1721,-3237,6455,-2089⟩)) (.branch (.leaf ⟨4257,-1698,-3264,6421,-2072⟩) (.leaf ⟨4260,-1649,-3294,6345,-2024⟩) (.leaf ⟨4255,-1674,-3269,6377,-2040⟩) (.leaf ⟨4258,-1624,-3300,6300,-1993⟩)) (.branch (.leaf ⟨4246,-1743,-3208,6486,-2105⟩) (.leaf ⟨4249,-1697,-3241,6412,-2057⟩) (.leaf ⟨4244,-1719,-3211,6445,-2073⟩) (.leaf ⟨4247,-1673,-3244,6369,-2026⟩)) (.branch (.leaf ⟨4253,-1649,-3273,6334,-2009⟩) (.leaf ⟨4256,-1599,-3304,6256,-1963⟩) (.leaf ⟨4251,-1624,-3276,6290,-1980⟩) (.leaf ⟨4254,-1573,-3307,6211,-1935⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232323 : BoxCovered ⟨⟨-2752,-2688⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4264,-1598,-3323,6265,-1976⟩) (.leaf ⟨4267,-1545,-3351,6185,-1930⟩) (.leaf ⟨4262,-1572,-3329,6219,-1946⟩) (.leaf ⟨4265,-1518,-3357,6138,-1901⟩)) (.branch (.leaf ⟨4270,-1490,-3377,6103,-1886⟩) (.leaf ⟨4274,-1433,-3401,6017,-1841⟩) (.leaf ⟨4269,-1463,-3383,6053,-1857⟩) (.leaf ⟨4272,-1405,-3408,5968,-1814⟩)) (.branch (.leaf ⟨4260,-1546,-3333,6173,-1917⟩) (.leaf ⟨4263,-1492,-3361,6091,-1874⟩) (.leaf ⟨4258,-1520,-3337,6127,-1891⟩) (.leaf ⟨4262,-1465,-3365,6042,-1847⟩)) (.branch (.leaf ⟨4267,-1435,-3388,6004,-1830⟩) (.leaf ⟨4270,-1377,-3413,5918,-1789⟩) (.leaf ⟨4265,-1408,-3392,5956,-1806⟩) (.leaf ⟨4268,-1348,-3417,5869,-1766⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232330 : BoxCovered ⟨⟨-2688,-2624⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4284,-1485,-3382,6136,-1921⟩) (.leaf ⟨4287,-1428,-3402,6054,-1876⟩) (.leaf ⟨4282,-1458,-3395,6086,-1888⟩) (.leaf ⟨4285,-1400,-3415,6002,-1845⟩)) (.branch (.leaf ⟨4290,-1369,-3419,5970,-1833⟩) (.leaf ⟨4293,-1308,-3435,5884,-1792⟩) (.leaf ⟨4288,-1339,-3433,5917,-1802⟩) (.leaf ⟨4292,-1278,-3449,5827,-1760⟩)) (.branch (.leaf ⟨4281,-1430,-3406,6033,-1856⟩) (.leaf ⟨4284,-1371,-3426,5948,-1813⟩) (.leaf ⟨4279,-1402,-3416,5982,-1827⟩) (.leaf ⟨4282,-1342,-3436,5896,-1785⟩)) (.branch (.leaf ⟨4287,-1310,-3445,5861,-1772⟩) (.leaf ⟨4290,-1247,-3462,5773,-1732⟩) (.leaf ⟨4285,-1280,-3455,5808,-1745⟩) (.leaf ⟨4288,-1217,-3472,5718,-1706⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232331 : BoxCovered ⟨⟨-2624,-2560⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4296,-1245,-3449,5797,-1752⟩) (.leaf ⟨4299,-1181,-3460,5707,-1714⟩) (.leaf ⟨4295,-1214,-3463,5738,-1721⟩) (.leaf ⟨4297,-1149,-3475,5651,-1686⟩)) (.branch (.leaf ⟨4302,-1115,-3469,5617,-1677⟩) (.leaf ⟨4305,-1047,-3476,5525,-1643⟩) (.leaf ⟨4300,-1082,-3485,5558,-1650⟩) (.leaf ⟨4303,-1013,-3492,5465,-1616⟩)) (.branch (.leaf ⟨4293,-1183,-3476,5683,-1694⟩) (.leaf ⟨4296,-1117,-3488,5591,-1658⟩) (.leaf ⟨4291,-1151,-3487,5627,-1669⟩) (.leaf ⟨4294,-1084,-3500,5533,-1634⟩)) (.branch (.leaf ⟨4299,-1049,-3499,5497,-1623⟩) (.leaf ⟨4302,-979,-3506,5402,-1590⟩) (.leaf ⟨4297,-1015,-3511,5438,-1600⟩) (.leaf ⟨4300,-944,-3519,5342,-1568⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232332 : BoxCovered ⟨⟨-2688,-2624⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4277,-1374,-3424,5932,-1799⟩) (.leaf ⟨4280,-1313,-3445,5844,-1759⟩) (.leaf ⟨4275,-1345,-3431,5881,-1773⟩) (.leaf ⟨4279,-1284,-3452,5789,-1733⟩)) (.branch (.leaf ⟨4283,-1250,-3464,5755,-1719⟩) (.leaf ⟨4287,-1186,-3482,5661,-1680⟩) (.leaf ⟨4282,-1220,-3472,5699,-1694⟩) (.leaf ⟨4285,-1155,-3489,5606,-1658⟩)) (.branch (.leaf ⟨4273,-1316,-3436,5830,-1749⟩) (.leaf ⟨4277,-1254,-3458,5737,-1709⟩) (.leaf ⟨4272,-1287,-3441,5776,-1726⟩) (.leaf ⟨4275,-1224,-3463,5685,-1688⟩)) (.branch (.leaf ⟨4280,-1190,-3478,5645,-1672⟩) (.leaf ⟨4283,-1123,-3496,5551,-1636⟩) (.leaf ⟨4278,-1159,-3483,5591,-1652⟩) (.leaf ⟨4281,-1091,-3501,5496,-1617⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0232333 : BoxCovered ⟨⟨-2624,-2560⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4290,-1120,-3497,5568,-1644⟩) (.leaf ⟨4293,-1051,-3510,5473,-1609⟩) (.leaf ⟨4288,-1087,-3505,5512,-1622⟩) (.leaf ⟨4291,-1018,-3519,5415,-1588⟩)) (.branch (.leaf ⟨4295,-981,-3521,5379,-1578⟩) (.leaf ⟨4298,-910,-3530,5281,-1546⟩) (.leaf ⟨4294,-947,-3530,5317,-1556⟩) (.leaf ⟨4297,-874,-3539,5217,-1526⟩)) (.branch (.leaf ⟨4286,-1055,-3512,5455,-1602⟩) (.leaf ⟨4289,-985,-3526,5357,-1569⟩) (.leaf ⟨4284,-1022,-3518,5398,-1583⟩) (.leaf ⟨4287,-951,-3532,5299,-1551⟩)) (.branch (.leaf ⟨4292,-913,-3538,5257,-1537⟩) (.leaf ⟨4295,-839,-3547,5156,-1508⟩) (.leaf ⟨4290,-878,-3544,5197,-1520⟩) (.leaf ⟨4293,-803,-3554,5094,-1491⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233000 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.leaf ⟨4355,-1842,-2253,6788,-2861⟩) (.leaf ⟨4358,-1755,-2254,6671,-2776⟩) (.leaf ⟨4355,-1751,-2431,6664,-2680⟩) (.leaf ⟨4358,-1660,-2427,6541,-2598⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233001 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.leaf ⟨4361,-1665,-2246,6551,-2704⟩) (.leaf ⟨4364,-1571,-2230,6428,-2645⟩) (.branch (.leaf ⟨4341,-1613,-2376,6543,-2660⟩) (.leaf ⟨4343,-1566,-2368,6479,-2626⟩) (.leaf ⟨4340,-1565,-2458,6478,-2576⟩) (.leaf ⟨4343,-1516,-2448,6409,-2540⟩)) (.branch (.leaf ⟨4345,-1517,-2357,6414,-2596⟩) (.leaf ⟨4347,-1468,-2344,6349,-2569⟩) (.leaf ⟨4345,-1466,-2436,6343,-2510⟩) (.leaf ⟨4347,-1416,-2422,6276,-2484⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233002 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4331,-1708,-2558,6672,-2657⟩) (.leaf ⟨4333,-1662,-2556,6608,-2612⟩) (.leaf ⟨4330,-1666,-2638,6612,-2576⟩) (.leaf ⟨4332,-1619,-2636,6546,-2532⟩)) (.branch (.leaf ⟨4335,-1615,-2552,6544,-2570⟩) (.leaf ⟨4338,-1566,-2546,6475,-2528⟩) (.leaf ⟨4335,-1570,-2631,6477,-2488⟩) (.leaf ⟨4337,-1521,-2623,6410,-2450⟩)) (.branch (.leaf ⟨4329,-1625,-2715,6551,-2499⟩) (.leaf ⟨4331,-1576,-2711,6484,-2456⟩) (.leaf ⟨4328,-1585,-2787,6490,-2425⟩) (.leaf ⟨4331,-1535,-2783,6419,-2380⟩)) (.branch (.leaf ⟨4334,-1526,-2706,6414,-2413⟩) (.leaf ⟨4336,-1476,-2698,6345,-2376⟩) (.leaf ⟨4333,-1484,-2777,6350,-2341⟩) (.leaf ⟨4335,-1432,-2769,6280,-2304⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233003 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4340,-1517,-2537,6409,-2492⟩) (.leaf ⟨4342,-1467,-2526,6342,-2460⟩) (.leaf ⟨4339,-1470,-2614,6342,-2415⟩) (.leaf ⟨4341,-1419,-2602,6274,-2384⟩)) (.branch (.leaf ⟨4344,-1416,-2513,6274,-2431⟩) (.leaf ⟨4346,-1364,-2497,6205,-2406⟩) (.leaf ⟨4343,-1367,-2587,6204,-2355⟩) (.leaf ⟨4345,-1314,-2571,6134,-2330⟩)) (.branch (.leaf ⟨4338,-1424,-2687,6276,-2342⟩) (.leaf ⟨4340,-1372,-2674,6206,-2311⟩) (.leaf ⟨4338,-1379,-2758,6205,-2268⟩) (.leaf ⟨4340,-1325,-2744,6134,-2237⟩)) (.branch (.leaf ⟨4343,-1318,-2659,6131,-2280⟩) (.leaf ⟨4345,-1264,-2642,6059,-2255⟩) (.leaf ⟨4342,-1270,-2728,6061,-2210⟩) (.leaf ⟨4344,-1215,-2710,5988,-2186⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233010 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4350,-1525,-2171,6427,-2722⟩) (.leaf ⟨4352,-1476,-2157,6364,-2701⟩) (.leaf ⟨4350,-1471,-2251,6354,-2630⟩) (.leaf ⟨4352,-1421,-2235,6289,-2610⟩)) (.branch (.leaf ⟨4354,-1426,-2141,6301,-2685⟩) (.leaf ⟨4356,-1376,-2122,6237,-2672⟩) (.leaf ⟨4354,-1370,-2217,6224,-2594⟩) (.leaf ⟨4355,-1319,-2196,6161,-2586⟩)) (.branch (.leaf ⟨4349,-1417,-2329,6283,-2546⟩) (.leaf ⟨4351,-1366,-2311,6216,-2527⟩) (.leaf ⟨4349,-1364,-2405,6208,-2461⟩) (.leaf ⟨4351,-1312,-2386,6140,-2442⟩)) (.branch (.leaf ⟨4353,-1314,-2291,6149,-2511⟩) (.leaf ⟨4355,-1262,-2269,6082,-2499⟩) (.leaf ⟨4352,-1259,-2365,6075,-2431⟩) (.leaf ⟨4354,-1205,-2341,6005,-2419⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233011 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4358,-1324,-2101,6172,-2662⟩) (.leaf ⟨4359,-1272,-2078,6111,-2661⟩) (.leaf ⟨4357,-1266,-2174,6095,-2577⟩) (.leaf ⟨4359,-1213,-2149,6029,-2572⟩)) (.branch (.leaf ⟨4361,-1219,-2053,6046,-2660⟩) (.leaf ⟨4362,-1165,-2026,5984,-2667⟩) (.leaf ⟨4360,-1159,-2122,5966,-2575⟩) (.leaf ⟨4362,-1104,-2093,5898,-2578⟩)) (.branch (.leaf ⟨4357,-1208,-2245,6014,-2490⟩) (.leaf ⟨4358,-1154,-2219,5949,-2490⟩) (.leaf ⟨4356,-1151,-2315,5936,-2411⟩) (.leaf ⟨4358,-1096,-2287,5866,-2406⟩)) (.branch (.leaf ⟨4360,-1099,-2190,5881,-2489⟩) (.leaf ⟨4361,-1043,-2159,5816,-2496⟩) (.leaf ⟨4359,-1040,-2257,5799,-2410⟩) (.leaf ⟨4361,-983,-2224,5728,-2413⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233012 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4348,-1312,-2479,6136,-2384⟩) (.leaf ⟨4350,-1259,-2459,6066,-2365⟩) (.leaf ⟨4347,-1260,-2552,6063,-2309⟩) (.leaf ⟨4349,-1206,-2530,5992,-2291⟩)) (.branch (.leaf ⟨4352,-1204,-2436,5996,-2350⟩) (.leaf ⟨4354,-1150,-2412,5925,-2338⟩) (.leaf ⟨4351,-1150,-2506,5920,-2276⟩) (.leaf ⟨4353,-1094,-2480,5847,-2265⟩)) (.branch (.leaf ⟨4347,-1209,-2622,5987,-2234⟩) (.leaf ⟨4349,-1153,-2599,5914,-2216⟩) (.leaf ⟨4346,-1159,-2689,5914,-2166⟩) (.leaf ⟨4348,-1102,-2666,5839,-2148⟩)) (.branch (.leaf ⟨4351,-1097,-2574,5840,-2202⟩) (.leaf ⟨4352,-1040,-2547,5769,-2194⟩) (.leaf ⟨4350,-1044,-2640,5763,-2134⟩) (.leaf ⟨4352,-986,-2611,5687,-2124⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233013 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4355,-1094,-2384,5857,-2334⟩) (.leaf ⟨4357,-1038,-2355,5785,-2330⟩) (.leaf ⟨4355,-1038,-2452,5774,-2257⟩) (.leaf ⟨4356,-980,-2421,5704,-2257⟩)) (.branch (.leaf ⟨4359,-981,-2323,5713,-2330⟩) (.leaf ⟨4360,-923,-2288,5645,-2338⟩) (.leaf ⟨4358,-922,-2387,5631,-2257⟩) (.leaf ⟨4360,-863,-2351,5556,-2261⟩)) (.branch (.leaf ⟨4354,-982,-2517,5695,-2187⟩) (.leaf ⟨4356,-923,-2485,5619,-2184⟩) (.leaf ⟨4353,-926,-2581,5615,-2120⟩) (.leaf ⟨4355,-867,-2547,5538,-2117⟩)) (.branch (.leaf ⟨4357,-864,-2450,5548,-2187⟩) (.leaf ⟨4359,-804,-2413,5472,-2191⟩) (.leaf ⟨4357,-806,-2511,5461,-2117⟩) (.leaf ⟨4358,-745,-2473,5387,-2125⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233020 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4327,-1546,-2856,6428,-2354⟩) (.leaf ⟨4330,-1494,-2852,6356,-2310⟩) (.leaf ⟨4326,-1507,-2921,6366,-2287⟩) (.leaf ⟨4329,-1455,-2916,6292,-2243⟩)) (.branch (.leaf ⟨4332,-1442,-2845,6285,-2272⟩) (.leaf ⟨4334,-1389,-2836,6214,-2236⟩) (.leaf ⟨4331,-1401,-2909,6220,-2206⟩) (.leaf ⟨4333,-1346,-2900,6147,-2171⟩)) (.branch (.leaf ⟨4325,-1470,-2981,6304,-2222⟩) (.leaf ⟨4328,-1416,-2977,6229,-2180⟩) (.leaf ⟨4324,-1433,-3038,6242,-2161⟩) (.leaf ⟨4327,-1377,-3034,6165,-2119⟩)) (.branch (.leaf ⟨4330,-1361,-2970,6156,-2143⟩) (.leaf ⟨4333,-1305,-2961,6078,-2106⟩) (.leaf ⟨4329,-1321,-3027,6090,-2083⟩) (.leaf ⟨4332,-1264,-3017,6011,-2047⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233021 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4337,-1334,-2825,6138,-2200⟩) (.leaf ⟨4339,-1279,-2811,6065,-2171⟩) (.leaf ⟨4336,-1291,-2888,6070,-2136⟩) (.leaf ⟨4338,-1234,-2874,5996,-2107⟩)) (.branch (.leaf ⟨4341,-1223,-2794,5991,-2144⟩) (.leaf ⟨4343,-1167,-2775,5916,-2121⟩) (.leaf ⟨4340,-1177,-2857,5920,-2081⟩) (.leaf ⟨4342,-1119,-2838,5843,-2058⟩)) (.branch (.leaf ⟨4335,-1248,-2949,6003,-2075⟩) (.leaf ⟨4337,-1190,-2934,5926,-2046⟩) (.leaf ⟨4334,-1206,-3006,5935,-2016⟩) (.leaf ⟨4336,-1146,-2991,5857,-1989⟩)) (.branch (.leaf ⟨4339,-1131,-2917,5849,-2021⟩) (.leaf ⟨4341,-1072,-2897,5771,-1998⟩) (.leaf ⟨4338,-1086,-2974,5778,-1964⟩) (.leaf ⟨4340,-1026,-2954,5698,-1942⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233022 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4323,-1396,-3091,6180,-2102⟩) (.leaf ⟨4326,-1340,-3087,6101,-2062⟩) (.leaf ⟨4322,-1360,-3140,6117,-2047⟩) (.leaf ⟨4325,-1302,-3136,6038,-2007⟩)) (.branch (.leaf ⟨4328,-1282,-3080,6025,-2026⟩) (.leaf ⟨4331,-1223,-3071,5945,-1991⟩) (.leaf ⟨4327,-1244,-3130,5960,-1972⟩) (.leaf ⟨4329,-1184,-3121,5881,-1940⟩)) (.branch (.leaf ⟨4321,-1325,-3186,6054,-1994⟩) (.leaf ⟨4324,-1266,-3182,5973,-1955⟩) (.leaf ⟨4320,-1289,-3228,5992,-1944⟩) (.leaf ⟨4322,-1229,-3225,5912,-1909⟩)) (.branch (.leaf ⟨4326,-1205,-3176,5894,-1921⟩) (.leaf ⟨4328,-1144,-3168,5814,-1890⟩) (.leaf ⟨4325,-1168,-3219,5829,-1873⟩) (.leaf ⟨4327,-1105,-3211,5747,-1842⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233023 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4333,-1164,-3059,5866,-1961⟩) (.leaf ⟨4335,-1103,-3045,5787,-1934⟩) (.leaf ⟨4332,-1123,-3109,5798,-1909⟩) (.leaf ⟨4334,-1061,-3095,5717,-1882⟩)) (.branch (.leaf ⟨4337,-1042,-3027,5707,-1909⟩) (.leaf ⟨4339,-980,-3007,5626,-1888⟩) (.leaf ⟨4336,-998,-3078,5636,-1858⟩) (.leaf ⟨4339,-935,-3058,5550,-1834⟩)) (.branch (.leaf ⟨4331,-1082,-3156,5730,-1859⟩) (.leaf ⟨4333,-1019,-3142,5647,-1833⟩) (.leaf ⟨4330,-1042,-3200,5661,-1812⟩) (.leaf ⟨4332,-977,-3186,5577,-1786⟩)) (.branch (.leaf ⟨4335,-955,-3125,5564,-1809⟩) (.leaf ⟨4337,-890,-3105,5480,-1789⟩) (.leaf ⟨4334,-912,-3170,5493,-1763⟩) (.leaf ⟨4336,-845,-3150,5407,-1743⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233030 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4345,-1109,-2754,5840,-2100⟩) (.leaf ⟨4347,-1051,-2730,5764,-2083⟩) (.leaf ⟨4344,-1060,-2816,5766,-2038⟩) (.leaf ⟨4346,-1000,-2791,5688,-2022⟩)) (.branch (.leaf ⟨4349,-992,-2703,5687,-2070⟩) (.leaf ⟨4351,-932,-2674,5609,-2060⟩) (.leaf ⟨4348,-940,-2764,5610,-2008⟩) (.leaf ⟨4350,-879,-2734,5530,-1998⟩)) (.branch (.leaf ⟨4343,-1012,-2875,5692,-1979⟩) (.leaf ⟨4345,-951,-2850,5613,-1963⟩) (.leaf ⟨4343,-964,-2931,5615,-1920⟩) (.leaf ⟨4345,-902,-2906,5533,-1904⟩)) (.branch (.leaf ⟨4347,-889,-2822,5532,-1950⟩) (.leaf ⟨4349,-827,-2791,5452,-1940⟩) (.leaf ⟨4347,-839,-2878,5452,-1892⟩) (.leaf ⟨4348,-775,-2847,5373,-1885⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233031 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4353,-872,-2642,5531,-2053⟩) (.leaf ⟨4354,-811,-2608,5456,-2053⟩) (.leaf ⟨4352,-817,-2701,5451,-1992⟩) (.leaf ⟨4354,-755,-2666,5370,-1989⟩)) (.branch (.leaf ⟨4356,-749,-2571,5377,-2054⟩) (.leaf ⟨4358,-687,-2531,5298,-2058⟩) (.leaf ⟨4355,-692,-2628,5293,-1993⟩) (.leaf ⟨4357,-629,-2587,0,0⟩)) (.branch (.leaf ⟨4351,-764,-2758,5370,-1934⟩) (.leaf ⟨4353,-700,-2722,5288,-1931⟩) (.leaf ⟨4350,-711,-2813,5290,-1879⟩) (.leaf ⟨4352,-646,-2776,5206,-1877⟩)) (.branch (.leaf ⟨4355,-636,-2683,5206,-1932⟩) (.leaf ⟨4356,-571,-2642,0,0⟩) (.leaf ⟨4354,-580,-2737,5122,-1878⟩) (.leaf ⟨4355,-514,-2694,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233032 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4342,-917,-2985,5540,-1867⟩) (.leaf ⟨4344,-853,-2959,5458,-1851⟩) (.leaf ⟨4341,-870,-3035,5466,-1816⟩) (.leaf ⟨4343,-805,-3009,5382,-1801⟩)) (.branch (.leaf ⟨4346,-789,-2931,5374,-1839⟩) (.leaf ⟨4347,-724,-2899,5293,-1833⟩) (.leaf ⟨4345,-739,-2981,5296,-1789⟩) (.leaf ⟨4347,-673,-2949,5211,-1781⟩)) (.branch (.leaf ⟨4340,-824,-3083,5391,-1769⟩) (.leaf ⟨4342,-758,-3057,5305,-1754⟩) (.leaf ⟨4338,-778,-3127,5320,-1726⟩) (.leaf ⟨4341,-710,-3102,5229,-1709⟩)) (.branch (.leaf ⟨4344,-690,-3028,5219,-1742⟩) (.leaf ⟨4346,-622,-2997,5131,-1734⟩) (.leaf ⟨4343,-642,-3073,5141,-1698⟩) (.leaf ⟨4344,-572,-3041,5055,-1692⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233033 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4349,-658,-2865,5209,-1827⟩) (.leaf ⟨4351,-592,-2828,5123,-1825⟩) (.leaf ⟨4348,-606,-2915,5128,-1778⟩) (.leaf ⟨4350,-538,-2877,5041,-1776⟩)) (.branch (.leaf ⟨4353,-525,-2788,0,0⟩) (.leaf ⟨4354,-457,-2745,0,0⟩) (.leaf ⟨4352,-470,-2837,0,0⟩) (.leaf ⟨4354,-401,-2793,0,0⟩)) (.branch (.leaf ⟨4347,-554,-2962,5047,-1731⟩) (.leaf ⟨4349,-485,-2924,4958,-1729⟩) (.leaf ⟨4346,-502,-3006,4966,-1687⟩) (.leaf ⟨4348,-432,-2968,0,0⟩)) (.branch (.leaf ⟨4351,-415,-2883,0,0⟩) (.leaf ⟨4353,-345,-2839,0,0⟩) (.leaf ⟨4350,-361,-2927,0,0⟩) (.leaf ⟨4352,-290,-2883,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233100 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4364,-1110,-1996,5919,-2674⟩) (.leaf ⟨4365,-1055,-1964,0,0⟩) (.leaf ⟨4363,-1048,-2061,5835,-2589⟩) (.leaf ⟨4365,-992,-2028,0,0⟩)) (.branch (.leaf ⟨4367,-998,-1930,0,0⟩) (.leaf ⟨4368,-942,-1894,0,0⟩) (.leaf ⟨4366,-935,-1992,0,0⟩) (.leaf ⟨4367,-877,-1953,0,0⟩)) (.branch (.leaf ⟨4363,-987,-2126,5747,-2504⟩) (.leaf ⟨4364,-930,-2090,0,0⟩) (.leaf ⟨4362,-926,-2189,5662,-2425⟩) (.leaf ⟨4364,-868,-2152,0,0⟩)) (.branch (.leaf ⟨4366,-872,-2052,0,0⟩) (.leaf ⟨4367,-813,-2012,0,0⟩) (.leaf ⟨4365,-809,-2112,0,0⟩) (.leaf ⟨4366,-749,-2070,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233101 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1792,1824⟩⟩ :=
  ⟨(.branch (.leaf ⟨4379,-822,-1864,5550,-2687⟩) (.leaf ⟨4380,-703,-1776,5430,-2764⟩) (.branch (.leaf ⟨4368,-754,-1970,0,0⟩) (.leaf ⟨4369,-694,-1925,0,0⟩) (.leaf ⟨4368,-689,-2026,0,0⟩) (.leaf ⟨4369,-628,-1979,0,0⟩)) (.branch (.leaf ⟨4370,-633,-1878,0,0⟩) (.leaf ⟨4371,-572,-1829,0,0⟩) (.leaf ⟨4370,-567,-1930,0,0⟩) (.leaf ⟨4371,-505,-1879,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233102 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4362,-865,-2252,5572,-2345⟩) (.leaf ⟨4363,-806,-2213,0,0⟩) (.leaf ⟨4361,-804,-2313,0,0⟩) (.leaf ⟨4363,-744,-2273,0,0⟩)) (.branch (.leaf ⟨4365,-746,-2171,0,0⟩) (.leaf ⟨4366,-685,-2128,0,0⟩) (.leaf ⟨4364,-683,-2230,0,0⟩) (.leaf ⟨4365,-622,-2184,0,0⟩)) (.branch (.leaf ⟨4361,-744,-2373,0,0⟩) (.leaf ⟨4362,-682,-2331,0,0⟩) (.leaf ⟨4360,-684,-2432,0,0⟩) (.leaf ⟨4361,-621,-2388,0,0⟩)) (.branch (.leaf ⟨4363,-621,-2287,0,0⟩) (.leaf ⟨4365,-558,-2240,0,0⟩) (.leaf ⟨4363,-559,-2342,0,0⟩) (.leaf ⟨4364,-495,-2294,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233103 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1824,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4367,-624,-2082,0,0⟩) (.leaf ⟨4368,-563,-2033,0,0⟩) (.leaf ⟨4367,-560,-2136,0,0⟩) (.leaf ⟨4368,-497,-2086,0,0⟩)) (.branch (.leaf ⟨4369,-500,-1982,0,0⟩) (.leaf ⟨4370,-437,-1929,0,0⟩) (.leaf ⟨4369,-434,-2033,0,0⟩) (.leaf ⟨4370,-370,-1978,0,0⟩)) (.branch (.leaf ⟨4366,-495,-2190,0,0⟩) (.leaf ⟨4367,-432,-2138,0,0⟩) (.leaf ⟨4365,-431,-2243,0,0⟩) (.leaf ⟨4367,-367,-2189,0,0⟩)) (.branch (.leaf ⟨4368,-368,-2084,0,0⟩) (.leaf ⟨4369,-303,-2027,0,0⟩) (.leaf ⟨4368,-302,-2133,0,0⟩) (.leaf ⟨4369,-236,-2074,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233120 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4359,-624,-2489,0,0⟩) (.leaf ⟨4361,-561,-2444,0,0⟩) (.leaf ⟨4358,-565,-2544,0,0⟩) (.leaf ⟨4360,-500,-2498,0,0⟩)) (.branch (.leaf ⟨4362,-497,-2397,0,0⟩) (.leaf ⟨4363,-432,-2347,0,0⟩) (.leaf ⟨4361,-435,-2449,0,0⟩) (.leaf ⟨4363,-370,-2398,0,0⟩)) (.branch (.leaf ⟨4358,-506,-2598,0,0⟩) (.leaf ⟨4359,-440,-2551,0,0⟩) (.leaf ⟨4357,-448,-2649,0,0⟩) (.leaf ⟨4358,-381,-2601,0,0⟩)) (.branch (.leaf ⟨4361,-374,-2501,0,0⟩) (.leaf ⟨4362,-307,-2448,0,0⟩) (.leaf ⟨4360,-313,-2550,0,0⟩) (.leaf ⟨4361,-245,-2497,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233121 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4365,-367,-2294,0,0⟩) (.leaf ⟨4366,-302,-2239,0,0⟩) (.leaf ⟨4364,-304,-2344,0,0⟩) (.leaf ⟨4365,-237,-2287,0,0⟩)) (.branch (.leaf ⟨4367,-236,-2181,0,0⟩) (.leaf ⟨4368,-169,-2121,0,0⟩) (.leaf ⟨4366,-170,-2228,0,0⟩) (.leaf ⟨4367,-103,-2166,0,0⟩)) (.branch (.leaf ⟨4363,-240,-2393,0,0⟩) (.leaf ⟨4364,-173,-2335,0,0⟩) (.leaf ⟨4362,-177,-2440,0,0⟩) (.leaf ⟨4364,-108,-2380,0,0⟩)) (.branch (.leaf ⟨4366,-105,-2274,0,0⟩) (.leaf ⟨4367,-36,-2210,0,0⟩) (.leaf ⟨4365,-39,-2318,0,0⟩) (.leaf ⟨4366,30,-2253,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233122 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4356,-390,-2699,0,0⟩) (.leaf ⟨4358,-321,-2650,0,0⟩) (.leaf ⟨4355,-332,-2746,0,0⟩) (.leaf ⟨4357,-262,-2697,0,0⟩)) (.branch (.leaf ⟨4359,-253,-2598,0,0⟩) (.leaf ⟨4360,-184,-2543,0,0⟩) (.leaf ⟨4358,-193,-2644,0,0⟩) (.leaf ⟨4359,-122,-2588,0,0⟩)) (.branch (.leaf ⟨4354,-275,-2792,0,0⟩) (.leaf ⟨4356,-204,-2741,0,0⟩) (.leaf ⟨4353,-218,-2835,0,0⟩) (.leaf ⟨4355,-145,-2784,0,0⟩)) (.branch (.leaf ⟨4357,-133,-2688,0,0⟩) (.leaf ⟨4359,-61,-2631,0,0⟩) (.leaf ⟨4356,-73,-2730,0,0⟩) (.leaf ⟨4358,0,-2673,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233123 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4362,-114,-2485,0,0⟩) (.leaf ⟨4363,-44,-2425,0,0⟩) (.leaf ⟨4361,-52,-2529,0,0⟩) (.leaf ⟨4362,19,-2468,0,0⟩)) (.branch (.leaf ⟨4364,26,-2361,0,0⟩) (.leaf ⟨4366,96,-2295,0,0⟩) (.leaf ⟨4364,91,-2403,0,0⟩) (.leaf ⟨4365,162,-2335,0,0⟩)) (.branch (.leaf ⟨4360,11,-2572,0,0⟩) (.leaf ⟨4362,83,-2509,0,0⟩) (.leaf ⟨4359,73,-2612,0,0⟩) (.leaf ⟨4361,146,-2548,0,0⟩)) (.branch (.leaf ⟨4363,155,-2443,0,0⟩) (.leaf ⟨4365,228,-2374,0,0⟩) (.leaf ⟨4363,220,-2481,0,0⟩) (.leaf ⟨4365,294,-2411,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233130 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4369,-103,-2057,0,0⟩) (.leaf ⟨4370,-35,-1992,0,0⟩) (.leaf ⟨4368,-35,-2101,0,0⟩) (.leaf ⟨4370,33,-2034,0,0⟩)) (.branch (.leaf ⟨4371,33,-1923,0,0⟩) (.leaf ⟨4372,101,-1853,0,0⟩) (.leaf ⟨4371,102,-1964,0,0⟩) (.leaf ⟨4372,171,-1891,0,0⟩)) (.branch (.leaf ⟨4368,33,-2144,0,0⟩) (.leaf ⟨4369,102,-2075,0,0⟩) (.leaf ⟨4368,100,-2185,0,0⟩) (.leaf ⟨4369,170,-2114,0,0⟩)) (.branch (.leaf ⟨4371,171,-2003,0,0⟩) (.leaf ⟨4372,241,-1928,0,0⟩) (.leaf ⟨4370,240,-2041,0,0⟩) (.leaf ⟨4371,311,-1964,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233131 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1856,1888⟩⟩ :=
  ⟨(.branch (.leaf ⟨4380,240,-1759,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4380,383,-1828,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233132 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4367,167,-2225,0,0⟩) (.leaf ⟨4369,238,-2153,0,0⟩) (.leaf ⟨4367,234,-2264,0,0⟩) (.leaf ⟨4368,306,-2190,0,0⟩)) (.branch (.leaf ⟨4370,310,-2078,0,0⟩) (.leaf ⟨4371,381,-1999,0,0⟩) (.leaf ⟨4370,378,-2113,0,0⟩) (.leaf ⟨4371,451,-2033,0,0⟩)) (.branch (.leaf ⟨4366,301,-2301,0,0⟩) (.leaf ⟨4368,374,-2226,0,0⟩) (.leaf ⟨4366,368,-2337,0,0⟩) (.leaf ⟨4367,442,-2261,0,0⟩)) (.branch (.leaf ⟨4369,447,-2148,0,0⟩) (.leaf ⟨4370,521,-2066,0,0⟩) (.leaf ⟨4369,516,-2181,0,0⟩) (.leaf ⟨4370,591,-2098,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233133 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1888,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4372,453,-1918,0,0⟩) (.leaf ⟨4373,526,-1834,0,0⟩) (.leaf ⟨4372,524,-1951,0,0⟩) (.leaf ⟨4373,597,-1865,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4371,594,-1982,0,0⟩) (.leaf ⟨4372,668,-1894,0,0⟩) (.leaf ⟨4371,665,-2012,0,0⟩) (.leaf ⟨4372,740,-1922,0,0⟩)) (.branch (.leaf ⟨4373,742,-1803,0,0⟩) (.leaf ⟨4374,817,-1710,0,0⟩) (.leaf ⟨4373,814,-1830,0,0⟩) (.leaf ⟨4374,889,-1734,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233200 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4319,-1254,-3267,5929,-1897⟩) (.leaf ⟨4321,-1193,-3264,5848,-1862⟩) (.leaf ⟨4317,-1220,-3303,5869,-1854⟩) (.leaf ⟨4320,-1157,-3301,5784,-1818⟩)) (.branch (.leaf ⟨4324,-1130,-3259,5763,-1827⟩) (.leaf ⟨4326,-1067,-3251,5680,-1797⟩) (.leaf ⟨4322,-1093,-3296,5700,-1786⟩) (.leaf ⟨4325,-1028,-3289,5613,-1755⟩)) (.branch (.leaf ⟨4316,-1185,-3336,5806,-1812⟩) (.leaf ⟨4319,-1121,-3334,5719,-1777⟩) (.leaf ⟨4315,-1151,-3366,5743,-1772⟩) (.leaf ⟨4317,-1086,-3365,5658,-1740⟩)) (.branch (.leaf ⟨4321,-1056,-3330,5634,-1746⟩) (.leaf ⟨4324,-990,-3323,5545,-1715⟩) (.leaf ⟨4320,-1019,-3362,5568,-1707⟩) (.leaf ⟨4322,-952,-3355,5481,-1679⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233201 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4328,-1002,-3241,5596,-1770⟩) (.leaf ⟨4331,-936,-3227,5507,-1742⟩) (.leaf ⟨4327,-962,-3279,5527,-1728⟩) (.leaf ⟨4330,-895,-3266,5437,-1701⟩)) (.branch (.leaf ⟨4333,-869,-3211,5421,-1720⟩) (.leaf ⟨4335,-801,-3192,5333,-1700⟩) (.leaf ⟨4332,-827,-3250,5349,-1679⟩) (.leaf ⟨4334,-758,-3231,5260,-1660⟩)) (.branch (.leaf ⟨4326,-923,-3314,5458,-1688⟩) (.leaf ⟨4328,-854,-3301,5370,-1664⟩) (.leaf ⟨4325,-883,-3346,5389,-1651⟩) (.leaf ⟨4327,-813,-3334,5299,-1628⟩)) (.branch (.leaf ⟨4331,-785,-3286,5277,-1641⟩) (.leaf ⟨4333,-714,-3267,5187,-1622⟩) (.leaf ⟨4329,-743,-3319,5208,-1607⟩) (.leaf ⟨4332,-671,-3300,5113,-1587⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233202 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4313,-1116,-3394,5682,-1737⟩) (.leaf ⟨4316,-1050,-3393,5593,-1703⟩) (.leaf ⟨4312,-1082,-3419,5619,-1701⟩) (.leaf ⟨4315,-1014,-3419,5528,-1668⟩)) (.branch (.leaf ⟨4318,-983,-3390,5505,-1673⟩) (.leaf ⟨4321,-914,-3384,5413,-1644⟩) (.leaf ⟨4317,-946,-3416,5439,-1639⟩) (.leaf ⟨4320,-876,-3411,5345,-1611⟩)) (.branch (.leaf ⟨4310,-1047,-3441,5558,-1670⟩) (.leaf ⟨4313,-979,-3442,5466,-1638⟩) (.leaf ⟨4309,-1013,-3462,5495,-1639⟩) (.leaf ⟨4312,-943,-3463,5401,-1607⟩)) (.branch (.leaf ⟨4316,-909,-3440,5372,-1608⟩) (.leaf ⟨4318,-838,-3435,5280,-1581⟩) (.leaf ⟨4314,-872,-3462,5309,-1580⟩) (.leaf ⟨4317,-800,-3457,5212,-1552⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233203 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4323,-844,-3376,5323,-1618⟩) (.leaf ⟨4326,-773,-3364,5228,-1594⟩) (.leaf ⟨4322,-805,-3403,5254,-1586⟩) (.leaf ⟨4324,-732,-3392,5161,-1564⟩)) (.branch (.leaf ⟨4328,-701,-3349,5136,-1573⟩) (.leaf ⟨4330,-628,-3331,5042,-1556⟩) (.leaf ⟨4327,-659,-3377,5063,-1542⟩) (.leaf ⟨4329,-585,-3360,4968,-1525⟩)) (.branch (.leaf ⟨4321,-766,-3428,5184,-1555⟩) (.leaf ⟨4323,-692,-3417,5089,-1534⟩) (.leaf ⟨4319,-726,-3450,5117,-1529⟩) (.leaf ⟨4322,-651,-3440,5018,-1506⟩)) (.branch (.leaf ⟨4325,-617,-3403,4994,-1514⟩) (.leaf ⟨4328,-541,-3386,4894,-1496⟩) (.leaf ⟨4324,-575,-3427,4921,-1487⟩) (.leaf ⟨4326,-498,-3410,4822,-1471⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233210 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4337,-733,-3169,5245,-1684⟩) (.leaf ⟨4339,-664,-3144,5156,-1670⟩) (.leaf ⟨4336,-688,-3209,5170,-1644⟩) (.leaf ⟨4338,-617,-3183,5080,-1630⟩)) (.branch (.leaf ⟨4341,-593,-3115,5066,-1659⟩) (.leaf ⟨4343,-523,-3084,4976,-1651⟩) (.leaf ⟨4340,-546,-3155,4988,-1620⟩) (.leaf ⟨4342,-473,-3123,4896,-1612⟩)) (.branch (.leaf ⟨4335,-643,-3245,5095,-1606⟩) (.leaf ⟨4337,-571,-3220,5003,-1593⟩) (.leaf ⟨4334,-598,-3279,5020,-1571⟩) (.leaf ⟨4336,-525,-3254,4926,-1559⟩)) (.branch (.leaf ⟨4339,-498,-3192,4910,-1583⟩) (.leaf ⟨4341,-424,-3160,4816,-1576⟩) (.leaf ⟨4338,-450,-3226,4831,-1549⟩) (.leaf ⟨4340,-375,-3195,4736,-1542⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233211 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4345,-451,-3049,4884,-1646⟩) (.leaf ⟨4347,-380,-3010,0,0⟩) (.leaf ⟨4344,-401,-3088,0,0⟩) (.leaf ⟨4346,-327,-3050,0,0⟩)) (.branch (.leaf ⟨4349,-307,-2969,0,0⟩) (.leaf ⟨4351,-234,-2924,0,0⟩) (.leaf ⟨4348,-254,-3008,0,0⟩) (.leaf ⟨4349,-179,-2963,0,0⟩)) (.branch (.leaf ⟨4343,-350,-3126,0,0⟩) (.leaf ⟨4345,-275,-3087,0,0⟩) (.leaf ⟨4342,-300,-3160,0,0⟩) (.leaf ⟨4344,-224,-3122,0,0⟩)) (.branch (.leaf ⟨4347,-200,-3046,0,0⟩) (.leaf ⟨4348,-124,-3000,0,0⟩) (.leaf ⟨4345,-147,-3080,0,0⟩) (.leaf ⟨4347,-70,-3035,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233212 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4333,-554,-3310,4944,-1539⟩) (.leaf ⟨4335,-479,-3286,4849,-1526⟩) (.leaf ⟨4331,-509,-3339,4872,-1510⟩) (.leaf ⟨4333,-433,-3315,4775,-1498⟩)) (.branch (.leaf ⟨4337,-403,-3258,4752,-1517⟩) (.leaf ⟨4339,-327,-3227,0,0⟩) (.leaf ⟨4335,-356,-3288,4677,-1489⟩) (.leaf ⟨4337,-278,-3257,0,0⟩)) (.branch (.leaf ⟨4330,-465,-3366,4796,-1482⟩) (.leaf ⟨4332,-387,-3342,4697,-1470⟩) (.leaf ⟨4328,-420,-3390,4723,-1457⟩) (.leaf ⟨4331,-341,-3367,4619,-1444⟩)) (.branch (.leaf ⟨4334,-309,-3315,4598,-1461⟩) (.leaf ⟨4336,-229,-3285,0,0⟩) (.leaf ⟨4333,-261,-3341,0,0⟩) (.leaf ⟨4335,-181,-3310,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233213 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4341,-250,-3193,0,0⟩) (.leaf ⟨4342,-172,-3155,0,0⟩) (.leaf ⟨4339,-199,-3223,0,0⟩) (.leaf ⟨4341,-120,-3185,0,0⟩)) (.branch (.leaf ⟨4344,-94,-3113,0,0⟩) (.leaf ⟨4346,-15,-3068,0,0⟩) (.leaf ⟨4343,-41,-3143,0,0⟩) (.leaf ⟨4345,39,-3098,0,0⟩)) (.branch (.leaf ⟨4338,-149,-3251,0,0⟩) (.leaf ⟨4340,-69,-3213,0,0⟩) (.leaf ⟨4337,-99,-3276,0,0⟩) (.leaf ⟨4339,-17,-3239,0,0⟩)) (.branch (.leaf ⟨4342,12,-3171,0,0⟩) (.leaf ⟨4344,94,-3126,0,0⟩) (.leaf ⟨4341,65,-3197,0,0⟩) (.leaf ⟨4343,148,-3152,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233220 : BoxCovered ⟨⟨-2560,-2496⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4307,-978,-3480,5434,-1612⟩) (.leaf ⟨4310,-907,-3482,5338,-1581⟩) (.leaf ⟨4306,-943,-3497,5370,-1584⟩) (.leaf ⟨4309,-871,-3499,5273,-1554⟩)) (.branch (.leaf ⟨4313,-835,-3481,5242,-1552⟩) (.leaf ⟨4315,-762,-3477,5147,-1527⟩) (.leaf ⟨4311,-798,-3499,5177,-1528⟩) (.leaf ⟨4314,-723,-3495,5078,-1502⟩)) (.branch (.leaf ⟨4304,-908,-3512,5308,-1561⟩) (.leaf ⟨4307,-835,-3514,5210,-1531⟩) (.leaf ⟨4303,-872,-3525,5243,-1537⟩) (.leaf ⟨4305,-798,-3528,5146,-1510⟩)) (.branch (.leaf ⟨4310,-760,-3514,5110,-1504⟩) (.leaf ⟨4312,-684,-3511,5012,-1480⟩) (.leaf ⟨4308,-723,-3528,5045,-1483⟩) (.leaf ⟨4311,-645,-3526,4942,-1459⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233221 : BoxCovered ⟨⟨-2496,-2432⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4318,-687,-3471,5047,-1502⟩) (.leaf ⟨4320,-611,-3461,4949,-1482⟩) (.leaf ⟨4316,-647,-3489,4980,-1480⟩) (.leaf ⟨4319,-570,-3480,4877,-1458⟩)) (.branch (.leaf ⟨4323,-533,-3448,4847,-1462⟩) (.leaf ⟨4325,-455,-3432,4747,-1446⟩) (.leaf ⟨4321,-491,-3468,4777,-1440⟩) (.leaf ⟨4323,-411,-3452,4675,-1425⟩)) (.branch (.leaf ⟨4315,-607,-3506,4909,-1457⟩) (.leaf ⟨4317,-529,-3497,4808,-1438⟩) (.leaf ⟨4313,-567,-3520,4841,-1438⟩) (.leaf ⟨4316,-487,-3512,4735,-1417⟩)) (.branch (.leaf ⟨4320,-449,-3485,4703,-1419⟩) (.leaf ⟨4322,-368,-3470,4600,-1404⟩) (.leaf ⟨4318,-406,-3500,4632,-1401⟩) (.leaf ⟨4320,-324,-3486,4527,-1386⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233222 : BoxCovered ⟨⟨-2560,-2496⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4301,-836,-3536,5181,-1517⟩) (.leaf ⟨4304,-761,-3539,5080,-1489⟩) (.leaf ⟨4299,-800,-3546,5119,-1498⟩) (.leaf ⟨4302,-724,-3550,5016,-1471⟩)) (.branch (.leaf ⟨4306,-684,-3540,4980,-1464⟩) (.leaf ⟨4309,-606,-3538,4875,-1441⟩) (.leaf ⟨4305,-646,-3551,4911,-1446⟩) (.leaf ⟨4307,-566,-3549,4808,-1424⟩)) (.branch (.leaf ⟨4298,-763,-3554,5053,-1480⟩) (.leaf ⟨4300,-686,-3558,4951,-1455⟩) (.leaf ⟨4296,-726,-3561,4990,-1464⟩) (.leaf ⟨4299,-648,-3565,4883,-1438⟩)) (.branch (.leaf ⟨4303,-607,-3560,4845,-1430⟩) (.leaf ⟨4306,-526,-3559,4737,-1408⟩) (.leaf ⟨4301,-567,-3567,4778,-1416⟩) (.leaf ⟨4304,-486,-3566,4669,-1394⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233223 : BoxCovered ⟨⟨-2496,-2432⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4312,-526,-3533,4769,-1419⟩) (.leaf ⟨4314,-445,-3525,4665,-1400⟩) (.leaf ⟨4310,-485,-3545,4700,-1403⟩) (.leaf ⟨4312,-403,-3537,4595,-1385⟩)) (.branch (.leaf ⟨4316,-363,-3514,4560,-1384⟩) (.leaf ⟨4319,-279,-3500,4450,-1369⟩) (.leaf ⟨4315,-319,-3526,4484,-1368⟩) (.leaf ⟨4317,-234,-3512,4376,-1355⟩)) (.branch (.leaf ⟨4308,-444,-3554,4631,-1388⟩) (.leaf ⟨4311,-360,-3547,4520,-1370⟩) (.leaf ⟨4307,-402,-3563,4558,-1374⟩) (.leaf ⟨4309,-317,-3556,4449,-1357⟩)) (.branch (.leaf ⟨4313,-275,-3537,4412,-1355⟩) (.leaf ⟨4315,-189,-3523,4302,-1342⟩) (.leaf ⟨4311,-231,-3546,4339,-1343⟩) (.leaf ⟨4314,-143,-3532,4224,-1329⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233230 : BoxCovered ⟨⟨-2432,-2368⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4327,-376,-3413,4646,-1433⟩) (.leaf ⟨4329,-295,-3390,4545,-1422⟩) (.leaf ⟨4326,-331,-3433,4569,-1410⟩) (.leaf ⟨4328,-249,-3410,0,0⟩)) (.branch (.leaf ⟨4331,-214,-3364,0,0⟩) (.leaf ⟨4333,-132,-3334,0,0⟩) (.leaf ⟨4330,-166,-3384,0,0⟩) (.leaf ⟨4332,-83,-3355,0,0⟩)) (.branch (.leaf ⟨4324,-286,-3451,4495,-1391⟩) (.leaf ⟨4326,-202,-3429,0,0⟩) (.leaf ⟨4323,-240,-3467,4418,-1373⟩) (.leaf ⟨4325,-156,-3446,0,0⟩)) (.branch (.leaf ⟨4328,-118,-3403,0,0⟩) (.leaf ⟨4330,-34,-3374,0,0⟩) (.leaf ⟨4327,-70,-3420,0,0⟩) (.leaf ⟨4329,16,-3391,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233231 : BoxCovered ⟨⟨-2368,-2304⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4335,-49,-3300,0,0⟩) (.leaf ⟨4338,34,-3263,0,0⟩) (.leaf ⟨4334,1,-3321,0,0⟩) (.leaf ⟨4337,86,-3284,0,0⟩)) (.branch (.leaf ⟨4340,118,-3221,0,0⟩) (.leaf ⟨4343,203,-3176,0,0⟩) (.leaf ⟨4339,172,-3243,0,0⟩) (.leaf ⟨4342,257,-3198,0,0⟩)) (.branch (.leaf ⟨4333,52,-3341,0,0⟩) (.leaf ⟨4336,138,-3304,0,0⟩) (.leaf ⟨4332,103,-3358,0,0⟩) (.leaf ⟨4335,191,-3322,0,0⟩)) (.branch (.leaf ⟨4338,225,-3263,0,0⟩) (.leaf ⟨4341,312,-3218,0,0⟩) (.leaf ⟨4337,279,-3281,0,0⟩) (.leaf ⟨4340,368,-3236,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233232 : BoxCovered ⟨⟨-2432,-2368⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4321,-194,-3482,0,0⟩) (.leaf ⟨4323,-109,-3460,0,0⟩) (.leaf ⟨4319,-148,-3495,0,0⟩) (.leaf ⟨4322,-61,-3474,0,0⟩)) (.branch (.leaf ⟨4325,-22,-3435,0,0⟩) (.leaf ⟨4328,66,-3407,0,0⟩) (.leaf ⟨4324,27,-3449,0,0⟩) (.leaf ⟨4327,116,-3420,0,0⟩)) (.branch (.leaf ⟨4318,-102,-3506,0,0⟩) (.leaf ⟨4320,-13,-3485,0,0⟩) (.leaf ⟨4316,-54,-3515,0,0⟩) (.leaf ⟨4319,35,-3495,0,0⟩)) (.branch (.leaf ⟨4323,77,-3461,0,0⟩) (.leaf ⟨4326,167,-3432,0,0⟩) (.leaf ⟨4322,126,-3471,0,0⟩) (.leaf ⟨4325,218,-3443,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233233 : BoxCovered ⟨⟨-2368,-2304⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4331,154,-3374,0,0⟩) (.leaf ⟨4334,243,-3338,0,0⟩) (.leaf ⟨4330,206,-3388,0,0⟩) (.leaf ⟨4333,297,-3352,0,0⟩)) (.branch (.leaf ⟨4336,333,-3297,0,0⟩) (.leaf ⟨4339,423,-3252,0,0⟩) (.leaf ⟨4335,388,-3311,0,0⟩) (.leaf ⟨4338,479,-3267,0,0⟩)) (.branch (.leaf ⟨4329,258,-3400,0,0⟩) (.leaf ⟨4332,350,-3364,0,0⟩) (.leaf ⟨4328,311,-3411,0,0⟩) (.leaf ⟨4330,404,-3375,0,0⟩)) (.branch (.leaf ⟨4334,443,-3324,0,0⟩) (.leaf ⟨4337,536,-3279,0,0⟩) (.leaf ⟨4333,498,-3335,0,0⟩) (.leaf ⟨4336,593,-3290,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233300 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4352,-161,-2876,0,0⟩) (.leaf ⟨4354,-87,-2825,0,0⟩) (.leaf ⟨4351,-105,-2915,0,0⟩) (.leaf ⟨4353,-30,-2863,0,0⟩)) (.branch (.leaf ⟨4355,-14,-2770,0,0⟩) (.leaf ⟨4357,61,-2712,0,0⟩) (.leaf ⟨4354,46,-2808,0,0⟩) (.leaf ⟨4356,121,-2749,0,0⟩)) (.branch (.leaf ⟨4350,-48,-2952,0,0⟩) (.leaf ⟨4352,28,-2900,0,0⟩) (.leaf ⟨4349,8,-2986,0,0⟩) (.leaf ⟨4351,86,-2934,0,0⟩)) (.branch (.leaf ⟨4354,105,-2844,0,0⟩) (.leaf ⟨4356,182,-2785,0,0⟩) (.leaf ⟨4353,164,-2878,0,0⟩) (.leaf ⟨4355,242,-2818,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233301 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4359,135,-2651,0,0⟩) (.leaf ⟨4361,210,-2586,0,0⟩) (.leaf ⟨4358,197,-2687,0,0⟩) (.leaf ⟨4360,273,-2622,0,0⟩)) (.branch (.leaf ⟨4362,285,-2518,0,0⟩) (.leaf ⟨4364,359,-2446,0,0⟩) (.leaf ⟨4362,349,-2553,0,0⟩) (.leaf ⟨4364,425,-2480,0,0⟩)) (.branch (.leaf ⟨4358,259,-2722,0,0⟩) (.leaf ⟨4360,336,-2656,0,0⟩) (.leaf ⟨4357,320,-2755,0,0⟩) (.leaf ⟨4359,399,-2688,0,0⟩)) (.branch (.leaf ⟨4361,413,-2586,0,0⟩) (.leaf ⟨4363,490,-2513,0,0⟩) (.leaf ⟨4361,477,-2617,0,0⟩) (.leaf ⟨4362,556,-2543,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233302 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4348,64,-3019,0,0⟩) (.leaf ⟨4350,143,-2966,0,0⟩) (.leaf ⟨4347,120,-3049,0,0⟩) (.leaf ⟨4350,200,-2996,0,0⟩)) (.branch (.leaf ⟨4353,222,-2910,0,0⟩) (.leaf ⟨4355,302,-2850,0,0⟩) (.leaf ⟨4352,281,-2940,0,0⟩) (.leaf ⟨4354,362,-2879,0,0⟩)) (.branch (.leaf ⟨4347,175,-3077,0,0⟩) (.leaf ⟨4349,257,-3024,0,0⟩) (.leaf ⟨4346,231,-3103,0,0⟩) (.leaf ⟨4348,315,-3050,0,0⟩)) (.branch (.leaf ⟨4351,340,-2967,0,0⟩) (.leaf ⟨4353,422,-2907,0,0⟩) (.leaf ⟨4350,398,-2993,0,0⟩) (.leaf ⟨4352,482,-2932,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233303 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4357,382,-2786,0,0⟩) (.leaf ⟨4358,461,-2718,0,0⟩) (.leaf ⟨4356,443,-2815,0,0⟩) (.leaf ⟨4358,524,-2747,0,0⟩)) (.branch (.leaf ⟨4360,541,-2647,0,0⟩) (.leaf ⟨4362,621,-2572,0,0⟩) (.leaf ⟨4359,605,-2675,0,0⟩) (.leaf ⟨4361,686,-2599,0,0⟩)) (.branch (.leaf ⟨4355,505,-2842,0,0⟩) (.leaf ⟨4357,587,-2773,0,0⟩) (.leaf ⟨4354,566,-2867,0,0⟩) (.leaf ⟨4356,650,-2798,0,0⟩)) (.branch (.leaf ⟨4359,669,-2701,0,0⟩) (.leaf ⟨4360,751,-2624,0,0⟩) (.leaf ⟨4358,733,-2725,0,0⟩) (.leaf ⟨4360,817,-2648,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233310 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4366,434,-2372,0,0⟩) (.leaf ⟨4367,510,-2294,0,0⟩) (.leaf ⟨4365,501,-2405,0,0⟩) (.leaf ⟨4366,577,-2325,0,0⟩)) (.branch (.leaf ⟨4368,585,-2212,0,0⟩) (.leaf ⟨4369,660,-2128,0,0⟩) (.leaf ⟨4368,654,-2243,0,0⟩) (.leaf ⟨4369,730,-2157,0,0⟩)) (.branch (.leaf ⟨4364,568,-2436,0,0⟩) (.leaf ⟨4366,645,-2355,0,0⟩) (.leaf ⟨4364,634,-2465,0,0⟩) (.leaf ⟨4365,712,-2384,0,0⟩)) (.branch (.leaf ⟨4367,722,-2272,0,0⟩) (.leaf ⟨4368,799,-2184,0,0⟩) (.leaf ⟨4367,791,-2299,0,0⟩) (.leaf ⟨4368,869,-2210,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233311 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1920,1952⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4371,736,-2040,0,0⟩) (.leaf ⟨4372,811,-1949,0,0⟩) (.leaf ⟨4370,806,-2068,0,0⟩) (.leaf ⟨4371,882,-1975,0,0⟩)) (.branch (.leaf ⟨4373,887,-1855,0,0⟩) (.leaf ⟨4373,962,-1758,0,0⟩) (.leaf ⟨4372,959,-1879,0,0⟩) (.leaf ⟨4373,1035,-1780,0,0⟩)) (.branch (.leaf ⟨4370,877,-2094,0,0⟩) (.leaf ⟨4371,954,-1999,0,0⟩) (.leaf ⟨4369,947,-2118,0,0⟩) (.leaf ⟨4370,1025,-2023,0,0⟩)) (.branch (.leaf ⟨4371,1031,-1902,0,0⟩) (.leaf ⟨4372,1108,-1801,0,0⟩) (.leaf ⟨4371,1103,-1923,0,0⟩) (.leaf ⟨4372,1180,-1821,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233312 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4363,700,-2493,0,0⟩) (.leaf ⟨4365,780,-2411,0,0⟩) (.leaf ⟨4363,767,-2520,0,0⟩) (.leaf ⟨4364,848,-2436,0,0⟩)) (.branch (.leaf ⟨4366,859,-2325,0,0⟩) (.leaf ⟨4367,939,-2235,0,0⟩) (.leaf ⟨4365,928,-2349,0,0⟩) (.leaf ⟨4367,1008,-2258,0,0⟩)) (.branch (.leaf ⟨4362,833,-2544,0,0⟩) (.leaf ⟨4363,915,-2460,0,0⟩) (.leaf ⟨4361,900,-2567,0,0⟩) (.leaf ⟨4363,983,-2482,0,0⟩)) (.branch (.leaf ⟨4365,997,-2372,0,0⟩) (.leaf ⟨4366,1078,-2279,0,0⟩) (.leaf ⟨4364,1065,-2393,0,0⟩) (.leaf ⟨4365,1147,-2299,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233313 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1952,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4368,1017,-2141,0,0⟩) (.leaf ⟨4369,1096,-2044,0,0⟩) (.leaf ⟨4368,1088,-2163,0,0⟩) (.leaf ⟨4369,1168,-2065,0,0⟩)) (.branch (.leaf ⟨4370,1175,-1944,0,0⟩) (.leaf ⟨4371,1253,-1839,0,0⟩) (.leaf ⟨4370,1247,-1963,0,0⟩) (.leaf ⟨4370,1326,-1857,0,0⟩)) (.branch (.leaf ⟨4367,1159,-2184,0,0⟩) (.leaf ⟨4368,1239,-2084,0,0⟩) (.leaf ⟨4366,1229,-2202,0,0⟩) (.leaf ⟨4367,1310,-2101,0,0⟩)) (.branch (.leaf ⟨4369,1319,-1980,0,0⟩) (.leaf ⟨4370,1399,-1873,0,0⟩) (.leaf ⟨4368,1391,-1996,0,0⟩) (.leaf ⟨4369,1472,-1887,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233320 : BoxCovered ⟨⟨-2304,-2240⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4345,287,-3127,0,0⟩) (.leaf ⟨4347,372,-3074,0,0⟩) (.leaf ⟨4344,343,-3149,0,0⟩) (.leaf ⟨4346,430,-3096,0,0⟩)) (.branch (.leaf ⟨4349,457,-3017,0,0⟩) (.leaf ⟨4352,542,-2956,0,0⟩) (.leaf ⟨4349,516,-3039,0,0⟩) (.leaf ⟨4351,603,-2977,0,0⟩)) (.branch (.leaf ⟨4343,400,-3169,0,0⟩) (.leaf ⟨4346,488,-3116,0,0⟩) (.leaf ⟨4342,457,-3187,0,0⟩) (.leaf ⟨4345,546,-3134,0,0⟩)) (.branch (.leaf ⟨4348,575,-3059,0,0⟩) (.leaf ⟨4350,663,-2997,0,0⟩) (.leaf ⟨4347,635,-3077,0,0⟩) (.leaf ⟨4349,724,-3015,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233321 : BoxCovered ⟨⟨-2240,-2176⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4354,628,-2891,0,0⟩) (.leaf ⟨4355,713,-2821,0,0⟩) (.leaf ⟨4353,689,-2912,0,0⟩) (.leaf ⟨4355,776,-2842,0,0⟩)) (.branch (.leaf ⟨4357,797,-2748,0,0⟩) (.leaf ⟨4359,882,-2670,0,0⟩) (.leaf ⟨4356,862,-2768,0,0⟩) (.leaf ⟨4358,948,-2690,0,0⟩)) (.branch (.leaf ⟨4352,751,-2931,0,0⟩) (.leaf ⟨4354,839,-2861,0,0⟩) (.leaf ⟨4351,813,-2949,0,0⟩) (.leaf ⟨4353,902,-2879,0,0⟩)) (.branch (.leaf ⟨4356,926,-2787,0,0⟩) (.leaf ⟨4357,1013,-2708,0,0⟩) (.leaf ⟨4355,991,-2804,0,0⟩) (.leaf ⟨4356,1079,-2725,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233322 : BoxCovered ⟨⟨-2304,-2240⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4341,513,-3204,0,0⟩) (.leaf ⟨4344,604,-3150,0,0⟩) (.leaf ⟨4340,571,-3218,0,0⟩) (.leaf ⟨4343,663,-3165,0,0⟩)) (.branch (.leaf ⟨4346,695,-3093,0,0⟩) (.leaf ⟨4348,785,-3031,0,0⟩) (.leaf ⟨4345,755,-3107,0,0⟩) (.leaf ⟨4347,847,-3046,0,0⟩)) (.branch (.leaf ⟨4339,629,-3231,0,0⟩) (.leaf ⟨4342,722,-3178,0,0⟩) (.leaf ⟨4338,687,-3242,0,0⟩) (.leaf ⟨4341,782,-3189,0,0⟩)) (.branch (.leaf ⟨4344,816,-3120,0,0⟩) (.leaf ⟨4346,909,-3058,0,0⟩) (.leaf ⟨4343,877,-3131,0,0⟩) (.leaf ⟨4345,971,-3069,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233323 : BoxCovered ⟨⟨-2240,-2176⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4350,876,-2965,0,0⟩) (.leaf ⟨4352,966,-2894,0,0⟩) (.leaf ⟨4349,939,-2979,0,0⟩) (.leaf ⟨4351,1030,-2908,0,0⟩)) (.branch (.leaf ⟨4354,1056,-2819,0,0⟩) (.leaf ⟨4355,1146,-2740,0,0⟩) (.leaf ⟨4353,1122,-2833,0,0⟩) (.leaf ⟨4354,1212,-2753,0,0⟩)) (.branch (.leaf ⟨4348,1002,-2991,0,0⟩) (.leaf ⟨4350,1095,-2920,0,0⟩) (.leaf ⟨4347,1066,-3002,0,0⟩) (.leaf ⟨4349,1160,-2931,0,0⟩)) (.branch (.leaf ⟨4352,1187,-2844,0,0⟩) (.leaf ⟨4353,1279,-2764,0,0⟩) (.leaf ⟨4351,1254,-2855,0,0⟩) (.leaf ⟨4352,1347,-2774,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233330 : BoxCovered ⟨⟨-2176,-2112⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4360,966,-2588,0,0⟩) (.leaf ⟨4362,1050,-2502,0,0⟩) (.leaf ⟨4360,1033,-2607,0,0⟩) (.leaf ⟨4361,1118,-2521,0,0⟩)) (.branch (.leaf ⟨4363,1134,-2412,0,0⟩) (.leaf ⟨4364,1217,-2318,0,0⟩) (.leaf ⟨4362,1203,-2430,0,0⟩) (.leaf ⟨4364,1287,-2335,0,0⟩)) (.branch (.leaf ⟨4359,1100,-2625,0,0⟩) (.leaf ⟨4360,1186,-2538,0,0⟩) (.leaf ⟨4358,1167,-2641,0,0⟩) (.leaf ⟨4359,1255,-2553,0,0⟩)) (.branch (.leaf ⟨4362,1272,-2446,0,0⟩) (.leaf ⟨4363,1357,-2350,0,0⟩) (.leaf ⟨4361,1341,-2461,0,0⟩) (.leaf ⟨4362,1427,-2364,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233331 : BoxCovered ⟨⟨-2112,-2048⟩,⟨1984,2016⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4366,1300,-2220,0,0⟩) (.leaf ⟨4367,1382,-2117,0,0⟩) (.leaf ⟨4365,1371,-2235,0,0⟩) (.leaf ⟨4366,1454,-2132,0,0⟩)) (.branch (.leaf ⟨4367,1463,-2011,0,0⟩) (.leaf ⟨4368,1544,-1901,0,0⟩) (.leaf ⟨4367,1536,-2024,0,0⟩) (.leaf ⟨4367,1617,-1913,0,0⟩)) (.branch (.leaf ⟨4364,1442,-2250,0,0⟩) (.leaf ⟨4365,1525,-2145,0,0⟩) (.leaf ⟨4363,1513,-2262,0,0⟩) (.leaf ⟨4364,1597,-2157,0,0⟩)) (.branch (.leaf ⟨4366,1608,-2036,0,0⟩) (.leaf ⟨4367,1691,-1923,0,0⟩) (.leaf ⟨4365,1681,-2047,0,0⟩) (.leaf ⟨4366,1764,-1933,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233332 : BoxCovered ⟨⟨-2176,-2112⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4357,1235,-2655,0,0⟩) (.leaf ⟨4358,1323,-2567,0,0⟩) (.leaf ⟨4356,1302,-2668,0,0⟩) (.leaf ⟨4357,1392,-2579,0,0⟩)) (.branch (.leaf ⟨4360,1411,-2473,0,0⟩) (.leaf ⟨4361,1498,-2376,0,0⟩) (.leaf ⟨4359,1481,-2485,0,0⟩) (.leaf ⟨4360,1569,-2386,0,0⟩)) (.branch (.leaf ⟨4355,1371,-2679,0,0⟩) (.leaf ⟨4356,1461,-2589,0,0⟩) (.leaf ⟨4354,1439,-2688,0,0⟩) (.leaf ⟨4355,1531,-2598,0,0⟩)) (.branch (.leaf ⟨4358,1551,-2494,0,0⟩) (.leaf ⟨4359,1640,-2395,0,0⟩) (.leaf ⟨4357,1621,-2502,0,0⟩) (.leaf ⟨4358,1711,-2402,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0233333 : BoxCovered ⟨⟨-2112,-2048⟩,⟨2016,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4362,1584,-2274,0,0⟩) (.leaf ⟨4363,1669,-2167,0,0⟩) (.leaf ⟨4361,1656,-2283,0,0⟩) (.leaf ⟨4362,1742,-2175,0,0⟩)) (.branch (.leaf ⟨4364,1754,-2056,0,0⟩) (.leaf ⟨4365,1837,-1940,0,0⟩) (.leaf ⟨4363,1827,-2063,0,0⟩) (.leaf ⟨4364,1911,-1947,0,0⟩)) (.branch (.leaf ⟨4360,1727,-2291,0,0⟩) (.leaf ⟨4361,1814,-2183,0,0⟩) (.leaf ⟨4359,1800,-2298,0,0⟩) (.leaf ⟨4360,1887,-2188,0,0⟩)) (.branch (.leaf ⟨4362,1900,-2069,0,0⟩) (.leaf ⟨4363,1984,-1952,0,0⟩) (.leaf ⟨4361,1973,-2074,0,0⟩) (.leaf ⟨4362,2058,-1955,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021220 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.leaf ⟨4342,-3165,383,5860,-5757⟩) (.leaf ⟨4348,-3261,320,5939,-6102⟩) (.leaf ⟨4338,-3168,343,6035,-5715⟩) (.branch (.leaf ⟨4296,-3208,311,6053,-5985⟩) (.leaf ⟨4301,-3256,283,6101,-6157⟩) (.leaf ⟨4294,-3199,294,6144,-5959⟩) (.leaf ⟨4299,-3243,267,6195,-6128⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021221 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4309,-3280,290,5955,-6392⟩) (.leaf ⟨4313,-3307,263,6006,-6574⟩) (.leaf ⟨4307,-3274,273,6055,-6363⟩) (.leaf ⟨4312,-3331,247,6109,-6541⟩)) (.branch (.leaf ⟨4317,-3332,237,6062,-6756⟩) (.leaf ⟨4321,-3355,212,6124,-6936⟩) (.leaf ⟨4316,-3360,222,6169,-6718⟩) (.leaf ⟨4320,-3389,199,6234,-6891⟩)) (.branch (.leaf ⟨4305,-3267,257,6154,-6331⟩) (.leaf ⟨4310,-3318,232,6211,-6505⟩) (.leaf ⟨4304,-3275,242,6251,-6298⟩) (.leaf ⟨4308,-3284,215,6312,-6467⟩)) (.branch (.leaf ⟨4314,-3318,205,6274,-6677⟩) (.leaf ⟨4318,-3339,180,6342,-6844⟩) (.leaf ⟨4313,-3336,193,6377,-6632⟩) (.leaf ⟨4317,-3366,170,6448,-6792⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021222 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4282,-3130,331,6139,-5606⟩) (.leaf ⟨4287,-3164,304,6185,-5767⟩) (.leaf ⟨4280,-3116,314,6222,-5582⟩) (.leaf ⟨4285,-3151,287,6271,-5741⟩)) (.branch (.leaf ⟨4292,-3198,277,6234,-5931⟩) (.leaf ⟨4297,-3230,251,6289,-6096⟩) (.leaf ⟨4290,-3184,260,6323,-5901⟩) (.leaf ⟨4295,-3218,235,6381,-6062⟩)) (.branch (.leaf ⟨4277,-3102,296,6304,-5557⟩) (.leaf ⟨4283,-3137,269,6356,-5712⟩) (.leaf ⟨4275,-3089,278,6385,-5530⟩) (.leaf ⟨4281,-3124,252,6440,-5682⟩)) (.branch (.leaf ⟨4288,-3171,243,6411,-5869⟩) (.leaf ⟨4293,-3205,218,6471,-6026⟩) (.leaf ⟨4286,-3159,226,6498,-5835⟩) (.leaf ⟨4291,-3183,199,6561,-5988⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021223 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4302,-3262,226,6347,-6262⟩) (.leaf ⟨4307,-3294,201,6411,-6425⟩) (.leaf ⟨4300,-3250,210,6442,-6223⟩) (.leaf ⟨4305,-3282,186,6509,-6381⟩)) (.branch (.leaf ⟨4311,-3297,173,6479,-6584⟩) (.leaf ⟨4316,-3355,155,6553,-6736⟩) (.leaf ⟨4310,-3313,162,6580,-6533⟩) (.leaf ⟨4314,-3305,131,6655,-6677⟩)) (.branch (.leaf ⟨4298,-3224,191,6536,-6182⟩) (.leaf ⟨4303,-3250,165,6605,-6333⟩) (.leaf ⟨4297,-3226,177,6628,-6137⟩) (.leaf ⟨4302,-3259,154,6700,-6282⟩)) (.branch (.leaf ⟨4308,-3272,139,6678,-6478⟩) (.leaf ⟨4313,-3291,113,6756,-6612⟩) (.leaf ⟨4307,-3258,122,6775,-6418⟩) (.leaf ⟨4312,-3276,95,6854,-6542⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021230 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4325,-3375,187,6191,-7109⟩) (.leaf ⟨4328,-3392,163,6264,-7275⟩) (.leaf ⟨4324,-3417,176,6304,-7058⟩) (.leaf ⟨4327,-3384,147,6380,-7214⟩)) (.branch (.leaf ⟨4332,-3406,139,6343,-7426⟩) (.leaf ⟨4335,-3417,116,6426,-7561⟩) (.leaf ⟨4331,-3397,123,6460,-7356⟩) (.leaf ⟨4335,-3407,100,6545,-7479⟩)) (.branch (.leaf ⟨4322,-3358,156,6415,-7002⟩) (.leaf ⟨4326,-3374,131,6493,-7149⟩) (.leaf ⟨4321,-3347,140,6524,-6942⟩) (.leaf ⟨4325,-3362,115,6603,-7079⟩)) (.branch (.leaf ⟨4330,-3386,107,6575,-7280⟩) (.leaf ⟨4334,-3394,83,6660,-7392⟩) (.leaf ⟨4329,-3373,90,6687,-7199⟩) (.leaf ⟨4333,-3380,65,6772,-7299⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021231 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4339,-3425,93,6513,-7674⟩) (.leaf ⟨4342,-3429,71,6602,-7765⟩) (.leaf ⟨4338,-3413,77,6632,-7582⟩) (.leaf ⟨4341,-3415,53,6720,-7661⟩)) (.branch (.leaf ⟨4345,-3429,48,6691,-7831⟩) (.leaf ⟨4348,-3426,27,6780,-7873⟩) (.leaf ⟨4344,-3414,31,6808,-7716⟩) (.leaf ⟨4348,-3408,8,6894,-7744⟩)) (.branch (.leaf ⟨4337,-3399,59,6747,-7483⟩) (.leaf ⟨4341,-3399,35,6835,-7548⟩) (.leaf ⟨4336,-3382,41,6859,-7377⟩) (.leaf ⟨4340,-3380,16,6944,-7429⟩)) (.branch (.leaf ⟨4344,-3395,12,6920,-7590⟩) (.leaf ⟨4347,-3387,-12,7003,-7610⟩) (.leaf ⟨4343,-3374,-9,7027,-7460⟩) (.leaf ⟨4347,-3364,-34,7105,-7465⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021232 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4320,-3335,123,6630,-6877⟩) (.leaf ⟨4324,-3349,98,6712,-7004⟩) (.leaf ⟨4319,-3321,105,6735,-6807⟩) (.leaf ⟨4323,-3333,79,6817,-6923⟩)) (.branch (.leaf ⟨4328,-3358,72,6796,-7112⟩) (.leaf ⟨4332,-3363,46,6881,-7199⟩) (.leaf ⟨4327,-3341,53,6901,-7018⟩) (.leaf ⟨4331,-3343,26,6985,-7091⟩)) (.branch (.leaf ⟨4318,-3306,87,6836,-6732⟩) (.leaf ⟨4322,-3316,60,6919,-6835⟩) (.leaf ⟨4316,-3289,67,6935,-6652⟩) (.leaf ⟨4321,-3296,38,7018,-6741⟩)) (.branch (.leaf ⟨4326,-3321,32,7002,-6917⟩) (.leaf ⟨4330,-3322,3,7085,-6976⟩) (.leaf ⟨4325,-3299,9,7100,-6809⟩) (.leaf ⟨4330,-3297,-22,7179,-6851⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021233 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4336,-3363,20,6966,-7262⟩) (.leaf ⟨4339,-3359,-6,7049,-7303⟩) (.leaf ⟨4335,-3342,-1,7068,-7140⟩) (.leaf ⟨4339,-3335,-29,7147,-7165⟩)) (.branch (.leaf ⟨4343,-3350,-32,7127,-7318⟩) (.leaf ⟨4347,-3337,-58,7201,-7312⟩) (.leaf ⟨4343,-3323,-57,7221,-7167⟩) (.leaf ⟨4347,-3307,-85,7289,-7149⟩)) (.branch (.leaf ⟨4335,-3317,-26,7164,-7008⟩) (.leaf ⟨4339,-3307,-55,7239,-7019⟩) (.leaf ⟨4335,-3289,-53,7254,-6867⟩) (.leaf ⟨4339,-3276,-85,7324,-6863⟩)) (.branch (.leaf ⟨4343,-3293,-85,7308,-7007⟩) (.leaf ⟨4347,-3274,-115,7369,-6977⟩) (.leaf ⟨4343,-3259,-117,7386,-6838⟩) (.leaf ⟨4347,-3237,-149,7441,-6797⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021320 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4351,-3419,6,6866,-7893⟩) (.leaf ⟨4354,-3408,-15,6949,-7893⟩) (.leaf ⟨4351,-3398,-14,6977,-7754⟩) (.leaf ⟨4354,-3385,-35,7055,-7745⟩)) (.branch (.leaf ⟨4357,-3393,-34,7026,-7877⟩) (.leaf ⟨4359,-3375,-53,7099,-7854⟩) (.leaf ⟨4357,-3368,-56,7127,-7723⟩) (.leaf ⟨4360,-3347,-75,7194,-7692⟩)) (.branch (.leaf ⟨4351,-3375,-35,7081,-7607⟩) (.leaf ⟨4354,-3359,-57,7154,-7590⟩) (.leaf ⟨4351,-3349,-58,7178,-7452⟩) (.leaf ⟨4354,-3330,-82,7245,-7427⟩)) (.branch (.leaf ⟨4357,-3339,-79,7221,-7561⟩) (.leaf ⟨4360,-3315,-99,7281,-7525⟩) (.leaf ⟨4357,-3307,-104,7306,-7391⟩) (.leaf ⟨4360,-3280,-126,7360,-7351⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021321 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4362,-3353,-70,7166,-7821⟩) (.leaf ⟨4364,-3327,-86,7227,-7789⟩) (.leaf ⟨4362,-3322,-93,7255,-7659⟩) (.leaf ⟨4365,-3293,-110,7309,-7622⟩)) (.branch (.leaf ⟨4367,-3298,-101,7283,-7755⟩) (.leaf ⟨4369,-3266,-113,7335,-7730⟩) (.leaf ⟨4367,-3261,-125,7360,-7591⟩) (.leaf ⟨4369,-3226,-138,7405,-7566⟩)) (.branch (.leaf ⟨4362,-3287,-118,7336,-7490⟩) (.leaf ⟨4365,-3256,-136,7384,-7451⟩) (.leaf ⟨4363,-3249,-146,7407,-7308⟩) (.leaf ⟨4365,-3215,-165,7449,-7272⟩)) (.branch (.leaf ⟨4367,-3221,-151,7428,-7420⟩) (.leaf ⟨4369,-3182,-165,7467,-7395⟩) (.leaf ⟨4368,-3176,-181,7485,-7236⟩) (.leaf ⟨4370,-3134,-195,7518,-7212⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021322 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4351,-3320,-84,7268,-7288⟩) (.leaf ⟨4354,-3298,-109,7329,-7255⟩) (.leaf ⟨4351,-3287,-112,7350,-7115⟩) (.leaf ⟨4354,-3262,-139,7404,-7074⟩)) (.branch (.leaf ⟨4357,-3272,-133,7383,-7213⟩) (.leaf ⟨4360,-3242,-156,7429,-7168⟩) (.leaf ⟨4357,-3233,-165,7450,-7026⟩) (.leaf ⟨4361,-3199,-189,7488,-6972⟩)) (.branch (.leaf ⟨4351,-3250,-144,7423,-6934⟩) (.leaf ⟨4354,-3222,-173,7469,-6885⟩) (.leaf ⟨4351,-3210,-181,7487,-6743⟩) (.leaf ⟨4355,-3178,-211,7524,-6683⟩)) (.branch (.leaf ⟨4358,-3190,-200,7507,-6827⟩) (.leaf ⟨4361,-3153,-226,7538,-6773⟩) (.leaf ⟨4358,-3142,-241,7554,-6624⟩) (.leaf ⟨4361,-3102,-268,7577,-6566⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021323 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4363,-3208,-177,7469,-7122⟩) (.leaf ⟨4366,-3170,-196,7503,-7080⟩) (.leaf ⟨4363,-3162,-212,7522,-6928⟩) (.leaf ⟨4366,-3120,-232,7549,-6885⟩)) (.branch (.leaf ⟨4368,-3128,-213,7534,-7048⟩) (.leaf ⟨4370,-3082,-228,7559,-7025⟩) (.leaf ⟨4369,-3075,-250,7570,-6849⟩) (.leaf ⟨4371,-3026,-265,7589,-6826⟩)) (.branch (.leaf ⟨4364,-3112,-250,7563,-6722⟩) (.leaf ⟨4366,-3067,-271,7583,-6682⟩) (.leaf ⟨4364,-3058,-293,7594,-6513⟩) (.leaf ⟨4367,-3009,-316,7605,-6467⟩)) (.branch (.leaf ⟨4369,-3018,-290,7597,-6646⟩) (.leaf ⟨4371,-2966,-305,7609,-6624⟩) (.leaf ⟨4369,-2957,-335,7612,-6435⟩) (.leaf ⟨4372,-2901,-351,7615,-6410⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021330 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4371,-3231,-123,7383,-7711⟩) (.leaf ⟨4372,-3193,-131,7429,-7705⟩) (.leaf ⟨4371,-3188,-148,7447,-7549⟩) (.leaf ⟨4373,-3146,-156,7487,-7541⟩)) (.leaf ⟨4381,0,0,7509,-7608⟩) (.branch (.leaf ⟨4371,-3140,-176,7503,-7379⟩) (.leaf ⟨4373,-3095,-184,7536,-7374⟩) (.leaf ⟨4372,-3089,-206,7547,-7198⟩) (.leaf ⟨4374,-3041,-214,7573,-7194⟩)) (.branch (.leaf ⟨4375,-3048,-189,0,0⟩) (.leaf ⟨4376,-2997,-190,0,0⟩) (.leaf ⟨4375,-2989,-219,0,0⟩) (.leaf ⟨4377,-2935,-220,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021331 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1408,1472⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,7593,-7675⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,7650,-7360⟩) (.leaf ⟨4381,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021332 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4372,-3034,-239,7582,-7012⟩) (.leaf ⟨4374,-2982,-247,7602,-7011⟩) (.leaf ⟨4373,-2974,-276,7604,-6815⟩) (.leaf ⟨4375,-2918,-284,7618,-6815⟩)) (.branch (.leaf ⟨4376,-2926,-252,7621,-7021⟩) (.leaf ⟨4377,-2868,-253,0,0⟩) (.leaf ⟨4376,-2859,-289,7632,-6833⟩) (.leaf ⟨4378,-2798,-289,0,0⟩)) (.branch (.leaf ⟨4373,-2910,-317,7617,-6614⟩) (.leaf ⟨4375,-2851,-325,7624,-6617⟩) (.leaf ⟨4374,-2842,-363,7616,-6402⟩) (.leaf ⟨4376,-2779,-370,7615,-6407⟩)) (.branch (.leaf ⟨4377,-2788,-329,7629,-6632⟩) (.leaf ⟨4378,-2723,-328,0,0⟩) (.leaf ⟨4377,-2713,-373,7616,-6430⟩) (.leaf ⟨4379,-2643,-371,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box021333 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1472,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4379,-2808,-249,0,0⟩) (.leaf ⟨4380,-2745,-242,0,0⟩) (.leaf ⟨4379,-2733,-284,0,0⟩) (.leaf ⟨4380,-2666,-275,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4380,-2654,-323,0,0⟩) (.leaf ⟨4381,-2584,-312,0,0⟩) (.leaf ⟨4380,-2571,-364,0,0⟩) (.leaf ⟨4381,-2496,-352,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022030 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4079,-2065,647,6206,-3104⟩) (.outside) (.leaf ⟨4074,-2054,623,6241,-3095⟩)) (.outside) (.branch (.outside) (.leaf ⟨4069,-2043,599,6275,-3085⟩) (.outside) (.leaf ⟨4064,-2032,576,6309,-3075⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022031 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4089,-2113,625,6224,-3175⟩) (.leaf ⟨4099,-2161,602,6244,-3249⟩) (.leaf ⟨4084,-2102,601,6260,-3165⟩) (.leaf ⟨4094,-2149,578,6282,-3239⟩)) (.branch (.leaf ⟨4108,-2208,578,6266,-3326⟩) (.leaf ⟨4117,-2255,554,6289,-3406⟩) (.leaf ⟨4103,-2196,554,6305,-3314⟩) (.leaf ⟨4113,-2242,530,6330,-3393⟩)) (.branch (.leaf ⟨4079,-2090,577,6296,-3155⟩) (.leaf ⟨4089,-2137,555,6319,-3227⟩) (.leaf ⟨4075,-2079,554,6331,-3144⟩) (.leaf ⟨4085,-2126,531,6355,-3215⟩)) (.branch (.leaf ⟨4099,-2184,531,6343,-3302⟩) (.leaf ⟨4108,-2230,507,6370,-3380⟩) (.leaf ⟨4094,-2172,508,6381,-3289⟩) (.leaf ⟨4104,-2218,484,6409,-3366⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022032 : BoxCovered ⟨⟨-3840,-3712⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4060,-2022,552,6343,-3064⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022033 : BoxCovered ⟨⟨-3712,-3584⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4070,-2068,530,6366,-3132⟩) (.leaf ⟨4080,-2114,508,6391,-3202⟩) (.leaf ⟨4065,-2057,507,6400,-3119⟩) (.leaf ⟨4076,-2103,485,6427,-3189⟩)) (.branch (.leaf ⟨4090,-2160,485,6419,-3275⟩) (.leaf ⟨4100,-2206,461,6448,-3351⟩) (.leaf ⟨4086,-2149,462,6456,-3261⟩) (.leaf ⟨4096,-2194,439,6486,-3335⟩)) (.branch (.leaf ⟨4061,-2046,484,6434,-3106⟩) (.leaf ⟨4071,-2092,462,6462,-3175⟩) (.leaf ⟨4056,-2035,462,6467,-3092⟩) (.leaf ⟨4067,-2081,440,6497,-3160⟩)) (.branch (.leaf ⟨4081,-2137,439,6492,-3246⟩) (.leaf ⟨4091,-2182,416,6524,-3319⟩) (.leaf ⟨4077,-2126,417,6528,-3230⟩) (.leaf ⟨4087,-2171,394,6561,-3302⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022110 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.leaf ⟨4291,-2779,461,6181,-4466⟩) (.branch (.leaf ⟨4236,-2848,428,6199,-4663⟩) (.leaf ⟨4242,-2888,399,6236,-4794⟩) (.leaf ⟨4232,-2834,407,6264,-4646⟩) (.leaf ⟨4239,-2873,379,6302,-4776⟩)) (.branch (.leaf ⟨4215,-2737,444,6254,-4384⟩) (.leaf ⟨4222,-2779,416,6289,-4504⟩) (.leaf ⟨4212,-2723,423,6313,-4367⟩) (.leaf ⟨4219,-2764,395,6350,-4486⟩)) (.branch (.leaf ⟨4229,-2819,387,6328,-4628⟩) (.leaf ⟨4236,-2859,359,6369,-4756⟩) (.leaf ⟨4226,-2805,367,6391,-4608⟩) (.leaf ⟨4233,-2845,339,6434,-4735⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022111 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4248,-2927,370,6275,-4929⟩) (.leaf ⟨4255,-2965,342,6318,-5067⟩) (.leaf ⟨4245,-2913,351,6344,-4909⟩) (.leaf ⟨4252,-2951,323,6389,-5045⟩)) (.branch (.leaf ⟨4261,-3003,314,6363,-5209⟩) (.leaf ⟨4267,-3039,287,6413,-5354⟩) (.leaf ⟨4258,-2989,296,6438,-5185⟩) (.leaf ⟨4264,-3026,269,6490,-5327⟩)) (.branch (.leaf ⟨4243,-2899,331,6413,-4887⟩) (.leaf ⟨4249,-2937,304,6460,-5021⟩) (.leaf ⟨4240,-2885,312,6480,-4864⟩) (.leaf ⟨4247,-2924,285,6530,-4996⟩)) (.branch (.leaf ⟨4256,-2975,277,6511,-5159⟩) (.leaf ⟨4262,-3013,250,6565,-5298⟩) (.leaf ⟨4253,-2962,258,6583,-5131⟩) (.leaf ⟨4260,-3000,232,6640,-5268⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022112 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4208,-2709,402,6371,-4349⟩) (.leaf ⟨4216,-2750,374,6411,-4467⟩) (.leaf ⟨4205,-2695,381,6429,-4330⟩) (.leaf ⟨4212,-2737,354,6471,-4447⟩)) (.branch (.leaf ⟨4223,-2791,347,6453,-4588⟩) (.leaf ⟨4230,-2832,319,6499,-4712⟩) (.leaf ⟨4220,-2778,326,6515,-4566⟩) (.leaf ⟨4227,-2818,299,6563,-4689⟩)) (.branch (.leaf ⟨4202,-2681,360,6487,-4310⟩) (.leaf ⟨4209,-2723,333,6530,-4425⟩) (.leaf ⟨4198,-2668,339,6543,-4290⟩) (.leaf ⟨4206,-2710,312,6589,-4403⟩)) (.branch (.leaf ⟨4217,-2764,306,6577,-4544⟩) (.leaf ⟨4224,-2805,279,6626,-4665⟩) (.leaf ⟨4214,-2751,286,6637,-4520⟩) (.leaf ⟨4222,-2791,259,6689,-4639⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022113 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4237,-2871,292,6548,-4840⟩) (.leaf ⟨4244,-2911,265,6600,-4970⟩) (.leaf ⟨4234,-2858,272,6614,-4815⟩) (.leaf ⟨4242,-2897,246,6668,-4943⟩)) (.branch (.leaf ⟨4251,-2949,239,6655,-5103⟩) (.leaf ⟨4258,-2987,213,6714,-5236⟩) (.leaf ⟨4249,-2936,220,6726,-5072⟩) (.leaf ⟨4255,-2972,193,6787,-5203⟩)) (.branch (.leaf ⟨4232,-2845,253,6679,-4788⟩) (.leaf ⟨4239,-2884,226,6736,-4914⟩) (.leaf ⟨4229,-2832,233,6744,-4761⟩) (.leaf ⟨4237,-2871,206,6803,-4884⟩)) (.branch (.leaf ⟨4246,-2923,201,6796,-5041⟩) (.leaf ⟨4253,-2959,174,6859,-5168⟩) (.leaf ⟨4244,-2910,181,6865,-5008⟩) (.leaf ⟨4251,-2945,153,6930,-5131⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022120 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4127,-2301,529,6315,-3489⟩) (.leaf ⟨4136,-2347,503,6342,-3575⟩) (.leaf ⟨4122,-2288,506,6357,-3475⟩) (.leaf ⟨4131,-2334,481,6386,-3560⟩)) (.branch (.leaf ⟨4144,-2392,478,6372,-3664⟩) (.leaf ⟨4153,-2437,451,6404,-3756⟩) (.leaf ⟨4140,-2379,455,6417,-3648⟩) (.leaf ⟨4149,-2424,429,6450,-3739⟩)) (.branch (.leaf ⟨4118,-2276,483,6398,-3461⟩) (.leaf ⟨4127,-2322,458,6429,-3544⟩) (.leaf ⟨4114,-2264,460,6439,-3446⟩) (.leaf ⟨4123,-2309,435,6471,-3528⟩)) (.branch (.leaf ⟨4136,-2367,433,6462,-3631⟩) (.leaf ⟨4145,-2411,407,6497,-3721⟩) (.leaf ⟨4133,-2354,410,6505,-3614⟩) (.leaf ⟨4142,-2398,385,6542,-3703⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022121 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4162,-2482,425,6438,-3851⟩) (.leaf ⟨4170,-2526,398,6474,-3950⟩) (.leaf ⟨4158,-2469,403,6486,-3834⟩) (.leaf ⟨4167,-2512,377,6524,-3931⟩)) (.branch (.leaf ⟨4179,-2569,372,6513,-4053⟩) (.leaf ⟨4187,-2612,345,6555,-4159⟩) (.leaf ⟨4175,-2556,350,6565,-4033⟩) (.leaf ⟨4184,-2599,324,6609,-4137⟩)) (.branch (.leaf ⟨4154,-2455,381,6534,-3815⟩) (.leaf ⟨4163,-2499,355,6574,-3911⟩) (.leaf ⟨4151,-2443,359,6581,-3795⟩) (.leaf ⟨4160,-2486,333,6623,-3890⟩)) (.branch (.leaf ⟨4172,-2543,329,6616,-4011⟩) (.leaf ⟨4181,-2585,302,6662,-4114⟩) (.leaf ⟨4169,-2529,307,6667,-3989⟩) (.leaf ⟨4177,-2572,281,6714,-4091⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022122 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4110,-2252,437,6479,-3430⟩) (.leaf ⟨4119,-2297,413,6513,-3511⟩) (.leaf ⟨4105,-2239,415,6519,-3413⟩) (.leaf ⟨4115,-2284,390,6554,-3493⟩)) (.branch (.leaf ⟨4129,-2341,388,6549,-3596⟩) (.leaf ⟨4138,-2386,363,6587,-3684⟩) (.leaf ⟨4125,-2329,366,6592,-3577⟩) (.leaf ⟨4134,-2373,341,6631,-3663⟩)) (.branch (.leaf ⟨4101,-2227,392,6558,-3396⟩) (.leaf ⟨4111,-2272,368,6595,-3475⟩) (.leaf ⟨4098,-2215,370,6597,-3378⟩) (.leaf ⟨4108,-2260,346,6635,-3456⟩)) (.branch (.leaf ⟨4121,-2316,343,6634,-3557⟩) (.leaf ⟨4131,-2360,319,6675,-3643⟩) (.leaf ⟨4117,-2304,321,6675,-3537⟩) (.leaf ⟨4127,-2348,297,6718,-3621⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022123 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4147,-2430,337,6628,-3774⟩) (.leaf ⟨4156,-2473,311,6671,-3869⟩) (.leaf ⟨4144,-2417,315,6674,-3753⟩) (.leaf ⟨4153,-2460,290,6719,-3846⟩)) (.branch (.leaf ⟨4165,-2516,286,6717,-3966⟩) (.leaf ⟨4174,-2559,260,6766,-4066⟩) (.leaf ⟨4162,-2504,264,6766,-3942⟩) (.leaf ⟨4171,-2546,238,6817,-4041⟩)) (.branch (.leaf ⟨4140,-2404,293,6719,-3731⟩) (.leaf ⟨4150,-2448,268,6766,-3822⟩) (.leaf ⟨4137,-2392,272,6764,-3708⟩) (.leaf ⟨4147,-2435,246,6812,-3798⟩)) (.branch (.leaf ⟨4159,-2491,243,6815,-3917⟩) (.leaf ⟨4169,-2534,217,6867,-4015⟩) (.leaf ⟨4156,-2478,221,6863,-3891⟩) (.leaf ⟨4166,-2521,195,6916,-3988⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022130 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4195,-2654,318,6599,-4268⟩) (.leaf ⟨4203,-2696,292,6647,-4380⟩) (.leaf ⟨4192,-2641,297,6655,-4245⟩) (.leaf ⟨4200,-2683,271,6704,-4355⟩)) (.branch (.leaf ⟨4211,-2737,265,6697,-4495⟩) (.leaf ⟨4219,-2778,239,6751,-4612⟩) (.leaf ⟨4208,-2724,244,6756,-4469⟩) (.leaf ⟨4217,-2765,218,6812,-4585⟩)) (.branch (.leaf ⟨4189,-2628,276,6710,-4221⟩) (.leaf ⟨4198,-2670,250,6761,-4330⟩) (.leaf ⟨4186,-2615,255,6764,-4196⟩) (.leaf ⟨4195,-2657,229,6817,-4304⟩)) (.branch (.leaf ⟨4206,-2711,224,6815,-4442⟩) (.leaf ⟨4214,-2752,198,6873,-4556⟩) (.leaf ⟨4203,-2698,203,6873,-4414⟩) (.leaf ⟨4212,-2740,178,6932,-4525⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022131 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4227,-2819,213,6808,-4732⟩) (.leaf ⟨4234,-2857,186,6868,-4852⟩) (.leaf ⟨4224,-2805,192,6871,-4702⟩) (.leaf ⟨4232,-2846,167,6934,-4820⟩)) (.branch (.leaf ⟨4242,-2898,162,6932,-4973⟩) (.leaf ⟨4249,-2930,132,7000,-5092⟩) (.leaf ⟨4240,-2885,142,6999,-4937⟩) (.leaf ⟨4247,-2913,108,7068,-5051⟩)) (.branch (.leaf ⟨4222,-2793,172,6933,-4670⟩) (.leaf ⟨4230,-2833,147,6998,-4785⟩) (.leaf ⟨4220,-2780,152,6995,-4638⟩) (.leaf ⟨4228,-2821,127,7061,-4749⟩)) (.branch (.leaf ⟨4238,-2873,122,7065,-4898⟩) (.leaf ⟨4245,-2893,80,7135,-5008⟩) (.leaf ⟨4236,-2861,103,7130,-4858⟩) (.leaf ⟨4243,-2867,44,7201,-4962⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022132 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4183,-2602,234,6817,-4170⟩) (.leaf ⟨4192,-2644,208,6872,-4276⟩) (.leaf ⟨4180,-2589,213,6870,-4143⟩) (.leaf ⟨4189,-2631,187,6926,-4248⟩)) (.branch (.leaf ⟨4201,-2686,182,6930,-4385⟩) (.leaf ⟨4209,-2727,157,6991,-4494⟩) (.leaf ⟨4198,-2673,162,6986,-4354⟩) (.leaf ⟨4207,-2714,136,7049,-4462⟩)) (.branch (.leaf ⟨4178,-2576,191,6922,-4116⟩) (.leaf ⟨4187,-2618,166,6980,-4219⟩) (.leaf ⟨4175,-2563,170,6973,-4087⟩) (.leaf ⟨4184,-2606,145,7033,-4188⟩)) (.branch (.leaf ⟨4196,-2660,141,7041,-4323⟩) (.leaf ⟨4204,-2690,99,7106,-4428⟩) (.leaf ⟨4193,-2637,102,7096,-4291⟩) (.leaf ⟨4201,-2664,53,7162,-4393⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022133 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4218,-2768,132,7055,-4604⟩) (.leaf ⟨4226,-2808,107,7123,-4712⟩) (.leaf ⟨4215,-2742,95,7115,-4569⟩) (.leaf ⟨4223,-2768,51,7184,-4673⟩)) (.branch (.leaf ⟨4233,-2819,48,7193,-4816⟩) (.leaf ⟨4241,-2835,-4,7265,-4914⟩) (.leaf ⟨4231,-2786,-5,7255,-4772⟩) (.leaf ⟨4240,-2795,-76,7327,-4862⟩)) (.branch (.leaf ⟨4212,-2717,53,7173,-4532⟩) (.leaf ⟨4220,-2735,-8,7243,-4632⟩) (.leaf ⟨4210,-2683,-14,7231,-4493⟩) (.leaf ⟨4221,-2772,46,7301,-4588⟩)) (.branch (.leaf ⟨4231,-2824,42,7315,-4725⟩) (.leaf ⟨4240,-2865,19,7387,-4807⟩) (.leaf ⟨4230,-2813,22,7373,-4674⟩) (.leaf ⟨4238,-2853,-1,7445,-4748⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022300 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4094,-2203,348,6635,-3359⟩) (.leaf ⟨4104,-2248,324,6674,-3436⟩) (.leaf ⟨4090,-2192,326,6673,-3339⟩) (.leaf ⟨4100,-2236,302,6713,-3415⟩)) (.branch (.leaf ⟨4114,-2292,299,6716,-3516⟩) (.leaf ⟨4124,-2336,275,6761,-3598⟩) (.leaf ⟨4110,-2280,277,6757,-3494⟩) (.leaf ⟨4120,-2323,253,6802,-3575⟩)) (.branch (.leaf ⟨4086,-2180,304,6709,-3319⟩) (.leaf ⟨4097,-2224,280,6752,-3394⟩) (.leaf ⟨4082,-2168,282,6746,-3298⟩) (.leaf ⟨4093,-2212,258,6789,-3372⟩)) (.branch (.leaf ⟨4107,-2267,256,6796,-3471⟩) (.leaf ⟨4117,-2311,231,6844,-3551⟩) (.leaf ⟨4103,-2255,234,6835,-3448⟩) (.leaf ⟨4114,-2299,209,6884,-3527⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022301 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4134,-2379,250,6808,-3684⟩) (.leaf ⟨4143,-2422,225,6857,-3773⟩) (.leaf ⟨4130,-2367,228,6851,-3660⟩) (.leaf ⟨4140,-2410,203,6902,-3747⟩)) (.branch (.leaf ⟨4153,-2465,199,6910,-3865⟩) (.leaf ⟨4163,-2508,174,6965,-3960⟩) (.leaf ⟨4150,-2453,178,6956,-3838⟩) (.leaf ⟨4160,-2496,153,7013,-3931⟩)) (.branch (.leaf ⟨4127,-2354,206,6894,-3634⟩) (.leaf ⟨4137,-2397,179,6946,-3720⟩) (.leaf ⟨4124,-2342,185,6936,-3608⟩) (.leaf ⟨4134,-2385,160,6990,-3693⟩)) (.branch (.leaf ⟨4147,-2440,157,7002,-3809⟩) (.leaf ⟨4157,-2483,132,7061,-3901⟩) (.leaf ⟨4144,-2419,101,7047,-3780⟩) (.leaf ⟨4152,-2449,25,7107,-3871⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022302 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4079,-2156,260,6781,-3277⟩) (.leaf ⟨4089,-2200,236,6826,-3349⟩) (.leaf ⟨4075,-2144,238,6816,-3255⟩) (.leaf ⟨4086,-2188,213,6863,-3326⟩)) (.branch (.leaf ⟨4100,-2243,211,6874,-3424⟩) (.leaf ⟨4110,-2286,184,6924,-3501⟩) (.leaf ⟨4097,-2231,185,6911,-3399⟩) (.leaf ⟨4107,-2274,166,6963,-3475⟩)) (.branch (.leaf ⟨4071,-2133,215,6851,-3232⟩) (.leaf ⟨4082,-2176,185,6898,-3301⟩) (.leaf ⟨4068,-2122,183,6884,-3209⟩) (.leaf ⟨4078,-2166,132,6933,-3277⟩)) (.branch (.leaf ⟨4093,-2219,169,6948,-3373⟩) (.leaf ⟨4102,-2259,68,7001,-3448⟩) (.leaf ⟨4088,-2209,46,6985,-3347⟩) (.leaf ⟨4101,-2250,123,7039,-3421⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022303 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4121,-2330,163,6977,-3581⟩) (.leaf ⟨4130,-2364,95,7033,-3665⟩) (.leaf ⟨4117,-2311,84,7017,-3554⟩) (.leaf ⟨4126,-2346,-17,7075,-3636⟩)) (.branch (.leaf ⟨4139,-2397,7,7091,-3751⟩) (.leaf ⟨4152,-2458,89,7153,-3839⟩) (.leaf ⟨4139,-2403,92,7135,-3720⟩) (.leaf ⟨4150,-2446,68,7198,-3807⟩)) (.branch (.leaf ⟨4114,-2298,-48,7057,-3526⟩) (.leaf ⟨4126,-2348,96,7116,-3606⟩) (.leaf ⟨4112,-2293,99,7096,-3497⟩) (.leaf ⟨4123,-2336,74,7156,-3575⟩)) (.branch (.leaf ⟨4137,-2391,71,7178,-3689⟩) (.leaf ⟨4147,-2434,46,7242,-3774⟩) (.leaf ⟨4134,-2378,50,7219,-3657⟩) (.leaf ⟨4145,-2421,25,7286,-3741⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022310 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4172,-2551,149,7024,-4057⟩) (.leaf ⟨4181,-2583,104,7085,-4157⟩) (.leaf ⟨4169,-2528,105,7073,-4027⟩) (.leaf ⟨4178,-2557,46,7137,-4125⟩)) (.branch (.leaf ⟨4190,-2611,51,7150,-4257⟩) (.leaf ⟨4199,-2630,-24,7217,-4357⟩) (.leaf ⟨4188,-2578,-40,7203,-4223⟩) (.leaf ⟨4198,-2665,53,7271,-4319⟩)) (.branch (.leaf ⟨4165,-2503,38,7122,-3996⟩) (.leaf ⟨4176,-2525,-61,7187,-4091⟩) (.leaf ⟨4165,-2513,85,7171,-3963⟩) (.leaf ⟨4175,-2556,61,7237,-4057⟩)) (.branch (.leaf ⟨4187,-2610,57,7254,-4187⟩) (.leaf ⟨4196,-2652,32,7324,-4280⟩) (.leaf ⟨4185,-2598,36,7305,-4150⟩) (.leaf ⟨4195,-2640,12,7376,-4239⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022311 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4210,-2718,50,7287,-4453⟩) (.leaf ⟨4219,-2760,26,7358,-4543⟩) (.leaf ⟨4208,-2706,29,7342,-4411⟩) (.leaf ⟨4217,-2748,5,7413,-4494⟩)) (.branch (.leaf ⟨4228,-2801,2,7430,-4621⟩) (.leaf ⟨4238,-2841,-22,7499,-4684⟩) (.leaf ⟨4227,-2789,-19,7483,-4564⟩) (.leaf ⟨4238,-2830,-42,7549,-4614⟩)) (.branch (.leaf ⟨4206,-2694,8,7395,-4367⟩) (.leaf ⟨4217,-2736,-16,7466,-4442⟩) (.leaf ⟨4205,-2682,-13,7447,-4320⟩) (.leaf ⟨4216,-2724,-37,7516,-4387⟩)) (.branch (.leaf ⟨4227,-2777,-39,7534,-4502⟩) (.leaf ⟨4238,-2818,-63,7595,-4539⟩) (.leaf ⟨4227,-2766,-60,7580,-4435⟩) (.leaf ⟨4237,-2807,-83,7637,-4458⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022312 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4162,-2501,64,7218,-3930⟩) (.leaf ⟨4173,-2543,39,7285,-4022⟩) (.leaf ⟨4160,-2489,43,7264,-3896⟩) (.leaf ⟨4170,-2531,18,7333,-3985⟩)) (.branch (.leaf ⟨4183,-2586,15,7355,-4111⟩) (.leaf ⟨4193,-2628,-10,7426,-4196⟩) (.leaf ⟨4181,-2574,-6,7404,-4071⟩) (.leaf ⟨4193,-2616,-31,7474,-4150⟩)) (.branch (.leaf ⟨4158,-2476,22,7310,-3861⟩) (.leaf ⟨4169,-2519,-3,7380,-3948⟩) (.leaf ⟨4156,-2464,0,7355,-3825⟩) (.leaf ⟨4168,-2507,-24,7425,-3908⟩)) (.branch (.leaf ⟨4180,-2561,-28,7451,-4030⟩) (.leaf ⟨4192,-2604,-52,7520,-4102⟩) (.leaf ⟨4180,-2549,-49,7496,-3985⟩) (.leaf ⟨4192,-2592,-73,7564,-4050⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022313 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4205,-2670,-34,7496,-4269⟩) (.leaf ⟨4216,-2712,-57,7562,-4327⟩) (.leaf ⟨4204,-2658,-55,7543,-4216⟩) (.leaf ⟨4215,-2700,-78,7605,-4262⟩)) (.branch (.leaf ⟨4227,-2754,-81,7622,-4361⟩) (.leaf ⟨4237,-2796,-104,7671,-4368⟩) (.leaf ⟨4227,-2742,-102,7658,-4281⟩) (.leaf ⟨4238,-2784,-125,7698,-4270⟩)) (.branch (.leaf ⟨4204,-2646,-76,7586,-4158⟩) (.leaf ⟨4215,-2688,-100,7643,-4191⟩) (.leaf ⟨4204,-2634,-97,7625,-4094⟩) (.leaf ⟨4215,-2677,-121,7675,-4113⟩)) (.branch (.leaf ⟨4227,-2731,-123,7688,-4194⟩) (.leaf ⟨4238,-2773,-146,7716,-4166⟩) (.leaf ⟨4227,-2719,-144,7710,-4100⟩) (.leaf ⟨4238,-2762,-167,7725,-4053⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022320 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4063,-2116,117,6918,-3185⟩) (.leaf ⟨4073,-2162,18,6968,-3251⟩) (.leaf ⟨4059,-2118,-14,6950,-3160⟩) (.leaf ⟨4072,-2140,128,7001,-3225⟩)) (.branch (.leaf ⟨4087,-2195,126,7020,-3321⟩) (.leaf ⟨4098,-2238,102,7076,-3392⟩) (.leaf ⟨4084,-2183,105,7055,-3293⟩) (.leaf ⟨4095,-2226,80,7112,-3364⟩)) (.branch (.leaf ⟨4058,-2086,131,6982,-3135⟩) (.leaf ⟨4069,-2128,107,7034,-3199⟩) (.leaf ⟨4054,-2074,110,7013,-3109⟩) (.leaf ⟨4066,-2116,86,7066,-3172⟩)) (.branch (.leaf ⟨4081,-2171,83,7089,-3265⟩) (.leaf ⟨4092,-2213,59,7148,-3334⟩) (.leaf ⟨4078,-2159,62,7123,-3236⟩) (.leaf ⟨4089,-2201,38,7182,-3304⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022321 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4109,-2281,77,7134,-3467⟩) (.leaf ⟨4120,-2323,53,7196,-3544⟩) (.leaf ⟨4106,-2268,56,7172,-3437⟩) (.leaf ⟨4118,-2311,31,7235,-3512⟩)) (.branch (.leaf ⟨4131,-2366,28,7261,-3624⟩) (.leaf ⟨4143,-2409,4,7328,-3706⟩) (.leaf ⟨4129,-2354,7,7301,-3591⟩) (.leaf ⟨4141,-2396,-18,7370,-3671⟩)) (.branch (.leaf ⟨4104,-2256,35,7209,-3406⟩) (.leaf ⟨4115,-2299,10,7273,-3480⟩) (.leaf ⟨4101,-2244,13,7245,-3374⟩) (.leaf ⟨4113,-2286,-11,7310,-3446⟩)) (.branch (.leaf ⟨4128,-2341,-15,7340,-3556⟩) (.leaf ⟨4141,-2384,-39,7411,-3634⟩) (.leaf ⟨4127,-2329,-36,7379,-3521⟩) (.leaf ⟨4140,-2372,-61,7450,-3597⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022322 : BoxCovered ⟨⟨-3584,-3456⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4051,-2062,89,7043,-3083⟩) (.leaf ⟨4063,-2105,65,7098,-3144⟩) (.leaf ⟨4048,-2051,68,7073,-3056⟩) (.leaf ⟨4060,-2093,44,7129,-3115⟩)) (.branch (.leaf ⟨4075,-2147,41,7156,-3207⟩) (.leaf ⟨4086,-2189,17,7216,-3273⟩) (.leaf ⟨4072,-2135,20,7188,-3177⟩) (.leaf ⟨4084,-2177,-5,7250,-3242⟩)) (.branch (.leaf ⟨4044,-2039,47,7102,-3028⟩) (.leaf ⟨4057,-2081,23,7159,-3086⟩) (.leaf ⟨4041,-2027,26,7130,-3000⟩) (.leaf ⟨4054,-2069,2,7188,-3057⟩)) (.branch (.leaf ⟨4069,-2123,-1,7219,-3147⟩) (.leaf ⟨4083,-2165,-26,7282,-3210⟩) (.leaf ⟨4068,-2110,-22,7249,-3116⟩) (.leaf ⟨4082,-2152,-47,7314,-3177⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022323 : BoxCovered ⟨⟨-3456,-3328⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4099,-2232,-8,7280,-3342⟩) (.leaf ⟨4112,-2274,-32,7347,-3412⟩) (.leaf ⟨4098,-2219,-29,7315,-3309⟩) (.leaf ⟨4112,-2262,-54,7383,-3378⟩)) (.branch (.leaf ⟨4126,-2317,-57,7417,-3485⟩) (.leaf ⟨4139,-2359,-82,7489,-3558⟩) (.leaf ⟨4125,-2304,-79,7454,-3449⟩) (.leaf ⟨4139,-2347,-103,7526,-3518⟩)) (.branch (.leaf ⟨4097,-2207,-50,7348,-3275⟩) (.leaf ⟨4111,-2249,-75,7418,-3342⟩) (.leaf ⟨4096,-2195,-71,7381,-3241⟩) (.leaf ⟨4110,-2237,-96,7452,-3306⟩)) (.branch (.leaf ⟨4125,-2292,-100,7489,-3411⟩) (.leaf ⟨4138,-2335,-125,7561,-3476⟩) (.leaf ⟨4124,-2279,-121,7524,-3372⟩) (.leaf ⟨4138,-2322,-146,7593,-3431⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022330 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4155,-2452,-21,7398,-3788⟩) (.leaf ⟨4167,-2494,-46,7469,-3868⟩) (.leaf ⟨4154,-2439,-42,7441,-3750⟩) (.leaf ⟨4167,-2482,-67,7512,-3825⟩)) (.branch (.leaf ⟨4179,-2537,-70,7539,-3939⟩) (.leaf ⟨4192,-2580,-94,7604,-3993⟩) (.leaf ⟨4179,-2525,-92,7580,-3888⟩) (.leaf ⟨4191,-2568,-116,7640,-3932⟩)) (.branch (.leaf ⟨4153,-2427,-64,7482,-3711⟩) (.leaf ⟨4166,-2470,-88,7552,-3780⟩) (.leaf ⟨4153,-2415,-85,7522,-3669⟩) (.leaf ⟨4166,-2457,-110,7590,-3731⟩)) (.branch (.leaf ⟨4179,-2513,-113,7617,-3834⟩) (.leaf ⟨4191,-2556,-137,7670,-3865⟩) (.leaf ⟨4179,-2500,-134,7649,-3774⟩) (.leaf ⟨4191,-2543,-159,7693,-3790⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022331 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4204,-2622,-118,7659,-4025⟩) (.leaf ⟨4215,-2665,-142,7700,-4028⟩) (.leaf ⟨4203,-2610,-140,7687,-3949⟩) (.leaf ⟨4215,-2653,-163,7716,-3935⟩)) (.branch (.leaf ⟨4227,-2708,-165,7722,-3997⟩) (.leaf ⟨4238,-2750,-188,7724,-3934⟩) (.leaf ⟨4227,-2696,-187,7725,-3887⟩) (.leaf ⟨4239,-2739,-210,7711,-3807⟩)) (.branch (.leaf ⟨4204,-2599,-161,7706,-3865⟩) (.leaf ⟨4216,-2642,-185,7722,-3833⟩) (.leaf ⟨4204,-2587,-183,7716,-3773⟩) (.leaf ⟨4216,-2630,-206,7718,-3725⟩)) (.branch (.leaf ⟨4228,-2685,-208,7716,-3769⟩) (.leaf ⟨4240,-2728,-231,7687,-3676⟩) (.leaf ⟨4228,-2673,-230,7697,-3647⟩) (.leaf ⟨4240,-2716,-253,7654,-3544⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022332 : BoxCovered ⟨⟨-3328,-3200⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4152,-2402,-107,7559,-3625⟩) (.leaf ⟨4166,-2445,-131,7624,-3679⟩) (.leaf ⟨4152,-2390,-128,7594,-3579⟩) (.leaf ⟨4165,-2433,-153,7652,-3621⟩)) (.branch (.leaf ⟨4178,-2488,-156,7675,-3708⟩) (.leaf ⟨4191,-2531,-180,7707,-3707⟩) (.leaf ⟨4179,-2476,-177,7692,-3634⟩) (.leaf ⟨4191,-2519,-202,7710,-3616⟩)) (.branch (.leaf ⟨4152,-2377,-150,7625,-3528⟩) (.leaf ⟨4165,-2420,-174,7674,-3555⟩) (.leaf ⟨4152,-2365,-171,7649,-3470⟩) (.leaf ⟨4165,-2408,-196,7685,-3482⟩)) (.branch (.leaf ⟨4179,-2464,-199,7700,-3552⟩) (.leaf ⟨4192,-2507,-224,7701,-3515⟩) (.leaf ⟨4179,-2451,-221,7695,-3460⟩) (.leaf ⟨4192,-2495,-245,7680,-3409⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box022333 : BoxCovered ⟨⟨-3200,-3072⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4204,-2575,-204,7716,-3673⟩) (.leaf ⟨4216,-2618,-228,7703,-3610⟩) (.leaf ⟨4204,-2563,-226,7704,-3566⟩) (.leaf ⟨4217,-2606,-250,7675,-3490⟩)) (.branch (.leaf ⟨4229,-2661,-251,7667,-3521⟩) (.leaf ⟨4240,-2287,-2436,7613,-3413⟩) (.leaf ⟨4227,-2253,-2344,7631,-3398⟩) (.leaf ⟨4235,-2243,-2443,7571,-3293⟩)) (.branch (.leaf ⟨4205,-2551,-248,7679,-3452⟩) (.leaf ⟨4214,-2213,-2248,7642,-3372⟩) (.leaf ⟨4201,-2170,-2152,7648,-3339⟩) (.leaf ⟨4209,-2167,-2249,7602,-3257⟩)) (.branch (.leaf ⟨4223,-2211,-2351,7590,-3279⟩) (.leaf ⟨4231,-2204,-2453,7524,-3175⟩) (.leaf ⟨4218,-2161,-2348,7545,-3165⟩) (.leaf ⟨4226,-2153,-2449,7475,-3065⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023000 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4273,-3076,261,6466,-5501⟩) (.leaf ⟨4278,-3108,234,6523,-5650⟩) (.leaf ⟨4270,-3061,242,6545,-5471⟩) (.leaf ⟨4276,-3098,217,6605,-5616⟩)) (.branch (.leaf ⟨4284,-3146,209,6584,-5799⟩) (.leaf ⟨4290,-3180,185,6649,-5946⟩) (.leaf ⟨4282,-3134,192,6669,-5761⟩) (.leaf ⟨4288,-3168,167,6736,-5902⟩)) (.branch (.leaf ⟨4268,-3050,224,6624,-5439⟩) (.leaf ⟨4274,-3082,198,6686,-5580⟩) (.leaf ⟨4266,-3037,206,6701,-5406⟩) (.leaf ⟨4273,-3073,181,6765,-5542⟩)) (.branch (.leaf ⟨4280,-3114,172,6752,-5720⟩) (.leaf ⟨4286,-3143,145,6822,-5856⟩) (.leaf ⟨4279,-3109,157,6834,-5676⟩) (.leaf ⟨4285,-3145,133,6906,-5806⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023001 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4295,-3198,156,6719,-6090⟩) (.leaf ⟨4300,-3223,130,6792,-6227⟩) (.leaf ⟨4294,-3202,144,6808,-6039⟩) (.leaf ⟨4299,-3207,110,6883,-6168⟩)) (.branch (.leaf ⟨4306,-3280,115,6870,-6354⟩) (.leaf ⟨4311,-3258,74,6949,-6467⟩) (.leaf ⟨4304,-3226,82,6962,-6286⟩) (.leaf ⟨4309,-3239,52,7042,-6388⟩)) (.branch (.leaf ⟨4292,-3169,118,6895,-5985⟩) (.leaf ⟨4298,-3225,104,6972,-6105⟩) (.leaf ⟨4291,-3179,110,6981,-5927⟩) (.leaf ⟨4296,-3171,67,7058,-6037⟩)) (.branch (.leaf ⟨4303,-3206,60,7051,-6211⟩) (.leaf ⟨4308,-3216,28,7131,-6300⟩) (.leaf ⟨4302,-3184,34,7137,-6131⟩) (.leaf ⟨4307,-3191,0,7216,-6206⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023002 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4264,-3024,188,6777,-5370⟩) (.leaf ⟨4271,-3061,163,6844,-5502⟩) (.leaf ⟨4262,-3012,169,6852,-5332⟩) (.leaf ⟨4269,-3049,145,6921,-5459⟩)) (.branch (.leaf ⟨4277,-3097,139,6914,-5630⟩) (.leaf ⟨4283,-3112,105,6988,-5753⟩) (.leaf ⟨4275,-3069,112,6993,-5582⟩) (.leaf ⟨4282,-3121,97,7068,-5695⟩)) (.branch (.leaf ⟨4260,-2993,147,6926,-5293⟩) (.leaf ⟨4267,-3037,126,6997,-5414⟩) (.leaf ⟨4258,-2978,125,6999,-5251⟩) (.leaf ⟨4265,-3007,95,7071,-5366⟩)) (.branch (.leaf ⟨4274,-3074,102,7070,-5529⟩) (.leaf ⟨4280,-3071,55,7146,-5634⟩) (.leaf ⟨4272,-3030,62,7145,-5473⟩) (.leaf ⟨4278,-3046,24,7221,-5569⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023003 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4289,-3133,74,7064,-5865⟩) (.leaf ⟨4295,-3149,41,7142,-5964⟩) (.leaf ⟨4288,-3111,48,7145,-5797⟩) (.leaf ⟨4293,-3123,12,7223,-5885⟩)) (.branch (.leaf ⟨4300,-3158,6,7220,-6046⟩) (.leaf ⟨4306,-3161,-33,7297,-6105⟩) (.leaf ⟨4300,-3128,-28,7299,-5951⟩) (.leaf ⟨4306,-3127,-72,7373,-5994⟩)) (.branch (.leaf ⟨4286,-3086,18,7223,-5726⟩) (.leaf ⟨4293,-3093,-24,7299,-5798⟩) (.leaf ⟨4285,-3055,-19,7298,-5648⟩) (.leaf ⟨4292,-3058,-67,7372,-5706⟩)) (.branch (.leaf ⟨4299,-3094,-69,7374,-5850⟩) (.leaf ⟨4306,-3088,-119,7443,-5873⟩) (.leaf ⟨4299,-3054,-119,7442,-5739⟩) (.leaf ⟨4306,-3043,-176,7506,-5743⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023010 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4315,-3269,45,7031,-6565⟩) (.leaf ⟨4320,-3274,15,7112,-6639⟩) (.leaf ⟨4314,-3247,21,7123,-6470⟩) (.leaf ⟨4319,-3249,-12,7202,-6530⟩)) (.branch (.leaf ⟨4325,-3274,-17,7192,-6690⟩) (.leaf ⟨4330,-3268,-50,7268,-6716⟩) (.leaf ⟨4324,-3245,-46,7278,-6565⟩) (.leaf ⟨4330,-3236,-82,7349,-6572⟩)) (.branch (.leaf ⟨4313,-3221,-6,7210,-6369⟩) (.leaf ⟨4319,-3220,-42,7287,-6411⟩) (.leaf ⟨4313,-3192,-38,7293,-6257⟩) (.leaf ⟨4319,-3187,-78,7366,-6282⟩)) (.branch (.leaf ⟨4324,-3213,-80,7359,-6429⟩) (.leaf ⟨4329,-3200,-119,7424,-6421⟩) (.leaf ⟨4324,-3176,-119,7432,-6282⟩) (.leaf ⟨4329,-3160,-162,7491,-6257⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023011 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4334,-3258,-84,7338,-6720⟩) (.leaf ⟨4339,-3242,-118,7401,-6698⟩) (.leaf ⟨4334,-3222,-119,7414,-6560⟩) (.leaf ⟨4339,-3203,-157,7470,-6523⟩)) (.branch (.leaf ⟨4343,-3221,-153,7456,-6660⟩) (.leaf ⟨4347,-3195,-188,7503,-6607⟩) (.leaf ⟨4343,-3178,-194,7517,-6472⟩) (.leaf ⟨4348,-3149,-232,7554,-6404⟩)) (.branch (.leaf ⟨4334,-3182,-160,7481,-6390⟩) (.leaf ⟨4339,-3160,-201,7529,-6338⟩) (.leaf ⟨4334,-3138,-207,7539,-6210⟩) (.leaf ⟨4339,-3112,-252,7578,-6144⟩)) (.branch (.leaf ⟨4344,-3132,-242,7566,-6270⟩) (.leaf ⟨4348,-3099,-282,7595,-6196⟩) (.leaf ⟨4344,-3080,-297,7606,-6064⟩) (.leaf ⟨4348,-3043,-341,7624,-5980⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023012 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4313,-3158,-75,7370,-6137⟩) (.leaf ⟨4318,-3149,-119,7438,-6146⟩) (.leaf ⟨4312,-3120,-119,7442,-6010⟩) (.leaf ⟨4318,-3107,-168,7503,-5998⟩)) (.branch (.leaf ⟨4324,-3134,-165,7498,-6126⟩) (.leaf ⟨4329,-3114,-213,7548,-6084⟩) (.leaf ⟨4324,-3088,-220,7554,-5959⟩) (.leaf ⟨4330,-3064,-274,7595,-5896⟩)) (.branch (.leaf ⟨4312,-3076,-172,7506,-5870⟩) (.leaf ⟨4318,-3059,-228,7559,-5840⟩) (.leaf ⟨4312,-3027,-237,7562,-5721⟩) (.leaf ⟨4318,-3005,-301,7606,-5671⟩)) (.branch (.leaf ⟨4324,-3036,-286,7601,-5782⟩) (.leaf ⟨4330,-3007,-346,7631,-5702⟩) (.leaf ⟨4324,-2977,-367,7638,-5596⟩) (.leaf ⟨4330,-2944,-433,7656,-5500⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023013 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4335,-3089,-262,7587,-6016⟩) (.leaf ⟨4339,-3058,-312,7616,-5940⟩) (.leaf ⟨4335,-3034,-328,7624,-5817⟩) (.leaf ⟨4340,-3000,-382,7642,-5724⟩)) (.branch (.leaf ⟨4344,-3023,-361,7633,-5849⟩) (.leaf ⟨4348,-2983,-408,7641,-5756⟩) (.leaf ⟨4344,-2961,-435,7649,-5626⟩) (.leaf ⟨4349,-2917,-487,7644,-5520⟩)) (.branch (.leaf ⟨4335,-2974,-406,7650,-5609⟩) (.leaf ⟨4340,-2935,-465,7656,-5503⟩) (.leaf ⟨4335,-2907,-499,7663,-5393⟩) (.leaf ⟨4340,-2865,-563,7657,-5276⟩)) (.branch (.leaf ⟨4345,-2892,-523,7650,-5392⟩) (.leaf ⟨4349,-2845,-577,7636,-5283⟩) (.leaf ⟨4345,-2818,-625,7640,-5156⟩) (.leaf ⟨4349,-2767,-682,7615,-5042⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023020 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4257,-2975,112,7070,-5207⟩) (.leaf ⟨4264,-3013,89,7143,-5315⟩) (.leaf ⟨4255,-2963,93,7140,-5160⟩) (.leaf ⟨4262,-2960,35,7214,-5261⟩)) (.branch (.leaf ⟨4270,-3004,30,7218,-5414⟩) (.leaf ⟨4277,-3015,-15,7294,-5498⟩) (.leaf ⟨4268,-2973,-11,7289,-5350⟩) (.leaf ⟨4276,-2979,-63,7363,-5422⟩)) (.branch (.leaf ⟨4253,-2915,40,7208,-5110⟩) (.leaf ⟨4260,-2929,-8,7282,-5203⟩) (.leaf ⟨4250,-2883,-5,7274,-5058⟩) (.leaf ⟨4259,-2891,-65,7348,-5140⟩)) (.branch (.leaf ⟨4268,-2936,-63,7357,-5280⟩) (.leaf ⟨4276,-2935,-128,7429,-5338⟩) (.leaf ⟨4268,-3017,9,7421,-5204⟩) (.leaf ⟨4276,-3055,-13,7490,-5247⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023021 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4284,-3020,-65,7369,-5564⟩) (.leaf ⟨4292,-3017,-121,7440,-5604⟩) (.leaf ⟨4284,-2977,-123,7435,-5471⟩) (.leaf ⟨4292,-3150,-18,7502,-5494⟩)) (.branch (.leaf ⟨4299,-3007,-182,7505,-5619⟩) (.leaf ⟨4306,-2992,-249,7562,-5604⟩) (.leaf ⟨4299,-2954,-263,7561,-5489⟩) (.leaf ⟨4306,-2934,-341,7609,-5454⟩)) (.branch (.leaf ⟨4284,-2928,-201,7497,-5371⟩) (.leaf ⟨4292,-3140,-36,7557,-5375⟩) (.leaf ⟨4284,-3092,-34,7552,-5262⟩) (.leaf ⟨4292,-2852,-404,7605,-5247⟩)) (.branch (.leaf ⟨4299,-2894,-368,7608,-5350⟩) (.leaf ⟨4306,-2869,-459,7647,-5295⟩) (.leaf ⟨4300,-2827,-506,7646,-5199⟩) (.leaf ⟨4307,-2798,-609,7673,-5122⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023022 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4250,-2844,-69,7338,-5000⟩) (.leaf ⟨4259,-2967,12,7411,-5071⟩) (.leaf ⟨4250,-2916,15,7400,-4939⟩) (.leaf ⟨4258,-2956,-7,7470,-4998⟩)) (.branch (.leaf ⟨4267,-3006,-10,7481,-5123⟩) (.leaf ⟨4276,-3044,-32,7545,-5148⟩) (.leaf ⟨4267,-2995,-30,7536,-5034⟩) (.leaf ⟨4276,-3033,-51,7594,-5041⟩)) (.branch (.leaf ⟨4249,-2905,-4,7458,-4873⟩) (.leaf ⟨4258,-2944,-27,7525,-4918⟩) (.leaf ⟨4248,-2893,-24,7513,-4802⟩) (.leaf ⟨4258,-2933,-47,7576,-4832⟩)) (.branch (.leaf ⟨4267,-2984,-49,7586,-4938⟩) (.leaf ⟨4276,-3023,-71,7636,-4926⟩) (.leaf ⟨4267,-2973,-69,7629,-4833⟩) (.leaf ⟨4276,-3012,-90,7670,-4802⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023023 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4284,-3082,-53,7601,-5145⟩) (.leaf ⟨4293,-3120,-73,7644,-5106⟩) (.leaf ⟨4285,-3072,-72,7641,-5016⟩) (.leaf ⟨4293,-3110,-92,7674,-4959⟩)) (.branch (.leaf ⟨4301,-3157,-93,7674,-5037⟩) (.leaf ⟨4308,-2722,-796,7688,-4940⟩) (.leaf ⟨4301,-3147,-111,7691,-4869⟩) (.leaf ⟨4309,-3185,-130,7690,-4750⟩)) (.branch (.leaf ⟨4285,-3061,-91,7673,-4880⟩) (.leaf ⟨4294,-3100,-111,7693,-4799⟩) (.leaf ⟨4285,-3051,-111,7695,-4735⟩) (.leaf ⟨4294,-3090,-130,7701,-4634⟩)) (.branch (.leaf ⟨4302,-3138,-130,7696,-4690⟩) (.leaf ⟨4310,-3176,-149,7680,-4554⟩) (.leaf ⟨4303,-3129,-149,7688,-4503⟩) (.leaf ⟨4311,-3167,-168,7657,-4352⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023030 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4312,-2971,-319,7609,-5562⟩) (.leaf ⟨4319,-2944,-391,7642,-5489⟩) (.leaf ⟨4313,-2908,-421,7645,-5389⟩) (.leaf ⟨4319,-2877,-504,7667,-5301⟩)) (.branch (.leaf ⟨4325,-2912,-465,7662,-5396⟩) (.leaf ⟨4330,-2875,-539,7669,-5289⟩) (.leaf ⟨4325,-2841,-586,7675,-5191⟩) (.leaf ⟨4331,-2800,-666,7668,-5066⟩)) (.branch (.leaf ⟨4313,-2838,-551,7671,-5210⟩) (.leaf ⟨4320,-2803,-643,7679,-5100⟩) (.leaf ⟨4314,-2763,-712,7684,-5018⟩) (.leaf ⟨4320,-2725,-812,7680,-4896⟩)) (.branch (.leaf ⟨4326,-2763,-732,7674,-4975⟩) (.leaf ⟨4331,-2719,-818,7656,-4842⟩) (.leaf ⟨4326,-2682,-906,7661,-4758⟩) (.leaf ⟨4332,-2634,-995,7628,-4611⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023031 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4336,-2834,-610,7662,-5165⟩) (.leaf ⟨4341,-2788,-679,7644,-5039⟩) (.leaf ⟨4336,-2755,-743,7650,-4936⟩) (.leaf ⟨4341,-2706,-815,7620,-4802⟩)) (.branch (.leaf ⟨4345,-2738,-744,7617,-4917⟩) (.leaf ⟨4350,-2683,-803,7578,-4793⟩) (.leaf ⟨4346,-2652,-881,7578,-4670⟩) (.leaf ⟨4350,-2595,-941,7531,-4548⟩)) (.branch (.leaf ⟨4337,-2671,-898,7623,-4699⟩) (.leaf ⟨4342,-2618,-971,7580,-4559⟩) (.leaf ⟨4337,-2583,-1075,7584,-4465⟩) (.leaf ⟨4342,-2528,-1148,7530,-4321⟩)) (.branch (.leaf ⟨4346,-2562,-1038,7529,-4428⟩) (.leaf ⟨4351,-2501,-1097,7468,-4298⟩) (.leaf ⟨4347,-2468,-1212,7466,-4182⟩) (.leaf ⟨4351,-2405,-1268,7397,-4057⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023032 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4315,-2685,-907,7685,-4818⟩) (.leaf ⟨4321,-2643,-1011,7667,-4681⟩) (.leaf ⟨4316,-2606,-1132,7673,-4613⟩) (.leaf ⟨4322,-2561,-1236,7641,-4463⟩)) (.branch (.leaf ⟨4327,-2597,-1108,7634,-4532⟩) (.leaf ⟨4333,-2547,-1195,7588,-4377⟩) (.leaf ⟨4328,-2513,-1331,7594,-4305⟩) (.leaf ⟨4333,-2460,-1415,7537,-4150⟩)) (.branch (.leaf ⟨4317,-2528,-1379,7648,-4402⟩) (.leaf ⟨4323,-2481,-1479,7602,-4243⟩) (.leaf ⟨4318,-2456,-1636,7610,-4190⟩) (.leaf ⟨4324,-2406,-1728,7551,-4025⟩)) (.branch (.leaf ⟨4329,-2430,-1568,7542,-4080⟩) (.leaf ⟨4334,-2374,-1646,7473,-3921⟩) (.leaf ⟨4329,-2352,-1809,7481,-3862⟩) (.leaf ⟨4334,-2293,-1878,7401,-3702⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023033 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4338,-2493,-1274,7531,-4227⟩) (.leaf ⟨4343,-2435,-1343,7465,-4080⟩) (.leaf ⟨4338,-2403,-1488,7469,-3996⟩) (.leaf ⟨4343,-2342,-1552,7392,-3849⟩)) (.branch (.leaf ⟨4347,-2373,-1403,7393,-3945⟩) (.leaf ⟨4351,-2307,-1453,7314,-3820⟩) (.leaf ⟨4347,-2277,-1605,7311,-3714⟩) (.leaf ⟨4352,-2208,-1648,7220,-3586⟩)) (.branch (.leaf ⟨4339,-2315,-1712,7394,-3766⟩) (.leaf ⟨4343,-2251,-1767,7310,-3624⟩) (.leaf ⟨4339,-2230,-1936,7313,-3549⟩) (.leaf ⟨4344,-2163,-1983,7217,-3404⟩)) (.branch (.leaf ⟨4348,-2183,-1813,7217,-3487⟩) (.leaf ⟨4352,-2111,-1848,7120,-3366⟩) (.leaf ⟨4348,-2092,-2021,7118,-3275⟩) (.leaf ⟨4352,-2017,-2048,7013,-3157⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023100 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4351,-3165,-222,7540,-6544⟩) (.leaf ⟨4355,-3130,-255,7569,-6476⟩) (.leaf ⟨4352,-3115,-268,7582,-6332⟩) (.leaf ⟨4355,-3077,-304,7603,-6262⟩)) (.branch (.leaf ⟨4358,-3091,-286,7591,-6412⟩) (.leaf ⟨4362,-3047,-315,7604,-6346⟩) (.leaf ⟨4359,-3034,-337,7614,-6188⟩) (.leaf ⟨4362,-2987,-368,7619,-6124⟩)) (.branch (.leaf ⟨4352,-3061,-322,7613,-6116⟩) (.leaf ⟨4356,-3019,-360,7623,-6035⟩) (.leaf ⟨4352,-3002,-383,7633,-5892⟩) (.leaf ⟨4356,-2957,-424,7632,-5806⟩)) (.branch (.leaf ⟨4359,-2973,-395,7626,-5962⟩) (.leaf ⟨4362,-2922,-428,7623,-5895⟩) (.leaf ⟨4359,-2907,-461,7626,-5729⟩) (.leaf ⟨4363,-2853,-495,7611,-5654⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023101 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4365,-2999,-342,7611,-6291⟩) (.leaf ⟨4367,-2947,-365,7616,-6249⟩) (.leaf ⟨4365,-2936,-396,7619,-6067⟩) (.leaf ⟨4368,-2880,-420,7613,-6020⟩)) (.branch (.leaf ⟨4370,-2892,-385,7614,-6213⟩) (.leaf ⟨4372,-2832,-401,7610,-6194⟩) (.leaf ⟨4370,-2821,-441,7604,-5989⟩) (.leaf ⟨4373,-2758,-457,7591,-5966⟩)) (.branch (.leaf ⟨4365,-2868,-457,7613,-5836⟩) (.leaf ⟨4368,-2809,-482,7599,-5789⟩) (.leaf ⟨4366,-2794,-526,7593,-5595⟩) (.leaf ⟨4369,-2732,-551,7569,-5548⟩)) (.branch (.leaf ⟨4371,-2746,-503,7580,-5754⟩) (.leaf ⟨4373,-2679,-519,7561,-5737⟩) (.leaf ⟨4371,-2666,-572,7545,-5519⟩) (.leaf ⟨4374,-2596,-587,7515,-5498⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023102 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4352,-2938,-454,7640,-5662⟩) (.leaf ⟨4356,-2889,-497,7629,-5570⟩) (.leaf ⟨4353,-2868,-535,7632,-5420⟩) (.leaf ⟨4357,-2815,-580,7611,-5324⟩)) (.branch (.leaf ⟨4360,-2835,-536,7611,-5485⟩) (.leaf ⟨4363,-2778,-572,7589,-5414⟩) (.leaf ⟨4360,-2758,-621,7585,-5242⟩) (.leaf ⟨4364,-2697,-657,7551,-5164⟩)) (.branch (.leaf ⟨4353,-2793,-628,7613,-5178⟩) (.leaf ⟨4357,-2736,-675,7581,-5079⟩) (.leaf ⟨4354,-2711,-736,7578,-4928⟩) (.leaf ⟨4357,-2652,-783,7539,-4832⟩)) (.branch (.leaf ⟨4361,-2676,-717,7543,-4990⟩) (.leaf ⟨4364,-2612,-753,7502,-4917⟩) (.leaf ⟨4361,-2588,-825,7491,-4741⟩) (.leaf ⟨4364,-2521,-861,7440,-4668⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023103 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4366,-2716,-602,7561,-5354⟩) (.leaf ⟨4369,-2650,-628,7529,-5307⟩) (.leaf ⟨4367,-2632,-688,7514,-5104⟩) (.leaf ⟨4369,-2563,-713,7476,-5063⟩)) (.branch (.leaf ⟨4372,-2581,-648,7494,-5274⟩) (.leaf ⟨4374,-2507,-662,7458,-5261⟩) (.leaf ⟨4372,-2491,-732,7432,-5031⟩) (.leaf ⟨4374,-2414,-745,7389,-5020⟩)) (.branch (.leaf ⟨4367,-2544,-784,7456,-4857⟩) (.leaf ⟨4370,-2471,-808,7406,-4812⟩) (.leaf ⟨4367,-2450,-890,7385,-4609⟩) (.leaf ⟨4370,-2375,-911,7327,-4565⟩)) (.branch (.leaf ⟨4372,-2396,-825,7357,-4786⟩) (.leaf ⟨4375,-2316,-835,7303,-4771⟩) (.leaf ⟨4373,-2296,-926,7266,-4536⟩) (.leaf ⟨4375,-2214,-933,7207,-4528⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023110 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4374,-2769,-413,7604,-6187⟩) (.leaf ⟨4376,-2702,-420,7596,-6194⟩) (.leaf ⟨4375,-2691,-468,7577,-5961⟩) (.leaf ⟨4377,-2621,-475,7562,-5971⟩)) (.branch (.leaf ⟨4378,-2632,-422,7588,-6215⟩) (.leaf ⟨4379,-2559,-419,7582,-6255⟩) (.leaf ⟨4378,-2548,-475,7549,-6000⟩) (.leaf ⟨4380,-2471,-471,7533,-6038⟩)) (.branch (.leaf ⟨4375,-2609,-530,7540,-5735⟩) (.leaf ⟨4377,-2536,-535,7517,-5747⟩) (.leaf ⟨4376,-2522,-597,7486,-5498⟩) (.leaf ⟨4378,-2445,-600,7456,-5512⟩)) (.branch (.leaf ⟨4379,-2459,-534,7494,-5773⟩) (.leaf ⟨4380,-2378,-527,7474,-5820⟩) (.leaf ⟨4379,-2365,-598,7429,-5547⟩) (.leaf ⟨4381,-2281,-589,7398,-5591⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023111 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1536,1600⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,-2484,-410,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,-2392,-460,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023112 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4376,-2430,-670,7422,-5262⟩) (.leaf ⟨4378,-2350,-672,7384,-5279⟩) (.leaf ⟨4376,-2334,-751,7344,-5024⟩) (.leaf ⟨4378,-2251,-750,7299,-5043⟩)) (.branch (.leaf ⟨4380,-2266,-667,7346,-5312⟩) (.leaf ⟨4381,-2179,-655,7312,-5364⟩) (.leaf ⟨4380,-2164,-742,7254,-5078⟩) (.leaf ⟨4381,-2074,-726,7213,-5134⟩)) (.branch (.leaf ⟨4377,-2233,-838,7251,-4778⟩) (.leaf ⟨4379,-2147,-834,7198,-4800⟩) (.leaf ⟨4377,-2128,-933,7147,-4536⟩) (.leaf ⟨4379,-2038,-924,7087,-4561⟩)) (.branch (.leaf ⟨4380,-2057,-822,7149,-4843⟩) (.leaf ⟨4381,0,0,7101,-4902⟩) (.leaf ⟨4381,-1946,-908,7027,-4602⟩) (.leaf ⟨4381,0,0,6976,-4670⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023113 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1600,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023120 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4354,-2625,-857,7533,-4681⟩) (.leaf ⟨4358,-2562,-905,7481,-4578⟩) (.leaf ⟨4354,-2533,-995,7475,-4434⟩) (.leaf ⟨4358,-2468,-1041,7413,-4330⟩)) (.branch (.leaf ⟨4361,-2496,-946,7426,-4492⟩) (.leaf ⟨4365,-2425,-979,7363,-4414⟩) (.leaf ⟨4362,-2398,-1079,7345,-4239⟩) (.leaf ⟨4365,-2325,-1110,7276,-4168⟩)) (.branch (.leaf ⟨4355,-2437,-1147,7402,-4183⟩) (.leaf ⟨4358,-2369,-1190,7333,-4085⟩) (.leaf ⟨4355,-2338,-1315,7321,-3942⟩) (.leaf ⟨4359,-2267,-1352,7240,-3840⟩)) (.branch (.leaf ⟨4362,-2297,-1225,7257,-3995⟩) (.leaf ⟨4365,-2221,-1251,7179,-3925⟩) (.leaf ⟨4362,-2193,-1382,7158,-3757⟩) (.leaf ⟨4365,-2114,-1402,7072,-3688⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023121 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4368,-2351,-1006,7299,-4356⟩) (.leaf ⟨4370,-2273,-1024,7235,-4318⟩) (.leaf ⟨4368,-2248,-1132,7204,-4111⟩) (.leaf ⟨4371,-2168,-1147,7129,-4069⟩)) (.branch (.leaf ⟨4373,-2192,-1035,7167,-4291⟩) (.leaf ⟨4375,-2107,-1039,7100,-4286⟩) (.leaf ⟨4373,-2084,-1153,7056,-4049⟩) (.leaf ⟨4375,-1996,-1152,6981,-4045⟩)) (.branch (.leaf ⟨4368,-2142,-1269,7098,-3869⟩) (.leaf ⟨4371,-2059,-1278,7015,-3830⟩) (.leaf ⟨4368,-2033,-1414,6983,-3634⟩) (.leaf ⟨4371,-1947,-1417,6892,-3596⟩)) (.branch (.leaf ⟨4373,-1972,-1279,6934,-3811⟩) (.leaf ⟨4375,-1882,-1271,6852,-3809⟩) (.leaf ⟨4373,-1858,-1411,6803,-3579⟩) (.leaf ⟨4375,-1765,-1397,6714,-3579⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023122 : BoxCovered ⟨⟨-2560,-2432⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4355,-2237,-1494,7230,-3707⟩) (.leaf ⟨4359,-2164,-1525,7140,-3607⟩) (.leaf ⟨4355,-2136,-1681,7129,-3480⟩) (.leaf ⟨4359,-2060,-1705,7031,-3381⟩)) (.branch (.leaf ⟨4362,-2087,-1548,7049,-3525⟩) (.leaf ⟨4365,-2006,-1561,6955,-3458⟩) (.leaf ⟨4362,-1980,-1720,6933,-3302⟩) (.leaf ⟨4365,-1896,-1726,6831,-3237⟩)) (.branch (.leaf ⟨4355,-2036,-1873,7021,-3262⟩) (.leaf ⟨4359,-1956,-1890,6916,-3166⟩) (.leaf ⟨4355,-1937,-2065,6907,-3055⟩) (.leaf ⟨4359,-1854,-2074,6794,-2963⟩)) (.branch (.leaf ⟨4362,-1873,-1897,6810,-3089⟩) (.leaf ⟨4365,-1786,-1895,6701,-3026⟩) (.leaf ⟨4362,-1768,-2073,6681,-2888⟩) (.leaf ⟨4365,-1678,-2064,6565,-2827⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023123 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4368,-1921,-1566,6859,-3406⟩) (.leaf ⟨4371,-1833,-1562,6760,-3370⟩) (.leaf ⟨4368,-1809,-1724,6727,-3187⟩) (.leaf ⟨4371,-1718,-1712,6621,-3152⟩)) (.branch (.leaf ⟨4373,-1741,-1549,6664,-3355⟩) (.leaf ⟨4375,-1646,-1528,6567,-3356⟩) (.leaf ⟨4373,-1624,-1692,6517,-3139⟩) (.leaf ⟨4375,-1526,-1663,6413,-3142⟩)) (.branch (.leaf ⟨4368,-1696,-1884,6589,-2978⟩) (.leaf ⟨4370,-1602,-1865,6480,-2950⟩) (.leaf ⟨4368,-1584,-2045,6446,-2781⟩) (.leaf ⟨4370,-1487,-2018,6329,-2755⟩)) (.branch (.leaf ⟨4373,-1505,-1836,6365,-2933⟩) (.leaf ⟨4375,-1404,-1800,6253,-2937⟩) (.leaf ⟨4372,-1387,-1982,6211,-2743⟩) (.leaf ⟨4374,-1283,-1937,6092,-2748⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023130 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4377,-2018,-1034,7032,-4296⟩) (.leaf ⟨4379,-1926,-1021,6965,-4323⟩) (.leaf ⟨4377,-1905,-1142,6906,-4058⟩) (.leaf ⟨4379,-1810,-1123,6831,-4088⟩)) (.branch (.leaf ⟨4381,-1831,-1000,6897,-4367⟩) (.leaf ⟨4381,0,0,6839,-4437⟩) (.leaf ⟨4381,-1712,-1097,6756,-4134⟩) (.leaf ⟨4381,0,0,6691,-4207⟩)) (.branch (.leaf ⟨4377,-1788,-1255,6770,-3824⟩) (.leaf ⟨4379,-1691,-1231,6687,-3856⟩) (.leaf ⟨4377,-1669,-1375,6624,-3596⟩) (.leaf ⟨4379,-1570,-1343,6534,-3629⟩)) (.branch (.leaf ⟨4381,-1591,-1198,6605,-3904⟩) (.leaf ⟨4381,0,0,6533,-3980⟩) (.leaf ⟨4381,-1467,-1303,6445,-3680⟩) (.leaf ⟨4381,0,0,6365,-3757⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023131 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1664,1728⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,6782,-4524⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,6627,-4296⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,6462,-4072⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,6287,-3851⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023132 : BoxCovered ⟨⟨-2304,-2176⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4377,-1548,-1498,6469,-3374⟩) (.leaf ⟨4379,-1446,-1460,6372,-3409⟩) (.leaf ⟨4377,-1425,-1625,6308,-3161⟩) (.leaf ⟨4379,-1320,-1579,6204,-3198⟩)) (.branch (.leaf ⟨4381,-1340,-1412,6276,-3462⟩) (.leaf ⟨4381,0,0,6189,-3541⟩) (.leaf ⟨4380,-1212,-1524,6104,-3256⟩) (.leaf ⟨4381,-1101,-1460,6006,-3331⟩)) (.branch (.leaf ⟨4377,-1300,-1754,6141,-2958⟩) (.leaf ⟨4378,-1193,-1700,6034,-3000⟩) (.leaf ⟨4376,-1176,-1884,5973,-2770⟩) (.leaf ⟨4378,-1066,-1821,5854,-2808⟩)) (.branch (.leaf ⟨4380,-1083,-1637,5922,-3054⟩) (.leaf ⟨4381,-969,-1565,5817,-3131⟩) (.leaf ⟨4379,-953,-1750,5740,-2867⟩) (.leaf ⟨4380,-836,-1670,5627,-2945⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023133 : BoxCovered ⟨⟨-2176,-2048⟩,⟨1728,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,6104,-3637⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,5914,-3429⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,5717,-3229⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,-717,-1581,5516,-3039⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023200 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4248,-2882,-45,7564,-4724⟩) (.leaf ⟨4258,-2922,-67,7620,-4738⟩) (.leaf ⟨4248,-2871,-65,7609,-4640⟩) (.leaf ⟨4258,-2911,-87,7658,-4636⟩)) (.branch (.leaf ⟨4267,-2962,-89,7665,-4720⟩) (.leaf ⟨4277,-3002,-110,7694,-4666⟩) (.leaf ⟨4267,-2951,-109,7693,-4599⟩) (.leaf ⟨4277,-2992,-130,7709,-4524⟩)) (.branch (.leaf ⟨4248,-2859,-85,7648,-4548⟩) (.leaf ⟨4258,-2900,-107,7687,-4525⟩) (.leaf ⟨4248,-2848,-106,7680,-4449⟩) (.leaf ⟨4258,-2889,-128,7709,-4407⟩)) (.branch (.leaf ⟨4268,-2941,-129,7710,-4467⟩) (.leaf ⟨4277,-2981,-150,7712,-4375⟩) (.leaf ⟨4268,-2930,-149,7717,-4329⟩) (.leaf ⟨4278,-2971,-170,7703,-4216⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023201 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4286,-3041,-130,7705,-4579⟩) (.leaf ⟨4295,-3080,-150,7697,-4458⟩) (.leaf ⟨4286,-3031,-150,7706,-4417⟩) (.leaf ⟨4295,-3071,-169,7681,-4280⟩)) (.branch (.leaf ⟨4303,-3119,-169,7669,-4315⟩) (.leaf ⟨4312,-3158,-187,7622,-4149⟩) (.leaf ⟨4304,-3110,-188,7637,-4121⟩) (.leaf ⟨4313,-3149,-206,7574,-3946⟩)) (.branch (.leaf ⟨4287,-3021,-170,7692,-4247⟩) (.leaf ⟨4296,-3061,-189,7652,-4096⟩) (.leaf ⟨4288,-3012,-190,7667,-4072⟩) (.leaf ⟨4297,-3052,-209,7612,-3909⟩)) (.branch (.leaf ⟨4305,-3101,-208,7593,-3926⟩) (.leaf ⟨4314,-3141,-226,7517,-3746⟩) (.leaf ⟨4306,-3092,-228,7538,-3733⟩) (.leaf ⟨4314,-2283,-2449,7452,-3554⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023202 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4248,-2837,-126,7705,-4342⟩) (.leaf ⟨4259,-2879,-148,7719,-4279⟩) (.leaf ⟨4248,-2826,-147,7720,-4226⟩) (.leaf ⟨4259,-2868,-169,7720,-4145⟩)) (.branch (.leaf ⟨4269,-2920,-170,7712,-4182⟩) (.leaf ⟨4279,-2961,-190,7683,-4052⟩) (.leaf ⟨4269,-2909,-190,7698,-4031⟩) (.leaf ⟨4280,-2951,-211,7650,-3885⟩)) (.branch (.leaf ⟨4249,-2815,-168,7724,-4102⟩) (.leaf ⟨4259,-2857,-190,7710,-4005⟩) (.leaf ⟨4249,-2804,-189,7718,-3972⟩) (.leaf ⟨4260,-2846,-211,7687,-3859⟩)) (.branch (.leaf ⟨4270,-2899,-211,7670,-3874⟩) (.leaf ⟨4280,-2941,-232,7609,-3720⟩) (.leaf ⟨4271,-2888,-232,7632,-3716⟩) (.leaf ⟨4281,-2931,-253,7556,-3554⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023203 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4289,-3002,-210,7631,-3896⟩) (.leaf ⟨4298,-3043,-229,7560,-3725⟩) (.leaf ⟨4290,-2992,-231,7583,-3719⟩) (.leaf ⟨4299,-3033,-250,7500,-3544⟩)) (.branch (.leaf ⟨4308,-3083,-248,7472,-3542⟩) (.leaf ⟨4313,-2243,-2606,7382,-3374⟩) (.leaf ⟨4306,-2262,-2665,7407,-3371⟩) (.leaf ⟨4312,-2204,-2734,7306,-3203⟩)) (.branch (.leaf ⟨4291,-2982,-252,7526,-3545⟩) (.leaf ⟨4299,-2282,-2695,7433,-3372⟩) (.leaf ⟨4291,-2300,-2700,7463,-3380⟩) (.leaf ⟨4297,-2251,-2778,7365,-3214⟩)) (.branch (.leaf ⟨4305,-2228,-2769,7333,-3205⟩) (.leaf ⟨4310,-2167,-2836,7228,-3045⟩) (.leaf ⟨4302,-2194,-2850,7260,-3054⟩) (.leaf ⟨4308,-2130,-2917,7146,-2898⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023210 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4319,-2389,-1888,7561,-3979⟩) (.leaf ⟨4325,-2336,-1972,7489,-3810⟩) (.leaf ⟨4320,-2328,-2125,7501,-3772⟩) (.leaf ⟨4325,-2273,-2199,7420,-3605⟩)) (.branch (.leaf ⟨4330,-2279,-2043,7408,-3646⟩) (.leaf ⟨4335,-2217,-2104,7318,-3487⟩) (.leaf ⟨4330,-2212,-2262,7329,-3442⟩) (.leaf ⟨4335,-2146,-2314,7230,-3286⟩)) (.branch (.leaf ⟨4320,-2275,-2336,7434,-3574⟩) (.leaf ⟨4325,-2216,-2402,7343,-3408⟩) (.leaf ⟨4319,-2226,-2518,7361,-3387⟩) (.leaf ⟨4324,-2164,-2578,7262,-3225⟩)) (.branch (.leaf ⟨4330,-2151,-2458,7243,-3248⟩) (.leaf ⟨4334,-2081,-2505,7140,-3101⟩) (.leaf ⟨4329,-2095,-2629,7155,-3070⟩) (.leaf ⟨4334,-2021,-2672,7042,-2924⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023211 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4339,-2150,-2153,7223,-3341⟩) (.leaf ⟨4344,-2080,-2193,7119,-3200⟩) (.leaf ⟨4339,-2076,-2357,7128,-3143⟩) (.leaf ⟨4343,-2001,-2390,7019,-3011⟩)) (.branch (.leaf ⟨4348,-2005,-2222,7012,-3074⟩) (.leaf ⟨4351,-1925,-2242,6904,-2963⟩) (.leaf ⟨4347,-1922,-2413,6905,-2889⟩) (.leaf ⟨4351,-1838,-2427,6787,-2778⟩)) (.branch (.leaf ⟨4339,-2007,-2542,7027,-2959⟩) (.leaf ⟨4343,-1928,-2569,6912,-2831⟩) (.leaf ⟨4338,-1943,-2705,6926,-2791⟩) (.leaf ⟨4342,-1859,-2730,6804,-2668⟩)) (.branch (.leaf ⟨4347,-1844,-2588,6792,-2713⟩) (.leaf ⟨4350,-1756,-2597,6670,-2611⟩) (.branch (.leaf ⟨4319,-1811,-2705,6813,-2707⟩) (.leaf ⟨4322,-1766,-2711,6747,-2649⟩) (.leaf ⟨4318,-1775,-2779,6757,-2629⟩) (.leaf ⟨4321,-1729,-2785,6691,-2572⟩)) (.branch (.leaf ⟨4324,-1720,-2714,6684,-2597⟩) (.leaf ⟨4327,-1673,-2716,6616,-2545⟩) (.leaf ⟨4323,-1682,-2788,6626,-2521⟩) (.leaf ⟨4326,-1634,-2789,6557,-2470⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023212 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4318,-2182,-2671,7283,-3210⟩) (.leaf ⟨4323,-2116,-2727,7176,-3052⟩) (.leaf ⟨4317,-2140,-2795,7199,-3044⟩) (.leaf ⟨4322,-2070,-2850,7086,-2892⟩)) (.branch (.leaf ⟨4328,-2043,-2775,7063,-2903⟩) (.leaf ⟨4332,-1965,-2815,6946,-2766⟩) (.leaf ⟨4327,-1994,-2897,6967,-2749⟩) (.branch (.leaf ⟨4298,-1946,-2899,6984,-2779⟩) (.leaf ⟨4301,-1904,-2917,6921,-2712⟩) (.leaf ⟨4297,-1920,-2955,6935,-2705⟩) (.leaf ⟨4300,-1877,-2972,6870,-2639⟩))) (.branch (.leaf ⟨4315,-2100,-2896,7115,-2892⟩) (.leaf ⟨4320,-2026,-2951,6997,-2747⟩) (.leaf ⟨4313,-2060,-2978,7029,-2752⟩) (.branch (.leaf ⟨4280,-2013,-3000,7048,-2774⟩) (.leaf ⟨4284,-1973,-3026,6983,-2701⟩) (.leaf ⟨4279,-1992,-3037,7002,-2705⟩) (.leaf ⟨4282,-1951,-3063,6938,-2636⟩))) (.branch (.branch (.leaf ⟨4290,-1978,-2963,7012,-2770⟩) (.leaf ⟨4293,-1937,-2985,6949,-2701⟩) (.leaf ⟨4288,-1955,-3009,6967,-2701⟩) (.leaf ⟨4291,-1913,-3031,6903,-2634⟩)) (.branch (.leaf ⟨4296,-1895,-3005,6885,-2634⟩) (.leaf ⟨4299,-1851,-3023,6819,-2569⟩) (.leaf ⟨4294,-1870,-3051,6838,-2569⟩) (.leaf ⟨4297,-1825,-3069,6771,-2506⟩)) (.branch (.leaf ⟨4287,-1932,-3050,6919,-2633⟩) (.leaf ⟨4290,-1889,-3072,6854,-2567⟩) (.leaf ⟨4285,-1909,-3087,6873,-2570⟩) (.leaf ⟨4288,-1866,-3110,6807,-2506⟩)) (.branch (.leaf ⟨4293,-1845,-3093,6787,-2504⟩) (.leaf ⟨4296,-1799,-3111,6720,-2442⟩) (.leaf ⟨4292,-1820,-3130,6737,-2442⟩) (.leaf ⟨4295,-1774,-3150,6668,-2382⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023213 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1856,1920⟩⟩ :=
  covered_branch box0232130 box0232131 box0232132 box0232133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023220 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4250,-2793,-210,7700,-3836⟩) (.leaf ⟨4261,-2835,-232,7654,-3709⟩) (.leaf ⟨4250,-2782,-232,7673,-3698⟩) (.leaf ⟨4262,-2825,-254,7611,-3560⟩)) (.branch (.leaf ⟨4272,-2878,-253,7584,-3558⟩) (.leaf ⟨4282,-2920,-274,7495,-3391⟩) (.leaf ⟨4273,-2868,-275,7527,-3403⟩) (.leaf ⟨4279,-2284,-2731,7435,-3245⟩)) (.branch (.leaf ⟨4251,-2771,-253,7635,-3557⟩) (.leaf ⟨4262,-2322,-2590,7560,-3415⟩) (.leaf ⟨4252,-2760,-275,7588,-3417⟩) (.leaf ⟨4259,-2286,-2614,7508,-3279⟩)) (.branch (.leaf ⟨4269,-2290,-2681,7472,-3264⟩) (.leaf ⟨4276,-2250,-2767,7369,-3105⟩) (.leaf ⟨4266,-2254,-2706,7410,-3128⟩) (.leaf ⟨4273,-2215,-2793,7300,-2974⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023221 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4288,-2270,-2765,7399,-3229⟩) (.leaf ⟨4294,-2218,-2842,7294,-3067⟩) (.leaf ⟨4285,-2237,-2813,7331,-3085⟩) (.leaf ⟨4292,-2183,-2891,7218,-2928⟩)) (.branch (.leaf ⟨4300,-2158,-2914,7181,-2911⟩) (.leaf ⟨4305,-2092,-2981,7065,-2765⟩) (.leaf ⟨4297,-2122,-2963,7103,-2781⟩) (.branch (.leaf ⟨4261,-2081,-3003,7123,-2795⟩) (.leaf ⟨4264,-2045,-3036,7061,-2724⟩) (.leaf ⟨4259,-2061,-3025,7082,-2732⟩) (.leaf ⟨4262,-2025,-3058,7020,-2663⟩))) (.branch (.leaf ⟨4283,-2203,-2850,7258,-2949⟩) (.leaf ⟨4289,-2147,-2928,7142,-2801⟩) (.leaf ⟨4279,-2166,-2877,7186,-2826⟩) (.leaf ⟨4286,-2110,-2956,7065,-2685⟩)) (.branch (.leaf ⟨4295,-2084,-3002,7021,-2660⟩) (.branch (.leaf ⟨4257,-2042,-3045,7041,-2672⟩) (.leaf ⟨4261,-2005,-3078,6976,-2603⟩) (.leaf ⟨4255,-2022,-3062,7000,-2614⟩) (.leaf ⟨4259,-1984,-3095,6934,-2547⟩)) (.branch (.leaf ⟨4246,-2072,-3006,7086,-2694⟩) (.leaf ⟨4250,-2038,-3042,7022,-2625⟩) (.leaf ⟨4244,-2052,-3018,7046,-2638⟩) (.leaf ⟨4248,-2018,-3055,6982,-2571⟩)) (.branch (.leaf ⟨4254,-2002,-3077,6957,-2558⟩) (.leaf ⟨4257,-1964,-3110,6892,-2494⟩) (.leaf ⟨4252,-1981,-3090,6916,-2505⟩) (.leaf ⟨4255,-1943,-3124,6851,-2444⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023222 : BoxCovered ⟨⟨-3072,-2944⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4248,-2270,-2534,7542,-3290⟩) (.leaf ⟨4255,-2247,-2630,7452,-3150⟩) (.leaf ⟨4243,-2227,-2542,7492,-3169⟩) (.leaf ⟨4251,-2205,-2639,7391,-3027⟩)) (.branch (.leaf ⟨4262,-2216,-2722,7346,-3001⟩) (.leaf ⟨4269,-2177,-2812,7231,-2852⟩) (.leaf ⟨4258,-2175,-2733,7278,-2881⟩) (.leaf ⟨4266,-2136,-2824,7158,-2739⟩)) (.branch (.leaf ⟨4239,-2182,-2545,7437,-3051⟩) (.leaf ⟨4247,-2161,-2643,7327,-2910⟩) (.leaf ⟨4234,-2134,-2544,7380,-2941⟩) (.leaf ⟨4242,-2114,-2643,7261,-2800⟩)) (.branch (.leaf ⟨4254,-2132,-2738,7209,-2769⟩) (.leaf ⟨4262,-2094,-2830,7087,-2636⟩) (.leaf ⟨4250,-2087,-2740,7139,-2666⟩) (.branch (.leaf ⟨4206,-2072,-2810,7157,-2664⟩) (.leaf ⟨4210,-2051,-2855,7094,-2600⟩) (.leaf ⟨4204,-2049,-2810,7120,-2613⟩) (.leaf ⟨4208,-2029,-2856,7057,-2552⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023223 : BoxCovered ⟨⟨-2944,-2816⟩,⟨1984,2048⟩⟩ :=
  covered_branch box0232230 box0232231 box0232232 box0232233

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023230 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1920,1984⟩⟩ :=
  covered_branch box0232300 box0232301 box0232302 box0232303

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023231 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1920,1984⟩⟩ :=
  covered_branch box0232310 box0232311 box0232312 box0232313

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023232 : BoxCovered ⟨⟨-2816,-2688⟩,⟨1984,2048⟩⟩ :=
  covered_branch box0232320 box0232321 box0232322 box0232323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023233 : BoxCovered ⟨⟨-2688,-2560⟩,⟨1984,2048⟩⟩ :=
  covered_branch box0232330 box0232331 box0232332 box0232333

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
  ⟨(.branch (.branch (.leaf ⟨4381,-581,-1678,5311,-2859⟩) (.leaf ⟨4381,-456,-1572,0,0⟩) (.leaf ⟨4380,-444,-1774,5107,-2694⟩) (.leaf ⟨4380,-317,-1659,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,-186,-1535,0,0⟩) (.leaf ⟨4381,-54,-1400,0,0⟩)) (.branch (.branch (.leaf ⟨4371,-374,-1873,0,0⟩) (.leaf ⟨4372,-310,-1815,0,0⟩) (.leaf ⟨4371,-306,-1921,0,0⟩) (.leaf ⟨4372,-241,-1861,0,0⟩)) (.leaf ⟨4379,-177,-1745,0,0⟩) (.branch (.leaf ⟨4370,-238,-1967,0,0⟩) (.leaf ⟨4371,-172,-1905,0,0⟩) (.leaf ⟨4370,-170,-2013,0,0⟩) (.leaf ⟨4371,-104,-1949,0,0⟩)) (.leaf ⟨4378,-38,-1828,0,0⟩)) (.branch (.leaf ⟨4380,-44,-1612,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4379,98,-1687,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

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
  covered_branch box0233220 box0233221 box0233222 box0233223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box023323 : BoxCovered ⟨⟨-2432,-2304⟩,⟨1984,2048⟩⟩ :=
  covered_branch box0233230 box0233231 box0233232 box0233233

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
theorem box032200 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032201 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1792,1856⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032202 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032203 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1856,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032220 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4374,1038,-1657,0,0⟩) (.leaf ⟨4375,1113,-1553,0,0⟩) (.leaf ⟨4374,1111,-1677,0,0⟩) (.leaf ⟨4374,1187,-1572,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4373,1184,-1697,0,0⟩) (.leaf ⟨4374,1261,-1589,0,0⟩) (.leaf ⟨4372,1258,-1715,0,0⟩) (.leaf ⟨4373,1335,-1605,0,0⟩)) (.branch (.leaf ⟨4374,1338,-1478,0,0⟩) (.leaf ⟨4375,1414,-1363,0,0⟩) (.leaf ⟨4374,1412,-1492,0,0⟩) (.leaf ⟨4374,1489,-1376,0,0⟩))) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4372,1331,-1732,0,0⟩) (.leaf ⟨4372,1409,-1620,0,0⟩) (.leaf ⟨4371,1405,-1747,0,0⟩) (.leaf ⟨4372,1483,-1634,0,0⟩)) (.branch (.leaf ⟨4373,1487,-1505,0,0⟩) (.leaf ⟨4373,1564,-1387,0,0⟩) (.leaf ⟨4372,1561,-1517,0,0⟩) (.leaf ⟨4373,1639,-1397,0,0⟩)) (.branch (.leaf ⟨4370,1478,-1762,0,0⟩) (.leaf ⟨4371,1557,-1647,0,0⟩) (.leaf ⟨4370,1551,-1775,0,0⟩) (.leaf ⟨4370,1631,-1658,0,0⟩)) (.branch (.leaf ⟨4372,1635,-1528,0,0⟩) (.leaf ⟨4372,1713,-1406,0,0⟩) (.leaf ⟨4371,1710,-1538,0,0⟩) (.leaf ⟨4371,1788,-1414,0,0⟩))) (.branch (.leaf ⟨4381,0,0,2132,-2610⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,1879,-2543⟩) (.leaf ⟨4380,2021,-950,1721,-2764⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032221 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4380,2028,-124,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4380,2179,-105,0,0⟩) (.leaf ⟨4380,2332,201,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4380,2176,-385,0,0⟩) (.leaf ⟨4380,2173,-667,0,0⟩) (.leaf ⟨4379,2324,-370,0,0⟩)) (.branch (.leaf ⟨4378,2327,-83,0,0⟩) (.leaf ⟨4379,2479,233,0,0⟩) (.leaf ⟨4377,2474,-58,0,0⟩) (.leaf ⟨4378,2623,268,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032222 : BoxCovered ⟨⟨-2048,-1920⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4369,1625,-1787,0,0⟩) (.leaf ⟨4370,1705,-1669,0,0⟩) (.leaf ⟨4368,1698,-1797,0,0⟩) (.leaf ⟨4369,1779,-1677,0,0⟩)) (.branch (.leaf ⟨4370,1784,-1547,0,0⟩) (.leaf ⟨4370,1863,-1421,0,0⟩) (.leaf ⟨4369,1858,-1554,0,0⟩) (.leaf ⟨4370,1937,-1426,0,0⟩)) (.branch (.leaf ⟨4367,1772,-1806,0,0⟩) (.leaf ⟨4368,1853,-1685,0,0⟩) (.leaf ⟨4366,1846,-1814,0,0⟩) (.leaf ⟨4367,1927,-1691,0,0⟩)) (.branch (.leaf ⟨4368,1933,-1560,0,0⟩) (.leaf ⟨4369,2012,-1431,0,0⟩) (.leaf ⟨4367,2007,-1565,0,0⟩) (.leaf ⟨4368,2086,-1434,0,0⟩))) (.branch (.leaf ⟨4380,2017,-1226,1632,-2488⟩) (.leaf ⟨4379,2171,-950,1469,-2706⟩) (.leaf ⟨4379,2166,-1229,1386,-2442⟩) (.leaf ⟨4378,2320,-945,1219,-2657⟩)) (.branch (.branch (.leaf ⟨4365,1920,-1821,0,0⟩) (.leaf ⟨4366,2001,-1696,0,0⟩) (.leaf ⟨4364,1994,-1826,0,0⟩) (.leaf ⟨4365,2075,-1700,0,0⟩)) (.branch (.leaf ⟨4366,2082,-1568,0,0⟩) (.leaf ⟨4367,2161,-1436,0,0⟩) (.leaf ⟨4365,2156,-1570,0,0⟩) (.leaf ⟨4366,2236,-1436,0,0⟩)) (.branch (.leaf ⟨4363,2068,-1829,0,0⟩) (.leaf ⟨4364,2150,-1703,0,0⟩) (.leaf ⟨4362,2142,-1832,0,0⟩) (.leaf ⟨4363,2224,-1704,0,0⟩)) (.branch (.leaf ⟨4364,2231,-1571,0,0⟩) (.leaf ⟨4365,2310,-1436,0,0⟩) (.leaf ⟨4363,2305,-1571,0,0⟩) (.leaf ⟨4364,2385,-1434,0,0⟩))) (.branch (.leaf ⟨4377,2316,-1228,1147,-2405⟩) (.leaf ⟨4377,2468,-937,970,-2616⟩) (.leaf ⟨4376,2465,-1222,903,-2374⟩) (.leaf ⟨4375,2616,-924,727,-2584⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032223 : BoxCovered ⟨⟨-1920,-1792⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4378,2322,-658,1313,-2944⟩) (.leaf ⟨4377,2471,-352,0,0⟩) (.leaf ⟨4377,2470,-645,1058,-2892⟩) (.leaf ⟨4376,2617,-330,906,-3148⟩)) (.branch (.leaf ⟨4376,2619,-30,0,0⟩) (.leaf ⟨4377,2764,306,0,0⟩) (.leaf ⟨4374,2761,1,0,0⟩) (.leaf ⟨4376,2903,347,0,0⟩)) (.branch (.leaf ⟨4376,2616,-629,805,-2848⟩) (.leaf ⟨4374,2761,-305,654,-3103⟩) (.leaf ⟨4374,2762,-609,559,-2814⟩) (.leaf ⟨4373,2903,-277,400,-3063⟩)) (.branch (.leaf ⟨4373,2902,34,506,-3375⟩) (.leaf ⟨4375,3039,390,349,-3660⟩) (.leaf ⟨4372,3039,71,248,-3332⟩) (.leaf ⟨4373,3171,435,94,-3616⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032230 : BoxCovered ⟨⟨-1792,-1664⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4380,2630,564,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4379,2771,610,0,0⟩) (.leaf ⟨4380,2919,966,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4380,3066,1337,0,0⟩) (.leaf ⟨4380,3214,1724,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032231 : BoxCovered ⟨⟨-1664,-1536⟩,⟨1920,1984⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,1186,-5948⟩) (.leaf ⟨4381,0,0,969,-6751⟩) (.leaf ⟨4381,0,0,613,-5795⟩) (.leaf ⟨4381,0,0,401,-6608⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032232 : BoxCovered ⟨⟨-1792,-1664⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4378,2909,658,0,0⟩) (.leaf ⟨4379,3052,1025,0,0⟩) (.leaf ⟨4377,3043,708,0,0⟩) (.leaf ⟨4378,3181,1085,0,0⟩)) (.branch (.leaf ⟨4379,3195,1407,0,0⟩) (.leaf ⟨4379,3336,1805,0,0⟩) (.leaf ⟨4378,3317,1478,0,0⟩) (.leaf ⟨4378,3452,1886,0,0⟩)) (.branch (.leaf ⟨4376,3173,760,205,-3965⟩) (.leaf ⟨4376,3305,1147,0,0⟩) (.leaf ⟨4374,3300,814,-51,-3919⟩) (.leaf ⟨4375,3424,1210,-189,-4240⟩)) (.branch (.leaf ⟨4377,3434,1549,0,0⟩) (.leaf ⟨4377,3562,1967,0,0⟩) (.leaf ⟨4375,3545,1621,-312,-4582⟩) (.leaf ⟨4375,3664,2048,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032233 : BoxCovered ⟨⟨-1664,-1536⟩,⟨1984,2048⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,54,-5654⟩) (.leaf ⟨4381,0,0,-150,-6470⟩) (.branch (.leaf ⟨4376,3686,2400,0,0⟩) (.leaf ⟨4375,3808,2845,0,0⟩) (.leaf ⟨4375,3779,2489,0,0⟩) (.leaf ⟨4374,3889,2943,0,0⟩)) (.leaf ⟨4381,0,0,-685,-6337⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00200 : BoxCovered ⟨⟨-4096,-3840⟩,⟨512,640⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3844,1740,1144,4322,-1290⟩) (.leaf ⟨3873,1861,1236,4180,-1363⟩) (.leaf ⟨3851,1695,1201,4360,-1361⟩) (.leaf ⟨3879,1812,1298,4221,-1438⟩)) (.branch (.leaf ⟨3902,1993,1336,4030,-1442⟩) (.leaf ⟨3931,2134,1445,3871,-1528⟩) (.leaf ⟨3909,1939,1403,4074,-1520⟩) (.leaf ⟨3938,2075,1517,3919,-1610⟩)) (.branch (.leaf ⟨3857,1647,1257,4399,-1431⟩) (.leaf ⟨3886,1761,1358,4264,-1512⟩) (.leaf ⟨3864,1598,1311,4441,-1502⟩) (.leaf ⟨3892,1707,1416,4310,-1587⟩)) (.branch (.leaf ⟨3915,1883,1467,4120,-1597⟩) (.leaf ⟨3945,2014,1587,3969,-1690⟩) (.leaf ⟨3922,1825,1530,4169,-1674⟩) (.leaf ⟨3951,1951,1654,4021,-1769⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00201 : BoxCovered ⟨⟨-3840,-3584⟩,⟨512,640⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3963,2286,1564,3704,-1623⟩) (.leaf ⟨3994,2450,1694,3527,-1727⟩) (.leaf ⟨3969,2222,1642,3756,-1709⟩) (.leaf ⟨4000,2381,1778,3583,-1817⟩)) (.leaf ⟨4182,2682,1960,3273,-1950⟩) (.branch (.leaf ⟨3975,2156,1717,3810,-1792⟩) (.leaf ⟨4006,2308,1859,3642,-1905⟩) (.leaf ⟨3981,2087,1789,3866,-1875⟩) (.leaf ⟨4012,2233,1936,3703,-1991⟩)) (.branch (.leaf ⟨4038,2473,2014,3464,-2028⟩) (.leaf ⟨4070,2649,2183,3277,-2164⟩) (.leaf ⟨4044,2390,2097,3531,-2119⟩) (.leaf ⟨4076,2559,2273,3349,-2259⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00202 : BoxCovered ⟨⟨-4096,-3840⟩,⟨640,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3870,1547,1362,4486,-1574⟩) (.leaf ⟨3899,1652,1471,4359,-1664⟩) (.leaf ⟨3876,1494,1412,4535,-1648⟩) (.leaf ⟨3905,1594,1524,4414,-1745⟩)) (.branch (.leaf ⟨3928,1764,1589,4222,-1752⟩) (.leaf ⟨3958,1885,1718,4077,-1848⟩) (.leaf ⟨3934,1701,1646,4279,-1833⟩) (.leaf ⟨3964,1817,1779,4137,-1927⟩)) (.branch (.leaf ⟨3882,1439,1459,4589,-1729⟩) (.leaf ⟨3911,1535,1575,4477,-1836⟩) (.outside) (.leaf ⟨3917,1474,1623,4553,-1946⟩)) (.branch (.leaf ⟨3940,1637,1700,4342,-1918⟩) (.leaf ⟨3970,1746,1837,4201,-2009⟩) (.leaf ⟨3946,1570,1752,4413,-2010⟩) (.leaf ⟨3976,1674,1892,4270,-2093⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00203 : BoxCovered ⟨⟨-3840,-3584⟩,⟨640,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3988,2015,1858,3926,-1955⟩) (.leaf ⟨4018,2154,2010,3767,-2075⟩) (.leaf ⟨3994,1941,1923,3989,-2035⟩) (.leaf ⟨4024,2073,2081,3834,-2157⟩)) (.branch (.leaf ⟨4050,2305,2177,3600,-2206⟩) (.leaf ⟨4082,2466,2359,3424,-2351⟩) (.leaf ⟨4056,2216,2253,3672,-2292⟩) (.leaf ⟨4088,2370,2440,3502,-2440⟩)) (.branch (.leaf ⟨4000,1864,1986,4055,-2115⟩) (.leaf ⟨4031,1990,2148,3904,-2238⟩) (.leaf ⟨4006,1785,2045,4126,-2196⟩) (.leaf ⟨4037,1904,2212,3978,-2318⟩)) (.branch (.leaf ⟨4061,2125,2325,3747,-2375⟩) (.leaf ⟨4093,2270,2517,3583,-2527⟩) (.leaf ⟨4068,2032,2393,3825,-2456⟩) (.leaf ⟨4099,2168,2590,3667,-2610⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00220 : BoxCovered ⟨⟨-4096,-3840⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3923,1411,1668,4659,-2106⟩) (.outside) (.leaf ⟨3928,1347,1711,4763,-2248⟩)) (.branch (.leaf ⟨3952,1502,1801,4493,-2114⟩) (.leaf ⟨3982,1600,1944,4347,-2182⟩) (.leaf ⟨3957,1432,1846,4587,-2231⟩) (.leaf ⟨3987,1524,1993,4434,-2280⟩)) (.branch (.outside) (.leaf ⟨3933,1281,1751,4839,-2327⟩) (.outside) (.leaf ⟨3938,1214,1789,4965,-2486⟩)) (.branch (.leaf ⟨3963,1361,1889,4695,-2363⟩) (.leaf ⟨3993,1447,2039,4532,-2388⟩) (.leaf ⟨3968,1289,1929,4828,-2527⟩) (.leaf ⟨3998,1368,2082,4646,-2510⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00221 : BoxCovered ⟨⟨-3840,-3584⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4012,1705,2101,4203,-2279⟩) (.leaf ⟨4043,1817,2271,4056,-2397⟩) (.leaf ⟨4018,1622,2153,4286,-2365⟩) (.leaf ⟨4048,1727,2327,4140,-2478⟩)) (.branch (.leaf ⟨4073,1936,2457,3907,-2535⟩) (.leaf ⟨4105,2064,2659,3753,-2691⟩) (.leaf ⟨4079,1838,2517,3993,-2613⟩) (.leaf ⟨4111,1958,2723,3844,-2769⟩)) (.branch (.leaf ⟨4023,1538,2202,4378,-2456⟩) (.leaf ⟨4054,1635,2379,4230,-2559⟩) (.leaf ⟨4028,1452,2247,4481,-2554⟩) (.leaf ⟨4059,1542,2428,4328,-2643⟩)) (.branch (.leaf ⟨4085,1739,2572,4084,-2690⟩) (.leaf ⟨4116,1849,2782,3938,-2845⟩) (.leaf ⟨4090,1637,2623,4180,-2767⟩) (.leaf ⟨4121,1739,2836,4036,-2919⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00222 : BoxCovered ⟨⟨-4096,-3840⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.outside) (.leaf ⟨3943,1146,1823,5292,-2941⟩) (.outside) (.leaf ⟨3947,1077,1855,5328,-2925⟩)) (.branch (.leaf ⟨3973,1215,1966,4995,-2735⟩) (.leaf ⟨4003,1288,2121,4777,-2647⟩) (.leaf ⟨3977,1140,2000,5169,-2939⟩) (.leaf ⟨4007,1207,2157,4925,-2799⟩)) (.branch (.outside) (.leaf ⟨3951,1007,1884,5515,-3113⟩) (.outside) (.leaf ⟨3955,937,1911,5621,-3185⟩)) (.branch (.leaf ⟨3981,1064,2031,5365,-3163⟩) (.leaf ⟨4012,1124,2190,5090,-2959⟩) (.leaf ⟨3986,988,2059,5577,-3401⟩) (.leaf ⟨4016,1041,2219,5271,-3130⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00223 : BoxCovered ⟨⟨-3840,-3584⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4033,1365,2289,4596,-2658⟩) (.leaf ⟨4064,1448,2472,4435,-2730⟩) (.leaf ⟨4038,1277,2327,4725,-2770⟩) (.leaf ⟨4069,1352,2512,4552,-2820⟩)) (.branch (.leaf ⟨4095,1535,2670,4283,-2844⟩) (.leaf ⟨4126,1627,2886,4139,-2991⟩) (.leaf ⟨4100,1431,2713,4394,-2921⟩) (.leaf ⟨4131,1514,2931,4247,-3061⟩)) (.branch (.leaf ⟨4042,1188,2362,4869,-2890⟩) (.leaf ⟨4073,1255,2549,4680,-2913⟩) (.leaf ⟨4046,1098,2392,5028,-3016⟩) (.leaf ⟨4077,1157,2581,4821,-3008⟩)) (.branch (.leaf ⟨4104,1325,2751,4513,-2998⟩) (.leaf ⟨4136,1399,2972,4361,-3129⟩) (.leaf ⟨4108,1219,2785,4641,-3074⟩) (.leaf ⟨4140,1284,3007,4481,-3194⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00230 : BoxCovered ⟨⟨-3584,-3328⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4136,2201,2879,3594,-2864⟩) (.leaf ⟨4169,2346,3119,3428,-3055⟩) (.leaf ⟨4142,2085,2947,3690,-2945⟩) (.leaf ⟨4173,2219,3191,3531,-3139⟩)) (.branch (.leaf ⟨4200,2498,3377,3254,-3265⟩) (.leaf ⟨4232,2649,3648,3071,-3494⟩) (.leaf ⟨4205,2359,3454,3365,-3352⟩) (.leaf ⟨4237,2496,3728,3192,-3585⟩)) (.branch (.leaf ⟨4147,1966,3010,3789,-3021⟩) (.leaf ⟨4179,2090,3258,3637,-3218⟩) (.leaf ⟨4153,1846,3068,3891,-3095⟩) (.leaf ⟨4184,1959,3319,3746,-3293⟩)) (.branch (.leaf ⟨4210,2217,3524,3480,-3434⟩) (.leaf ⟨4242,2340,3801,3316,-3671⟩) (.leaf ⟨4215,2073,3588,3596,-3511⟩) (.leaf ⟨4246,2181,3866,3442,-3751⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00231 : BoxCovered ⟨⟨-3328,-3072⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4262,2779,3911,2879,-3744⟩) (.leaf ⟨4289,2857,4125,2677,-4017⟩) (.leaf ⟨4267,2611,3993,3011,-3839⟩) (.leaf ⟨4293,2673,4207,2821,-4117⟩)) (.branch (.leaf ⟨4310,2857,4247,2464,-4315⟩) (.leaf ⟨4327,2788,4261,2240,-4642⟩) (.leaf ⟨4314,2661,4327,2622,-4421⟩) (.leaf ⟨4332,2580,4339,2412,-4753⟩)) (.branch (.leaf ⟨4272,2439,4066,3146,-3929⟩) (.leaf ⟨4297,2485,4277,2968,-4212⟩) (.leaf ⟨4276,2263,4129,3283,-4013⟩) (.leaf ⟨4302,2291,4335,3117,-4299⟩)) (.branch (.leaf ⟨4319,2457,4393,2782,-4520⟩) (.leaf ⟨4336,2363,4400,2587,-4856⟩) (.leaf ⟨4323,2247,4442,2944,-4611⟩) (.leaf ⟨4339,2138,4441,2764,-4951⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00232 : BoxCovered ⟨⟨-3584,-3328⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4158,1724,3121,3997,-3165⟩) (.leaf ⟨4189,1825,3375,3857,-3364⟩) (.leaf ⟨4162,1601,3168,4107,-3233⟩) (.leaf ⟨4193,1691,3424,3971,-3430⟩)) (.branch (.leaf ⟨4220,1927,3646,3715,-3584⟩) (.leaf ⟨4251,2020,3923,3571,-3826⟩) (.leaf ⟨4225,1779,3696,3836,-3652⟩) (.leaf ⟨4256,1855,3972,3701,-3896⟩)) (.branch (.leaf ⟨4167,1476,3210,4220,-3296⟩) (.leaf ⟨4198,1554,3468,4088,-3493⟩) (.leaf ⟨4171,1350,3247,4338,-3356⟩) (.leaf ⟨4202,1416,3505,4208,-3551⟩)) (.branch (.leaf ⟨4230,1629,3739,3960,-3715⟩) (.leaf ⟨4260,1688,4010,3833,-3961⟩) (.leaf ⟨4234,1477,3774,4085,-3773⟩) (.leaf ⟨4264,1518,4039,3966,-4020⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00233 : BoxCovered ⟨⟨-3328,-3072⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4280,2083,4182,3422,-4092⟩) (.leaf ⟨4306,2092,4378,3268,-4381⟩) (.leaf ⟨4285,1900,4223,3562,-4164⟩) (.leaf ⟨4309,1887,4407,3420,-4455⟩)) (.branch (.leaf ⟨4326,2030,4475,3108,-4696⟩) (.leaf ⟨4342,1904,4460,2943,-5039⟩) (.leaf ⟨4329,1806,4488,3274,-4773⟩) (.leaf ⟨4344,1662,4457,3124,-5119⟩)) (.branch (.leaf ⟨4288,1712,4252,3704,-4230⟩) (.leaf ⟨4312,1678,4420,3574,-4524⟩) (.leaf ⟨4292,1520,4267,3848,-4291⟩) (.leaf ⟨4315,1462,4414,3729,-4586⟩)) (.branch (.leaf ⟨4331,1575,4481,3441,-4843⟩) (.leaf ⟨4346,1410,4428,3305,-5191⟩) (.leaf ⟨4333,1336,4450,3609,-4907⟩) (.leaf ⟨4346,1148,4370,3488,-5255⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00320 : BoxCovered ⟨⟨-3072,-2816⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,1981,-5251⟩) (.leaf ⟨4381,0,0,1482,-6115⟩) (.branch (.leaf ⟨4349,2227,4319,2384,-5223⟩) (.leaf ⟨4360,2067,4180,2173,-5625⟩) (.leaf ⟨4352,1986,4349,2578,-5323⟩) (.leaf ⟨4362,1806,4195,2384,-5728⟩)) (.branch (.leaf ⟨4368,1887,4003,1954,-6064⟩) (.leaf ⟨4374,1676,3791,1728,-6543⟩) (.leaf ⟨4369,1598,3994,2185,-6170⟩) (.leaf ⟨4374,1351,3749,1981,-6652⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00321 : BoxCovered ⟨⟨-2816,-2560⟩,⟨768,896⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,951,-7143⟩) (.leaf ⟨4381,0,0,478,-8257⟩) (.leaf ⟨4381,0,0,1531,-7396⟩) (.leaf ⟨4381,0,0,1178,-8511⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00322 : BoxCovered ⟨⟨-3072,-2816⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4354,1734,4354,2773,-5413⟩) (.leaf ⟨4363,1532,4179,2597,-5822⟩) (.leaf ⟨4356,1472,4331,2970,-5496⟩) (.leaf ⟨4364,1243,4130,2812,-5906⟩)) (.branch (.leaf ⟨4370,1293,3949,2418,-6266⟩) (.leaf ⟨4373,1005,3664,2237,-6751⟩) (.leaf ⟨4368,970,3864,2652,-6352⟩) (.leaf ⟨4370,636,3530,2493,-6837⟩)) (.branch (.leaf ⟨4356,1197,4277,3167,-5569⟩) (.leaf ⟨4363,938,4042,3028,-5981⟩) (.leaf ⟨4355,907,4185,3366,-5635⟩) (.leaf ⟨4360,613,3908,3244,-6046⟩)) (.branch (.leaf ⟨4366,625,3730,2887,-6428⟩) (.leaf ⟨4366,241,3338,2749,-6912⟩) (.leaf ⟨4361,254,3541,3123,-6493⟩) (.leaf ⟨4364,-182,3085,3006,-6976⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00323 : BoxCovered ⟨⟨-2816,-2560⟩,⟨896,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4374,644,3314,2057,-7274⟩) (.leaf ⟨4372,191,2891,1889,-7829⟩) (.leaf ⟨4369,222,3120,2337,-7360⟩) (.leaf ⟨4372,-280,2638,2196,-7912⟩)) (.branch (.leaf ⟨4375,-354,2402,1752,-8389⟩) (.leaf ⟨4380,-954,1885,1678,-8898⟩) (.leaf ⟨4378,-848,2111,2089,-8466⟩) (.leaf ⟨4381,0,0,2043,-8967⟩)) (.branch (.leaf ⟨4368,-225,2867,2618,-7433⟩) (.leaf ⟨4375,-763,2334,2504,-7980⟩) (.leaf ⟨4372,-693,2554,2899,-7493⟩) (.leaf ⟨4378,-1247,1992,2810,-8034⟩)) (.branch (.leaf ⟨4380,-1330,1793,2424,-8527⟩) (.leaf ⟨4381,0,0,2405,-9018⟩) (.leaf ⟨4381,0,0,2758,-8571⟩) (.leaf ⟨4381,0,0,2764,-9051⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02000 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨3989,911,2083,5776,-3598⟩) (.leaf ⟨4020,958,2245,5467,-3307⟩) (.leaf ⟨3993,833,2105,5982,-3787⟩) (.leaf ⟨4023,874,2267,5676,-3482⟩)) (.outside) (.branch (.leaf ⟨3996,755,2123,6164,-3899⟩) (.leaf ⟨4026,789,2286,5889,-3644⟩) (.leaf ⟨3998,676,2138,6340,-3971⟩) (.leaf ⟨4029,704,2302,6102,-3782⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02001 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4050,1007,2420,5203,-3145⟩) (.leaf ⟨4081,1059,2609,4975,-3105⟩) (.leaf ⟨4054,916,2443,5391,-3275⟩) (.leaf ⟨4085,960,2633,5141,-3199⟩)) (.branch (.leaf ⟨4113,1112,2815,4777,-3148⟩) (.leaf ⟨4144,1167,3038,4607,-3256⟩) (.leaf ⟨4116,1005,2840,4923,-3220⟩) (.leaf ⟨4148,1051,3063,4738,-3313⟩)) (.branch (.leaf ⟨4057,824,2463,5592,-3398⟩) (.leaf ⟨4088,860,2654,5317,-3288⟩) (.leaf ⟨4060,732,2479,5797,-3506⟩) (.leaf ⟨4091,760,2670,5497,-3365⟩)) (.branch (.leaf ⟨4120,897,2861,5074,-3284⟩) (.leaf ⟨4151,933,3084,4873,-3365⟩) (.leaf ⟨4123,788,2877,5228,-3339⟩) (.leaf ⟨4154,815,3099,5008,-3408⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02002 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.leaf ⟨4001,598,2151,6513,-4028⟩) (.leaf ⟨4032,619,2314,6312,-3884⟩) (.leaf ⟨4003,519,2160,6529,-4045⟩) (.leaf ⟨4034,534,2323,6517,-3940⟩)) (.outside) (.branch (.leaf ⟨4005,440,2166,6482,-4047⟩) (.leaf ⟨4036,448,2329,6680,-3928⟩) (.outside) (.leaf ⟨4038,363,2331,6628,-3836⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02003 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4063,640,2491,6002,-3588⟩) (.leaf ⟨4094,660,2682,5675,-3423⟩) (.leaf ⟨4065,548,2499,6195,-3633⟩) (.leaf ⟨4097,560,2690,5841,-3456⟩)) (.branch (.leaf ⟨4125,679,2888,5380,-3381⟩) (.leaf ⟨4157,695,3109,5141,-3442⟩) (.leaf ⟨4128,570,2895,5521,-3406⟩) (.leaf ⟨4160,575,3112,5266,-3464⟩)) (.branch (.leaf ⟨4067,455,2504,6362,-3634⟩) (.leaf ⟨4099,459,2693,5985,-3460⟩) (.leaf ⟨4069,362,2505,6485,-3589⟩) (.leaf ⟨4101,357,2692,6096,-3436⟩)) (.branch (.leaf ⟨4131,459,2895,5644,-3413⟩) (.leaf ⟨4163,451,3108,5377,-3475⟩) (.leaf ⟨4133,346,2890,5742,-3404⟩) (.leaf ⟨4165,323,3094,5472,-3476⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02010 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4175,1223,3278,4459,-3412⟩) (.leaf ⟨4207,1277,3535,4330,-3604⟩) (.leaf ⟨4179,1096,3304,4584,-3462⟩) (.leaf ⟨4210,1137,3559,4454,-3652⟩)) (.branch (.leaf ⟨4238,1322,3801,4212,-3826⟩) (.leaf ⟨4268,1344,4056,4101,-4074⟩) (.leaf ⟨4242,1165,3818,4340,-3874⟩) (.leaf ⟨4271,1165,4060,4236,-4121⟩)) (.branch (.leaf ⟨4182,967,3323,4710,-3507⟩) (.leaf ⟨4214,994,3575,4579,-3695⟩) (.leaf ⟨4186,837,3336,4837,-3546⟩) (.leaf ⟨4218,849,3582,4704,-3732⟩)) (.branch (.leaf ⟨4245,1004,3825,4469,-3916⟩) (.leaf ⟨4274,982,4048,4373,-4164⟩) (.leaf ⟨4248,839,3819,4598,-3952⟩) (.leaf ⟨4276,790,4018,4509,-4200⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02011 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4295,1322,4266,3992,-4345⟩) (.leaf ⟨4317,1239,4387,3885,-4641⟩) (.leaf ⟨4297,1118,4246,4138,-4393⟩) (.leaf ⟨4318,1007,4336,4042,-4690⟩)) (.branch (.leaf ⟨4334,1087,4393,3778,-4963⟩) (.leaf ⟨4346,872,4277,3671,-5312⟩) (.leaf ⟨4333,827,4304,3948,-5012⟩) (.leaf ⟨4343,580,4144,3855,-5361⟩)) (.branch (.leaf ⟨4299,906,4205,4284,-4436⟩) (.leaf ⟨4318,764,4255,4199,-4732⟩) (.leaf ⟨4299,684,4137,4429,-4472⟩) (.leaf ⟨4316,507,4139,4356,-4768⟩)) (.branch (.leaf ⟨4331,551,4176,4117,-5054⟩) (.leaf ⟨4339,267,3962,4038,-5403⟩) (.leaf ⟨4327,255,4002,4286,-5089⟩) (.leaf ⟨4335,-75,3719,4221,-5437⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02012 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4189,705,3342,4961,-3576⟩) (.leaf ⟨4221,700,3578,4827,-3762⟩) (.leaf ⟨4192,570,3339,5079,-3599⟩) (.leaf ⟨4223,545,3561,4948,-3786⟩)) (.branch (.leaf ⟨4250,667,3796,4726,-3983⟩) (.leaf ⟨4277,589,3963,4645,-4231⟩) (.leaf ⟨4252,486,3753,4852,-4008⟩) (.leaf ⟨4276,373,3877,4779,-4256⟩)) (.branch (.leaf ⟨4194,429,3324,5190,-3615⟩) (.leaf ⟨4224,381,3525,5063,-3805⟩) (.leaf ⟨4196,281,3293,5290,-3624⟩) (.leaf ⟨4224,204,3464,5173,-3818⟩)) (.branch (.leaf ⟨4251,290,3681,4976,-4027⟩) (.leaf ⟨4273,137,3750,4912,-4275⟩) (.leaf ⟨4249,74,3571,5096,-4042⟩) (.leaf ⟨4276,-127,3570,5042,-4290⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02013 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4298,447,4035,4575,-4502⟩) (.leaf ⟨4312,230,3977,4512,-4798⟩) (.leaf ⟨4294,191,3890,4719,-4527⟩) (.leaf ⟨4310,-74,3759,4667,-4821⟩)) (.branch (.leaf ⟨4324,-68,3769,4455,-5118⟩) (.leaf ⟨4342,-452,3404,4403,-5463⟩) (.leaf ⟨4331,-427,3463,4623,-5139⟩) (.leaf ⟨4348,-869,3005,4584,-5482⟩)) (.branch (.leaf ⟨4294,-94,3690,4862,-4546⟩) (.leaf ⟨4319,-415,3469,4822,-4838⟩) (.leaf ⟨4304,-416,3419,5003,-4559⟩) (.leaf ⟨4326,-801,3091,4974,-4850⟩)) (.branch (.leaf ⟨4338,-829,3073,4789,-5154⟩) (.leaf ⟨4351,-1323,2523,4764,-5494⟩) (.leaf ⟨4342,-1273,2592,4954,-5163⟩) (.leaf ⟨4352,-1797,1980,4942,-5500⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02020 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4039,276,2329,6514,-3736⟩) (.outside) (.leaf ⟨4040,188,2323,6401,-3643⟩)) (.outside) (.branch (.outside) (.leaf ⟨4041,97,2311,6291,-3557⟩) (.outside) (.leaf ⟨4041,-3,2291,6184,-3478⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02021 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4071,267,2501,6540,-3507⟩) (.leaf ⟨4103,252,2684,6165,-3388⟩) (.leaf ⟨4072,170,2491,6515,-3415⟩) (.leaf ⟨4104,143,2668,6189,-3326⟩)) (.branch (.leaf ⟨4135,228,2875,5810,-3380⟩) (.leaf ⟨4166,187,3066,5548,-3470⟩) (.leaf ⟨4135,101,2847,5846,-3349⟩) (.leaf ⟨4166,36,3017,5603,-3460⟩)) (.branch (.leaf ⟨4072,66,2473,6432,-3330⟩) (.leaf ⟨4104,23,2639,6172,-3260⟩) (.leaf ⟨4075,6,2478,6324,-3255⟩) (.leaf ⟨4111,-23,2661,6119,-3198⟩)) (.branch (.leaf ⟨4139,-41,2799,5851,-3317⟩) (.leaf ⟨4173,13,3090,5641,-3450⟩) (.leaf ⟨4147,-58,2858,5833,-3290⟩) (.leaf ⟨4184,-98,3071,5669,-3444⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02022 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.leaf ⟨4051,-49,2296,6081,-3404⟩) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02023 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4087,-81,2463,6212,-3189⟩) (.leaf ⟨4123,-118,2643,6038,-3150⟩) (.leaf ⟨4099,-167,2444,6100,-3129⟩) (.leaf ⟨4136,-210,2622,5941,-3120⟩)) (.branch (.leaf ⟨4160,-159,2838,5805,-3274⟩) (.leaf ⟨4197,-207,3047,5699,-3442⟩) (.leaf ⟨4173,-259,2814,5788,-3269⟩) (.leaf ⟨4210,-315,3020,5743,-3444⟩)) (.branch (.leaf ⟨4111,-252,2423,5991,-3075⟩) (.leaf ⟨4148,-302,2598,5857,-3112⟩) (.leaf ⟨4123,-336,2398,5885,-3026⟩) (.leaf ⟨4160,-392,2570,5859,-3116⟩)) (.branch (.leaf ⟨4185,-358,2786,5807,-3272⟩) (.leaf ⟨4223,-421,2988,5805,-3445⟩) (.leaf ⟨4198,-455,2754,5867,-3273⟩) (.leaf ⟨4236,-525,2953,5882,-3441⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02030 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4196,118,3240,5379,-3628⟩) (.leaf ⟨4222,5,3368,5276,-3827⟩) (.leaf ⟨4200,-67,3153,5456,-3629⟩) (.leaf ⟨4236,-226,3221,5371,-3833⟩)) (.branch (.leaf ⟨4256,-172,3409,5211,-4052⟩) (.leaf ⟨4287,-432,3319,5170,-4300⟩) (.leaf ⟨4269,-460,3177,5323,-4059⟩) (.leaf ⟨4297,-787,2978,5295,-4305⟩)) (.branch (.leaf ⟨4208,-24,3322,5525,-3630⟩) (.leaf ⟨4245,-67,3572,5463,-3836⟩) (.leaf ⟨4221,-143,3299,5590,-3631⟩) (.leaf ⟨4258,-196,3546,5554,-3838⟩)) (.branch (.leaf ⟨4280,-802,2856,5432,-4062⟩) (.leaf ⟨4304,-1197,2536,5417,-4306⟩) (.leaf ⟨4288,-1201,2432,5539,-4062⟩) (.leaf ⟨4308,-1648,2000,5538,-4303⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02031 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4312,-786,3059,5142,-4567⟩) (.leaf ⟨4331,-1234,2618,5125,-4855⟩) (.leaf ⟨4319,-1208,2599,5280,-4570⟩) (.leaf ⟨4333,-1701,2063,5274,-4855⟩)) (.branch (.leaf ⟨4344,-1745,2038,5117,-5165⟩) (.leaf ⟨4351,-2251,1433,5118,-5498⟩) (.leaf ⟨4342,-2204,1470,5278,-5161⟩) (.leaf ⟨4347,-2631,976,5292,-5490⟩)) (.branch (.leaf ⟨4321,-1668,2051,5414,-4568⟩) (.leaf ⟨4332,-2161,1482,5421,-4850⟩) (.leaf ⟨4320,-2125,1468,5547,-4562⟩) (.leaf ⟨4327,-2548,986,5565,-4840⟩)) (.branch (.leaf ⟨4338,-2590,988,5437,-5152⟩) (.leaf ⟨4344,-2892,678,5463,-5475⟩) (.leaf ⟨4334,-2847,682,5593,-5137⟩) (.leaf ⟨4340,-3031,525,5631,-5454⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02032 : BoxCovered ⟨⟨-3584,-3328⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4234,-261,3273,5658,-3632⟩) (.leaf ⟨4271,-1221,2293,5644,-3838⟩) (.leaf ⟨4248,-377,3242,5732,-3633⟩) (.leaf ⟨4276,-1648,1797,5737,-3835⟩)) (.branch (.leaf ⟨4293,-1641,1914,5646,-4059⟩) (.leaf ⟨4306,-2096,1427,5657,-4297⟩) (.leaf ⟨4291,-2076,1359,5752,-4053⟩) (.leaf ⟨4301,-2464,937,5775,-4287⟩)) (.branch (.leaf ⟨4258,-1667,1657,5815,-3630⟩) (.leaf ⟨4274,-2062,1270,5833,-3829⟩) (.leaf ⟨4256,-2051,1167,5903,-3623⟩) (.leaf ⟨4268,-2374,844,5930,-3818⟩)) (.branch (.leaf ⟨4285,-2421,894,5858,-4043⟩) (.leaf ⟨4295,-2668,666,5891,-4272⟩) (.leaf ⟨4278,-2588,658,5965,-4028⟩) (.leaf ⟨4288,-2725,562,6007,-4253⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02033 : BoxCovered ⟨⟨-3328,-3072⟩,⟨1408,1536⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4315,-2506,969,5678,-4552⟩) (.leaf ⟨4322,-2795,680,5707,-4825⟩) (.leaf ⟨4309,-2736,674,5806,-4537⟩) (.leaf ⟨4317,-2897,547,5847,-4805⟩)) (.branch (.leaf ⟨4330,-2970,536,5746,-5117⟩) (.leaf ⟨4336,-3082,450,5797,-5428⟩) (.leaf ⟨4325,-3026,460,5897,-5091⟩) (.leaf ⟨4332,-3099,400,5959,-5395⟩)) (.branch (.leaf ⟨4304,-2839,543,5933,-4518⟩) (.leaf ⟨4312,-2920,482,5984,-4781⟩) (.leaf ⟨4297,-2809,502,6058,-4494⟩) (.leaf ⟨4306,-2890,443,6118,-4751⟩)) (.branch (.leaf ⟨4319,-2991,424,6045,-5060⟩) (.branch (.leaf ⟨4272,-3059,388,6059,-5294⟩) (.leaf ⟨4277,-3095,359,6097,-5448⟩) (.leaf ⟨4269,-3045,370,6136,-5275⟩) (.leaf ⟨4274,-3081,341,6177,-5427⟩)) (.branch (.leaf ⟨4254,-2955,409,6135,-4966⟩) (.leaf ⟨4260,-2993,380,6172,-5109⟩) (.leaf ⟨4251,-2941,390,6205,-4948⟩) (.leaf ⟨4257,-2979,361,6245,-5089⟩)) (.branch (.leaf ⟨4266,-3030,351,6213,-5255⟩) (.leaf ⟨4272,-3067,324,6257,-5404⟩) (.leaf ⟨4263,-3016,333,6288,-5233⟩) (.leaf ⟨4269,-3053,305,6335,-5380⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02100 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4353,599,4050,3565,-5691⟩) (.leaf ⟨4356,263,3720,3460,-6103⟩) (.leaf ⟨4348,268,3864,3764,-5740⟩) (.leaf ⟨4353,-117,3468,3676,-6150⟩)) (.branch (.leaf ⟨4359,-147,3288,3358,-6548⟩) (.leaf ⟨4368,-632,2766,3262,-7028⟩) (.leaf ⟨4364,-578,2966,3593,-6593⟩) (.leaf ⟨4372,-1102,2388,3518,-7069⟩)) (.branch (.leaf ⟨4345,-92,3616,3962,-5780⟩) (.leaf ⟨4358,-529,3146,3891,-6188⟩) (.leaf ⟨4351,-487,3295,4160,-5812⟩) (.leaf ⟨4362,-975,2748,4106,-6217⟩)) (.branch (.leaf ⟨4367,-1036,2576,3827,-6628⟩) (.leaf ⟨4374,-1576,1969,3772,-7099⟩) (.leaf ⟨4370,-1509,2132,4059,-6653⟩) (.leaf ⟨4374,-2030,1541,4024,-7119⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02101 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4375,-1171,2192,3178,-7541⟩) (.leaf ⟨4380,-1712,1633,3116,-8074⟩) (.leaf ⟨4377,-1643,1801,3457,-7576⟩) (.leaf ⟨4380,-2140,1287,3418,-8100⟩)) (.branch (.leaf ⟨4381,0,0,3089,-8599⟩) (.leaf ⟨4381,0,0,3120,-9066⟩) (.leaf ⟨4381,0,0,3417,-8612⟩) (.leaf ⟨4381,0,0,3472,-9062⟩)) (.branch (.leaf ⟨4378,-2086,1413,3733,-7598⟩) (.leaf ⟨4380,-2509,982,3718,-8111⟩) (.leaf ⟨4377,-2474,1066,4007,-7609⟩) (.leaf ⟨4380,-2809,739,4015,-8109⟩)) (.branch (.leaf ⟨4381,0,0,3742,-8608⟩) (.leaf ⟨4381,0,0,3818,-9041⟩) (.leaf ⟨4381,-3044,530,4062,-8589⟩) (.leaf ⟨4381,0,0,4158,-9001⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02102 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4356,-918,2894,4357,-5836⟩) (.leaf ⟨4365,-1444,2285,4319,-6238⟩) (.leaf ⟨4359,-1381,2418,4553,-5852⟩) (.leaf ⟨4365,-1913,1787,4530,-6249⟩)) (.branch (.leaf ⟨4370,-1973,1667,4290,-6669⟩) (.leaf ⟨4374,-2436,1149,4274,-7127⟩) (.leaf ⟨4370,-2394,1232,4519,-6675⟩) (.leaf ⟨4373,-2766,835,4522,-7125⟩)) (.branch (.leaf ⟨4359,-1854,1893,4747,-5860⟩) (.leaf ⟨4364,-2348,1309,4740,-6253⟩) (.leaf ⟨4358,-2300,1378,4939,-5861⟩) (.leaf ⟨4362,-2707,919,4947,-6248⟩)) (.branch (.leaf ⟨4368,-2739,879,4745,-6671⟩) (.leaf ⟨4371,-3010,613,4766,-7113⟩) (.leaf ⟨4366,-2990,636,4969,-6659⟩) (.leaf ⟨4369,-3173,471,5008,-7089⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02103 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4377,-2789,788,4278,-7607⟩) (.leaf ⟨4379,-3036,559,4308,-8093⟩) (.leaf ⟨4375,-3025,587,4545,-7594⟩) (.leaf ⟨4377,-3197,435,4597,-8063⟩)) (.branch (.leaf ⟨4380,-3202,416,4376,-8553⟩) (.leaf ⟨4381,0,0,4492,-8942⟩) (.leaf ⟨4379,-3312,335,4685,-8501⟩) (.leaf ⟨4381,-3389,264,4818,-8865⟩)) (.branch (.leaf ⟨4374,-3188,454,4809,-7568⟩) (.leaf ⟨4376,-3305,351,4881,-8019⟩) (.leaf ⟨4372,-3293,367,5069,-7530⟩) (.leaf ⟨4375,-3373,292,5159,-7960⟩)) (.branch (.leaf ⟨4378,-3384,277,4988,-8433⟩) (.leaf ⟨4380,-3438,220,5135,-8769⟩) (.leaf ⟨4377,-3428,233,5284,-8347⟩) (.leaf ⟨4379,-3466,184,5443,-8653⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02110 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,3226,-9412⟩) (.leaf ⟨4381,0,0,3411,-9601⟩) (.leaf ⟨4381,0,0,3595,-9394⟩) (.leaf ⟨4381,0,0,3788,-9573⟩)) (.branch (.leaf ⟨4381,0,0,3660,-9642⟩) (.leaf ⟨4381,0,0,3951,-9578⟩) (.leaf ⟨4381,0,0,4035,-9611⟩) (.leaf ⟨4381,0,0,4317,-9549⟩)) (.branch (.leaf ⟨4381,0,0,3957,-9355⟩) (.leaf ⟨4381,0,0,4157,-9523⟩) (.leaf ⟨4381,0,0,4311,-9296⟩) (.leaf ⟨4381,0,0,4516,-9451⟩)) (.branch (.leaf ⟨4381,0,0,4401,-9557⟩) (.leaf ⟨4381,0,0,4672,-9498⟩) (.leaf ⟨4381,0,0,4757,-9480⟩) (.leaf ⟨4381,0,0,5015,-9425⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02111 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1024,1152⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,5279,-9330⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02112 : BoxCovered ⟨⟨-2560,-2304⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,4657,-9217⟩) (.leaf ⟨4381,0,0,4865,-9357⟩) (.leaf ⟨4381,0,0,4993,-9116⟩) (.leaf ⟨4381,0,0,5202,-9240⟩)) (.branch (.leaf ⟨4381,0,0,5100,-9380⟩) (.leaf ⟨4381,0,0,5346,-9328⟩) (.leaf ⟨4381,0,0,5430,-9257⟩) (.leaf ⟨4381,0,0,5663,-9207⟩)) (.branch (.leaf ⟨4381,-3473,173,5318,-8993⟩) (.leaf ⟨4381,0,0,5527,-9100⟩) (.leaf ⟨4380,-3489,142,5631,-8850⟩) (.leaf ⟨4381,0,0,5837,-8935⟩)) (.branch (.leaf ⟨4381,0,0,5746,-9109⟩) (.leaf ⟨4381,0,0,5965,-9061⟩) (.leaf ⟨4381,0,0,6046,-8936⟩) (.leaf ⟨4381,0,0,6250,-8889⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02113 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1152,1280⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,5592,-9243⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,5892,-9131⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,6176,-8994⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,6443,-8831⟩) (.leaf ⟨4381,0,0,6628,-8790⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02120 : BoxCovered ⟨⟨-3072,-2816⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4356,-2671,952,5129,-5854⟩) (.leaf ⟨4360,-2963,655,5152,-6235⟩) (.leaf ⟨4352,-2931,669,5316,-5841⟩) (.leaf ⟨4357,-3120,501,5354,-6213⟩)) (.branch (.leaf ⟨4364,-3151,487,5189,-6637⟩) (.leaf ⟨4367,-3272,382,5245,-7056⟩) (.leaf ⟨4361,-3242,399,5407,-6606⟩) (.leaf ⟨4365,-3325,325,5479,-7011⟩)) (.branch (.leaf ⟨4349,-3080,514,5501,-5820⟩) (.leaf ⟨4354,-3201,415,5552,-6184⟩) (.leaf ⟨4346,-3148,432,5682,-5792⟩) (.leaf ⟨4351,-3232,363,5747,-6147⟩)) (.branch (.leaf ⟨4359,-3285,343,5620,-6565⟩) (.leaf ⟨4363,-3348,283,5708,-6955⟩) (.leaf ⟨4356,-3297,303,5830,-6515⟩) (.leaf ⟨4360,-3350,248,5932,-6887⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02121 : BoxCovered ⟨⟨-2816,-2560⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4370,-3354,308,5324,-7479⟩) (.leaf ⟨4373,-3412,248,5432,-7886⟩) (.leaf ⟨4368,-3385,265,5575,-7416⟩) (.leaf ⟨4371,-3429,212,5698,-7796⟩)) (.branch (.leaf ⟨4375,-3452,197,5571,-8244⟩) (.leaf ⟨4378,-3478,153,5740,-8515⟩) (.leaf ⟨4374,-3460,166,5850,-8120⟩) (.leaf ⟨4377,-3478,123,6026,-8356⟩)) (.branch (.leaf ⟨4366,-3396,230,5819,-7338⟩) (.leaf ⟨4370,-3432,181,5957,-7688⟩) (.branch (.leaf ⟨4328,-3385,218,5961,-7201⟩) (.leaf ⟨4331,-3404,193,6028,-7381⟩) (.leaf ⟨4326,-3381,202,6077,-7157⟩) (.leaf ⟨4330,-3399,178,6147,-7330⟩)) (.branch (.leaf ⟨4334,-3420,170,6101,-7551⟩) (.leaf ⟨4337,-3433,147,6180,-7705⟩) (.leaf ⟨4333,-3414,154,6223,-7491⟩) (.leaf ⟨4336,-3426,131,6304,-7636⟩))) (.branch (.branch (.leaf ⟨4342,-3453,154,6005,-7985⟩) (.leaf ⟨4345,-3462,132,6091,-8118⟩) (.leaf ⟨4341,-3449,139,6136,-7916⟩) (.leaf ⟨4344,-3457,117,6223,-8039⟩)) (.branch (.leaf ⟨4348,-3469,111,6181,-8227⟩) (.leaf ⟨4350,-3473,91,6275,-8312⟩) (.leaf ⟨4347,-3463,96,6314,-8138⟩) (.leaf ⟨4350,-3465,76,6408,-8211⟩)) (.branch (.leaf ⟨4340,-3443,124,6264,-7841⟩) (.leaf ⟨4343,-3450,102,6353,-7955⟩) (.leaf ⟨4340,-3435,109,6390,-7760⟩) (.leaf ⟨4343,-3441,87,6479,-7862⟩)) (.branch (.leaf ⟨4346,-3454,81,6444,-8043⟩) (.leaf ⟨4349,-3454,61,6536,-8106⟩) (.leaf ⟨4346,-3443,65,6570,-7940⟩) (.leaf ⟨4349,-3441,44,6661,-7992⟩)))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.leaf ⟨4380,-3492,113,5931,-8681⟩) (.leaf ⟨4381,0,0,6131,-8745⟩) (.leaf ⟨4379,-3485,85,6216,-8489⟩) (.leaf ⟨4381,-3479,50,6407,-8528⟩)) (.branch (.leaf ⟨4381,0,0,6328,-8737⟩) (.leaf ⟨4381,0,0,6515,-8691⟩) (.leaf ⟨4381,0,0,6590,-8510⟩) (.leaf ⟨4381,0,0,6760,-8464⟩)) (.branch (.branch (.leaf ⟨4353,-3473,72,6370,-8368⟩) (.leaf ⟨4355,-3471,54,6465,-8402⟩) (.leaf ⟨4352,-3463,57,6501,-8261⟩) (.leaf ⟨4355,-3459,38,6594,-8285⟩)) (.branch (.leaf ⟨4357,-3465,36,6559,-8415⟩) (.leaf ⟨4360,-3457,20,6649,-8408⟩) (.leaf ⟨4357,-3451,20,6685,-8292⟩) (.leaf ⟨4359,-3440,3,6771,-8283⟩)) (.branch (.leaf ⟨4352,-3451,41,6628,-8145⟩) (.leaf ⟨4354,-3444,21,6718,-8164⟩) (.leaf ⟨4351,-3436,24,6750,-8024⟩) (.leaf ⟨4354,-3427,4,6837,-8032⟩)) (.branch (.leaf ⟨4357,-3435,3,6805,-8161⟩) (.leaf ⟨4359,-3421,-14,6887,-8147⟩) (.leaf ⟨4357,-3415,-15,6919,-8023⟩) (.leaf ⟨4359,-3399,-33,6997,-8004⟩))) (.branch (.branch (.leaf ⟨4362,-3445,4,6737,-8390⟩) (.leaf ⟨4364,-3430,-10,6819,-8365⟩) (.leaf ⟨4362,-3426,-12,6854,-8259⟩) (.leaf ⟨4364,-3409,-27,6932,-8233⟩)) (.leaf ⟨4381,0,0,6979,-8209⟩) (.branch (.leaf ⟨4362,-3405,-30,6965,-8121⟩) (.leaf ⟨4364,-3385,-45,7037,-8093⟩) (.leaf ⟨4362,-3380,-49,7069,-7975⟩) (.leaf ⟨4364,-3358,-65,7136,-7945⟩)) (.branch (.leaf ⟨4366,-3362,-58,7106,-8063⟩) (.leaf ⟨4368,-3336,-70,7169,-8036⟩) (.leaf ⟨4366,-3332,-79,7199,-7915⟩) (.leaf ⟨4368,-3303,-91,7256,-7889⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02131 : BoxCovered ⟨⟨-2304,-2048⟩,⟨1280,1408⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,6690,-8641⟩) (.leaf ⟨4381,0,0,6856,-8613⟩) (.leaf ⟨4381,0,0,6915,-8423⟩) (.leaf ⟨4381,0,0,7062,-8407⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,7115,-8175⟩) (.leaf ⟨4381,0,0,7242,-8172⟩) (.leaf ⟨4381,0,0,7286,-7897⟩) (.leaf ⟨4381,0,0,7392,-7906⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,7497,-7958⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.leaf ⟨4135,-418,2370,5919,-2970⟩) (.leaf ⟨4173,-480,2538,5929,-3112⟩) (.leaf ⟨4147,-499,2339,5987,-2965⟩) (.leaf ⟨4185,-567,2504,6003,-3105⟩)) (.branch (.leaf ⟨4211,-549,2720,5945,-3266⟩) (.leaf ⟨4235,-2035,1062,5966,-3432⟩) (.leaf ⟨4213,-2006,966,6024,-3256⟩) (.leaf ⟨4227,-2246,752,6051,-3419⟩)) (.branch (.outside) (.leaf ⟨4190,-2079,744,6075,-3094⟩) (.outside) (.branch (.leaf ⟨4079,-2038,717,6121,-3050⟩) (.leaf ⟨4089,-2087,696,6135,-3120⟩) (.leaf ⟨4074,-2027,693,6156,-3043⟩) (.leaf ⟨4084,-2076,671,6171,-3112⟩))) (.branch (.leaf ⟨4204,-2178,698,6102,-3242⟩) (.leaf ⟨4218,-2275,649,6135,-3402⟩) (.leaf ⟨4195,-2154,649,6178,-3226⟩) (.leaf ⟨4209,-2250,601,6217,-3383⟩))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.leaf ⟨4248,-2318,794,5994,-3611⟩) (.leaf ⟨4260,-2517,635,6028,-3803⟩) (.leaf ⟨4240,-2396,644,6085,-3594⟩) (.leaf ⟨4252,-2489,589,6126,-3783⟩)) (.branch (.leaf ⟨4271,-2608,578,6071,-4009⟩) (.leaf ⟨4281,-2695,519,6121,-4230⟩) (.leaf ⟨4263,-2579,533,6176,-3986⟩) (.leaf ⟨4274,-2666,476,6234,-4202⟩)) (.branch (.leaf ⟨4231,-2369,597,6175,-3574⟩) (.leaf ⟨4244,-2461,544,6223,-3759⟩) (.leaf ⟨4223,-2343,551,6263,-3551⟩) (.branch (.leaf ⟨4153,-2419,523,6280,-3693⟩) (.leaf ⟨4161,-2464,496,6309,-3787⟩) (.leaf ⟨4149,-2405,500,6326,-3678⟩) (.leaf ⟨4157,-2450,474,6356,-3772⟩))) (.branch (.leaf ⟨4256,-2551,489,6279,-3958⟩) (.branch (.leaf ⟨4193,-2624,458,6300,-4124⟩) (.leaf ⟨4201,-2667,430,6334,-4235⟩) (.leaf ⟨4189,-2610,437,6354,-4108⟩) (.leaf ⟨4197,-2653,409,6390,-4217⟩)) (.branch (.leaf ⟨4170,-2508,469,6339,-3885⟩) (.leaf ⟨4178,-2553,442,6372,-3986⟩) (.leaf ⟨4166,-2495,447,6389,-3869⟩) (.leaf ⟨4174,-2539,420,6424,-3969⟩)) (.branch (.leaf ⟨4186,-2596,415,6408,-4091⟩) (.leaf ⟨4194,-2639,388,6446,-4199⟩) (.leaf ⟨4182,-2582,393,6461,-4072⟩) (.leaf ⟨4190,-2625,366,6501,-4179⟩)))), by decide +kernel⟩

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
  ⟨(.branch (.outside) (.branch (.branch (.leaf ⟨4052,-2024,439,6500,-3078⟩) (.leaf ⟨4063,-2069,417,6531,-3144⟩) (.outside) (.leaf ⟨4058,-2058,395,6564,-3128⟩)) (.branch (.leaf ⟨4073,-2114,394,6563,-3213⟩) (.leaf ⟨4083,-2159,371,6598,-3285⟩) (.leaf ⟨4069,-2103,372,6598,-3196⟩) (.leaf ⟨4079,-2147,349,6634,-3266⟩)) (.branch (.outside) (.leaf ⟨4054,-2047,372,6597,-3112⟩) (.outside) (.leaf ⟨4050,-2036,350,6630,-3094⟩)) (.branch (.leaf ⟨4065,-2092,350,6632,-3178⟩) (.leaf ⟨4076,-2136,327,6670,-3247⟩) (.leaf ⟨4061,-2080,328,6666,-3160⟩) (.leaf ⟨4072,-2124,305,6705,-3228⟩))) (.outside) (.branch (.branch (.outside) (.leaf ⟨4046,-2025,328,6661,-3076⟩) (.outside) (.outside)) (.branch (.leaf ⟨4057,-2069,306,6699,-3141⟩) (.leaf ⟨4068,-2113,283,6739,-3208⟩) (.leaf ⟨4053,-2058,284,6732,-3121⟩) (.leaf ⟨4064,-2101,261,6773,-3187⟩)) (.outside) (.branch (.leaf ⟨4049,-2046,262,6763,-3101⟩) (.leaf ⟨4060,-2090,239,6806,-3165⟩) (.leaf ⟨4045,-2035,240,6795,-3080⟩) (.leaf ⟨4057,-2079,215,6838,-3143⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02222 : BoxCovered ⟨⟨-4096,-3840⟩,⟨1920,2048⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box02223 : BoxCovered ⟨⟨-3840,-3584⟩,⟨1920,2048⟩⟩ :=
  ⟨(.branch (.outside) (.branch (.outside) (.branch (.leaf ⟨4042,-2025,214,6825,-3058⟩) (.leaf ⟨4053,-2070,177,6870,-3120⟩) (.outside) (.leaf ⟨4048,-2068,96,6901,-3097⟩)) (.outside) (.branch (.outside) (.leaf ⟨4046,-2044,154,6932,-3073⟩) (.outside) (.leaf ⟨4043,-2032,133,6962,-3049⟩))) (.outside) (.outside)), by decide +kernel⟩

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
theorem box03200 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1536,1664⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03201 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1536,1664⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03202 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1664,1792⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03203 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1664,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03220 : BoxCovered ⟨⟨-2048,-1792⟩,⟨1792,1920⟩⟩ :=
  covered_branch box032200 box032201 box032202 box032203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box03221 : BoxCovered ⟨⟨-1792,-1536⟩,⟨1792,1920⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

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
theorem box0000 : BoxCovered ⟨⟨-4096,-3584⟩,⟨0,256⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3841,2196,78,3933,-85⟩) (.leaf ⟨3902,2533,91,3573,-95⟩) (.leaf ⟨3858,2184,233,3942,-254⟩) (.leaf ⟨3919,2519,273,3585,-286⟩)) (.branch (.leaf ⟨3965,2929,107,3167,-108⟩) (.leaf ⟨4029,2947,72,0,0⟩) (.leaf ⟨3982,2912,321,3181,-324⟩) (.leaf ⟨4044,2942,217,0,0⟩)) (.branch (.leaf ⟨3877,2160,387,3962,-421⟩) (.leaf ⟨3938,2490,453,3608,-474⟩) (.leaf ⟨3896,2123,538,3991,-587⟩) (.leaf ⟨3957,2447,630,3643,-661⟩)) (.branch (.leaf ⟨4000,2877,532,3209,-538⟩) (.leaf ⟨4062,2934,362,2755,-613⟩) (.leaf ⟨4019,2825,740,3250,-748⟩) (.leaf ⟨4082,3270,871,2804,-853⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0001 : BoxCovered ⟨⟨-3584,-3072⟩,⟨0,256⟩⟩ :=
  ⟨(.branch (.leaf ⟨4230,3398,157,1891,-304⟩) (.leaf ⟨4305,4059,173,0,0⟩) (.branch (.leaf ⟨4115,3232,383,0,0⟩) (.leaf ⟨4163,3547,404,0,0⟩) (.leaf ⟨4135,3220,537,2295,-979⟩) (.leaf ⟨4182,3536,565,0,0⟩)) (.leaf ⟨4349,4044,519,607,-1219⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0002 : BoxCovered ⟨⟨-4096,-3584⟩,⟨256,512⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3917,2075,685,4029,-750⟩) (.leaf ⟨3977,2390,802,3688,-843⟩) (.leaf ⟨3939,2016,828,4077,-909⟩) (.leaf ⟨3998,2319,969,3745,-1022⟩)) (.branch (.leaf ⟨4039,2757,942,3304,-955⟩) (.leaf ⟨4102,3189,1109,2869,-1088⟩) (.leaf ⟨4059,2673,1137,3371,-1156⟩) (.leaf ⟨4122,3088,1338,2949,-1317⟩)) (.branch (.leaf ⟨3961,1946,965,4133,-1064⟩) (.leaf ⟨4019,2236,1129,3811,-1195⟩) (.branch (.leaf ⟨3831,1824,1023,4254,-1146⟩) (.leaf ⟨3859,1953,1106,4106,-1211⟩) (.leaf ⟨3838,1783,1084,4287,-1218⟩) (.leaf ⟨3866,1908,1172,4142,-1287⟩)) (.leaf ⟨4039,2141,1281,3888,-1362⟩)) (.branch (.leaf ⟨4080,2574,1324,3451,-1351⟩) (.leaf ⟨4142,2969,1557,3044,-1537⟩) (.leaf ⟨4100,2461,1502,3542,-1538⟩) (.leaf ⟨4162,2834,1765,3152,-1749⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0003 : BoxCovered ⟨⟨-3584,-3072⟩,⟨256,512⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4158,3203,691,2373,-1247⟩) (.leaf ⟨4204,3520,728,0,0⟩) (.leaf ⟨4185,3182,846,2469,-1508⟩) (.leaf ⟨4229,3500,890,1920,-1738⟩)) (.branch (.leaf ⟨4245,3852,762,0,0⟩) (.leaf ⟨4281,4199,794,0,0⟩) (.leaf ⟨4268,3834,932,0,0⟩) (.leaf ⟨4303,4181,971,0,0⟩)) (.branch (.leaf ⟨4205,3432,1836,2582,-1760⟩) (.leaf ⟨4257,3477,1054,2056,-2026⟩) (.leaf ⟨4225,3269,2080,2712,-2000⟩) (.leaf ⟨4286,3764,2449,2211,-2300⟩)) (.branch (.leaf ⟨4295,3812,1103,1453,-2347⟩) (.leaf ⟨4327,4160,1148,758,-2735⟩) (.leaf ⟨4324,3787,1274,1640,-2661⟩) (.leaf ⟨4354,4137,1326,984,-3097⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0020 : BoxCovered ⟨⟨-4096,-3584⟩,⟨512,768⟩⟩ :=
  covered_branch box00200 box00201 box00202 box00203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0021 : BoxCovered ⟨⟨-3584,-3072⟩,⟨512,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4245,3088,2307,2856,-2228⟩) (.leaf ⟨4305,3549,2716,2384,-2560⟩) (.branch (.leaf ⟨4103,2840,2368,3078,-2311⟩) (.leaf ⟨4135,3045,2570,2867,-2473⟩) (.leaf ⟨4109,2742,2465,3157,-2412⟩) (.leaf ⟨4141,2937,2674,2953,-2579⟩)) (.leaf ⟨4323,3313,2961,2574,-2802⟩)) (.branch (.leaf ⟨4355,3758,1447,1848,-2957⟩) (.leaf ⟨4381,0,0,1236,-3437⟩) (.leaf ⟨4376,3695,3404,2075,-3233⟩) (.leaf ⟨4381,0,0,1509,-3751⟩)) (.branch (.branch (.leaf ⟨4115,2640,2557,3238,-2509⟩) (.leaf ⟨4147,2826,2773,3042,-2683⟩) (.leaf ⟨4120,2534,2645,3323,-2603⟩) (.leaf ⟨4152,2710,2868,3134,-2782⟩)) (.branch (.leaf ⟨4179,3023,3008,2834,-2872⟩) (.leaf ⟨4211,3223,3254,2613,-3079⟩) (.leaf ⟨4184,2897,3109,2934,-2977⟩) (.leaf ⟨4216,3086,3363,2723,-3190⟩)) (.branch (.leaf ⟨4126,2426,2728,3411,-2694⟩) (.leaf ⟨4158,2592,2957,3229,-2877⟩) (.leaf ⟨4131,2315,2806,3501,-2781⟩) (.leaf ⟨4163,2470,3040,3327,-2968⟩)) (.branch (.leaf ⟨4190,2767,3204,3038,-3077⟩) (.leaf ⟨4222,2944,3465,2836,-3296⟩) (.leaf ⟨4195,2634,3294,3144,-3173⟩) (.leaf ⟨4227,2798,3560,2952,-3398⟩))) (.branch (.branch (.leaf ⟨4241,3405,3495,2379,-3305⟩) (.leaf ⟨4268,3529,3688,2130,-3553⟩) (.leaf ⟨4247,3256,3611,2499,-3423⟩) (.leaf ⟨4273,3371,3813,2262,-3678⟩)) (.leaf ⟨4381,0,0,1802,-4039⟩) (.branch (.leaf ⟨4252,3102,3719,2623,-3536⟩) (.leaf ⟨4279,3206,3928,2397,-3797⟩) (.leaf ⟨4257,2943,3819,2749,-3642⟩) (.leaf ⟨4284,3034,4032,2535,-3910⟩)) (.leaf ⟨4381,0,0,2112,-4299⟩))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,534,-4017⟩) (.leaf ⟨4381,0,0,-272,-4723⟩) (.leaf ⟨4381,0,0,866,-4376⟩) (.leaf ⟨4381,0,0,133,-5134⟩)) (.branch (.leaf ⟨4381,0,0,-1193,-5582⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,-695,-6053⟩) (.leaf ⟨4381,0,0,-1533,-7070⟩)) (.branch (.leaf ⟨4381,0,0,1220,-4703⟩) (.leaf ⟨4381,0,0,563,-5505⟩) (.leaf ⟨4381,0,0,1593,-4994⟩) (.leaf ⟨4381,0,0,1014,-5832⟩)) (.branch (.leaf ⟨4381,0,0,-168,-6472⟩) (.leaf ⟨4381,0,0,-886,-7537⟩) (.leaf ⟨4381,0,0,383,-6835⟩) (.leaf ⟨4381,0,0,-213,-7933⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0031 : BoxCovered ⟨⟨-2560,-2048⟩,⟨512,768⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,-449,-8697⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0032 : BoxCovered ⟨⟨-3072,-2560⟩,⟨768,1024⟩⟩ :=
  covered_branch box00320 box00321 box00322 box00323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0033 : BoxCovered ⟨⟨-2560,-2048⟩,⟨768,1024⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,352,-9032⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,1156,-9281⟩) (.leaf ⟨4381,0,0,1606,-9404⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4381,0,0,1701,-9282⟩) (.leaf ⟨4381,0,0,1836,-9497⟩) (.leaf ⟨4381,0,0,2088,-9345⟩) (.leaf ⟨4381,0,0,2238,-9556⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,2472,-9388⟩) (.leaf ⟨4381,0,0,2635,-9592⟩) (.leaf ⟨4381,0,0,2852,-9410⟩) (.leaf ⟨4381,0,0,3026,-9608⟩)) (.branch (.leaf ⟨4381,0,0,2882,-9639⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,3275,-9652⟩) (.leaf ⟨4381,0,0,0,0⟩))) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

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
theorem box0320 : BoxCovered ⟨⟨-2048,-1536⟩,⟨1536,1792⟩⟩ :=
  covered_branch box03200 box03201 box03202 box03203

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0321 : BoxCovered ⟨⟨-1536,-1024⟩,⟨1536,1792⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0322 : BoxCovered ⟨⟨-2048,-1536⟩,⟨1792,2048⟩⟩ :=
  covered_branch box03220 box03221 box03222 box03223

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box0323 : BoxCovered ⟨⟨-1536,-1024⟩,⟨1792,2048⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,193,-7472⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,-343,-7339⟩) (.leaf ⟨4381,0,0,-530,-8254⟩) (.leaf ⟨4381,0,0,-861,-7203⟩) (.leaf ⟨4381,0,0,-1025,-8115⟩)) (.branch (.leaf ⟨4381,0,0,-715,-9215⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,-1181,-9069⟩) (.leaf ⟨4381,0,0,-1332,-10064⟩))) (.branch (.leaf ⟨4381,0,0,-553,-12026⟩) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4376,3815,5799,0,0⟩) (.leaf ⟨4376,3916,5596,0,0⟩) (.leaf ⟨4371,3765,5760,0,0⟩)) (.leaf ⟨4381,0,0,-1676,-13987⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box000 : BoxCovered ⟨⟨-4096,-3072⟩,⟨0,512⟩⟩ :=
  covered_branch box0000 box0001 box0002 box0003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box001 : BoxCovered ⟨⟨-3072,-2048⟩,⟨0,512⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4362,4780,188,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.branch (.leaf ⟨4313,4559,826,0,0⟩) (.leaf ⟨4340,4908,952,0,0⟩) (.leaf ⟨4333,4541,1010,0,0⟩) (.leaf ⟨4357,4790,1390,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4355,4521,1193,0,0⟩) (.leaf ⟨4375,4592,1892,0,0⟩) (.leaf ⟨4375,4204,2587,229,-3626⟩) (.leaf ⟨4381,0,0,-645,-4271⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box031 : BoxCovered ⟨⟨-1024,0⟩,⟨1024,1536⟩⟩ :=
  ⟨(.leaf ⟨4381,0,0,0,0⟩), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box032 : BoxCovered ⟨⟨-2048,-1024⟩,⟨1536,2048⟩⟩ :=
  covered_branch box0320 box0321 box0322 box0323

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box033 : BoxCovered ⟨⟨-1024,0⟩,⟨1536,2048⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4371,-4111,17,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4376,-4114,29,0,0⟩)) (.leaf ⟨4375,-4084,16,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,-4116,46,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4374,-1132,3646,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4371,-568,4332,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box00 : BoxCovered ⟨⟨-4096,-2048⟩,⟨0,1024⟩⟩ :=
  covered_branch box000 box001 box002 box003

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box01 : BoxCovered ⟨⟨-2048,0⟩,⟨0,1024⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4361,-4096,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩)), by decide +kernel⟩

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

end EHP.Certificates.SepticCriticalPairs.SmallTop
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.SmallTop.caps j := by unfold EHP.Certificates.SepticCriticalPairs.SmallTop.caps; split <;> norm_num
  have inside : (⟨⟨-4096,0⟩,⟨0,2048⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    simp only [IntRectangle.Contains,IntSpan.Contains,base, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, zero_add, add_zero, Int.cast_ofNat, Int.cast_neg]
    exact ⟨⟨by simpa only [Nat.cast_ofNat, Int.cast_zero] using xlo, by simpa only [Nat.cast_ofNat, Int.cast_zero] using xhi⟩, ⟨by simpa only [Nat.cast_ofNat, Int.cast_zero] using ylo, by simpa only [Nat.cast_ofNat, Int.cast_zero] using yhi⟩⟩
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.SmallTop.box0
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.SmallTop.caps, Finset.sum_range_succ] at h ⊢
  exact h

