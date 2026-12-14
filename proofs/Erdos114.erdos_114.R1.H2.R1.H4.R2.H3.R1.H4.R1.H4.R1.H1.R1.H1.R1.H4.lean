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
theorem box31220 : BoxCovered ⟨⟨2048,2304⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.leaf ⟨4023,3449,1788,-4280,-3728⟩) (.branch (.leaf ⟨3784,3096,2040,-5311,-5808⟩) (.leaf ⟨3768,2843,2137,-5177,-5889⟩) (.leaf ⟨3774,3042,1915,-5267,-5742⟩) (.leaf ⟨3758,2799,2014,-5140,-5824⟩)) (.branch (.leaf ⟨3794,3459,1528,-5462,-5467⟩) (.leaf ⟨3779,3222,1673,-5341,-5582⟩) (.leaf ⟨3783,3381,1412,-5400,-5409⟩) (.leaf ⟨3769,3155,1557,-5288,-5524⟩)) (.branch (.leaf ⟨3764,2986,1795,-5221,-5681⟩) (.leaf ⟨3749,2754,1897,-5103,-5764⟩) (.leaf ⟨3754,2930,1681,-5176,-5623⟩) (.leaf ⟨3740,2708,1784,-5065,-5707⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31221 : BoxCovered ⟨⟨2304,2560⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3750,2595,2213,-5047,-5954⟩) (.leaf ⟨3732,2354,2269,-4921,-6005⟩) (.leaf ⟨3742,2561,2093,-5017,-5892⟩) (.leaf ⟨3724,2330,2153,-4898,-5945⟩)) (.branch (.leaf ⟨3713,2121,2307,-4800,-6044⟩) (.leaf ⟨3693,1897,2329,-4685,-6070⟩) (.leaf ⟨3705,2105,2195,-4783,-5986⟩) (.leaf ⟨3686,1889,2221,-4674,-6015⟩)) (.branch (.leaf ⟨3733,2526,1978,-4987,-5833⟩) (.leaf ⟨3716,2303,2041,-4874,-5888⟩) (.leaf ⟨3724,2489,1868,-4955,-5777⟩) (.leaf ⟨3708,2276,1933,-4849,-5834⟩)) (.branch (.leaf ⟨3698,2088,2087,-4765,-5931⟩) (.leaf ⟨3679,1879,2117,-4661,-5963⟩) (.leaf ⟨3690,2068,1983,-4746,-5879⟩) (.leaf ⟨3672,1867,2016,-4647,-5914⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31222 : BoxCovered ⟨⟨2048,2304⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3772,3303,1302,-5339,-5356⟩) (.leaf ⟨3758,3088,1447,-5235,-5470⟩) (.leaf ⟨3761,3225,1197,-5279,-5306⟩) (.leaf ⟨3748,3021,1342,-5182,-5419⟩)) (.branch (.leaf ⟨3744,2873,1571,-5130,-5569⟩) (.leaf ⟨3730,2661,1676,-5026,-5653⟩) (.leaf ⟨3734,2816,1467,-5084,-5518⟩) (.leaf ⟨3720,2613,1573,-4987,-5603⟩)) (.branch (.leaf ⟨3749,3147,1098,-5218,-5259⟩) (.leaf ⟨3737,2953,1242,-5129,-5372⟩) (.leaf ⟨3738,3071,1004,-5159,-5217⟩) (.leaf ⟨3726,2886,1147,-5076,-5329⟩)) (.branch (.leaf ⟨3724,2758,1367,-5038,-5471⟩) (.leaf ⟨3710,2564,1474,-4947,-5556⟩) (.leaf ⟨3714,2701,1272,-4992,-5427⟩) (.leaf ⟨3701,2515,1379,-4908,-5513⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31223 : BoxCovered ⟨⟨2304,2560⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3715,2451,1762,-4923,-5725⟩) (.leaf ⟨3699,2246,1830,-4823,-5783⟩) (.leaf ⟨3706,2412,1660,-4891,-5675⟩) (.leaf ⟨3691,2216,1731,-4796,-5735⟩)) (.branch (.leaf ⟨3682,2046,1882,-4726,-5830⟩) (.leaf ⟨3665,1853,1919,-4632,-5867⟩) (.leaf ⟨3675,2023,1786,-4705,-5784⟩) (.leaf ⟨3658,1837,1826,-4616,-5822⟩)) (.branch (.leaf ⟨3697,2372,1563,-4857,-5629⟩) (.leaf ⟨3682,2184,1635,-4769,-5690⟩) (.leaf ⟨3687,2332,1469,-4824,-5586⟩) (.leaf ⟨3673,2151,1544,-4741,-5648⟩)) (.branch (.leaf ⟨3667,1999,1693,-4683,-5740⟩) (.leaf ⟨3650,1819,1736,-4599,-5780⟩) (.leaf ⟨3658,1973,1603,-4660,-5699⟩) (.leaf ⟨3642,1800,1649,-4582,-5740⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31230 : BoxCovered ⟨⟨2560,2816⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3672,1683,2335,-4575,-6086⟩) (.leaf ⟨3650,1478,2329,-4472,-6091⟩) (.leaf ⟨3666,1682,2232,-4569,-6034⟩) (.leaf ⟨3644,1484,2230,-4471,-6043⟩)) (.branch (.leaf ⟨3627,1284,2310,-4376,-6088⟩) (.leaf ⟨3603,1100,2280,-4286,-6077⟩) (.leaf ⟨3622,1295,2216,-4379,-6042⟩) (.leaf ⟨3599,1116,2192,-4293,-6034⟩)) (.branch (.leaf ⟨3660,1679,2133,-4562,-5984⟩) (.leaf ⟨3639,1487,2135,-4468,-5996⟩) (.leaf ⟨3653,1673,2036,-4553,-5937⟩) (.leaf ⟨3633,1487,2043,-4464,-5952⟩)) (.branch (.leaf ⟨3617,1304,2126,-4380,-5999⟩) (.leaf ⟨3594,1130,2106,-4298,-5994⟩) (.leaf ⟨3612,1310,2038,-4380,-5957⟩) (.leaf ⟨3590,1141,2023,-4302,-5955⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31231 : BoxCovered ⟨⟨2816,3072⟩,⟨2816,2944⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3581,927,2240,-4204,-6058⟩) (.leaf ⟨3558,764,2192,-4128,-6033⟩) (.leaf ⟨3576,948,2157,-4214,-6019⟩) (.leaf ⟨3553,789,2115,-4141,-5998⟩)) (.branch (.leaf ⟨3534,612,2137,-4058,-6003⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3571,966,2077,-4222,-5982⟩) (.leaf ⟨3549,811,2039,-4152,-5964⟩) (.leaf ⟨3567,982,1998,-4229,-5946⟩) (.leaf ⟨3544,831,1965,-4162,-5931⟩)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31232 : BoxCovered ⟨⟨2560,2816⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3647,1666,1943,-4543,-5893⟩) (.leaf ⟨3627,1486,1953,-4458,-5909⟩) (.leaf ⟨3640,1656,1853,-4532,-5850⟩) (.leaf ⟨3621,1483,1867,-4452,-5869⟩)) (.branch (.leaf ⟨3607,1314,1953,-4379,-5918⟩) (.leaf ⟨3585,1150,1942,-4304,-5918⟩) (.leaf ⟨3601,1316,1870,-4376,-5880⟩) (.leaf ⟨3580,1157,1863,-4305,-5883⟩)) (.branch (.leaf ⟨3633,1645,1766,-4520,-5810⟩) (.leaf ⟨3614,1477,1783,-4444,-5831⟩) (.leaf ⟨3626,1633,1682,-4506,-5772⟩) (.leaf ⟨3608,1471,1702,-4435,-5795⟩)) (.branch (.leaf ⟨3595,1316,1790,-4372,-5844⟩) (.leaf ⟨3575,1162,1787,-4304,-5850⟩) (.leaf ⟨3589,1315,1712,-4367,-5810⟩) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box31233 : BoxCovered ⟨⟨2816,3072⟩,⟨2944,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3563,995,1921,-4234,-5912⟩) (.outside) (.outside) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32110 : BoxCovered ⟨⟨1536,1792⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.leaf ⟨4025,4011,-803,-3013,-2504⟩) (.leaf ⟨3957,3782,-275,-3266,-2841⟩) (.leaf ⟨4013,3723,-887,-2854,-2648⟩) (.leaf ⟨3947,3541,-364,-3107,-2951⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32111 : BoxCovered ⟨⟨1792,2048⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.leaf ⟨3921,3517,221,-3452,-3170⟩) (.branch (.leaf ⟨3749,3334,571,-5242,-4916⟩) (.leaf ⟨3738,3167,753,-5173,-5054⟩) (.leaf ⟨3737,3240,491,-5170,-4885⟩) (.leaf ⟨3727,3082,670,-5108,-5020⟩)) (.leaf ⟨3891,3303,77,-3299,-3250⟩) (.branch (.leaf ⟨3724,3147,415,-5100,-4857⟩) (.leaf ⟨3715,2998,591,-5044,-4990⟩) (.leaf ⟨3712,3056,343,-5031,-4832⟩) (.leaf ⟨3703,2916,517,-4981,-4962⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32112 : BoxCovered ⟨⟨1536,1792⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3841,3549,-1073,-5016,-3800⟩) (.leaf ⟨3814,3486,-808,-5057,-3996⟩) (.leaf ⟨3832,3414,-1099,-4912,-3809⟩) (.leaf ⟨3806,3359,-841,-4961,-4000⟩)) (.branch (.leaf ⟨3786,3406,-557,-5064,-4182⟩) (.leaf ⟨3758,3313,-323,-5053,-4357⟩) (.leaf ⟨3779,3287,-599,-4975,-4180⟩) (.leaf ⟨3750,3202,-371,-4970,-4349⟩)) (.branch (.leaf ⟨3823,3284,-1120,-4810,-3820⟩) (.leaf ⟨3797,3235,-872,-4869,-4005⟩) (.leaf ⟨3814,3159,-1139,-4710,-3833⟩) (.leaf ⟨3789,3116,-898,-4778,-4013⟩)) (.branch (.leaf ⟨3771,3171,-636,-4889,-4180⟩) (.leaf ⟨3743,3093,-415,-4889,-4344⟩) (.leaf ⟨3763,3059,-670,-4805,-4182⟩) (.leaf ⟨3736,2988,-455,-4811,-4342⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32113 : BoxCovered ⟨⟨1792,2048⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.leaf ⟨3868,3101,-31,-3158,-3333⟩) (.branch (.leaf ⟨3700,2967,275,-4963,-4810⟩) (.leaf ⟨3691,2835,447,-4920,-4938⟩) (.leaf ⟨3687,2879,210,-4897,-4791⟩) (.leaf ⟨3679,2756,380,-4859,-4916⟩)) (.branch (.leaf ⟨3714,3003,-208,-4879,-4498⟩) (.leaf ⟨3685,2903,-16,-4859,-4642⟩) (.leaf ⟨3707,2905,-254,-4805,-4491⟩) (.leaf ⟨3679,2812,-67,-4791,-4631⟩)) (.branch (.leaf ⟨3674,2793,148,-4832,-4775⟩) (.leaf ⟨3667,2677,323,-4800,-4897⟩) (.leaf ⟨3662,2709,89,-4769,-4761⟩) (.leaf ⟨3654,2601,257,-4742,-4881⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32130 : BoxCovered ⟨⟨1536,1792⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3805,3037,-1155,-4611,-3848⟩) (.leaf ⟨3780,3001,-922,-4690,-4022⟩) (.leaf ⟨3796,2920,-1168,-4513,-3864⟩) (.leaf ⟨3772,2889,-943,-4603,-4034⟩)) (.branch (.leaf ⟨3755,2950,-701,-4723,-4187⟩) (.leaf ⟨3728,2885,-492,-4735,-4342⟩) (.leaf ⟨3747,2844,-728,-4644,-4194⟩) (.leaf ⟨3720,2785,-526,-4661,-4344⟩)) (.branch (.leaf ⟨3787,2807,-1178,-4416,-3881⟩) (.leaf ⟨3763,2781,-960,-4519,-4047⟩) (.leaf ⟨3778,2697,-1186,-4319,-3900⟩) (.leaf ⟨3755,2676,-976,-4435,-4062⟩)) (.branch (.leaf ⟨3739,2741,-753,-4566,-4202⟩) (.leaf ⟨3713,2689,-556,-4589,-4348⟩) (.leaf ⟨3731,2642,-775,-4491,-4213⟩) (.leaf ⟨3705,2595,-584,-4518,-4354⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32131 : BoxCovered ⟨⟨1792,2048⟩,⟨3328,3456⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3700,2809,-297,-4734,-4487⟩) (.leaf ⟨3672,2723,-114,-4724,-4623⟩) (.leaf ⟨3693,2716,-336,-4664,-4485⟩) (.leaf ⟨3665,2636,-158,-4659,-4618⟩)) (.branch (.leaf ⟨3649,2626,31,-4708,-4750⟩) (.leaf ⟨3642,2526,199,-4685,-4867⟩) (.leaf ⟨3638,2548,7,-4647,-4741⟩) (.leaf ⟨3630,2452,144,-4629,-4856⟩)) (.branch (.leaf ⟨3686,2625,-372,-4597,-4485⟩) (.leaf ⟨3659,2551,-199,-4596,-4614⟩) (.leaf ⟨3679,2537,-405,-4531,-4488⟩) (.leaf ⟨3652,2469,-236,-4535,-4613⟩)) (.branch (.leaf ⟨3630,2469,-37,-4589,-4735⟩) (.leaf ⟨3617,2380,90,-4575,-4846⟩) (.leaf ⟨3624,2393,-79,-4531,-4730⟩) (.leaf ⟨3605,2309,38,-4522,-4839⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32132 : BoxCovered ⟨⟨1536,1792⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3769,2591,-1192,-4222,-3919⟩) (.leaf ⟨3746,2575,-988,-4353,-4077⟩) (.leaf ⟨3759,2489,-1195,-4125,-3938⟩) (.leaf ⟨3737,2477,-999,-4273,-4094⟩)) (.branch (.leaf ⟨3722,2545,-794,-4417,-4225⟩) (.leaf ⟨3698,2504,-609,-4450,-4362⟩) (.leaf ⟨3714,2452,-811,-4346,-4238⟩) (.leaf ⟨3690,2415,-632,-4384,-4372⟩)) (.branch (.leaf ⟨3750,2391,-1197,-4028,-3958⟩) (.leaf ⟨3729,2383,-1007,-4193,-4112⟩) (.leaf ⟨3741,2296,-1197,-3933,-3979⟩) (.leaf ⟨3720,2291,-1014,-4115,-4131⟩)) (.branch (.leaf ⟨3706,2362,-825,-4275,-4253⟩) (.leaf ⟨3682,2329,-652,-4319,-4383⟩) (.leaf ⟨3698,2274,-838,-4207,-4269⟩) (.leaf ⟨3674,2246,-670,-4257,-4396⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32133 : BoxCovered ⟨⟨1792,2048⟩,⟨3456,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3672,2451,-435,-4467,-4492⟩) (.leaf ⟨3645,2389,-271,-4475,-4614⟩) (.leaf ⟨3665,2367,-462,-4405,-4498⟩) (.leaf ⟨3638,2310,-303,-4417,-4616⟩)) (.branch (.leaf ⟨3618,2318,-118,-4475,-4728⟩) (.leaf ⟨3593,2240,25,-4470,-4834⟩) (.leaf ⟨3611,2245,-154,-4421,-4727⟩) (.leaf ⟨3584,2172,-15,-4419,-4831⟩)) (.branch (.leaf ⟨3657,2286,-487,-4345,-4505⟩) (.leaf ⟨3632,2234,-332,-4360,-4620⟩) (.leaf ⟨3650,2208,-510,-4286,-4514⟩) (.leaf ⟨3625,2160,-359,-4305,-4626⟩)) (.branch (.leaf ⟨3605,2174,-187,-4368,-4729⟩) (.leaf ⟨3577,2106,-51,-4369,-4830⟩) (.leaf ⟨3598,2104,-218,-4316,-4732⟩) (.leaf ⟨3571,2042,-85,-4321,-4830⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32300 : BoxCovered ⟨⟨1024,1280⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.leaf ⟨3884,-420,-3168,-952,-3201⟩) (.leaf ⟨3861,106,-3059,-1356,-3263⟩) (.leaf ⟨3857,-445,-2916,-934,-3366⟩) (.leaf ⟨3825,31,-2832,-1299,-3413⟩)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32301 : BoxCovered ⟨⟨1280,1536⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3752,516,-2956,-1956,-3362⟩) (.leaf ⟨3758,767,-2807,-2435,-3493⟩) (.leaf ⟨3736,411,-2889,-1876,-3419⟩) (.leaf ⟨3742,691,-2723,-2334,-3536⟩)) (.branch (.leaf ⟨3760,1012,-2622,-2973,-3655⟩) (.leaf ⟨3752,2192,-1378,-3476,-3831⟩) (.leaf ⟨3745,922,-2559,-2865,-3688⟩) (.leaf ⟨3742,2101,-1368,-3369,-3856⟩)) (.branch (.leaf ⟨3719,398,-2758,-1806,-3477⟩) (.leaf ⟨3726,567,-2684,-2245,-3583⟩) (.leaf ⟨3703,321,-2678,-1744,-3537⟩) (.leaf ⟨3710,517,-2587,-2169,-3632⟩)) (.branch (.leaf ⟨3730,842,-2491,-2771,-3724⟩) (.leaf ⟨3732,1052,-2313,-3277,-3885⟩) (.leaf ⟨3714,769,-2420,-2698,-3764⟩) (.leaf ⟨3717,968,-2261,-3215,-3919⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32302 : BoxCovered ⟨⟨1024,1280⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.leaf ⟨3831,-462,-2685,-920,-3522⟩) (.branch (.leaf ⟨3681,-124,-2697,-1188,-3510⟩) (.leaf ⟨3678,92,-2642,-1402,-3544⟩) (.leaf ⟨3667,-145,-2593,-1169,-3582⟩) (.leaf ⟨3662,61,-2543,-1370,-3611⟩)) (.branch (.leaf ⟨3672,-575,-2527,-839,-3631⟩) (.leaf ⟨3664,-368,-2519,-991,-3638⟩) (.leaf ⟨3658,-574,-2425,-837,-3703⟩) (.leaf ⟨3650,-375,-2419,-984,-3709⟩)) (.branch (.leaf ⟨3654,-165,-2492,-1152,-3653⟩) (.leaf ⟨3646,32,-2448,-1341,-3679⟩) (.leaf ⟨3641,-182,-2396,-1137,-3723⟩) (.leaf ⟨3630,6,-2356,-1315,-3745⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32303 : BoxCovered ⟨⟨1280,1536⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3687,281,-2579,-1692,-3597⟩) (.leaf ⟨3694,507,-2468,-2110,-3683⟩) (.leaf ⟨3671,262,-2474,-1648,-3659⟩) (.leaf ⟨3678,456,-2385,-2071,-3737⟩)) (.branch (.leaf ⟨3699,704,-2348,-2648,-3808⟩) (.leaf ⟨3702,891,-2205,-3181,-3958⟩) (.leaf ⟨3684,643,-2276,-2634,-3856⟩) (.leaf ⟨3688,821,-2147,-3177,-4002⟩)) (.branch (.leaf ⟨3655,225,-2385,-1615,-3720⟩) (.leaf ⟨3663,411,-2303,-2066,-3794⟩) (.leaf ⟨3639,191,-2298,-1600,-3782⟩) (.leaf ⟨3647,368,-2224,-2134,-3856⟩)) (.branch (.leaf ⟨3669,588,-2204,-2674,-3911⟩) (.leaf ⟨3673,757,-2087,-3189,-4048⟩) (.leaf ⟨3654,537,-2134,-2744,-3967⟩) (.leaf ⟨3659,697,-2028,-3104,-4078⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32310 : BoxCovered ⟨⟨1536,1792⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3732,2204,-1195,-3841,-4001⟩) (.leaf ⟨3711,2203,-1018,-4040,-4151⟩) (.leaf ⟨3722,2116,-1192,-3756,-4024⟩) (.leaf ⟨3702,2117,-1021,-3971,-4173⟩)) (.branch (.leaf ⟨3689,2190,-848,-4142,-4286⟩) (.leaf ⟨3666,2165,-685,-4197,-4410⟩) (.leaf ⟨3681,2108,-857,-4080,-4305⟩) (.leaf ⟨3658,2087,-699,-4139,-4425⟩)) (.branch (.leaf ⟨3713,2030,-1187,-3681,-4050⟩) (.leaf ⟨3693,2035,-1022,-3907,-4196⟩) (.leaf ⟨3704,1948,-1181,-3621,-4079⟩) (.leaf ⟨3684,1955,-1022,-3852,-4222⟩)) (.branch (.leaf ⟨3672,2028,-863,-4022,-4325⟩) (.leaf ⟨3650,2011,-711,-4083,-4442⟩) (.leaf ⟨3664,1952,-869,-3967,-4347⟩) (.leaf ⟨3642,1938,-721,-4029,-4460⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32311 : BoxCovered ⟨⟨1792,2048⟩,⟨3584,3712⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3643,2131,-531,-4230,-4525⟩) (.leaf ⟨3618,2088,-384,-4252,-4634⟩) (.leaf ⟨3635,2057,-549,-4175,-4537⟩) (.leaf ⟨3611,2018,-407,-4200,-4643⟩)) (.branch (.leaf ⟨3592,2037,-246,-4266,-4736⟩) (.outside) (.leaf ⟨3586,1971,-273,-4217,-4742⟩) (.outside)) (.branch (.leaf ⟨3628,1985,-565,-4122,-4551⟩) (.leaf ⟨3604,1950,-427,-4149,-4653⟩) (.leaf ⟨3620,1915,-580,-4069,-4565⟩) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32312 : BoxCovered ⟨⟨1536,1792⟩,⟨3712,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3694,1869,-1174,-3579,-4112⟩) (.leaf ⟨3675,1879,-1021,-3802,-4250⟩) (.leaf ⟨3685,1792,-1166,-3543,-4146⟩) (.leaf ⟨3666,1804,-1018,-3741,-4275⟩)) (.branch (.leaf ⟨3655,1878,-872,-3910,-4369⟩) (.leaf ⟨3634,1867,-730,-3973,-4478⟩) (.outside) (.outside)) (.branch (.leaf ⟨3675,916,-1952,-3475,-4174⟩) (.outside) (.outside) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box32313 : BoxCovered ⟨⟨1792,2048⟩,⟨3712,3840⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33000 : BoxCovered ⟨⟨2048,2304⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3727,2994,915,-5100,-5178⟩) (.leaf ⟨3715,2819,1057,-5024,-5289⟩) (.leaf ⟨3716,2919,830,-5042,-5142⟩) (.leaf ⟨3705,2753,971,-4972,-5252⟩)) (.branch (.leaf ⟨3703,2643,1182,-4946,-5386⟩) (.leaf ⟨3691,2466,1289,-4868,-5472⟩) (.leaf ⟨3693,2585,1095,-4901,-5349⟩) (.leaf ⟨3681,2416,1203,-4828,-5434⟩)) (.branch (.leaf ⟨3704,2844,750,-4984,-5110⟩) (.leaf ⟨3694,2687,889,-4921,-5218⟩) (.leaf ⟨3693,2771,673,-4927,-5080⟩) (.leaf ⟨3683,2621,812,-4870,-5187⟩)) (.branch (.leaf ⟨3682,2527,1013,-4855,-5314⟩) (.leaf ⟨3671,2367,1121,-4789,-5399⟩) (.leaf ⟨3672,2470,935,-4810,-5283⟩) (.leaf ⟨3660,2317,1042,-4749,-5367⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33001 : BoxCovered ⟨⟨2304,2560⟩,⟨3072,3200⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3678,2290,1380,-4790,-5546⟩) (.leaf ⟨3664,2117,1456,-4712,-5608⟩) (.leaf ⟨3668,2249,1295,-4756,-5508⟩) (.leaf ⟨3655,2082,1372,-4684,-5571⟩)) (.branch (.leaf ⟨3650,1947,1517,-4637,-5661⟩) (.leaf ⟨3635,1780,1565,-4563,-5703⟩) (.leaf ⟨3641,1919,1435,-4613,-5624⟩) (.leaf ⟨3627,1759,1485,-4544,-5668⟩)) (.branch (.leaf ⟨3658,2206,1213,-4721,-5473⟩) (.leaf ⟨3646,2047,1291,-4654,-5537⟩) (.leaf ⟨3649,2164,1135,-4687,-5441⟩) (.leaf ⟨3636,2011,1214,-4625,-5505⟩)) (.branch (.leaf ⟨3632,1890,1355,-4588,-5591⟩) (.leaf ⟨3619,1737,1407,-4524,-5635⟩) (.leaf ⟨3624,1861,1279,-4564,-5559⟩) (.leaf ⟨3610,1713,1333,-4504,-5605⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33002 : BoxCovered ⟨⟨2048,2304⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3681,2698,601,-4872,-5054⟩) (.leaf ⟨3671,2556,739,-4820,-5159⟩) (.leaf ⟨3670,2626,532,-4817,-5030⟩) (.leaf ⟨3660,2492,669,-4770,-5134⟩)) (.branch (.leaf ⟨3661,2412,861,-4766,-5254⟩) (.leaf ⟨3650,2267,967,-4709,-5337⟩) (.leaf ⟨3650,2356,789,-4721,-5227⟩) (.leaf ⟨3640,2217,896,-4670,-5310⟩)) (.branch (.leaf ⟨3658,2555,470,-4763,-5009⟩) (.leaf ⟨3649,2429,602,-4721,-5111⟩) (.leaf ⟨3646,2486,406,-4710,-4991⟩) (.leaf ⟨3638,2366,541,-4673,-5091⟩)) (.branch (.leaf ⟨3640,2299,722,-4677,-5203⟩) (.leaf ⟨3629,2167,828,-4631,-5286⟩) (.leaf ⟨3629,2243,659,-4634,-5182⟩) (.leaf ⟨3619,2118,763,-4593,-5263⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box33003 : BoxCovered ⟨⟨2304,2560⟩,⟨3200,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3639,2121,1060,-4652,-5411⟩) (.leaf ⟨3627,1975,1140,-4595,-5475⟩) (.leaf ⟨3629,2078,989,-4618,-5384⟩) (.leaf ⟨3618,1939,1069,-4566,-5448⟩)) (.branch (.leaf ⟨3615,1831,1206,-4539,-5530⟩) (.leaf ⟨3602,1689,1261,-4483,-5576⟩) (.leaf ⟨3606,1801,1136,-4513,-5503⟩) (.leaf ⟨3593,1665,1192,-4462,-5550⟩)) (.branch (.leaf ⟨3619,2034,921,-4584,-5359⟩) (.leaf ⟨3608,1902,1001,-4536,-5423⟩) (.leaf ⟨3609,1991,856,-4550,-5336⟩) (.leaf ⟨3598,1864,936,-4506,-5400⟩)) (.branch (.leaf ⟨3597,1770,1069,-4488,-5478⟩) (.outside) (.outside) (.outside))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3010 : BoxCovered ⟨⟨1024,1536⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,-10742,-6854⟩) (.leaf ⟨4378,11639,1001,-10599,-5124⟩) (.leaf ⟨4381,0,0,-10524,-6204⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4358,11435,464,-10224,-4585⟩) (.leaf ⟨4362,11032,2425,-10190,-5668⟩) (.leaf ⟨4334,11017,0,-9798,-4153⟩) (.leaf ⟨4335,10534,1860,-9809,-5216⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3011 : BoxCovered ⟨⟨1536,2048⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,-10231,-7715⟩) (.leaf ⟨4372,9123,6484,-9358,-8346⟩) (.leaf ⟨4376,10352,4639,-10014,-7105⟩) (.leaf ⟨4349,8840,5661,-9159,-7769⟩)) (.branch (.leaf ⟨4333,7416,7022,-8298,-8724⟩) (.leaf ⟨4270,439,6684,-7259,-8884⟩) (.leaf ⟨4313,7251,6215,-8173,-8189⟩) (.leaf ⟨4267,5763,6463,-7215,-8403⟩)) (.branch (.leaf ⟨4351,9936,3923,-9715,-6575⟩) (.leaf ⟨4326,8506,4890,-8922,-7253⟩) (.leaf ⟨4323,9458,3250,-9383,-6111⟩) (.leaf ⟨4300,8146,4187,-8660,-6794⟩)) (.branch (.leaf ⟨4292,7051,5473,-8018,-7704⟩) (.leaf ⟨4251,5684,5781,-7141,-7961⟩) (.leaf ⟨4269,6826,4795,-7841,-7267⟩) (.leaf ⟨4233,5574,5151,-7045,-7558⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3012 : BoxCovered ⟨⟨1024,1536⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,-8937,-2573⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4371,9678,-2673,-8416,-2347⟩)) (.branch (.leaf ⟨4323,10474,-406,-9369,-3793⟩) (.leaf ⟨4305,9965,1335,-9407,-4835⟩) (.leaf ⟨4310,9862,-764,-8920,-3509⟩) (.leaf ⟨4274,9367,859,-8998,-4515⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4357,9047,-2874,-7887,-2189⟩) (.leaf ⟨4377,7538,-4778,0,0⟩) (.leaf ⟨4341,8389,-3032,-7362,-2083⟩)) (.branch (.leaf ⟨4296,9220,-1076,-8466,-3286⟩) (.leaf ⟨4242,8768,437,-8591,-4249⟩) (.leaf ⟨4281,8573,-1346,-8014,-3115⟩) (.leaf ⟨4208,8183,67,-8190,-4031⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3013 : BoxCovered ⟨⟨1536,2048⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4294,8957,2635,-9035,-5708⟩) (.leaf ⟨4274,7775,3551,-8384,-6387⟩) (.leaf ⟨4264,8453,2085,-8679,-5360⟩) (.leaf ⟨4247,7398,2982,-8101,-6030⟩)) (.branch (.leaf ⟨4246,6582,4179,-7649,-6874⟩) (.leaf ⟨4213,5439,4572,-6931,-7192⟩) (.leaf ⟨4223,6326,3620,-7448,-6524⟩) (.leaf ⟨4193,5285,4042,-6803,-6861⟩)) (.branch (.leaf ⟨4233,7958,1598,-8324,-5062⟩) (.leaf ⟨4219,7022,2473,-7817,-5718⟩) (.leaf ⟨4202,7476,1170,-7974,-4809⟩) (.leaf ⟨4190,6651,2020,-7536,-5447⟩)) (.branch (.leaf ⟨4199,6060,3115,-7241,-6213⟩) (.leaf ⟨4173,5115,3557,-6665,-6563⟩) (.leaf ⟨4174,5790,2659,-7031,-5938⟩) (.leaf ⟨4152,4934,3114,-6520,-6296⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3030 : BoxCovered ⟨⟨1024,1536⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4358,6877,-4802,0,0⟩) (.leaf ⟨4323,7725,-3156,-6844,-2020⟩) (.leaf ⟨4337,6205,-4802,0,0⟩) (.leaf ⟨4305,7066,-3254,-6333,-1988⟩)) (.branch (.leaf ⟨4266,7939,-1578,-7569,-2987⟩) (.leaf ⟨4192,7619,-252,-7802,-3852⟩) (.leaf ⟨4251,7324,-1774,-7132,-2896⟩) (.leaf ⟨4179,7081,-527,-7425,-3710⟩)) (.branch (.leaf ⟨4314,5530,-4789,0,0⟩) (.leaf ⟨4286,6418,-3334,-5829,-1982⟩) (.leaf ⟨4290,4854,-4775,0,0⟩) (.leaf ⟨4266,5783,-3404,-5330,-1994⟩)) (.branch (.leaf ⟨4235,6733,-1940,-6706,-2836⟩) (.leaf ⟨4166,6569,-762,-7059,-3602⟩) (.leaf ⟨4219,6165,-2084,-6288,-2802⟩) (.leaf ⟨4153,6082,-963,-6706,-3521⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3031 : BoxCovered ⟨⟨1536,2048⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4170,7011,796,-7634,-4596⟩) (.leaf ⟨4161,6286,1619,-7260,-5213⟩) (.leaf ⟨4138,6564,470,-7305,-4419⟩) (.leaf ⟨4132,5930,1263,-6990,-5013⟩)) (.branch (.leaf ⟨4148,5519,2250,-6820,-5697⟩) (.leaf ⟨4130,4746,2712,-6369,-6058⟩) (.leaf ⟨4122,5248,1883,-6612,-5486⟩) (.leaf ⟨4107,4551,2347,-6216,-5847⟩)) (.branch (.leaf ⟨4106,6137,187,-6990,-4275⟩) (.leaf ⟨4102,5586,950,-6730,-4843⟩) (.leaf ⟨4079,5729,-57,-6689,-4158⟩) (.leaf ⟨4071,5253,674,-6478,-4701⟩)) (.branch (.leaf ⟨4095,4981,1554,-6406,-5303⟩) (.leaf ⟨4083,4355,2016,-6061,-5661⟩) (.leaf ⟨4067,4718,1261,-6205,-5146⟩) (.leaf ⟨4059,4157,1718,-5907,-5498⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3032 : BoxCovered ⟨⟨1024,1536⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4263,4174,-4770,0,0⟩) (.leaf ⟨4245,5156,-3472,-4836,-2019⟩) (.leaf ⟨4236,3489,-4783,0,0⟩) (.leaf ⟨4223,4534,-3550,-4346,-2052⟩)) (.branch (.leaf ⟨4202,5617,-2211,-5878,-2787⟩) (.leaf ⟨4140,5618,-1136,-6368,-3466⟩) (.leaf ⟨4185,5083,-2333,-5473,-2789⟩) (.leaf ⟨4127,5174,-1290,-6041,-3430⟩)) (.branch (.leaf ⟨4206,2800,-4821,-2448,-1381⟩) (.leaf ⟨4200,3909,-3647,-3864,-2092⟩) (.leaf ⟨4174,2117,-4876,-2064,-1511⟩) (.leaf ⟨4175,3281,-3769,-3403,-2141⟩)) (.branch (.leaf ⟨4168,4558,-2458,-5068,-2802⟩) (.leaf ⟨4114,4870,-1294,-5725,-3412⟩) (.leaf ⟨4150,4032,-2600,-2434,-1644⟩) (.leaf ⟨4100,4501,-1374,-2856,-1989⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3033 : BoxCovered ⟨⟨1536,2048⟩,⟨2816,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4069,5341,-269,-6401,-4067⟩) (.leaf ⟨4041,4933,433,-6237,-4583⟩) (.leaf ⟨4058,4971,-454,-6127,-3997⟩) (.leaf ⟨4010,4626,221,-6007,-4488⟩)) (.branch (.leaf ⟨4039,4462,1001,-6009,-5012⟩) (.leaf ⟨4033,3960,1449,-5754,-5356⟩) (.leaf ⟨4010,4213,769,-5819,-4899⟩) (.leaf ⟨4007,3766,1207,-4087,-3365⟩)) (.branch (.leaf ⟨4047,4618,-616,-5868,-3947⟩) (.leaf ⟨3979,4332,35,-5787,-4412⟩) (.leaf ⟨4036,4317,-701,-5621,-3914⟩) (.leaf ⟨3966,4051,-129,-5578,-4354⟩)) (.branch (.leaf ⟨3981,3972,564,-5637,-4806⟩) (.leaf ⟨3980,3575,990,-3904,-3394⟩) (.leaf ⟨3951,3740,382,-5461,-4730⟩) (.leaf ⟨3953,3388,796,-3736,-3434⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3100 : BoxCovered ⟨⟨2048,2560⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4204,-134,6136,-6326,-8877⟩) (.leaf ⟨4173,-612,5591,-5519,-8748⟩) (.leaf ⟨4209,128,5874,-6349,-8455⟩) (.leaf ⟨4163,3231,6341,-5593,-8386⟩)) (.branch (.leaf ⟨4113,2018,6560,-4836,-8532⟩) (.leaf ⟨4046,1099,6125,-4270,-8258⟩) (.leaf ⟨4107,2198,6071,-4946,-8228⟩) (.leaf ⟨4043,1313,5711,-4405,-8007⟩)) (.branch (.leaf ⟨4203,4435,5874,-6343,-8064⟩) (.leaf ⟨4153,3320,5802,-5639,-8047⟩) (.leaf ⟨4189,4418,5303,-6314,-7703⟩) (.leaf ⟨4142,3375,5294,-5661,-7730⟩)) (.branch (.leaf ⟨4098,2340,5603,-5030,-7939⟩) (.leaf ⟨4040,1494,5312,-4515,-7767⟩) (.leaf ⟨4089,2449,5158,-5091,-7667⟩) (.leaf ⟨4034,1642,4929,-4603,-7537⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3101 : BoxCovered ⟨⟨2560,3072⟩,⟨2048,2304⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3971,331,5636,-3810,-7949⟩) (.leaf ⟨3933,-299,5117,-3445,-7620⟩) (.leaf ⟨3973,568,5292,-3960,-7746⟩) (.leaf ⟨3902,-50,4835,-3602,-7460⟩)) (.branch (.leaf ⟨3939,-806,4585,-3163,-7284⟩) (.leaf ⟨3941,-1203,4056,-2953,-6951⟩) (.leaf ⟨3909,-553,4360,-3322,-7162⟩) (.leaf ⟨3915,-952,3881,-3110,-6861⟩)) (.branch (.leaf ⟨3973,773,4956,-4087,-7549⟩) (.leaf ⟨3899,170,4559,-3740,-7303⟩) (.leaf ⟨3972,949,4632,-4195,-7360⟩) (.leaf ⟨3902,363,4288,-3859,-7150⟩)) (.branch (.leaf ⟨3879,-326,4137,-3464,-7040⟩) (.leaf ⟨3887,-724,3705,-3252,-6770⟩) (.leaf ⟨3849,-123,3916,-3590,-6920⟩) (.leaf ⟨3858,-518,3528,-3381,-6679⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3102 : BoxCovered ⟨⟨2048,2560⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4174,4372,4773,-6264,-7370⟩) (.leaf ⟨4129,3400,4817,-5662,-7435⟩) (.leaf ⟨4158,4303,4281,-6198,-7066⟩) (.leaf ⟨4116,3399,4371,-5645,-7162⟩)) (.branch (.leaf ⟨4081,2529,4737,-5131,-7411⟩) (.leaf ⟨4027,1762,4563,-4672,-7320⟩) (.leaf ⟨4071,2582,4340,-5153,-7172⟩) (.leaf ⟨4020,1856,4214,-4723,-7114⟩)) (.branch (.leaf ⟨4141,4214,3827,-6118,-6789⟩) (.leaf ⟨4104,3376,3955,-5613,-6912⟩) (.leaf ⟨4124,4110,3409,-6028,-6538⟩) (.leaf ⟨4090,3335,3568,-5569,-6682⟩)) (.branch (.leaf ⟨4059,2612,3965,-5159,-6950⟩) (.leaf ⟨4013,1927,3883,-4759,-6922⟩) (.leaf ⟨4049,2622,3614,-5151,-6744⟩) (.leaf ⟨4004,1978,3570,-4780,-6742⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3103 : BoxCovered ⟨⟨2560,3072⟩,⟨2304,2560⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3970,1097,4318,-4284,-7178⟩) (.leaf ⟨3904,531,4025,-3962,-7002⟩) (.leaf ⟨3966,1222,4018,-4356,-7006⟩) (.leaf ⟨3904,676,3769,-4049,-6860⟩)) (.branch (.leaf ⟨3830,57,3698,-3701,-6802⟩) (.leaf ⟨3829,-333,3353,-3496,-6589⟩) (.leaf ⟨3835,215,3485,-3798,-6688⟩) (.leaf ⟨3800,-167,3179,-3599,-6500⟩)) (.branch (.leaf ⟨3960,1324,3730,-4414,-6842⟩) (.leaf ⟨3903,801,3522,-4122,-6724⟩) (.leaf ⟨3954,1406,3455,-4457,-6688⟩) (.leaf ⟨3900,905,3285,-4183,-6595⟩)) (.branch (.leaf ⟨3837,354,3277,-3882,-6578⟩) (.leaf ⟨3769,-19,3007,-3690,-6414⟩) (.leaf ⟨3839,475,3076,-3955,-6473⟩) (.leaf ⟨3769,112,2840,-3770,-6330⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3120 : BoxCovered ⟨⟨2048,2560⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4106,3993,3024,-5929,-6311⟩) (.leaf ⟨4075,3278,3209,-5513,-6472⟩) (.leaf ⟨4086,3866,2672,-5824,-6108⟩) (.leaf ⟨4060,3208,2877,-5450,-6281⟩)) (.branch (.leaf ⟨4037,2615,3286,-5132,-6555⟩) (.leaf ⟨3994,2011,3275,-4789,-6575⟩) (.leaf ⟨4026,2593,2979,-5103,-6381⟩) (.leaf ⟨3985,2028,2997,-4788,-6420⟩)) (.branch (.leaf ⟨4066,3731,2350,-5714,-5926⟩) (.leaf ⟨4043,3128,2570,-5379,-6110⟩) (.leaf ⟨4045,3592,2056,-5602,-5764⟩) (.leaf ⟨4026,3040,2288,-4383,-4094⟩)) (.branch (.leaf ⟨4013,2558,2694,-5065,-6223⟩) (.leaf ⟨3976,2031,2736,-4245,-4664⟩) (.branch (.leaf ⟨3767,2657,2467,-5103,-6089⟩) (.leaf ⟨3748,2397,2515,-4963,-6136⟩) (.leaf ⟨3759,2627,2337,-5076,-6020⟩) (.leaf ⟨3740,2376,2390,-4943,-6069⟩)) (.branch (.leaf ⟨3727,2146,2544,-4829,-6168⟩) (.leaf ⟨3706,1906,2556,-4702,-6188⟩) (.leaf ⟨3720,2135,2423,-4815,-6104⟩) (.leaf ⟨3699,1903,2440,-4694,-6128⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3121 : BoxCovered ⟨⟨2560,3072⟩,⟨2560,2816⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3948,1470,3193,-4489,-6544⟩) (.leaf ⟨3896,993,3058,-4232,-6473⟩) (.leaf ⟨3941,1517,2946,-4510,-6409⟩) (.leaf ⟨3890,1064,2840,-4270,-6359⟩)) (.branch (.leaf ⟨3838,579,2881,-4016,-6373⟩) (.leaf ⟨3773,227,2676,-3840,-6250⟩) (.leaf ⟨3837,668,2694,-4068,-6278⟩) (.leaf ⟨3775,328,2517,-3901,-6174⟩)) (.branch (.leaf ⟨3932,1551,2712,-4090,-4828⟩) (.branch (.leaf ⟨3648,1212,2710,-4346,-6290⟩) (.leaf ⟨3624,1008,2656,-4241,-6263⟩) (.leaf ⟨3643,1235,2606,-4357,-6237⟩) (.leaf ⟨3619,1035,2558,-4256,-6214⟩)) (.branch (.leaf ⟨3684,1678,2552,-4582,-6197⟩) (.leaf ⟨3660,1460,2534,-4470,-6195⟩) (.leaf ⟨3678,1682,2442,-4580,-6140⟩) (.leaf ⟨3655,1471,2430,-4472,-6142⟩)) (.branch (.leaf ⟨3637,1254,2504,-4365,-6185⟩) (.leaf ⟨3614,1060,2463,-4268,-6166⟩) (.leaf ⟨3631,1270,2405,-4371,-6135⟩) (.leaf ⟨3609,1082,2370,-4278,-6121⟩))) (.branch (.branch (.leaf ⟨3600,816,2593,-4145,-6230⟩) (.leaf ⟨3575,638,2521,-4057,-6189⟩) (.leaf ⟨3596,849,2502,-4163,-6184⟩) (.leaf ⟨3571,674,2436,-4078,-6148⟩)) (.branch (.leaf ⟨3550,473,2443,-3978,-6144⟩) (.leaf ⟨3523,320,2358,-3907,-6094⟩) (.leaf ⟨3546,512,2364,-4001,-6107⟩) (.leaf ⟨3520,362,2286,-3932,-6061⟩)) (.branch (.leaf ⟨3591,878,2412,-4178,-6141⟩) (.leaf ⟨3567,707,2353,-4096,-6109⟩) (.leaf ⟨3586,904,2325,-4192,-6099⟩) (.leaf ⟨3562,737,2272,-4113,-6070⟩)) (.branch (.leaf ⟨3543,549,2287,-4022,-6071⟩) (.leaf ⟨3517,401,2214,-3955,-6028⟩) (.leaf ⟨3539,582,2211,-4041,-6036⟩) (.outside)))), by decide +kernel⟩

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
  ⟨(.branch (.leaf ⟨4160,-3418,-140,0,0⟩) (.branch (.leaf ⟨4174,-6240,-3581,0,0⟩) (.leaf ⟨4198,-5286,-4633,0,0⟩) (.leaf ⟨4135,-6009,-3230,0,0⟩) (.leaf ⟨4162,-5164,-4230,0,0⟩)) (.leaf ⟨4113,-3269,-157,0,0⟩) (.branch (.leaf ⟨4092,-5623,-2901,0,0⟩) (.leaf ⟨4121,-4883,-3827,0,0⟩) (.leaf ⟨4051,-5188,-2606,0,0⟩) (.leaf ⟨4081,-4540,-3452,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3201 : BoxCovered ⟨⟨512,1024⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4206,-4108,-5410,0,0⟩) (.leaf ⟨4195,-2772,-5857,0,0⟩) (.leaf ⟨4175,-4122,-4991,0,0⟩) (.leaf ⟨4170,-2939,-5471,0,0⟩)) (.branch (.leaf ⟨4164,-1347,-5936,0,0⟩) (.leaf ⟨4114,95,-5624,0,0⟩) (.leaf ⟨4147,-1673,-5636,0,0⟩) (.leaf ⟨4100,-375,-5459,0,0⟩)) (.branch (.leaf ⟨4137,-3972,-4550,0,0⟩) (.leaf ⟨4137,-2939,-5036,0,0⟩) (.leaf ⟨4098,-3740,-4123,0,0⟩) (.leaf ⟨4100,-2836,-4593,0,0⟩)) (.branch (.leaf ⟨4121,-1833,-5258,0,0⟩) (.leaf ⟨4084,-694,-5196,0,0⟩) (.leaf ⟨4089,-1869,-4843,0,0⟩) (.leaf ⟨4060,-877,-4859,-616,-2155⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3202 : BoxCovered ⟨⟨0,512⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.leaf ⟨4062,-3104,-171,1893,-3825⟩) (.branch (.leaf ⟨4008,-4764,-2343,0,0⟩) (.leaf ⟨4039,-4192,-3112,0,0⟩) (.leaf ⟨3966,-4373,-2111,0,0⟩) (.leaf ⟨3998,-3866,-2809,0,0⟩)) (.leaf ⟨4006,-2925,-183,1564,-4028⟩) (.branch (.leaf ⟨3925,-4013,-1905,0,0⟩) (.leaf ⟨3958,-3562,-2539,0,0⟩) (.leaf ⟨3885,-3688,-1722,0,0⟩) (.leaf ⟨3919,-3285,-2298,0,0⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3203 : BoxCovered ⟨⟨512,1024⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4059,-3486,-3730,0,0⟩) (.leaf ⟨4064,-2687,-4173,0,0⟩) (.leaf ⟨4019,-3237,-3375,0,0⟩) (.leaf ⟨4027,-2527,-3788,283,-2733⟩)) (.branch (.leaf ⟨4054,-1835,-4429,-120,-2413⟩) (.leaf ⟨4031,-965,-4490,-599,-2390⟩) (.leaf ⟨4022,-1770,-4040,-150,-2639⟩) (.leaf ⟨4000,-998,-4125,-591,-2610⟩)) (.branch (.leaf ⟨3981,-3004,-3057,606,-3086⟩) (.leaf ⟨3991,-2371,-3442,221,-2938⟩) (.leaf ⟨3943,-2786,-2773,521,-3266⟩) (.leaf ⟨3955,-2219,-3129,163,-3129⟩)) (.branch (.leaf ⟨3989,-1691,-3683,-180,-2848⟩) (.leaf ⟨3970,-1002,-3780,-588,-2816⟩) (.leaf ⟨3956,-1612,-3360,-210,-3043⟩) (.leaf ⟨3941,-990,-3462,-589,-3010⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3210 : BoxCovered ⟨⟨1024,1536⟩,⟨3072,3328⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4140,1469,-4925,-1757,-1668⟩) (.leaf ⟨4149,2657,-3910,-2972,-2201⟩) (.leaf ⟨4104,897,-4920,-1521,-1850⟩) (.leaf ⟨4120,2059,-4042,-2592,-2281⟩)) (.branch (.leaf ⟨4132,3502,-2766,-2281,-1871⟩) (.leaf ⟨4085,4156,-1434,-2686,-2175⟩) (.leaf ⟨4113,2970,-2953,-2148,-2087⟩) (.leaf ⟨4070,3835,-1476,-2535,-2355⟩)) (.branch (.leaf ⟨4065,442,-4821,-1348,-2048⟩) (.leaf ⟨4089,1524,-4116,-2269,-2382⟩) (.leaf ⟨4023,115,-4621,-1223,-2253⟩) (.leaf ⟨4054,1084,-4095,-2009,-2506⟩)) (.branch (.leaf ⟨4092,2451,-3138,-2031,-2292⟩) (.branch (.leaf ⟨3891,3618,-1648,-4670,-3377⟩) (.leaf ⟨3866,3593,-1354,-4906,-3593⟩) (.leaf ⟨3881,3471,-1653,-4531,-3397⟩) (.leaf ⟨3857,3452,-1369,-4788,-3608⟩)) (.branch (.leaf ⟨3912,1876,-3487,-3296,-2940⟩) (.leaf ⟨3894,3320,-1940,-3919,-3191⟩) (.leaf ⟨3899,1655,-3518,-3119,-2970⟩) (.leaf ⟨3884,3179,-1929,-3749,-3215⟩)) (.branch (.leaf ⟨3871,3329,-1656,-4391,-3418⟩) (.leaf ⟨3847,3316,-1382,-4672,-3625⟩) (.leaf ⟨3861,3192,-1656,-4250,-3440⟩) (.leaf ⟨3838,3184,-1392,-4556,-3643⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3211 : BoxCovered ⟨⟨1536,2048⟩,⟨3072,3328⟩⟩ :=
  covered_branch box32110 box32111 box32112 box32113

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3212 : BoxCovered ⟨⟨1024,1536⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3991,-100,-4347,-1129,-2455⟩) (.leaf ⟨4016,749,-3973,-1806,-2646⟩) (.leaf ⟨3966,-237,-4042,-1060,-2653⟩) (.leaf ⟨3977,506,-3777,-1647,-2797⟩)) (.branch (.branch (.leaf ⟨3885,1455,-3524,-2950,-3001⟩) (.leaf ⟨3873,3042,-1916,-3579,-3238⟩) (.leaf ⟨3869,1276,-3505,-2793,-3037⟩) (.leaf ⟨3863,2911,-1902,-3408,-3262⟩)) (.branch (.leaf ⟨3851,3060,-1653,-4106,-3462⟩) (.leaf ⟨3829,3057,-1399,-4438,-3662⟩) (.leaf ⟨3842,2933,-1649,-3958,-3484⟩) (.leaf ⟨3819,2935,-1403,-4321,-3682⟩)) (.branch (.leaf ⟨3854,1119,-3464,-2640,-3074⟩) (.leaf ⟨3852,1476,-3142,-3240,-3287⟩) (.leaf ⟨3837,981,-3404,-2502,-3115⟩) (.leaf ⟨3837,1320,-3122,-3087,-3315⟩)) (.branch (.leaf ⟨3832,2810,-1642,-3809,-3506⟩) (.leaf ⟨3810,2817,-1406,-4202,-3703⟩) (.leaf ⟨3822,2692,-1633,-3659,-3527⟩) (.leaf ⟨3800,2703,-1406,-4082,-3723⟩))) (.branch (.leaf ⟨3938,-324,-3735,-1012,-2845⟩) (.leaf ⟨3938,331,-3543,-1524,-2952⟩) (.leaf ⟨3910,-381,-3442,-978,-3028⟩) (.leaf ⟨3899,203,-3298,-1430,-3109⟩)) (.branch (.branch (.leaf ⟨3820,861,-3330,-2372,-3159⟩) (.leaf ⟨3822,1180,-3082,-2939,-3346⟩) (.leaf ⟨3803,757,-3244,-2253,-3205⟩) (.leaf ⟨3806,1057,-3028,-2800,-3379⟩)) (.branch (.leaf ⟨3812,2579,-1623,-3509,-3549⟩) (.leaf ⟨3791,2593,-1404,-3958,-3744⟩) (.leaf ⟨3802,2470,-1611,-3359,-3572⟩) (.leaf ⟨3781,2487,-1400,-3836,-3765⟩)) (.branch (.leaf ⟨3786,666,-3152,-2144,-3255⟩) (.leaf ⟨3790,949,-2962,-2669,-3414⟩) (.leaf ⟨3769,586,-3055,-2045,-3307⟩) (.leaf ⟨3774,853,-2887,-2547,-3452⟩)) (.branch (.leaf ⟨3791,1223,-2726,-3216,-3596⟩) (.leaf ⟨3771,2385,-1394,-3714,-3786⟩) (.leaf ⟨3776,1111,-2679,-3089,-3624⟩) (.leaf ⟨3762,2287,-1387,-3591,-3808⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3213 : BoxCovered ⟨⟨1536,2048⟩,⟨3328,3584⟩⟩ :=
  covered_branch box32130 box32131 box32132 box32133

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3220 : BoxCovered ⟨⟨0,512⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.leaf ⟨3941,-3569,-618,1296,-4215⟩) (.branch (.leaf ⟨3847,-3392,-1558,0,0⟩) (.leaf ⟨3881,-3033,-2083,753,-3602⟩) (.leaf ⟨3809,-3123,-1413,922,-3933⟩) (.leaf ⟨3844,-2802,-1891,663,-3745⟩)) (.leaf ⟨3868,-3016,-508,1076,-4390⟩) (.branch (.leaf ⟨3773,-2879,-1282,826,-4050⟩) (.leaf ⟨3809,-2591,-1718,580,-3879⟩) (.leaf ⟨3738,-2656,-1165,738,-4162⟩) (.leaf ⟨3775,-2398,-1563,505,-4006⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3221 : BoxCovered ⟨⟨512,1024⟩,⟨3584,3840⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3906,-2586,-2518,444,-3433⟩) (.leaf ⟨3920,-2076,-2848,110,-3306⟩) (.leaf ⟨3870,-2402,-2289,372,-3590⟩) (.leaf ⟨3887,-1943,-2596,59,-3472⟩)) (.branch (.leaf ⟨3923,-1530,-3067,-239,-3225⟩) (.leaf ⟨3911,-970,-3172,-593,-3191⟩) (.leaf ⟨3891,-1450,-2802,-268,-3396⟩) (.leaf ⟨3882,-945,-2908,-599,-3361⟩)) (.branch (.leaf ⟨3835,-2231,-2084,307,-3737⟩) (.leaf ⟨3854,-1819,-2368,12,-3628⟩) (.leaf ⟨3803,-2075,-1899,246,-3875⟩) (.leaf ⟨3823,-1703,-2163,-31,-3775⟩)) (.branch (.leaf ⟨3860,-1374,-2563,-295,-3556⟩) (.leaf ⟨3853,-916,-2668,-607,-3521⟩) (.leaf ⟨3830,-1300,-2346,-321,-3707⟩) (.leaf ⟨3825,-885,-2450,-616,-3672⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3222 : BoxCovered ⟨⟨0,512⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.leaf ⟨3801,-2561,-419,895,-4555⟩) (.branch (.leaf ⟨3705,-2453,-1060,658,-4269⟩) (.leaf ⟨3742,-2221,-1424,436,-4126⟩) (.leaf ⟨3673,-2268,-966,585,-4371⟩) (.leaf ⟨3711,-2059,-1299,372,-4240⟩)) (.leaf ⟨3739,-2183,-348,745,-4712⟩) (.branch (.leaf ⟨3642,-2099,-881,518,-4469⟩) (.leaf ⟨3682,-1910,-1186,315,-4350⟩) (.leaf ⟨3614,-1944,-805,457,-4564⟩) (.leaf ⟨3654,-1774,-1085,261,-4454⟩))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3223 : BoxCovered ⟨⟨512,1024⟩,⟨3840,4096⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨3772,-1930,-1733,191,-4006⟩) (.leaf ⟨3793,-1595,-1977,-72,-3913⟩) (.leaf ⟨3742,-1797,-1583,139,-4130⟩) (.leaf ⟨3764,-1494,-1809,-110,-4044⟩)) (.branch (.leaf ⟨3801,-1230,-2150,-346,-3849⟩) (.leaf ⟨3797,-853,-2251,-625,-3815⟩) (.leaf ⟨3773,-1164,-1972,-370,-3984⟩) (.branch (.leaf ⟨3625,-917,-2095,-565,-3924⟩) (.leaf ⟨3622,-740,-2128,-699,-3914⟩) (.leaf ⟨3611,-896,-2009,-571,-3990⟩) (.leaf ⟨3609,-728,-2042,-702,-3980⟩))) (.branch (.leaf ⟨3714,-1674,-1448,92,-4248⟩) (.leaf ⟨3735,-1399,-1657,-145,-4169⟩) (.leaf ⟨3686,-1560,-1325,48,-4361⟩) (.leaf ⟨3709,-1312,-1520,-178,-4287⟩)) (.branch (.leaf ⟨3746,-1100,-1811,-392,-4112⟩) (.branch (.leaf ⟨3598,-876,-1927,-578,-4054⟩) (.leaf ⟨3595,-715,-1959,-706,-4044⟩) (.outside) (.outside)) (.outside) (.outside))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.branch (.leaf ⟨3644,-571,-2327,-835,-3774⟩) (.leaf ⟨3637,-382,-2324,-978,-3779⟩) (.leaf ⟨3630,-568,-2233,-834,-3843⟩) (.leaf ⟨3624,-388,-2232,-973,-3847⟩)) (.branch (.leaf ⟨3628,-198,-2304,-1125,-3791⟩) (.leaf ⟨3617,-17,-2268,-1290,-3810⟩) (.leaf ⟨3615,-211,-2216,-1114,-3858⟩) (.leaf ⟨3604,-39,-2183,-1264,-3875⟩)) (.branch (.leaf ⟨3617,-564,-2144,-834,-3911⟩) (.leaf ⟨3611,-392,-2145,-969,-3914⟩) (.leaf ⟨3604,-560,-2059,-834,-3976⟩) (.leaf ⟨3598,-395,-2061,-965,-3979⟩)) (.branch (.leaf ⟨3602,-222,-2130,-1105,-3923⟩) (.leaf ⟨3592,-58,-2102,-1249,-3938⟩) (.outside) (.outside))) (.branch (.branch (.leaf ⟨3624,161,-2215,-1644,-3846⟩) (.leaf ⟨3632,329,-2147,-2265,-3918⟩) (.leaf ⟨3609,132,-2135,-1729,-3906⟩) (.outside)) (.branch (.leaf ⟨3639,490,-2065,-2592,-3997⟩) (.outside) (.outside) (.outside)) (.outside) (.outside)) (.outside) (.outside)), by decide +kernel⟩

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
  ⟨(.branch (.branch (.branch (.leaf ⟨3619,1619,1600,-4492,-5736⟩) (.leaf ⟨3601,1462,1624,-4425,-5761⟩) (.leaf ⟨3611,1603,1522,-4477,-5703⟩) (.leaf ⟨3595,1452,1549,-4414,-5729⟩)) (.branch (.leaf ⟨3583,1311,1637,-4360,-5778⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3604,1587,1447,-4462,-5671⟩) (.leaf ⟨3588,1441,1476,-4402,-5699⟩) (.leaf ⟨3596,1569,1374,-4446,-5642⟩) (.outside)) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3302 : BoxCovered ⟨⟨2048,2560⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3634,2417,353,-4657,-4975⟩) (.leaf ⟨3626,2304,482,-4626,-5073⟩) (.leaf ⟨3623,2350,299,-4606,-4961⟩) (.leaf ⟨3615,2244,423,-4579,-5058⟩)) (.branch (.leaf ⟨3618,2188,597,-4591,-5163⟩) (.leaf ⟨3609,2069,701,-4554,-5243⟩) (.leaf ⟨3607,2133,541,-4549,-5146⟩) (.leaf ⟨3598,2020,644,-4517,-5225⟩)) (.branch (.leaf ⟨3611,2284,248,-4556,-4950⟩) (.leaf ⟨3603,2184,369,-4534,-5045⟩) (.leaf ⟨3598,2220,189,-4507,-4940⟩) (.leaf ⟨3592,2125,323,-4489,-5034⟩)) (.branch (.leaf ⟨3596,2079,486,-4508,-5131⟩) (.leaf ⟨3587,1972,588,-4479,-5210⟩) (.leaf ⟨3584,2026,435,-4467,-5119⟩) (.leaf ⟨3576,1924,535,-4442,-5196⟩))) (.branch (.branch (.leaf ⟨3599,1948,794,-4516,-5315⟩) (.leaf ⟨3589,1827,874,-4476,-5379⟩) (.leaf ⟨3589,1906,734,-4482,-5297⟩) (.outside)) (.outside) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3586,2157,141,-4459,-4933⟩) (.leaf ⟨3580,2067,276,-4445,-5024⟩) (.leaf ⟨3574,2095,97,-4412,-4928⟩) (.leaf ⟨3568,2011,223,-4401,-5017⟩)) (.branch (.leaf ⟨3573,1973,386,-4427,-5108⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3562,2032,74,-4366,-4924⟩) (.outside) (.outside) (.outside)) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box3303 : BoxCovered ⟨⟨2560,3072⟩,⟨3328,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box300 : BoxCovered ⟨⟨0,1024⟩,⟨2048,2560⟩⟩ :=
  ⟨(.branch (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)))), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box301 : BoxCovered ⟨⟨1024,2048⟩,⟨2048,2560⟩⟩ :=
  covered_branch box3010 box3011 box3012 box3013

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box302 : BoxCovered ⟨⟨0,1024⟩,⟨2560,3072⟩⟩ :=
  ⟨(.branch (.branch (.leaf ⟨4292,-3839,-72,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩) (.leaf ⟨4267,-3759,-88,0,0⟩) (.leaf ⟨4381,0,0,0,0⟩)) (.branch (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4362,3543,-7332,0,0⟩) (.leaf ⟨4369,5444,-6271,0,0⟩) (.leaf ⟨4336,2948,-7186,0,0⟩) (.leaf ⟨4346,4791,-6185,0,0⟩)) (.leaf ⟨4381,0,0,0,0⟩) (.branch (.leaf ⟨4307,2326,-7012,0,0⟩) (.leaf ⟨4320,4122,-6084,0,0⟩) (.leaf ⟨4275,1685,-6829,0,0⟩) (.leaf ⟨4291,3441,-5982,0,0⟩))) (.branch (.leaf ⟨4237,-3663,-105,0,0⟩) (.leaf ⟨4372,-3735,-312,0,0⟩) (.leaf ⟨4201,-3549,-123,0,0⟩) (.branch (.leaf ⟨4231,-6044,-4258,0,0⟩) (.leaf ⟨4248,-4920,-5347,0,0⟩) (.leaf ⟨4205,-6237,-3930,0,0⟩) (.leaf ⟨4226,-5189,-5008,0,0⟩))) (.branch (.branch (.leaf ⟨4278,-2609,-6690,0,0⟩) (.leaf ⟨4247,-810,-6929,0,0⟩) (.leaf ⟨4263,-3075,-6397,0,0⟩) (.leaf ⟨4236,-1383,-6682,0,0⟩)) (.branch (.leaf ⟨4240,1031,-6650,0,0⟩) (.leaf ⟨4260,2749,-5891,0,0⟩) (.leaf ⟨4203,373,-6483,0,0⟩) (.leaf ⟨4227,2050,-5819,0,0⟩)) (.branch (.leaf ⟨4248,-3520,-6098,0,0⟩) (.leaf ⟨4226,-1935,-6436,0,0⟩) (.leaf ⟨4230,-3892,-5777,0,0⟩) (.leaf ⟨4213,-2421,-6172,0,0⟩)) (.branch (.leaf ⟨4178,-270,-6324,0,0⟩) (.leaf ⟨4192,1354,-5764,0,0⟩) (.leaf ⟨4173,-863,-6154,0,0⟩) (.leaf ⟨4154,688,-5711,0,0⟩)))), by decide +kernel⟩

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
  ⟨(.branch (.branch (.branch (.leaf ⟨3941,-1503,3538,-2804,-6627⟩) (.leaf ⟨3936,-1718,3040,-2707,-6316⟩) (.leaf ⟨3917,-1259,3408,-2956,-6565⟩) (.leaf ⟨3916,-1484,2949,-2853,-6278⟩)) (.branch (.leaf ⟨3925,-1858,2569,-2655,-6020⟩) (.leaf ⟨3903,-1988,1263,-2640,-5742⟩) (.leaf ⟨3908,-1638,2512,-2794,-6002⟩) (.leaf ⟨3894,-1729,2102,-2771,-5740⟩)) (.branch (.leaf ⟨3893,-1035,3274,-3096,-6501⟩) (.leaf ⟨3893,-1269,2853,-2989,-6236⟩) (.leaf ⟨3866,-831,3137,-3224,-6435⟩) (.leaf ⟨3870,-1070,2752,-3114,-6193⟩)) (.branch (.leaf ⟨3890,-1434,2449,-2924,-5980⟩) (.leaf ⟨3879,-1538,2067,-2894,-5735⟩) (.leaf ⟨3868,-1244,2379,-3045,-5956⟩) (.outside))) (.outside) (.branch (.branch (.leaf ⟨3839,-646,3000,-3341,-6369⟩) (.leaf ⟨3845,-888,2648,-3229,-6148⟩) (.leaf ⟨3811,-477,2861,-3446,-6303⟩) (.leaf ⟨3819,-722,2542,-3335,-6102⟩)) (.branch (.leaf ⟨3846,-1069,2305,-3157,-5929⟩) (.outside) (.leaf ⟨3824,-908,2228,-3261,-5901⟩) (.outside)) (.branch (.leaf ⟨3782,-326,2724,-3541,-6238⟩) (.leaf ⟨3793,-570,2434,-3431,-6056⟩) (.leaf ⟨3753,-189,2587,-3626,-6174⟩) (.leaf ⟨3765,-433,2326,-3519,-6010⟩)) (.outside)) (.outside)), by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box312 : BoxCovered ⟨⟨2048,3072⟩,⟨2560,3072⟩⟩ :=
  covered_branch box3120 box3121 box3122 box3123

set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
theorem box313 : BoxCovered ⟨⟨3072,4096⟩,⟨2560,3072⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3722,-67,2452,-3702,-6113⟩) (.outside) (.leaf ⟨3706,41,2320,-3769,-6054⟩) (.outside)) (.outside) (.branch (.branch (.leaf ⟨3495,180,2269,-3843,-6040⟩) (.outside) (.outside) (.outside)) (.outside) (.outside) (.outside)) (.outside)) (.outside) (.outside) (.outside)), by decide +kernel⟩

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

end EHP.Certificates.SepticCriticalPairs.SmallTop
open EHP.Certificates EHP.Certificates.CriticalPair

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro t ht xlo xhi ylo yhi
  have pos (j : ℕ) : 0 ≤ EHP.Certificates.SepticCriticalPairs.SmallTop.caps j := by unfold EHP.Certificates.SepticCriticalPairs.SmallTop.caps; split <;> norm_num
  have inside : (⟨⟨0,4096⟩,⟨2048,4096⟩⟩ : IntRectangle).Contains ((base:ℂ)*t) := by
    norm_num [IntRectangle.Contains,IntSpan.Contains,base,Complex.mul_re,Complex.mul_im] <;> constructor <;> constructor <;> linarith
  obtain ⟨tree,ok⟩ := EHP.Certificates.SepticCriticalPairs.SmallTop.box3
  have h := Tree.sound pos tree ok t ht inside
  norm_num [BoundsAt, EHP.criticalPairDerivativeWeight, EHP.criticalPairValueWeight, EHP.Certificates.SepticCriticalPairs.SmallTop.caps, Finset.sum_range_succ] at h ⊢
  exact h

