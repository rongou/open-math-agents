import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Farthest-pair quintic shape reduction. -/
noncomputable section
open Polynomial Metric Set
open scoped ComplexConjugate Pointwise
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) : (criticalValues p).Finite := (finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne')).image _

def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0

theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp

theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]

theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring

/-- The translation used to center a monic polynomial. -/
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree

def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))


def affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)

theorem affineNormalizedPolynomial_natDegree (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    (affineNormalizedPolynomial p a b).natDegree = p.natDegree := by
  simp [affineNormalizedPolynomial, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
    natDegree_comp, natDegree_C_mul_X a ha]

theorem affineNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (a b : ℂ) (ha : a ≠ 0) : (affineNormalizedPolynomial p a b).Monic := by
  have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
    rw [add_comm, leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
    one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]

theorem affineNormalizedPolynomial_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).eval z =
      (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, eval_comp]

theorem affineNormalizedPolynomial_derivative_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).derivative.eval z =
      (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, derivative_comp, eval_comp]
  ring

theorem affineNormalizedPolynomial_critical (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
    IsCriticalPoint (affineNormalizedPolynomial p a b) z ↔
      IsCriticalPoint p (a * z + b) := by
  simp only [IsCriticalPoint, affineNormalizedPolynomial_derivative_eval, mul_eq_zero,
    inv_eq_zero, pow_ne_zero _ ha, ha, false_or]


theorem criticalValues_add_C (p : ℂ[X]) (k : ℂ) :
    criticalValues (p + C k) = (fun v => v + k) '' criticalValues p := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨p.eval ζ, ⟨ζ, ?_, rfl⟩, ?_⟩
    · simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using hζ
    · simp only [eval_add, eval_C]
  · rintro ⟨v, ⟨ζ, hζ, rfl⟩, rfl⟩
    refine ⟨ζ, ?_, ?_⟩
    · simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using hζ
    · simp only [eval_add, eval_C]

theorem criticalValues_diam_add_C (p : ℂ[X]) (k : ℂ) :
    Metric.diam (criticalValues (p + C k)) = Metric.diam (criticalValues p) := by
  rw [criticalValues_add_C]
  exact (isometry_add_right k).diam_image _

theorem criticalValues_affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    criticalValues (affineNormalizedPolynomial p a b) =
      (fun v => (a ^ p.natDegree)⁻¹ * v) '' criticalValues p := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨p.eval (a * ζ + b), ⟨a * ζ + b, ?_, rfl⟩, ?_⟩
    · exact (affineNormalizedPolynomial_critical p a b ζ ha).mp hζ
    · exact (affineNormalizedPolynomial_eval p a b ζ).symm
  · rintro ⟨v, ⟨ζ, hζ, rfl⟩, rfl⟩
    have hc : a * ((ζ - b) / a) + b = ζ := by field_simp; ring
    refine ⟨(ζ - b) / a, ?_, ?_⟩
    · change IsCriticalPoint (affineNormalizedPolynomial p a b) ((ζ - b) / a)
      rw [affineNormalizedPolynomial_critical p a b _ ha, hc]
      exact hζ
    · change (affineNormalizedPolynomial p a b).eval ((ζ - b) / a) = (a ^ p.natDegree)⁻¹ * p.eval ζ
      rw [affineNormalizedPolynomial_eval, hc]

theorem criticalValues_diam_affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    Metric.diam (criticalValues (affineNormalizedPolynomial p a b)) =
      (‖a‖ ^ p.natDegree)⁻¹ * Metric.diam (criticalValues p) := by
  rw [criticalValues_affineNormalizedPolynomial p a b ha]
  change Metric.diam ((a ^ p.natDegree)⁻¹ • criticalValues p) = _
  rw [diam_smul₀, norm_inv, norm_pow]


/-- Difference of the two marked critical values. All four arguments
are critical points with their derivative-root multiplicities. -/
def quinticCriticalChord (a b c d : ℂ) : ℂ :=
  -(5/6) * (b-a)^3 * (((a+b)/2-c)*((a+b)/2-d)+(b-a)^2/20)

private def quinticPrimitive (a b c d : ℂ) : ℂ[X] :=
  X^5 - C (5/4*(a+b+c+d))*X^4
    + C (5/3*(a*b+a*c+a*d+b*c+b*d+c*d))*X^3
    - C (5/2*(a*b*c+a*b*d+a*c*d+b*c*d))*X^2 + C (5*a*b*c*d)*X

private theorem quinticPrimitive_derivative (a b c d : ℂ) :
    (quinticPrimitive a b c d).derivative =
      C 5*(X-C a)*(X-C b)*(X-C c)*(X-C d) := by
  apply Polynomial.funext
  intro z
  simp only [quinticPrimitive,derivative_add,derivative_sub,derivative_C_mul,
    derivative_X_pow,derivative_X,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_pow,
    eval_one]
  norm_num
  ring

theorem quintic_derivative_of_critical_roots (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (a b c d : ℂ) (hr : p.derivative.roots={a,b,c,d}) :
    p.derivative=C 5*(X-C a)*(X-C b)*(X-C c)*(X-C d) := by
  have h := (IsAlgClosed.splits p.derivative).eq_prod_roots
  simpa [hr,leadingCoeff_derivative,hp.leadingCoeff,hd,mul_assoc] using h

/-- A prescribed pair of distinct critical points can be placed first in
the list of four roots, even when one of them is multiple. -/
theorem quintic_mark_two_critical_points (p : ℂ[X]) (hd : p.natDegree=5)
    (a b : ℂ) (hab : a≠b) (ha : IsCriticalPoint p a) (hb : IsCriticalPoint p b) :
    ∃ c d : ℂ, p.derivative.roots={a,b,c,d} := by
  classical
  have hne : p.derivative≠0 := derivative_ne_zero.mpr (by omega)
  have hcard : p.derivative.roots.card=4 := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,natDegree_derivative,hd]
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((mem_roots hne).mpr ha)
  have hbs := (mem_roots hne).mpr hb
  rw [hs,Multiset.mem_cons] at hbs
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem (hbs.resolve_left hab.symm)
  rw [hs,ht] at hcard
  simp only [Multiset.card_cons] at hcard
  obtain ⟨c,d,hcd⟩ := Multiset.card_eq_two.mp (show t.card=2 by omega)
  exact ⟨c,d,by rw [hs,ht,hcd]; rfl⟩

/-- Closed formula for an actual critical-value difference of a monic
quintic, valid also on all collision strata. -/
theorem quintic_critical_value_difference (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (a b c d : ℂ) (hr : p.derivative.roots={a,b,c,d}) :
    p.eval b-p.eval a=quinticCriticalChord a b c d := by
  let q := quinticPrimitive a b c d
  have hconst : p-q=C ((p-q).coeff 0) := eq_C_of_derivative_eq_zero (by
    rw [derivative_sub,quintic_derivative_of_critical_roots p hp hd a b c d hr,
      quinticPrimitive_derivative,sub_self])
  have he (z : ℂ) : p.eval z-q.eval z=(p-q).coeff 0 := by
    simpa only [eval_sub,eval_C] using congrArg (fun f : ℂ[X] => f.eval z) hconst
  have hval : q.eval b-q.eval a=quinticCriticalChord a b c d := by
    simp only [q,quinticPrimitive,quinticCriticalChord,eval_pow,eval_sub,eval_add,eval_mul,
      eval_C,eval_X]
    ring
  linear_combination he b - he a + hval

private theorem quintic_midpoint_sq (a b c : ℂ) (ha : ‖a-c‖≤1) (hb : ‖b-c‖≤1) :
    ‖(a+b)/2-c‖^2+‖b-a‖^2/4≤1 := by
  have h := parallelogram_law_with_norm ℝ (a-c) (b-c)
  rw [show a-c+(b-c)=2*((a+b)/2-c) by ring,
      show a-c-(b-c)=-(b-a) by ring,norm_neg,norm_mul] at h
  norm_num at h
  nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) ha 2,
    pow_le_pow_left₀ (norm_nonneg _) hb 2]

/-- Chord bound when all four critical points lie within unit distance
of one another. -/
theorem norm_quinticCriticalChord_le (a b c d : ℂ)
    (hac : ‖a-c‖≤1) (hbc : ‖b-c‖≤1) (had : ‖a-d‖≤1) (hbd : ‖b-d‖≤1) :
    ‖quinticCriticalChord a b c d‖≤5/6*‖b-a‖^3 := by
  have hc := quintic_midpoint_sq a b c hac hbc
  have hd := quintic_midpoint_sq a b d had hbd
  have hprod : ‖(a+b)/2-c‖*‖(a+b)/2-d‖+‖b-a‖^2/20≤1 := by
    nlinarith only [hc,hd,sq_nonneg (‖(a+b)/2-c‖-‖(a+b)/2-d‖),sq_nonneg ‖b-a‖]
  have hnorm := norm_add_le (((a+b)/2-c)*((a+b)/2-d)) ((b-a)^2/20)
  rw [norm_mul,norm_div,norm_pow] at hnorm
  norm_num at hnorm
  have hlast := hnorm.trans hprod
  rw [quinticCriticalChord,norm_mul,norm_mul,norm_neg,norm_div,norm_pow]
  norm_num
  exact mul_le_of_le_one_right (by positivity) hlast

/-- The normalized bound for the entire set of critical values. -/
theorem quintic_critical_diameter_le_of_unit_dist (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5)
    (hunit : ∀ a b, IsCriticalPoint p a → IsCriticalPoint p b → ‖a-b‖≤1) :
    diam (criticalValues p)≤5/6 := by
  apply diam_le_of_forall_dist_le (by norm_num)
  rintro _ ⟨b,hb,rfl⟩ _ ⟨a,ha,rfl⟩
  by_cases h : a=b
  · subst b; norm_num
  obtain ⟨c,d,hr⟩ := quintic_mark_two_critical_points p hd a b h ha hb
  have hne : p.derivative≠0 := derivative_ne_zero.mpr (by omega)
  have hc : IsCriticalPoint p c := (mem_roots hne).mp (by simp [hr])
  have hd' : IsCriticalPoint p d := (mem_roots hne).mp (by simp [hr])
  rw [dist_eq_norm,quintic_critical_value_difference p hp hd a b c d hr]
  calc
    _ ≤ 5/6*‖b-a‖^3 := norm_quinticCriticalChord_le a b c d (hunit _ _ ha hc)
      (hunit _ _ hb hc) (hunit _ _ ha hd') (hunit _ _ hb hd')
    _ ≤ 5/6 := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) (hunit _ _ hb ha))


/-- With the first two critical points at 0 and 1, these are the signed,
normalized cubic and quadratic coefficients after centering the source. -/
def quinticShapeF (u v : ℂ) : ℂ := -(2+2*(v-u)^2+(u+v-1)^2)/16

def quinticShapeG (u v : ℂ) : ℂ := (u+v-1)*(1-(v-u)^2)/32

def quinticShapeOne (u v : ℂ) : ℂ := (-3+5*(u+v)-10*u*v)/12

def quinticShapeAt (u v : ℂ) : ℂ := u^3*(-3*u^2+5*(u+u*v)-10*v)/12

def quinticShapeValues (u v : ℂ) : Set ℂ :=
  {0,quinticShapeOne u v,quinticShapeAt u v,quinticShapeAt v u}

private def shapePolynomial (u v : ℂ) : ℂ[X] :=
  X^5-C (5/4*(1+u+v))*X^4+C (5/3*(u+v+u*v))*X^3-C (5/2*u*v)*X^2

private theorem shapePolynomial_form (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    p=shapePolynomial u v+C (p.eval 0) := by
  let q := shapePolynomial u v
  have he : (p-q).derivative=0 := by
    rw [derivative_sub,sub_eq_zero,quintic_derivative_of_critical_roots p hp hd 0 1 u v hr]
    apply Polynomial.funext
    intro z
    simp only [q,shapePolynomial,derivative_sub,derivative_add,derivative_C_mul,
      derivative_X_pow,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_pow]
    norm_num
    ring
  have hc := eq_C_of_derivative_eq_zero he
  have h0 : (p-q).coeff 0=p.eval 0 := by
    simp [q,shapePolynomial,coeff_zero_eq_eval_zero]
  rw [h0] at hc
  exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)

/-- The two coefficient formulas are for the centered translate of the
given polynomial itself. -/
theorem quintic_shape_centered_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    3*(centeredPolynomial p).coeff 3/10=quinticShapeF u v ∧
      (centeredPolynomial p).coeff 2/10=quinticShapeG u v := by
  let μ := (1+u+v)/4
  have hpoly := shapePolynomial_form p hp hd u v hr
  have hcoeff4 := congrArg (fun f : ℂ[X] => f.coeff 4) hpoly
  simp only [shapePolynomial,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow,coeff_C]
    at hcoeff4
  norm_num at hcoeff4
  have hshift : centeringShift p=μ := by
    rw [centeringShift,nextCoeff_of_natDegree_pos (by omega),hd]
    norm_num
    dsimp only [μ]
    linear_combination -hcoeff4/5
  have hder : (centeredPolynomial p).derivative=
      C 5*X^4 + C (10*quinticShapeF u v)*X^2 + C (20*quinticShapeG u v)*X +
        C (5*μ*(μ-1)*(μ-u)*(μ-v)) := by
    rw [centeredPolynomial,hshift,derivative_comp,
      quintic_derivative_of_critical_roots p hp hd 0 1 u v hr]
    apply Polynomial.funext
    intro z
    simp only [μ,quinticShapeF,quinticShapeG,derivative_add,derivative_X,derivative_C,
      eval_comp,eval_add,eval_pow,eval_sub,eval_mul,eval_X,eval_C,eval_one,eval_zero]
    ring
  have h2 := congrArg (fun f : ℂ[X] => f.coeff 2) hder
  have h1 := congrArg (fun f : ℂ[X] => f.coeff 1) hder
  simp only [coeff_derivative,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] at h2 h1
  norm_num at h2 h1
  exact ⟨by linear_combination h2/10,by linear_combination h1/20⟩

theorem quintic_marked_critical_iff (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v z : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    IsCriticalPoint p z ↔ z=0 ∨ z=1 ∨ z=u ∨ z=v := by
  rw [IsCriticalPoint,quintic_derivative_of_critical_roots p hp hd 0 1 u v hr]
  simp [sub_eq_zero,or_assoc]

/-- The four critical values, translated by the value at 0. Equality of
sets allows both critical points and critical values to coincide. -/
theorem quintic_shape_critical_values (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    criticalValues p=(fun w => w+p.eval 0) '' quinticShapeValues u v := by
  have he (z : ℂ) : p.eval z=(shapePolynomial u v).eval z+p.eval 0 := by
    simpa only [eval_add,eval_C] using
      congrArg (fun f : ℂ[X] => f.eval z) (shapePolynomial_form p hp hd u v hr)
  have h₁ : (shapePolynomial u v).eval 1=quinticShapeOne u v := by
    simp only [shapePolynomial,quinticShapeOne,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    ring
  have hu : (shapePolynomial u v).eval u=quinticShapeAt u v := by
    simp only [shapePolynomial,quinticShapeAt,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    ring
  have hv : (shapePolynomial u v).eval v=quinticShapeAt v u := by
    simp only [shapePolynomial,quinticShapeAt,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    ring
  have hone := (he 1).trans (congrArg (·+p.eval 0) h₁)
  have hu' := (he u).trans (congrArg (·+p.eval 0) hu)
  have hv' := (he v).trans (congrArg (·+p.eval 0) hv)
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases (quintic_marked_critical_iff p hp hd u v z hr).mp hz with rfl|rfl|rfl|rfl
    · exact ⟨0,by simp [quinticShapeValues],zero_add _⟩
    · exact ⟨_,by simp [quinticShapeValues],hone.symm⟩
    · exact ⟨_,by simp [quinticShapeValues],hu'.symm⟩
    · exact ⟨_,by simp [quinticShapeValues],hv'.symm⟩
  · rintro ⟨w,hw,rfl⟩
    simp only [quinticShapeValues,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨0,(quintic_marked_critical_iff p hp hd u v _ hr).mpr (by simp),by simp⟩
    · exact ⟨1,(quintic_marked_critical_iff p hp hd u v _ hr).mpr (by simp),hone⟩
    · exact ⟨u,(quintic_marked_critical_iff p hp hd u v _ hr).mpr (by simp),hu'⟩
    · exact ⟨v,(quintic_marked_critical_iff p hp hd u v _ hr).mpr (by simp),hv'⟩

theorem quintic_shape_critical_diameter (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    diam (criticalValues p)=diam (quinticShapeValues u v) := by
  rw [quintic_shape_critical_values p hp hd u v hr]
  exact (isometry_add_right (p.eval 0)).diam_image _


theorem compact_diameter_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    simpa only [Set.mem_setOf_eq, dist_eq_norm] using! hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)


/-- Marking and rescaling a farthest pair of critical points reduces every
quintic of positive critical-value diameter to the source-shape chart.
The scale and translation are retained for the subsequent deficit comparison. -/
theorem quintic_farthest_pair_normalization (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (hpos : 0<diam (criticalValues p)) :
    ∃ a b u v : ℂ, a≠0 ∧
      let q := affineNormalizedPolynomial p a b
      q.Monic ∧ q.natDegree=5 ∧ q.derivative.roots={0,1,u,v} ∧
        (∀ x y, IsCriticalPoint q x → IsCriticalPoint q y → ‖x-y‖≤1) ∧
        diam (criticalValues p)=‖a‖^5*diam (quinticShapeValues u v) := by
  have hne : (criticalValues p).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,diam_empty] at hpos
    exact lt_irrefl _ hpos
  have hvs := (criticalValues_finite p (by omega)).isCompact
  obtain ⟨_,⟨r,hr,rfl⟩,_,⟨s,hs,rfl⟩,hrs⟩ := compact_diameter_pair _ hvs hne
  have hneq : r≠s := by
    intro he
    rw [he,sub_self,norm_zero] at hrs
    linarith
  let S : Set ℂ := {z | IsCriticalPoint p z}
  have hS : S.Finite := by
    simpa only [S,IsCriticalPoint,IsRoot] using
      finite_setOfPred_isRoot (derivative_ne_zero.mpr (by omega) : p.derivative≠0)
  obtain ⟨b,hb,c,hc,hdiam⟩ := compact_diameter_pair S hS.isCompact ⟨r,hr⟩
  let a := c-b
  have hsize : ‖a‖=diam S := (norm_sub_rev _ _).trans hdiam
  have ha : a≠0 := by
    have h := dist_le_diam_of_mem hS.isCompact.isBounded (show r∈S from hr) (show s∈S from hs)
    have hpos' := (dist_pos.mpr hneq).trans_le h
    intro hzero
    rw [←hsize,hzero,norm_zero] at hpos'
    exact lt_irrefl _ hpos'
  let q := affineNormalizedPolynomial p a b
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a b ha
  have hdq : q.natDegree=5 := (affineNormalizedPolynomial_natDegree p a b ha).trans hd
  have h₀ : IsCriticalPoint q 0 := (affineNormalizedPolynomial_critical p a b 0 ha).mpr
    (by simpa only [mul_zero,zero_add] using (show IsCriticalPoint p b from hb))
  have h₁ : IsCriticalPoint q 1 := (affineNormalizedPolynomial_critical p a b 1 ha).mpr
    (by simpa only [a,mul_one,sub_add_cancel] using (show IsCriticalPoint p c from hc))
  obtain ⟨u,v,huv⟩ := quintic_mark_two_critical_points q hdq 0 1 zero_ne_one h₀ h₁
  refine ⟨a,b,u,v,ha,hq,hdq,huv,?_,?_⟩
  · intro x y hx hy
    have hxy := dist_le_diam_of_mem hS.isCompact.isBounded
      (show a*x+b∈S from (affineNormalizedPolynomial_critical p a b x ha).mp hx)
      (show a*y+b∈S from (affineNormalizedPolynomial_critical p a b y ha).mp hy)
    rw [dist_eq_norm,show a*x+b-(a*y+b)=a*(x-y) by ring,norm_mul,←hsize] at hxy
    exact (le_of_mul_le_mul_left (by simpa only [mul_one] using hxy) (norm_pos_iff.mpr ha) :
      ‖x-y‖≤1)
  · have hqD := criticalValues_diam_affineNormalizedPolynomial p a b ha
    change diam (criticalValues q)=_ at hqD
    rw [hd,quintic_shape_critical_diameter q hq hdq u v huv] at hqD
    rw [hqD,mul_inv_cancel_left₀ (pow_ne_zero 5 (norm_ne_zero_iff.mpr ha))]

/-- In the chart, the two remaining roots belong to the lens of the two
unit disks, and are within unit distance of each other. -/
theorem quintic_shape_source_lens (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v})
    (hunit : ∀ a b, IsCriticalPoint p a → IsCriticalPoint p b → ‖a-b‖≤1) :
    ‖u‖≤1 ∧ ‖u-1‖≤1 ∧ ‖v‖≤1 ∧ ‖v-1‖≤1 ∧ ‖u-v‖≤1 := by
  have h₀ := (quintic_marked_critical_iff p hp hd u v 0 hr).mpr (by simp)
  have h₁ := (quintic_marked_critical_iff p hp hd u v 1 hr).mpr (by simp)
  have hu := (quintic_marked_critical_iff p hp hd u v u hr).mpr (by simp)
  have hv := (quintic_marked_critical_iff p hp hd u v v hr).mpr (by simp)
  exact ⟨by simpa only [sub_zero] using hunit u 0 hu h₀,hunit u 1 hu h₁,
    by simpa only [sub_zero] using hunit v 0 hv h₀,hunit v 1 hv h₁,hunit u v hu hv⟩


/-- Conditions inherited from a marked farthest pair of critical points. -/
structure QuinticShapeData (u v : ℂ) : Prop where
  u₀ : ‖u‖≤1
  u₁ : ‖u-1‖≤1
  v₀ : ‖v‖≤1
  v₁ : ‖v-1‖≤1
  uv : ‖u-v‖≤1
  collinear : ∃ b a : ℂ, quinticShapeValues u v ⊆ range (fun t : ℝ => b+a*(t:ℂ))
  diameter : diam (quinticShapeValues u v)≤5/6

def QuinticShapeBoundAt (u v : ℂ) : Prop :=
  17/16*(diam (quinticShapeValues u v)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖quinticShapeF u v‖) (5/2*‖quinticShapeG u v‖^(1/3:ℝ))

theorem quintic_shape_data_of_marked (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5)
    (u v : ℂ) (hr : p.derivative.roots={0,1,u,v})
    (hunit : ∀ a b, IsCriticalPoint p a → IsCriticalPoint p b → ‖a-b‖≤1)
    (hcol : ∃ b a : ℂ, criticalValues p ⊆ range (fun t : ℝ => b+a*(t:ℂ))) :
    QuinticShapeData u v := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := quintic_shape_source_lens p hp hd u v hr hunit
  refine ⟨h₀,h₁,h₂,h₃,h₄,?_,?_⟩
  · obtain ⟨b,a,h⟩ := hcol
    refine ⟨b-p.eval 0,a,?_⟩
    intro w hw
    have hm : w+p.eval 0∈criticalValues p := by
      rw [quintic_shape_critical_values p hp hd u v hr]
      exact ⟨w,hw,rfl⟩
    obtain ⟨t,ht⟩ := h hm
    exact ⟨t,by linear_combination ht⟩
  · rw [←quintic_shape_critical_diameter p hp hd u v hr]
    exact quintic_critical_diameter_le_of_unit_dist p hp hd hunit

theorem affine_scale_coeff_div (F : ℂ[X]) (n : ℕ) (hd : F.natDegree=n)
    (a : ℂ) (ha : a≠0) (j : ℕ) (hj : j≤n) :
    (affineNormalizedPolynomial F a 0).coeff j = F.coeff j/a^(n-j) := by
  simp only [affineNormalizedPolynomial,map_zero,add_zero,coeff_C_mul,comp_C_mul_X_coeff,hd]
  have he : a^n=a^(n-j)*a^j := by rw [←pow_add,Nat.sub_add_cancel hj]
  rw [he]
  field_simp

theorem affineNormalizedPolynomial_centered_zero (p : ℂ[X]) (hc : IsCentered p)
    (a : ℂ) (ha : a≠0) : IsCentered (affineNormalizedPolynomial p a 0) := by
  unfold IsCentered at hc ⊢
  rw [affineNormalizedPolynomial_natDegree p a 0 ha]
  simp only [affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul,
    comp_C_mul_X_coeff, hc, zero_mul, mul_zero]


theorem centered_affine (p : ℂ[X]) (hp : p.Monic) (hc : IsCentered p)
    (hn : 0 < p.natDegree) (a b : ℂ) (ha : a ≠ 0) :
    centeredPolynomial (affineNormalizedPolynomial p a b) = affineNormalizedPolynomial p a 0 := by
  let r := affineNormalizedPolynomial p a 0
  let q := affineNormalizedPolynomial p a b
  have hr := affineNormalizedPolynomial_monic p hp a 0 ha
  have hrd : r.natDegree = p.natDegree := affineNormalizedPolynomial_natDegree p a 0 ha
  have hrc := affineNormalizedPolynomial_centered_zero p hc a ha
  have hq : q = r.comp (X + C (b/a)) := by
    apply Polynomial.funext
    intro x
    simp only [q, r, affineNormalizedPolynomial_eval, eval_comp, eval_add, eval_X, eval_C, add_zero]
    congr 2
    field_simp
  have hrpos : 0 < r.natDegree := by rw [hrd]; exact hn
  have hrnext : r.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos hrpos]
    exact hrc
  have hshift : centeringShift q = -(b/a) := by
    rw [centeringShift,hq,nextCoeff_comp_translate r hr,natDegree_comp_translate,hrnext,zero_add]
    field_simp [show (r.natDegree : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hrpos.ne']
  change centeredPolynomial q = r
  rw [centeredPolynomial,hshift,hq]
  apply Polynomial.funext
  intro x
  simp [eval_comp]

theorem proof_shape_normalization : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro p hp hd hc hdiam hcol
  have hcp : IsCentered p := by simpa [IsCentered,hd] using hc
  have hD : diam (criticalValues p) = 2 := hdiam
  obtain ⟨a,b,u,v,ha,hq,hdq,roots,hunit,hsize⟩ :=
    quintic_farthest_pair_normalization p hp hd (by rw [hD]; norm_num)
  let q := affineNormalizedPolynomial p a b
  have hal : ∃ c m : ℂ, criticalValues q ⊆ range (fun t : ℝ => c+m*(t:ℂ)) := by
    refine ⟨0,(a^p.natDegree)⁻¹,?_⟩
    rw [show q=affineNormalizedPolynomial p a b from rfl, criticalValues_affineNormalizedPolynomial p a b ha]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,rfl⟩ := hcol hx
    exact ⟨t,by simp⟩
  have shape := quintic_shape_data_of_marked q hq hdq u v roots hunit hal
  obtain ⟨hf,hg⟩ := quintic_shape_centered_coefficients q hq hdq u v roots
  rw [show centeredPolynomial q = affineNormalizedPolynomial p a 0 from
    centered_affine p hp hcp (by omega) a b ha,
    affine_scale_coeff_div p 5 hd a ha 3 (by decide)] at hf
  rw [show centeredPolynomial q = affineNormalizedPolynomial p a 0 from
    centered_affine p hp hcp (by omega) a b ha,
    affine_scale_coeff_div p 5 hd a ha 2 (by decide)] at hg
  have hn : 0<‖a‖ := norm_pos_iff.mpr ha
  have hs : diam (quinticShapeValues u v)/2=(‖a‖⁻¹)^5 := by
    rw [hD] at hsize
    rw [inv_pow]
    field_simp
    nlinarith only [hsize]
  norm_num only [Nat.reduceSub] at hf hg
  refine ⟨‖a‖,u,v,hn,⟨shape.u₀,shape.u₁,shape.v₀,shape.v₁,shape.uv,shape.collinear,shape.diameter⟩,hs,?_,?_⟩
  · change ‖quinticShapeF u v‖ = _
    rw [←hf,show 3*(p.coeff 3/a^2)/10=(3*p.coeff 3/10)/a^2 by ring,norm_div,norm_pow]
  · change ‖quinticShapeG u v‖ = _
    rw [←hg,show p.coeff 2/a^3/10=(p.coeff 2/10)/a^3 by ring,norm_div,norm_pow]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1.H2 := OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1.proof_shape_normalization
