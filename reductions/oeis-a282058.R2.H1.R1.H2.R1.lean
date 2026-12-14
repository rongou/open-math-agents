import OMAReductions.R_oeis_a282058_R2_H1_R1

/-!
# A congruence sieve for A282058

Write D = 8n+1. For D squarefree and 2 modulo 3, the theorem below
constructs the required representation whenever -D is a square modulo
one of 5, 7, 11, 17, 29 or 37. This includes zero residues.

There is also a second family. When 5 divides D and -D is a nonzero
square modulo 17 or 29, the two even coordinates can be taken divisible
by 4 using a quaternion rotation, then separated modulo 8.

A third argument uses any representation D = 16k² + a² + b² for
which a² + b² has a prime factor congruent to 5 modulo 8. Multiplying
Gaussian integers with a choice of conjugation gives the desired parity.

The three-square theorem and the conversion lemma are imported from
the parent reduction. In the first family, failure forces even entries congruent
to 2 modulo 4 into distinct sign classes modulo 24.
For 5, 29 and 37, rotations from null lines break this restriction.
For 7, 11 and 17, the rotations constrain which two reflections of
denominator 3 may be composed. The resulting recurrence would make
a nonzero integer divisible by every power of 3.
-/

namespace OMA.R_oeis_a282058_R2_H1_R1_H2_R1
open OMA.S_oeis_a282058

/- Write D = 8n+1. A reflection in the plane x = y+z interchanges
the two possible types of even coordinates, (0,0) and (2,2) modulo 4. -/
lemma reflect {x y z : ℤ} (h : (x-y-z)%3=0) :
    ∃ t : ℤ, 3*t = 2*(x-y-z) ∧
      (x-t)^2+(y+t)^2+(z+t)^2 = x^2+y^2+z^2 := by
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero h
  refine ⟨2*k, by omega, ?_⟩
  linear_combination (-4*k) * hk

lemma signed {x y z D : ℤ} (eq : x^2+y^2+z^2=D) (md : D%3=2) :
    (x-y-z)%3=0 ∨ (x+y-z)%3=0 ∨ (x-y+z)%3=0 ∨ (x+y+z)%3=0 := by
  have table : ∀ a b c : ZMod 3, a^2+b^2+c^2=2 →
      a-b-c=0 ∨ a+b-c=0 ∨ a-b+c=0 ∨ a+b+c=0 := by decide +kernel
  have cast : ((x^2+y^2+z^2 : ℤ) : ZMod 3) = 2 := by
    rw [eq]
    exact (ZMod.intCast_eq_intCast_iff' D 2 3).mpr (by exact md) |>.trans (by norm_num)
  push_cast at cast
  have zero (u : ℤ) : u%3=0 ↔ (u : ZMod 3)=0 := by
    simpa using (ZMod.intCast_eq_intCast_iff' u 0 3).symm
  simp only [zero, Int.cast_add, Int.cast_sub]
  exact table x y z cast


/- Adapted from the quaternion lift by @MattGaiser. The coordinate
type and the matrix of generators are inlined here. -/
namespace A004432ShortVectors

open MeasureTheory Module
open scoped ENNReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a004432.R2.H1.lean#L12-L60 (via LTS Wiki)
/-- The rank-four Minkowski bound needed for quaternion lattices of index p². -/
theorem exists_short_vector (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2) :
    ∃ v : L, v ≠ 0 ∧ ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ ^ 2 < 2 * (p : ℝ) := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund := ZLattice.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin 4)))
  change IsAddFundamentalDomain L F volume at hfund
  have hFfinite : volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hF : volume F = ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [← hc, ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      measureReal_def, ENNReal.ofReal_toReal hFfinite]
  let r := Real.sqrt (2 * (p : ℝ))
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hvol : volume F * 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin 4)) < volume B := by
    have hf : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
    have hball := InnerProductSpace.volume_ball_of_dim_even (k := 2) (by omega :
      finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2) (0 : EuclideanSpace ℝ (Fin 4)) r
    change volume B = _ at hball
    rw [hF, hball, hf, ← ENNReal.ofReal_pow hr]
    have h16 : (2 : ℝ≥0∞) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h16, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hpi : 8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hnum := mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hpr)
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hrsq]
    norm_num
    nlinarith
  have hsymm : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    simpa [B, Metric.mem_ball, dist_zero_right] using hx
  have : Countable ↥L.toAddSubgroup := by
    change Countable ↥L
    exact b.repr.injective.countable
  obtain ⟨v, hv, hnorm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := L.toAddSubgroup) hfund hsymm (convex_ball _ _) hvol
  have hnorm' : ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ < r := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hnorm
  refine ⟨v, hv, ?_⟩
  rw [← hrsq]
  exact pow_lt_pow_left₀ hnorm' (norm_nonneg _) (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a004432.R2.H1.lean#L61-L79 (via LTS Wiki)
/-- If squared norms in the lattice are integral multiples of p, the short
vector has squared norm exactly p. -/
theorem exists_vector_of_squared_norm (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2)
    (hdiv : ∀ v : L, ∃ k : ℤ, ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ ^ 2 = (p : ℝ) * (k : ℝ)) :
    ∃ v : L, ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ ^ 2 = (p : ℝ) := by
  obtain ⟨v, hv, hlt⟩ := exists_short_vector p hp L hc
  obtain ⟨k, hk⟩ := hdiv v
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hv' : (v : (EuclideanSpace ℝ (Fin 4))) ≠ 0 := fun h => hv (Subtype.ext h)
  have hpos : 0 < ‖(v : (EuclideanSpace ℝ (Fin 4)))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv')
  rw [hk] at hpos hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_right hpos hp'.le
  have hklt : (k : ℝ) < 2 := by
    rw [mul_comm (2 : ℝ)] at hlt
    exact (mul_lt_mul_iff_right₀ hp').mp hlt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hk2 : k < (2 : ℤ) := by exact_mod_cast hklt
  have hki : k = 1 := by omega
  exact ⟨v, by simpa [hki] using hk⟩

end A004432ShortVectors

open Module Matrix MeasureTheory

namespace A004432Congruence

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a004432.R2.H1.lean#L87-L173 (via LTS Wiki)
set_option maxHeartbeats 1000000 in
/-- A norm-p integral quaternion in the two prescribed congruence planes.
The scalar and final coordinates are determined modulo p by the middle two. -/
theorem exists_norm_lift (p : ℕ) (hp : 0 < p) (A B : ℤ)
    (hab : (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0) :
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p : ℤ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
  classical
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(p:ℝ),0,0,0; 0,p,0,0; A,B,1,0; B,-(A:ℝ),0,1]
  have hd : M.det = (p : ℝ)^2 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [Fin.prod_univ_four, M, pow_two]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hij)
  have hne : M.det ≠ 0 := by rw [hd]; positivity
  let b := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hne)
  have hb : ⇑b = M.row := coe_basisOfPiSpaceOfLinearIndependent _
  let L := Submodule.span ℤ (Set.range b)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let LE := ZLattice.comap ℝ L e.toLinearMap
  have hcov : ZLattice.covolume LE = (p : ℝ)^2 := by
    trans ZLattice.covolume L volume
    · exact ZLattice.covolume_comap L volume volume (e := e) (PiLp.volume_preserving_ofLp _)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b volume),
      ZSpan.volume_real_fundamentalDomain, hb]
    change |M.det| = _
    simp [hd]
  have integerCoords (v : LE) : ∃ r s t u : ℤ,
      (v : (EuclideanSpace ℝ (Fin 4))) 0 = (r : ℝ) ∧
      (v : (EuclideanSpace ℝ (Fin 4))) 1 = (u : ℝ) ∧
      (v : (EuclideanSpace ℝ (Fin 4))) 2 = (s : ℝ) ∧
      (v : (EuclideanSpace ℝ (Fin 4))) 3 = (t : ℝ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
    have hmem : e v.val ∈ Submodule.span ℤ (Set.range b) := v.property
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    rw [hb] at hc
    have hcoords (i : Fin 4) := congrFun hc i
    refine ⟨p*c 0 + A*c 2 + B*c 3, c 2, c 3, p*c 1 + B*c 2 - A*c 3,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hcoords 0
      simp [Fin.sum_univ_four, M, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 1
      simp [Fin.sum_univ_four, M, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 2
      simpa [Fin.sum_univ_four, M, Matrix.row, e] using h.symm
    · have h := hcoords 3
      simpa [Fin.sum_univ_four, M, Matrix.row, e] using h.symm
    · simp
    · simp
  have normCoords (v : LE) (r s t u : ℤ)
      (hr : (v : (EuclideanSpace ℝ (Fin 4))) 0 = (r : ℝ))
      (hu : (v : (EuclideanSpace ℝ (Fin 4))) 1 = (u : ℝ))
      (hs : (v : (EuclideanSpace ℝ (Fin 4))) 2 = (s : ℝ))
      (ht : (v : (EuclideanSpace ℝ (Fin 4))) 3 = (t : ℝ)) :
      ‖(v : (EuclideanSpace ℝ (Fin 4)))‖^2 =
        ((r^2+s^2+t^2+u^2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hr, hu, hs, ht]
    push_cast
    ring
  have hdiv (v : LE) : ∃ k : ℤ, ‖(v : (EuclideanSpace ℝ (Fin 4)))‖^2 =
      (p : ℝ) * (k : ℝ) := by
    obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
    have hz : ((r^2+s^2+t^2+u^2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h₁, h₂]
      linear_combination ((s : ZMod p)^2+(t : ZMod p)^2)*hab
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k, (normCoords v r s t u hr hu hs ht).trans ?_⟩
    exact_mod_cast hk
  obtain ⟨v,hv⟩ := A004432ShortVectors.exists_vector_of_squared_norm p hp LE hcov hdiv
  obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
  refine ⟨r,s,t,u, ?_, h₁, h₂⟩
  rw [normCoords v r s t u hr hu hs ht] at hv
  exact_mod_cast hv

end A004432Congruence

/- If D has a prime divisor p congruent to 3 mod 4, every
representation can switch type. In the other case D is already a
sum of two squares. -/
lemma nullPlane {p : ℕ} [Fact p.Prime] (hp : p%4=3)
    {x y z : ZMod p} (eq : x^2+y^2+z^2=0) :
    ∃ A B : ZMod p, A^2+B^2+1=0 ∧ -B*x+A*y+z=0 := by
  by_cases hz : z=0
  · have zero (u v : ZMod p) (e : u^2+v^2=0) : v=0 := by
      by_contra hv
      have sq : IsSquare (-1:ZMod p) := by
        refine ⟨u/v,?_⟩
        field_simp
        linear_combination -e
      exact (ZMod.exists_sq_eq_neg_one_iff.mp sq) hp
    rw [hz,zero_pow (by decide : 2≠0),add_zero] at eq
    have hy := zero x y eq
    have hx := zero y x (by rwa [add_comm])
    obtain ⟨A,B,h⟩ := ZMod.sq_add_sq p (-1:ZMod p)
    exact ⟨A,B,by linear_combination h,by simp [hz,hy,hx]⟩
  · refine ⟨y/z,-x/z,?_,?_⟩
    · field_simp
      linear_combination eq
    · field_simp
      linear_combination eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a004432.R2.H1.lean#L563-L601 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma conjugateZero {F : Type} [Field F] (A B r s t u x y z : F)
    (hab : A^2+B^2+1=0) (hr : r=A*s+B*t) (hu : u=B*s-A*t)
    (perp : -B*x+A*y+z=0) :
    (r^2+s^2-t^2-u^2)*x + 2*(s*t+r*u)*y + 2*(s*u-r*t)*z = 0 ∧
    2*(s*t-r*u)*x + (r^2-s^2+t^2-u^2)*y + 2*(t*u+r*s)*z = 0 ∧
    2*(s*u+r*t)*x + 2*(t*u-r*s)*y + (r^2-s^2-t^2+u^2)*z = 0 := by
  rw [hr,hu]
  refine ⟨?_,?_,?_⟩
  · linear_combination ((s^2-t^2)*x+2*s*t*y)*hab + 2*(B*(s^2-t^2)-2*A*s*t)*perp
  · linear_combination (2*s*t*x-(s^2-t^2)*y)*hab + 2*(A*(s^2-t^2)+2*B*s*t)*perp
  · linear_combination ((s^2+t^2)*z)*hab - 2*(s^2+t^2)*perp

set_option maxHeartbeats 2000000 in
lemma switchType {n p : ℕ} [Fact p.Prime] (hp : p%4=3) (hd : p ∣ 8*n+1)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) :
    ∃ a b c : ℤ, a^2+b^2+c^2=8*(n:ℤ)+1 ∧ a%2=1 ∧ b%4=0 ∧ c%4=0 := by
  have zero : (x:ZMod p)^2+(y:ZMod p)^2+(z:ZMod p)^2=0 := by
    have h : ((x^2+y^2+z^2:ℤ):ZMod p)=0 := by
      rw [eq]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact_mod_cast hd
    push_cast at h
    exact h
  obtain ⟨A,B,hab,perp⟩ := nullPlane hp zero
  have ca : ((A.val:ℤ):ZMod p)=A := by simp
  have cb : ((B.val:ℤ):ZMod p)=B := by simp
  obtain ⟨r,s,t,u,norm,hr,hu⟩ := A004432Congruence.exists_norm_lift p
    (by omega) A.val B.val (by rw [ca,cb]; exact hab)
  rw [ca,cb] at hr hu
  let X := (r^2+s^2-t^2-u^2)*x + 2*(s*t+r*u)*y + 2*(s*u-r*t)*z
  let Y := 2*(s*t-r*u)*x + (r^2-s^2+t^2-u^2)*y + 2*(t*u+r*s)*z
  let Z := 2*(s*u+r*t)*x + 2*(t*u-r*s)*y + (r^2-s^2-t^2+u^2)*z
  have div : (X:ZMod p)=0 ∧ (Y:ZMod p)=0 ∧ (Z:ZMod p)=0 := by
    dsimp [X,Y,Z]
    push_cast
    exact conjugateZero A B r s t u x y z hab hr hu perp
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp div.1
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp div.2.1
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp div.2.2
  have out : a^2+b^2+c^2=8*(n:ℤ)+1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (by omega : (p:ℤ)≠0))
    calc
      _ = ((p:ℤ)*a)^2+((p:ℤ)*b)^2+((p:ℤ)*c)^2 := by ring
      _ = (r^2+s^2+t^2+u^2)^2*(x^2+y^2+z^2) := by
        rw [← ha,← hb,← hc]
        dsimp [X,Y,Z]
        ring
      _ = _ := by rw [norm,eq]
  have change4 (l k : ℤ) (e : l%4=k%4) : (l:ZMod 4)=(k:ZMod 4) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mpr e
  have cast4 (l k : ℤ) (e : (l:ZMod 4)=(k:ZMod 4)) : l%4=k%4 :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mp e
  have hn : ((r^2+s^2+t^2+u^2:ℤ):ZMod 4)=3 := by
    rw [norm]
    simpa using change4 p 3 (by omega)
  have ex : (x:ZMod 4)=1 ∨ (x:ZMod 4)=3 := by
    by_cases h : x%4=1
    · left; simpa using change4 x 1 (by omega)
    · right; simpa using change4 x 3 (by omega)
  have ey : (y:ZMod 4)=2 := by simpa using change4 y 2 (by omega)
  have ez : (z:ZMod 4)=2 := by simpa using change4 z 2 (by omega)
  have table : ∀ r s t u x : ZMod 4, r^2+s^2+t^2+u^2=3 → (x=1 ∨ x=3) →
      2*(s*t-r*u)*x + (r^2-s^2+t^2-u^2)*2 + 2*(t*u+r*s)*2 = 0 ∧
      2*(s*u+r*t)*x + 2*(t*u-r*s)*2 + (r^2-s^2-t^2+u^2)*2 = 0 := by decide +kernel
  have zero4 : (((p:ℤ)*b:ℤ):ZMod 4)=0 ∧ (((p:ℤ)*c:ℤ):ZMod 4)=0 := by
    rw [← hb,← hc]
    dsimp [Y,Z]
    push_cast at hn ⊢
    rw [ey,ez]
    exact table r s t u x hn ex
  push_cast at zero4
  have pp : (p:ZMod 4)=3 := by simpa using change4 p 3 (by omega)
  rw [pp] at zero4
  have cancel : ∀ b : ZMod 4, 3*b=0 → b=0 := by decide +kernel
  have bv : b%4=0 := cast4 b 0 (by simpa using cancel b zero4.1)
  have cv : c%4=0 := cast4 c 0 (by simpa using cancel c zero4.2)
  refine ⟨a,b,c,out,?_,bv,cv⟩
  by_contra hn
  obtain ⟨i,hi⟩ := Int.dvd_of_emod_eq_zero (show a%2=0 by omega)
  obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero bv
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero cv
  rw [hi,hj,hk] at out
  ring_nf at out
  omega

lemma squareEight (x : ℤ) :
    x^2%8 = if x%2=1 then 1 else if x%4=2 then 4 else 0 := by
  have e : x^2%8=(x%8)^2%8 := by simpa only [pow_two] using Int.mul_emod x x 8
  rw [e,show x%2=x%8%2 by omega,show x%4=x%8%4 by omega]
  have lo : 0 ≤ x%8 := by omega
  have hi : x%8 < 8 := by omega
  interval_cases x%8 <;> decide

/-- Jones and Pall's (8,1) representation by x² + 16y² + 16z². -/
theorem startA (n : ℕ) :
    ∃ x y z : ℤ, x^2+y^2+z^2=8*(n:ℤ)+1 ∧ x%2=1 ∧ y%4=0 ∧ z%4=0 := by
  by_cases pair : ∃ a b : ℕ, 8*n+1=a^2+b^2
  · obtain ⟨a,b,ab⟩ := pair
    have e : (a:ℤ)^2+(b:ℤ)^2=8*(n:ℤ)+1 := by exact_mod_cast ab.symm
    have aa := squareEight a
    have bb := squareEight b
    have cases : ((a:ℤ)%2=1 ∧ (b:ℤ)%4=0) ∨ ((b:ℤ)%2=1 ∧ (a:ℤ)%4=0) := by
      split_ifs at aa bb <;> omega
    rcases cases with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact ⟨a,b,0,by simpa using e,ha,hb,rfl⟩
    · exact ⟨b,a,0,by simpa [add_comm] using e,hb,ha,rfl⟩
  rw [Nat.eq_sq_add_sq_iff] at pair
  push Not at pair
  obtain ⟨p,pm,hp,_⟩ := pair
  have prime : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors pm⟩
  obtain ⟨a,b,c,he⟩ := Ankeny.sum_three_squares (8*n+1) (by omega) (by
    intro k j hk
    cases k with
    | zero => simp only [pow_zero, one_mul] at hk; omega
    | succ k =>
      rw [pow_succ] at hk
      have : 4 ∣ 8*n+1 := ⟨4^k*(8*j+7), by rw [hk]; ring⟩
      omega)
  push_cast at he
  let D := 8*(n:ℤ)+1
  have odd : ∃ u v w : ℤ, u^2+v^2+w^2=D ∧ u%2=1 := by
    by_cases ha : a%2=1
    · exact ⟨a,b,c,he,ha⟩
    by_cases hb : b%2=1
    · exact ⟨b,a,c,by dsimp [D]; linear_combination he,hb⟩
    refine ⟨c,a,b,by dsimp [D]; linear_combination he,?_⟩
    by_contra hc
    obtain ⟨i,hi⟩ := Int.dvd_of_emod_eq_zero (show a%2=0 by omega)
    obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero (show b%2=0 by omega)
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero (show c%2=0 by omega)
    rw [hi,hj,hk] at he
    ring_nf at he
    omega
  obtain ⟨u,v,w,h,hu⟩ := odd
  have aa := squareEight u
  have bb := squareEight v
  have cc := squareEight w
  rw [if_pos hu] at aa
  have cases : (v%4=0 ∧ w%4=0) ∨ (v%4=2 ∧ w%4=2) := by
    dsimp [D] at h
    split_ifs at bb cc <;> omega
  rcases cases with ⟨hv,hw⟩|⟨hv,hw⟩
  · exact ⟨u,v,w,h,hu,hv,hw⟩
  · exact switchType hp (Nat.dvd_of_mem_primeFactors pm) h hu hv hw

lemma startB (n : ℕ) (md : (8*n+1)%3=2) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = 8*(n:ℤ)+1 ∧ x%2=1 ∧ y%4=2 ∧ z%4=2 := by
  let D := 8*(n:ℤ)+1
  have hd : D%3=2 := by dsimp [D]; omega
  obtain ⟨x,y,z,eq,hx,hy,hz⟩ := startA n
  have step (b c : ℤ) (eb : b%4=0) (ec : c%4=0) (e : x^2+b^2+c^2=D)
      (div : (x-b-c)%3=0) :
      ∃ i j k : ℤ, i^2+j^2+k^2=D ∧ i%2=1 ∧ j%4=2 ∧ k%4=2 := by
    obtain ⟨t,ht,et⟩ := reflect div
    exact ⟨x-t,b+t,c+t,et.trans e,by omega,by omega,by omega⟩
  rcases signed eq hd with h1|h1|h1|h1
  · exact step y z hy hz eq h1
  · exact step (-y) z (by omega) hz (by simpa using eq) (by omega)
  · exact step y (-z) hy (by omega) (by simpa using eq) (by omega)
  · exact step (-y) (-z) (by omega) (by omega) (by simpa using eq) (by omega)

lemma finish {n : ℕ} {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) (ne : y%8≠z%8)
    (div : (x-y-z)%3=0) : IsTriPlusTwoOddSq n := by
  obtain ⟨t,ht,et⟩ := reflect div
  have turn {a b c : ℤ} (e : a^2+b^2+c^2=8*(n:ℤ)+1)
      (ha : a%2=1) (hb : b%8=0) (hc : c%8=4) : IsTriPlusTwoOddSq n := by
    have result := A282058.convert (p:=1) (m:=n) ha hb hc (by simpa using e)
    simpa [show (8*n+1)/8=n by omega] using result
  by_cases zero : (y+t)%8=0
  · exact turn (et.trans eq) (by omega) zero (by omega)
  · exact turn (a:=x-t) (b:=z+t) (c:=y+t) (by linear_combination et+eq)
      (by omega) (by omega) (by omega)

/- If a representation is impossible then, up to signs and exchange,
each pair of type (2,2) has residues (2,10) modulo 24. -/
lemma obstruction {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) :
    x%6=3 ∧ ((y%24=2 ∨ y%24=22) ∧ (z%24=10 ∨ z%24=14) ∨
              (z%24=2 ∨ z%24=22) ∧ (y%24=10 ∨ y%24=14)) := by
  have up : y%8=z%8 → (x-y+z)%3≠0 ∧ (x+y-z)%3≠0 := by
    intro same
    constructor
    · intro h
      exact no (finish (y:=y) (z:=-z) (x:=x) (by simpa using eq)
        hx hy (by omega) (by omega) (by omega))
    · intro h
      exact no (finish (x:=x) (y:=-y) (z:=z) (by simpa using eq)
        hx (by omega) hz (by omega) (by omega))
  have dn : y%8≠z%8 → (x-y-z)%3≠0 ∧ (x+y+z)%3≠0 := by
    intro diff
    constructor
    · exact fun h => no (finish eq hx hy hz diff h)
    · intro h
      exact no (finish (x:=x) (y:=-y) (z:=-z) (by simpa using eq)
        hx (by omega) (by omega) (by omega) (by omega))

  have test (b c : ℤ) (e : x^2+b^2+c^2=8*(n:ℤ)+1)
      (h : (x-b+c)%3≠0 ∧ (x+b-c)%3≠0) :
      x%3=0 ∧ b%3≠0 ∧ (b+c)%3=0 := by
    have table : ∀ a b c : ZMod 3, a^2+b^2+c^2=2 →
        a-b+c≠0 ∧ a+b-c≠0 → a=0 ∧ b≠0 ∧ b+c=0 := by decide +kernel
    have zero (u : ℤ) : u%3=0 ↔ (u : ZMod 3)=0 := by
      simpa using (ZMod.intCast_eq_intCast_iff' u 0 3).symm
    have cast : ((x^2+b^2+c^2:ℤ):ZMod 3)=2 := by
      rw [e]
      exact (ZMod.intCast_eq_intCast_iff' (8*(n:ℤ)+1) 2 3).mpr (by omega) |>.trans (by norm_num)
    push_cast at cast
    simp only [ne_eq,zero,Int.cast_add,Int.cast_sub] at h ⊢
    exact table x b c cast h
  have classify (a : ℤ) (ha : a%4=2) :
      a%24=2 ∨ a%24=6 ∨ a%24=10 ∨ a%24=14 ∨ a%24=18 ∨ a%24=22 := by omega
  have cls : x%3=0 ∧ y%3≠0 ∧
      ((y%8=z%8 ∧ (y+z)%3=0) ∨ (y%8≠z%8 ∧ (y-z)%3=0)) := by
    by_cases h : y%8=z%8
    · obtain ⟨a,b,c⟩ := test y z eq (up h)
      exact ⟨a,b,Or.inl ⟨h,c⟩⟩
    · obtain ⟨a,b,c⟩ := test y (-z) (by simpa using eq) (by
        simpa [sub_eq_add_neg,add_assoc] using dn h)
      exact ⟨a,b,Or.inr ⟨h,by omega⟩⟩
  have cy := classify y hy
  have cz := classify z hz
  clear * - cls cy cz hx
  rcases cy with h|h|h|h|h|h <;> omega

lemma obstructA {n : ℕ} (zero : (8*n+1)%5=0)
    (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=0) (hz : z%4=0) :
    y%8=z%8 ∧ x%5=0 ∧ y%5≠0 ∧ z%5≠0 ∧ (y^2+z^2)%5=0 := by
  have turn (a b c : ℤ) (e : a^2+b^2+c^2=8*(n:ℤ)+1)
      (odd : a%2=1) (v : b%4=0) (w : c%4=0) (ne : b%8≠c%8) : False := by
    have get (b c : ℤ) (he : a^2+b^2+c^2=8*(n:ℤ)+1) (u : b%8=0) (t : c%8=4) : False := by
      have got := A282058.convert (p:=1) (m:=n) odd u t (by simpa using he)
      exact no (by simpa [show (8*n+1)/8=n by omega] using got)
    by_cases h : b%8=0
    · exact get b c e h (by omega)
    · exact get c b (by linear_combination e) (by omega) (by omega)
  have same : y%8=z%8 := by by_contra h; exact turn x y z eq hx hy hz h
  have total : (x^2+y^2+z^2)%5=0 := by omega
  have forbid (b c : ℤ) (hb : b%4=0) (hc : c%4=0) (e : x^2+b^2+c^2=8*(n:ℤ)+1)
      (s : b%8=c%8) (h : c%5=0) : False := by
    have pair : (x^2+b^2)%5=0 := by
      obtain ⟨i,hi⟩ := Int.dvd_of_emod_eq_zero h
      rw [hi] at e
      ring_nf at e
      omega
    obtain ⟨a,v,ev,ho,ne,hv⟩ := A282058.five_cross hx hb hc s pair
    exact turn a v c (by linear_combination ev+e) ho hv hc ne
  have nz : z%5≠0 := forbid y z hy hz eq same
  have ny : y%5≠0 := forbid z y hz hy (by linear_combination eq) same.symm
  have table : ∀ a b c : ZMod 5, a^2+b^2+c^2=0 → b≠0 → c≠0 → a=0 := by decide +kernel
  have test (u : ℤ) : u%5=0 ↔ (u:ZMod 5)=0 := by
    simpa using (ZMod.intCast_eq_intCast_iff' u 0 5).symm
  have xx : x%5=0 := by
    rw [test] at total ⊢
    push_cast at total
    exact table x y z total (mt (test y).mpr ny) (mt (test z).mpr nz)
  refine ⟨same,xx,ny,nz,?_⟩
  obtain ⟨i,hi⟩ := Int.dvd_of_emod_eq_zero xx
  rw [hi] at total
  ring_nf at total
  omega

/- Clear a common auxiliary prime from the last two entries.
After dividing them by p, multiply by one of two conjugate
Gaussian integers of norm p². -/
lemma cleanPair {p : ℕ} [Fact p.Prime] (hp : 1<p)
    (a b : ℤ) (norm : a^2+b^2=(p:ℤ)^2) (unit : (2*a:ZMod p)≠0)
    (y z : ℤ) (pos : 0<y^2+z^2) :
    ∃ u v : ℤ, u^2+v^2=y^2+z^2 ∧ ((u:ZMod p)≠0 ∨ (v:ZMod p)≠0) := by
  suffices general : ∀ n : ℕ, ∀ y z : ℤ, (n:ℤ)=y^2+z^2 → 0<n →
      ∃ u v : ℤ, u^2+v^2=y^2+z^2 ∧ ((u:ZMod p)≠0 ∨ (v:ZMod p)≠0) by
    exact general (y^2+z^2).toNat y z (Int.toNat_of_nonneg pos.le) (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y z hn hpos
    by_cases good : (y:ZMod p)≠0 ∨ (z:ZMod p)≠0
    · exact ⟨y,z,rfl,good⟩
    push Not at good
    obtain ⟨Y,hY⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp good.1
    obtain ⟨Z,hZ⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp good.2
    have e : y^2+z^2=(p:ℤ)^2*(Y^2+Z^2) := by rw [hY,hZ]; ring
    have pq : 1<(p:ℤ)^2 := one_lt_pow₀ (by exact_mod_cast hp) (by decide)
    have ps : 0<Y^2+Z^2 := pos_of_mul_pos_right (by omega : 0<(p:ℤ)^2*(Y^2+Z^2)) (by omega)
    have lt := lt_mul_of_one_lt_left ps pq
    obtain ⟨u,v,ev,pr⟩ := ih (Y^2+Z^2).toNat (by omega) Y Z
      (Int.toNat_of_nonneg ps.le) (by omega)
    rw [e,← ev,← norm]
    by_cases ok : ((a*u+b*v:ℤ):ZMod p)≠0 ∨ ((a*v-b*u:ℤ):ZMod p)≠0
    · exact ⟨a*u+b*v,a*v-b*u,by ring,ok⟩
    refine ⟨a*u-b*v,a*v+b*u,by ring,?_⟩
    by_contra fail
    push Not at ok fail
    push_cast at ok fail
    have hu : (2*a:ZMod p)*u=0 := by linear_combination ok.1 + fail.1
    have hv : (2*a:ZMod p)*v=0 := by linear_combination ok.2 + fail.2
    exact pr.elim (fun h => h ((mul_eq_zero.mp hu).resolve_left unit))
      (fun h => h ((mul_eq_zero.mp hv).resolve_left unit))

lemma normalize {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) :
    ∃ b c : ℤ, x^2+b^2+c^2=8*(n:ℤ)+1 ∧ x%6=3 ∧ b%24=2 ∧ c%24=10 := by
  obtain ⟨ox,h⟩ := obstruction md no eq hx hy hz
  have fix (u r : ℤ) (hr : u%24=r ∨ u%24=24-r) (lo : 0<r) (hi : r<24) :
      ∃ v : ℤ, v^2=u^2 ∧ v%24=r := by
    rcases hr with h|h
    · exact ⟨u,rfl,h⟩
    · exact ⟨-u,neg_sq _,by omega⟩
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨b,hb,mb⟩ := fix y 2 l (by decide) (by decide)
    obtain ⟨c,hc,mc⟩ := fix z 10 r (by decide) (by decide)
    exact ⟨b,c,by rw [hb,hc,eq],ox,mb,mc⟩
  · obtain ⟨b,hb,mb⟩ := fix z 2 l (by decide) (by decide)
    obtain ⟨c,hc,mc⟩ := fix y 10 r (by decide) (by decide)
    exact ⟨b,c,by rw [hb,hc]; linear_combination eq,ox,mb,mc⟩

/- A perpendicular null vector (1,A,B) modulo p gives the direction
of a rational orthogonal transformation. The three rows below are all
multiples of that vector modulo p. -/
lemma integralTurn {n p : ℕ}
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    {A B : ZMod p} (perp : (x:ZMod p)+A*y+B*z=0)
    (a b c d e f g h i : ℤ)
    (base :
      a^2+d^2+g^2=(p:ℤ)^2 ∧ b^2+e^2+h^2=(p:ℤ)^2 ∧ c^2+f^2+i^2=(p:ℤ)^2 ∧
      a*b+d*e+g*h=0 ∧ a*c+d*f+g*i=0 ∧ b*c+e*f+h*i=0 ∧
      (b:ZMod p)=a*A ∧ (c:ZMod p)=a*B ∧ (e:ZMod p)=d*A ∧
      (f:ZMod p)=d*B ∧ (h:ZMod p)=g*A ∧ (i:ZMod p)=g*B) (pn : (p:ℤ)≠0) :
    ∃ u v w : ℤ, (p:ℤ)*u=a*x+b*y+c*z ∧ (p:ℤ)*v=d*x+e*y+f*z ∧
      (p:ℤ)*w=g*x+h*y+i*z ∧ u^2+v^2+w^2=8*(n:ℤ)+1 := by
  obtain ⟨aa,bb,cc,ab,ac,bc,ba,ca,ed,fd,hg,ig⟩ := base
  have row (l m k : ℤ) (hm : (m:ZMod p)=l*A) (hk : (k:ZMod p)=l*B) :
      ∃ s : ℤ, (p:ℤ)*s=l*x+m*y+k*z := by
    have div : (p:ℤ) ∣ l*x+m*y+k*z := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hm,hk]
      linear_combination (l:ZMod p) * perp
    obtain ⟨s,hs⟩ := div
    exact ⟨s,hs.symm⟩
  obtain ⟨u,hu⟩ := row a b c ba ca
  obtain ⟨v,hv⟩ := row d e f ed fd
  obtain ⟨w,hw⟩ := row g h i hg ig
  have out : u^2+v^2+w^2=8*(n:ℤ)+1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 pn)
    calc
      _ = ((p:ℤ)*u)^2+((p:ℤ)*v)^2+((p:ℤ)*w)^2 := by ring
      _ = _ := by
        rw [hu,hv,hw]
        linear_combination x^2*aa + y^2*bb + z^2*cc + 2*x*y*ab +
          2*x*z*ac + 2*y*z*bc + (p:ℤ)^2*eq
  exact ⟨u,v,w,hu,hv,hw,out⟩

lemma rotate {n p : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%6=3) (hy : y%24=2) (hz : z%24=10)
    (hp : (p:ℤ)%24=5 ∨ (p:ℤ)%24=13)
    {A B : ZMod p} (perp : (x:ZMod p)+A*y+B*z=0)
    (a b c d e f g h i : ℤ)
    (base :
      a^2+d^2+g^2=(p:ℤ)^2 ∧ b^2+e^2+h^2=(p:ℤ)^2 ∧ c^2+f^2+i^2=(p:ℤ)^2 ∧
      a*b+d*e+g*h=0 ∧ a*c+d*f+g*i=0 ∧ b*c+e*f+h*i=0 ∧
      (b:ZMod p)=a*A ∧ (c:ZMod p)=a*B ∧ (e:ZMod p)=d*A ∧
      (f:ZMod p)=d*B ∧ (h:ZMod p)=g*A ∧ (i:ZMod p)=g*B)
    (cert :
      d%4=0 ∧ g%4=0 ∧ (3*a+2*b+10*c)%2=1 ∧
      (3*d+2*e+10*f)%4=2 ∧ (3*g+2*h+10*i)%4=2 ∧
      ((3*a+2*b+10*c)%3≠0 ∨ (3*d+2*e+10*f)%24=(3*g+2*h+10*i)%24)) : False := by
  obtain ⟨dd,gg,odd,ev,ew,escape⟩ := cert
  obtain ⟨u,v,w,hu,hv,hw,out⟩ := integralTurn eq perp a b c d e f g h i base (by omega)
  have small (s l m k : ℤ) (hs : (p:ℤ)*s=l*x+m*y+k*z) :
      ((p:ℤ)%24*s-(3*l+2*m+10*k))%6=0 := by
    obtain ⟨P,hP⟩ : ∃ t, (p:ℤ)=(p:ℤ)%24+24*t := ⟨(p:ℤ)/24,by omega⟩
    obtain ⟨X,hX⟩ : ∃ t, x=3+6*t := ⟨x/6,by omega⟩
    obtain ⟨Y,hY⟩ : ∃ t, y=2+24*t := ⟨y/24,by omega⟩
    obtain ⟨Z,hZ⟩ : ∃ t, z=10+24*t := ⟨z/24,by omega⟩
    apply Int.emod_eq_zero_of_dvd
    refine ⟨l*X+4*m*Y+4*k*Z-4*P*s,?_⟩
    linear_combination hs - s*hP + l*hX + m*hY + k*hZ
  have large (s l m k : ℤ) (hs : (p:ℤ)*s=l*x+m*y+k*z) (hl : l%4=0) :
      ((p:ℤ)%24*s-(3*l+2*m+10*k))%24=0 := by
    obtain ⟨P,hP⟩ : ∃ t, (p:ℤ)=(p:ℤ)%24+24*t := ⟨(p:ℤ)/24,by omega⟩
    obtain ⟨X,hX⟩ : ∃ t, x=3+6*t := ⟨x/6,by omega⟩
    obtain ⟨Y,hY⟩ : ∃ t, y=2+24*t := ⟨y/24,by omega⟩
    obtain ⟨Z,hZ⟩ : ∃ t, z=10+24*t := ⟨z/24,by omega⟩
    obtain ⟨L,hL⟩ := Int.dvd_of_emod_eq_zero hl
    apply Int.emod_eq_zero_of_dvd
    refine ⟨L*X+m*Y+k*Z-P*s,?_⟩
    linear_combination hs - s*hP + l*hX + m*hY + k*hZ + 6*X*hL
  have su := small u a b c hu
  have sv := large v d e f hv dd
  have sw := large w g h i hw gg
  have step (hu' : u%2=1) (hv' : v%4=2) (hw' : w%4=2) :
      u%3=0 ∧ v%24≠w%24 := by
    have := obstruction md no out hu' hv' hw'
    omega
  clear * - hp step su sv sw odd ev ew escape
  rcases hp with hp|hp <;> rw [hp] at su sv sw <;>
    have h := step (by omega) (by omega) (by omega) <;> omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma avoid5 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%6=3) (hy : y%24=2) (hz : z%24=10)
    (A B : ZMod 5) (iso : A^2+B^2= -1) (perp : (x:ZMod 5)+A*y+B*z=0) : False := by
  have table : ∀ a b : ZMod 5, a^2+b^2= -1 →
      (a=2 ∧ b=0) ∨
      (a=0 ∧ b=2) ∨
      (a=0 ∧ b=3) ∨
      (a=3 ∧ b=0) := by decide +kernel
  have use := rotate md no eq hx hy hz (p:=5) (by decide) perp
  rcases table A B iso with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact use 3 (-4) 0 4 3 0 0 0 5 (by decide +kernel) (by decide +kernel)
  · exact use 3 0 (-4) 0 5 0 4 0 3 (by decide +kernel) (by decide +kernel)
  · exact use 3 0 4 0 5 0 (-4) 0 3 (by decide +kernel) (by decide +kernel)
  · exact use 3 4 0 (-4) 3 0 0 0 5 (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma table17 (A B : ZMod 17) (iso : A^2+B^2= -1) :
    ∃ a b c d e f g h i : ℤ,
      (a^2+d^2+g^2=17^2 ∧ b^2+e^2+h^2=17^2 ∧ c^2+f^2+i^2=17^2 ∧
      a*b+d*e+g*h=0 ∧ a*c+d*f+g*i=0 ∧ b*c+e*f+h*i=0 ∧
      (b:ZMod 17)=a*A ∧ (c:ZMod 17)=a*B ∧ (e:ZMod 17)=d*A ∧
      (f:ZMod 17)=d*B ∧ (h:ZMod 17)=g*A ∧ (i:ZMod 17)=g*B) ∧
      (a%2=1 ∧ d%4=0 ∧ g%4=0 ∧ (e+f)%2=1 ∧ (h+i)%2=1 ∧
      ((d-g)%8=4 ∨ (b^2+c^2)%5≠0)) := by
  have table : ∀ a b : ZMod 17, a^2+b^2= -1 →
      (a=5 ∧ b=5) ∨
      (a=10 ∧ b=1) ∨
      (a=10 ∧ b=16) ∨
      (a=5 ∧ b=12) ∨
      (a=1 ∧ b=10) ∨
      (a=4 ∧ b=0) ∨
      (a=1 ∧ b=7) ∨
      (a=0 ∧ b=4) ∨
      (a=0 ∧ b=13) ∨
      (a=16 ∧ b=10) ∨
      (a=13 ∧ b=0) ∨
      (a=16 ∧ b=7) ∨
      (a=12 ∧ b=5) ∨
      (a=7 ∧ b=1) ∨
      (a=7 ∧ b=16) ∨
      (a=12 ∧ b=12) := by decide +kernel
  rcases table A B iso with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨1,-12,-12,12,9,-8,12,-8,9,by decide +kernel⟩
  · exact ⟨9,-12,-8,12,1,12,-8,-12,9,by decide +kernel⟩
  · exact ⟨9,-12,8,12,1,-12,8,12,9,by decide +kernel⟩
  · exact ⟨1,-12,12,12,9,8,-12,8,9,by decide +kernel⟩
  · exact ⟨9,-8,-12,-8,9,-12,12,12,1,by decide +kernel⟩
  · exact ⟨15,-8,0,8,15,0,0,0,17,by decide +kernel⟩
  · exact ⟨9,-8,12,-8,9,12,-12,-12,1,by decide +kernel⟩
  · exact ⟨15,0,-8,0,17,0,8,0,15,by decide +kernel⟩
  · exact ⟨15,0,8,0,17,0,-8,0,15,by decide +kernel⟩
  · exact ⟨9,8,-12,8,9,12,12,-12,1,by decide +kernel⟩
  · exact ⟨15,8,0,-8,15,0,0,0,17,by decide +kernel⟩
  · exact ⟨9,8,12,8,9,-12,-12,12,1,by decide +kernel⟩
  · exact ⟨1,12,-12,-12,9,8,12,8,9,by decide +kernel⟩
  · exact ⟨9,12,-8,-12,1,-12,-8,12,9,by decide +kernel⟩
  · exact ⟨9,12,8,-12,1,12,8,-12,9,by decide +kernel⟩
  · exact ⟨1,12,12,-12,9,-8,-12,-8,9,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma table29 (A B : ZMod 29) (iso : A^2+B^2= -1) :
    ∃ a b c d e f g h i : ℤ,
      (a^2+d^2+g^2=29^2 ∧ b^2+e^2+h^2=29^2 ∧ c^2+f^2+i^2=29^2 ∧
      a*b+d*e+g*h=0 ∧ a*c+d*f+g*i=0 ∧ b*c+e*f+h*i=0 ∧
      (b:ZMod 29)=a*A ∧ (c:ZMod 29)=a*B ∧ (e:ZMod 29)=d*A ∧
      (f:ZMod 29)=d*B ∧ (h:ZMod 29)=g*A ∧ (i:ZMod 29)=g*B) ∧
      (a%2=1 ∧ d%4=0 ∧ g%4=0 ∧ (e+f)%2=1 ∧ (h+i)%2=1 ∧
      ((d-g)%8=4 ∨ (b^2+c^2)%5≠0)) ∧
      (d%4=0 ∧ g%4=0 ∧ (3*a+2*b+10*c)%2=1 ∧
      (3*d+2*e+10*f)%4=2 ∧ (3*g+2*h+10*i)%4=2 ∧
      ((3*a+2*b+10*c)%3≠0 ∨ (3*d+2*e+10*f)%24=(3*g+2*h+10*i)%24)) := by
  have table : ∀ a b : ZMod 29, a^2+b^2= -1 →
      (a=21 ∧ b=14) ∨
      (a=11 ∧ b=20) ∨
      (a=11 ∧ b=9) ∨
      (a=21 ∧ b=15) ∨
      (a=17 ∧ b=0) ∨
      (a=14 ∧ b=21) ∨
      (a=2 ∧ b=16) ∨
      (a=2 ∧ b=13) ∨
      (a=14 ∧ b=8) ∨
      (a=20 ∧ b=11) ∨
      (a=16 ∧ b=2) ∨
      (a=16 ∧ b=27) ∨
      (a=20 ∧ b=18) ∨
      (a=0 ∧ b=17) ∨
      (a=0 ∧ b=12) ∨
      (a=9 ∧ b=11) ∨
      (a=13 ∧ b=2) ∨
      (a=13 ∧ b=27) ∨
      (a=9 ∧ b=18) ∨
      (a=15 ∧ b=21) ∨
      (a=27 ∧ b=16) ∨
      (a=27 ∧ b=13) ∨
      (a=15 ∧ b=8) ∨
      (a=12 ∧ b=0) ∨
      (a=8 ∧ b=14) ∨
      (a=18 ∧ b=20) ∨
      (a=18 ∧ b=9) ∨
      (a=8 ∧ b=15) := by decide +kernel
  rcases table A B iso with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨3,-24,-16,24,11,-12,16,-12,21,by decide +kernel⟩
  · exact ⟨11,-24,-12,24,3,16,-12,-16,21,by decide +kernel⟩
  · exact ⟨11,-24,12,24,3,-16,12,16,21,by decide +kernel⟩
  · exact ⟨3,-24,16,24,11,12,-16,12,21,by decide +kernel⟩
  · exact ⟨21,-20,0,20,21,0,0,0,29,by decide +kernel⟩
  · exact ⟨3,-16,-24,16,21,-12,24,-12,11,by decide +kernel⟩
  · exact ⟨21,-16,-12,16,3,24,-12,-24,11,by decide +kernel⟩
  · exact ⟨21,-16,12,16,3,-24,12,24,11,by decide +kernel⟩
  · exact ⟨3,-16,24,16,21,12,-24,12,11,by decide +kernel⟩
  · exact ⟨11,-12,-24,-12,21,-16,24,16,3,by decide +kernel⟩
  · exact ⟨21,-12,-16,-12,11,-24,16,24,3,by decide +kernel⟩
  · exact ⟨21,-12,16,-12,11,24,-16,-24,3,by decide +kernel⟩
  · exact ⟨11,-12,24,-12,21,16,-24,-16,3,by decide +kernel⟩
  · exact ⟨21,0,-20,0,29,0,20,0,21,by decide +kernel⟩
  · exact ⟨21,0,20,0,29,0,-20,0,21,by decide +kernel⟩
  · exact ⟨11,12,-24,12,21,16,24,-16,3,by decide +kernel⟩
  · exact ⟨21,12,-16,12,11,24,16,-24,3,by decide +kernel⟩
  · exact ⟨21,12,16,12,11,-24,-16,24,3,by decide +kernel⟩
  · exact ⟨11,12,24,12,21,-16,-24,16,3,by decide +kernel⟩
  · exact ⟨3,16,-24,-16,21,12,24,12,11,by decide +kernel⟩
  · exact ⟨21,16,-12,-16,3,-24,-12,24,11,by decide +kernel⟩
  · exact ⟨21,16,12,-16,3,24,12,-24,11,by decide +kernel⟩
  · exact ⟨3,16,24,-16,21,-12,-24,-12,11,by decide +kernel⟩
  · exact ⟨21,20,0,-20,21,0,0,0,29,by decide +kernel⟩
  · exact ⟨3,24,-16,-24,11,12,16,12,21,by decide +kernel⟩
  · exact ⟨11,24,-12,-24,3,-16,-12,16,21,by decide +kernel⟩
  · exact ⟨11,24,12,-24,3,16,12,-16,21,by decide +kernel⟩
  · exact ⟨3,24,16,-24,11,-12,-16,-12,21,by decide +kernel⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma avoid37 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%6=3) (hy : y%24=2) (hz : z%24=10)
    (A B : ZMod 37) (iso : A^2+B^2= -1) (perp : (x:ZMod 37)+A*y+B*z=0) : False := by
  have table : ∀ a b : ZMod 37, a^2+b^2= -1 →
      (a=25 ∧ b=22) ∨
      (a=25 ∧ b=15) ∨
      (a=3 ∧ b=29) ∨
      (a=11 ∧ b=10) ∨
      (a=11 ∧ b=27) ∨
      (a=3 ∧ b=8) ∨
      (a=29 ∧ b=3) ∨
      (a=32 ∧ b=23) ∨
      (a=32 ∧ b=14) ∨
      (a=29 ∧ b=34) ∨
      (a=10 ∧ b=11) ∨
      (a=6 ∧ b=0) ∨
      (a=10 ∧ b=26) ∨
      (a=22 ∧ b=25) ∨
      (a=23 ∧ b=32) ∨
      (a=23 ∧ b=5) ∨
      (a=22 ∧ b=12) ∨
      (a=0 ∧ b=6) ∨
      (a=0 ∧ b=31) ∨
      (a=15 ∧ b=25) ∨
      (a=14 ∧ b=32) ∨
      (a=14 ∧ b=5) ∨
      (a=15 ∧ b=12) ∨
      (a=27 ∧ b=11) ∨
      (a=31 ∧ b=0) ∨
      (a=27 ∧ b=26) ∨
      (a=8 ∧ b=3) ∨
      (a=5 ∧ b=23) ∨
      (a=5 ∧ b=14) ∨
      (a=8 ∧ b=34) ∨
      (a=34 ∧ b=29) ∨
      (a=26 ∧ b=10) ∨
      (a=26 ∧ b=27) ∨
      (a=34 ∧ b=8) ∨
      (a=12 ∧ b=22) ∨
      (a=12 ∧ b=15) := by decide +kernel
  have use := rotate md no eq hx hy hz (p:=37) (by decide) perp
  rcases table A B iso with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact use 3 (-36) (-8) (-28) 3 (-24) (-24) (-8) 27 (by decide +kernel) (by decide +kernel)
  · exact use 3 (-36) 8 (-28) 3 24 24 8 27 (by decide +kernel) (by decide +kernel)
  · exact use 3 (-28) (-24) (-36) 3 (-8) (-8) (-24) 27 (by decide +kernel) (by decide +kernel)
  · exact use 21 (-28) (-12) 12 21 (-28) 28 12 21 (by decide +kernel) (by decide +kernel)
  · exact use 21 (-28) 12 12 21 28 (-28) (-12) 21 (by decide +kernel) (by decide +kernel)
  · exact use 3 (-28) 24 (-36) 3 8 8 24 27 (by decide +kernel) (by decide +kernel)
  · exact use 3 (-24) (-28) (-8) 27 (-24) (-36) (-8) 3 (by decide +kernel) (by decide +kernel)
  · exact use 27 (-24) (-8) (-8) 3 (-36) (-24) (-28) 3 (by decide +kernel) (by decide +kernel)
  · exact use 27 (-24) 8 (-8) 3 36 24 28 3 (by decide +kernel) (by decide +kernel)
  · exact use 3 (-24) 28 (-8) 27 24 36 8 3 (by decide +kernel) (by decide +kernel)
  · exact use 21 (-12) (-28) 28 21 12 12 (-28) 21 (by decide +kernel) (by decide +kernel)
  · exact use 35 (-12) 0 12 35 0 0 0 37 (by decide +kernel) (by decide +kernel)
  · exact use 21 (-12) 28 28 21 (-12) (-12) 28 21 (by decide +kernel) (by decide +kernel)
  · exact use 3 (-8) (-36) (-24) 27 (-8) (-28) (-24) 3 (by decide +kernel) (by decide +kernel)
  · exact use 27 (-8) (-24) (-24) 3 (-28) (-8) (-36) 3 (by decide +kernel) (by decide +kernel)
  · exact use 27 (-8) 24 (-24) 3 28 8 36 3 (by decide +kernel) (by decide +kernel)
  · exact use 3 (-8) 36 (-24) 27 8 28 24 3 (by decide +kernel) (by decide +kernel)
  · exact use 35 0 (-12) 0 37 0 12 0 35 (by decide +kernel) (by decide +kernel)
  · exact use 35 0 12 0 37 0 (-12) 0 35 (by decide +kernel) (by decide +kernel)
  · exact use 3 8 (-36) 24 27 8 (-28) 24 3 (by decide +kernel) (by decide +kernel)
  · exact use 27 8 (-24) 24 3 28 (-8) 36 3 (by decide +kernel) (by decide +kernel)
  · exact use 27 8 24 24 3 (-28) 8 (-36) 3 (by decide +kernel) (by decide +kernel)
  · exact use 3 8 36 24 27 (-8) 28 (-24) 3 (by decide +kernel) (by decide +kernel)
  · exact use 21 12 (-28) (-28) 21 (-12) 12 28 21 (by decide +kernel) (by decide +kernel)
  · exact use 35 12 0 (-12) 35 0 0 0 37 (by decide +kernel) (by decide +kernel)
  · exact use 21 12 28 (-28) 21 12 (-12) (-28) 21 (by decide +kernel) (by decide +kernel)
  · exact use 3 24 (-28) 8 27 24 (-36) 8 3 (by decide +kernel) (by decide +kernel)
  · exact use 27 24 (-8) 8 3 36 (-24) 28 3 (by decide +kernel) (by decide +kernel)
  · exact use 27 24 8 8 3 (-36) 24 (-28) 3 (by decide +kernel) (by decide +kernel)
  · exact use 3 24 28 8 27 (-24) 36 (-8) 3 (by decide +kernel) (by decide +kernel)
  · exact use 3 28 (-24) 36 3 8 (-8) 24 27 (by decide +kernel) (by decide +kernel)
  · exact use 21 28 (-12) (-12) 21 28 28 (-12) 21 (by decide +kernel) (by decide +kernel)
  · exact use 21 28 12 (-12) 21 (-28) (-28) 12 21 (by decide +kernel) (by decide +kernel)
  · exact use 3 28 24 36 3 (-8) 8 (-24) 27 (by decide +kernel) (by decide +kernel)
  · exact use 3 36 (-8) 28 3 24 (-24) 8 27 (by decide +kernel) (by decide +kernel)
  · exact use 3 36 8 28 3 (-24) 24 (-8) 27 (by decide +kernel) (by decide +kernel)

lemma rotateA {n p : ℕ} (zero : (8*n+1)%5=0) (no : ¬ IsTriPlusTwoOddSq n)
    (hp : (p:ℤ)%8=1 ∨ (p:ℤ)%8=5)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    {A B : ZMod p} (perp : (x:ZMod p)+A*y+B*z=0)
    (a b c d e f g h i : ℤ)
    (hx : x%2=1) (hy : y%4=0) (hz : z%4=0)
    (base :
      a^2+d^2+g^2=(p:ℤ)^2 ∧ b^2+e^2+h^2=(p:ℤ)^2 ∧ c^2+f^2+i^2=(p:ℤ)^2 ∧
      a*b+d*e+g*h=0 ∧ a*c+d*f+g*i=0 ∧ b*c+e*f+h*i=0 ∧
      (b:ZMod p)=a*A ∧ (c:ZMod p)=a*B ∧ (e:ZMod p)=d*A ∧
      (f:ZMod p)=d*B ∧ (h:ZMod p)=g*A ∧ (i:ZMod p)=g*B)
    (guard :
      a%2=1 ∧ d%4=0 ∧ g%4=0 ∧ (e+f)%2=1 ∧ (h+i)%2=1 ∧
      ((d-g)%8=4 ∨ (b^2+c^2)%5≠0)) : False := by
  obtain ⟨u,v,w,hu,hv,hw,out⟩ := integralTurn eq perp a b c d e f g h i base (by omega)
  obtain ⟨same,x0,y5,_,yz⟩ := obstructA zero no eq hx hy hz
  obtain ⟨aa,dd,gg,ef,hi,split⟩ := guard
  obtain ⟨P,hP⟩ : ∃ t, (p:ℤ)=(p:ℤ)%8+8*t := ⟨(p:ℤ)/8,by omega⟩
  obtain ⟨X,hX⟩ : ∃ t, x=1+2*t := ⟨x/2,by omega⟩
  obtain ⟨Y,hY⟩ := Int.dvd_of_emod_eq_zero hy
  obtain ⟨Z,hZ⟩ : ∃ t, z=y+8*t := ⟨(z-y)/8,by omega⟩
  have ou : ((p:ℤ)%8*u-a)%2=0 := by
    apply Int.emod_eq_zero_of_dvd
    refine ⟨a*X+2*(b+c)*Y+4*c*Z-4*P*u,?_⟩
    linear_combination hu - u*hP + a*hX + (b+c)*hY + c*hZ
  have res (s l m k : ℤ) (hs : (p:ℤ)*s=l*x+m*y+k*z)
      (hl : l%4=0) (hm : (m+k)%2=1) : ((p:ℤ)%8*s-l-y)%8=0 := by
    obtain ⟨L,hL⟩ := Int.dvd_of_emod_eq_zero hl
    obtain ⟨M,hM⟩ : ∃ t, m+k=1+2*t := ⟨(m+k)/2,by omega⟩
    apply Int.emod_eq_zero_of_dvd
    refine ⟨L*X+M*Y+k*Z-P*s,?_⟩
    linear_combination hs - s*hP + l*hX + (m+k-1)*hY + k*hZ + 2*X*hL + 4*Y*hM
  have ov := res v d e f hv dd ef
  have ow := res w g h i hw gg hi
  have parity : u%2=1 ∧ v%4=0 ∧ w%4=0 := by
    clear * - ou ov ow hp dd gg aa hy
    rcases hp with h|h <;> rw [h] at ou ov ow <;> omega
  obtain ⟨newSame,u0,_⟩ := obstructA zero no out parity.1 parity.2.1 parity.2.2
  rcases split with diff|nonzero
  · clear * - ov ow hp diff newSame
    rcases hp with h|h <;> rw [h] at ov ow <;> omega
  · have cast (l : ℤ) : l%5=0 ↔ (l:ZMod 5)=0 := by
      simpa using (ZMod.intCast_eq_intCast_iff' l 0 5).symm
    have e5 := congrArg (fun t : ℤ => (t:ZMod 5)) hu
    rw [cast] at yz u0 x0
    push_cast at e5 yz
    rw [u0,x0,mul_zero,mul_zero,zero_add] at e5
    apply nonzero
    rw [cast]
    push_cast
    have prime : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply (mul_eq_zero.mp (show ((b:ZMod 5)^2+(c:ZMod 5)^2)*y^2=0 by
      linear_combination ((c:ZMod 5)*z-b*y)*e5 + (c:ZMod 5)^2*yz)).resolve_right
    exact pow_ne_zero 2 (mt (cast y).mpr y5)

lemma avoid29 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%6=3) (hy : y%24=2) (hz : z%24=10)
    (A B : ZMod 29) (iso : A^2+B^2= -1) (perp : (x:ZMod 29)+A*y+B*z=0) : False := by
  obtain ⟨a,b,c,d,e,f,g,h,i,base,_,check⟩ := table29 A B iso
  exact rotate md no eq hx hy hz (by decide) perp a b c d e f g h i base check

/- If the negative norm is a square in the residue field, the
perpendicular plane contains a null vector. Here we insist that its
first coordinate is nonzero and record exactly the exceptions. -/
lemma polar {K : Type} [Field K] (two : (2:K)≠0) (x y z : K)
    (sq : IsSquare (-(x^2+y^2+z^2)))
    (avoid : ∀ A B : K, A^2+B^2= -1 → x+A*y+B*z=0 → False) :
    y^2+z^2=0 ∧ (x=0 ∨ (y=0 ∧ z=0)) := by
  obtain ⟨t,ht⟩ := sq
  have zero : y^2+z^2=0 := by
    by_contra hn
    apply avoid ((-x*y+t*z)/(y^2+z^2)) ((-x*z-t*y)/(y^2+z^2))
    · field_simp
      linear_combination -(y^2+z^2)*ht
    · field_simp
      ring
  refine ⟨zero, ?_⟩
  by_cases hx : x=0
  · exact Or.inl hx
  by_cases hy : y=0
  · rw [hy,zero_pow (by decide : 2≠0),zero_add] at zero
    exact Or.inr ⟨hy,eq_zero_of_pow_eq_zero zero⟩
  have hz : z≠0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2≠0),add_zero] at zero
    exact hy (eq_zero_of_pow_eq_zero zero)
  exfalso
  apply avoid ((y^2-x^2)/(2*x*y)) ((-y^2-x^2)/(2*x*z))
  · field_simp
    linear_combination (x^2+y^2)^2*zero
  · field_simp
    ring

/-- When five ramifies, a split auxiliary prime gives a nontrivial
null line after clearing its common powers from the last two entries. -/
lemma fiveAndSplit {n p : ℕ} [Fact p.Prime] (zero : (8*n+1)%5=0)
    (ht : (2:ZMod p)≠0) (hf : (4:ZMod p)≠0)
    (a b : ℤ) (norm : a^2+b^2=(p:ℤ)^2) (unit : (2*a:ZMod p)≠0)
    (sq : IsSquare (-(8*(n:ZMod p)+1))) (nz : 8*(n:ZMod p)+1≠0)
    (avoid : ¬ IsTriPlusTwoOddSq n → ∀ {x y z : ℤ}, x^2+y^2+z^2=8*(n:ℤ)+1 →
      x%2=1 → y%4=0 → z%4=0 → ∀ A B : ZMod p,
      A^2+B^2= -1 → (x:ZMod p)+A*y+B*z=0 → False) : IsTriPlusTwoOddSq n := by
  by_contra no
  obtain ⟨x,y,z,eq,hx,hy,hz⟩ := startA n
  have ny := (obstructA zero no eq hx hy hz).2.2.1
  obtain ⟨Y,hY⟩ := Int.dvd_of_emod_eq_zero hy
  obtain ⟨Z,hZ⟩ := Int.dvd_of_emod_eq_zero hz
  have pos : 0<Y^2+Z^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by omega)) (sq_nonneg Z)
  obtain ⟨u,v,ev,pr⟩ := cleanPair (Fact.out : p.Prime).one_lt a b norm unit Y Z pos
  have e : x^2+(4*u)^2+(4*v)^2=8*(n:ℤ)+1 := by
    rw [hY,hZ] at eq
    linear_combination eq + 16*ev
  have ec := congrArg (fun t : ℤ => (t:ZMod p)) e
  push_cast at ec
  have h : IsSquare (-((x:ZMod p)^2+((4*u:ℤ):ZMod p)^2+((4*v:ℤ):ZMod p)^2)) := by
    push_cast
    rwa [ec]
  obtain ⟨cancel,axis⟩ := polar ht _ _ _ h (avoid no e hx (by omega) (by omega))
  push_cast at cancel axis
  rcases axis with x0|⟨u0,v0⟩
  · apply nz
    rw [← ec,add_assoc,cancel,x0]
    ring
  · exact pr.elim (fun h => h ((mul_eq_zero.mp u0).resolve_left hf))
      (fun h => h ((mul_eq_zero.mp v0).resolve_left hf))

theorem fiveFamily (n : ℕ) (zero : (8*n+1)%5=0)
    (aux : (IsSquare (-(8*(n:ZMod 17)+1)) ∧ 8*(n:ZMod 17)+1≠0) ∨
           (IsSquare (-(8*(n:ZMod 29)+1)) ∧ 8*(n:ZMod 29)+1≠0)) :
    IsTriPlusTwoOddSq n := by
  rcases aux with ⟨sq,nz⟩|⟨sq,nz⟩
  · have ht : (2:ZMod 17)≠0 := by decide
    have hf : (4:ZMod 17)≠0 := by decide
    have unit : (2*(15:ℤ):ZMod 17)≠0 := by decide
    have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
    refine fiveAndSplit zero ht hf 15 8 (by norm_num) unit sq nz ?_
    intro no x y z eq hx hy hz A B iso perp
    obtain ⟨a,b,c,d,e,f,g,h,i,base,check⟩ := table17 A B iso
    exact rotateA (p:=17) zero no (by decide) eq perp a b c d e f g h i
      hx hy hz base check
  · have ht : (2:ZMod 29)≠0 := by decide
    have hf : (4:ZMod 29)≠0 := by decide
    have unit : (2*(21:ℤ):ZMod 29)≠0 := by decide
    have hp : Fact (Nat.Prime 29) := ⟨by decide⟩
    refine fiveAndSplit zero ht hf 21 20 (by norm_num) unit sq nz ?_
    intro no x y z eq hx hy hz A B iso perp
    obtain ⟨a,b,c,d,e,f,g,h,i,base,check,_⟩ := table29 A B iso
    exact rotateA (p:=29) zero no (by decide) eq perp a b c d e f g h i
      hx hy hz base check

lemma ramifiedFive {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%6=3) (hy : y%24=2) (hz : z%24=10)
    (zero : (y:ZMod 5)^2+(z:ZMod 5)^2=0) : False := by
  have turn (b : ℤ) (hb : b%24=10 ∨ b%24=14) (eb : b^2=z^2)
      (div : (3*y+4*b)%5=0) : False := by
    let u := (3*y+4*b)/5
    let v := (3*b-4*y)/5
    have hu : 5*u=3*y+4*b := by dsimp [u]; omega
    have hv : 5*v=3*b-4*y := by dsimp [v]; omega
    have norm : x^2+u^2+v^2=8*(n:ℤ)+1 := by
      have hh : 25*(u^2+v^2)=25*(y^2+b^2) := calc
        _ = (5*u)^2+(5*v)^2 := by ring
        _ = _ := by rw [hu,hv]; ring
      linarith only [hh,eq,eb]
    have := obstruction md no norm (by omega) (by omega) (by omega)
    omega
  have table : ∀ a b : ZMod 5, a^2+b^2=0 → 3*a+4*b=0 ∨ 3*a-4*b=0 := by decide +kernel
  rcases table y z zero with h|h
  · apply turn z (Or.inl hz) rfl
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    exact h
  · apply turn (-z) (by omega) (neg_sq z)
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    linear_combination h

/- Move through a triple of type (0,0) and reflect in a different
plane on the way back. The three possible new odd coordinates are
listed to make the congruence argument independent of any choices. -/

set_option maxHeartbeats 1500000 in
lemma stepB {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) (same : y%8=z%8) :
    ∃ a b c : ℤ, a^2+b^2+c^2=8*(n:ℤ)+1 ∧ a%2=1 ∧ b%4=2 ∧ c%4=2 ∧
      b%8=c%8 ∧
      ((9*a=7*x-4*y-4*z ∧ 9*b= -4*x+y-8*z ∧ 9*c= -4*x-8*y+z) ∨
       (9*a=x-4*y+8*z ∧ 9*b= -4*x+7*y+4*z ∧ 9*c=8*x+4*y+z) ∨
       (9*a=x+8*y-4*z ∧ 9*b=8*x+y+4*z ∧ 9*c= -4*x+4*y+7*z)) := by
  have div : (x-y-z)%3=0 := by
    have := obstruction md no eq hx hy hz
    omega
  obtain ⟨t,ht,et⟩ := reflect div
  let u := x-t
  let v := y+t
  let w := z+t
  have en : u^2+v^2+w^2=8*(n:ℤ)+1 := et.trans eq
  have hu : u%2=1 := by dsimp [u]; omega
  have hv : v%4=0 := by dsimp [v]; omega
  have hw : w%4=0 := by dsimp [w]; omega
  have rel : (u-v-w)%3=0 := by dsimp [u,v,w]; omega
  have next : (-u-v-w)%3=0 ∨ (u+v-w)%3=0 ∨ (u-v+w)%3=0 := by
    have table : ∀ a b c : ZMod 3, a-b-c=0 →
        -a-b-c=0 ∨ a+b-c=0 ∨ a-b+c=0 ∨ a^2+b^2+c^2≠2 := by decide +kernel
    have zero (r : ℤ) : r%3=0 ↔ (r : ZMod 3)=0 := by
      simpa using (ZMod.intCast_eq_intCast_iff' r 0 3).symm
    have ne : ((u^2+v^2+w^2:ℤ):ZMod 3)=2 := by
      rw [en]
      exact (ZMod.intCast_eq_intCast_iff' (8*(n:ℤ)+1) 2 3).mpr (by omega) |>.trans (by norm_num)
    push_cast at ne
    simp only [zero,Int.cast_add,Int.cast_neg,Int.cast_sub] at rel ⊢
    rcases table u v w rel with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (h ne).elim
  rcases next with h|h|h
  · obtain ⟨s,hs,es⟩ := reflect (x:=-u) (y:=v) (z:=w) h
    rw [neg_sq] at es
    refine ⟨-u-s,v+s,w+s,es.trans en,by omega,by omega,by omega,by omega,Or.inl ?_⟩
    dsimp [u,v,w] at hs ⊢
    omega
  · obtain ⟨s,hs,es⟩ := reflect (x:=u) (y:=-v) (z:=w) (by omega)
    rw [neg_sq] at es
    refine ⟨u-s,-v+s,w+s,es.trans en,by omega,by omega,by omega,by omega,Or.inr (Or.inl ?_)⟩
    dsimp [u,v,w] at hs ⊢
    omega
  · obtain ⟨s,hs,es⟩ := reflect (x:=u) (y:=v) (z:=-w) (by omega)
    rw [neg_sq] at es
    refine ⟨u-s,v+s,-w+s,es.trans en,by omega,by omega,by omega,by omega,Or.inr (Or.inr ?_)⟩
    dsimp [u,v,w] at hs ⊢
    omega

/- If both continuations always lead to a multiple of the same
linear form, iterate divisibility by three. -/
lemma infiniteThree (s : ℤ → Prop) (a : ℤ) (ha : s a) (nz : a ≠ 0)
    (step : ∀ x, s x → ∃ y z, s y ∧ s z ∧
      (14*x=9*(y-z) ∨ 16*x=9*(y+z))) : False := by
  have div (k : ℕ) : ∀ x, s x → (3:ℤ)^k ∣ x := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      obtain ⟨y,z,hy,hz,h⟩ := step x hx
      obtain ⟨b,hb⟩ := ih y hy
      obtain ⟨c,hc⟩ := ih z hz
      rcases h with h|h
      · have cp : IsCoprime (3:ℤ) 14 := ⟨5,-1,by norm_num⟩
        apply cp.pow_left.dvd_of_dvd_mul_left
        exact ⟨3*(b-c), by rw [h,hb,hc,pow_succ]; ring⟩
      · have cp : IsCoprime (3:ℤ) 16 := ⟨-5,1,by norm_num⟩
        apply cp.pow_left.dvd_of_dvd_mul_left
        exact ⟨3*(b+c), by rw [h,hb,hc,pow_succ]; ring⟩
  have h : (3:ℕ)^a.natAbs ∣ a.natAbs := by
    have d := Int.natAbs_dvd_natAbs.mpr (div a.natAbs a ha)
    simpa using d
  exact (Nat.lt_pow_self (by decide : 1<3) (n:=a.natAbs)).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) h)

/- The filter f records the nonvanishing of the linear forms that
would give a useful integral rotation. For each sign of x, stepB
produces one of three continuations. A finite check on the two indices
shows that either both steps reflect x, or they reflect y and z in
some order. The first case propagates the coordinate x, the second
propagates y+z. Their recurrences are checked over the integers. -/
set_option maxHeartbeats 1000000 in
lemma descend {p n : ℕ} (md : (8*n+1)%3=2)
    (sq : IsSquare (-(8*(n:ZMod p)+1)))
    (d : ZMod p) (hd : d*9=1)
    (f : ZMod p → ZMod p → ZMod p → Bool)
    (valid : ¬ IsTriPlusTwoOddSq n → ∀ {x y z : ℤ}, x^2+y^2+z^2=8*(n:ℤ)+1 →
      x%2=1 → y%4=2 → z%4=2 → y%8=z%8 → f x y z=true)
    (table : ∀ x y z : ZMod p, f x y z=true →
      (∃ t : ZMod p, -(x^2+y^2+z^2)=t*t) →
      let next := fun (r : ZMod p) (i : Fin 3) =>
        if i=0 then (d*(7*r-4*y-4*z),d*(-4*r+y-8*z),d*(-4*r-8*y+z))
        else if i=1 then (d*(r-4*y+8*z),d*(-4*r+7*y+4*z),d*(8*r+4*y+z))
        else (d*(r+8*y-4*z),d*(8*r+y+4*z),d*(-4*r+4*y+7*z))
      ∀ i j : Fin 3,
        let a := next x i
        let b := next (-x) j
        f a.1 a.2.1 a.2.2=true → f b.1 b.2.1 b.2.2=true →
        ((x=0 ∨ y=z) ∧ (a.1=0 ∨ a.2.1=a.2.2) ∧ (b.1=0 ∨ b.2.1=b.2.2) ∧ i=0 ∧ j=0) ∨
        (¬(x=0 ∨ y=z) ∧ ¬(a.1=0 ∨ a.2.1=a.2.2) ∧ ¬(b.1=0 ∨ b.2.1=b.2.2) ∧
          ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)))) : IsTriPlusTwoOddSq n := by
  by_contra no
  let val (x y z : ℤ) := if (x:ZMod p)=0 ∨ (y:ZMod p)=z then x else y+z
  let s (a : ℤ) := ∃ x y z : ℤ, x^2+y^2+z^2=8*(n:ℤ)+1 ∧
    x%2=1 ∧ y%4=2 ∧ z%4=2 ∧ y%8=z%8 ∧ a=val x y z
  obtain ⟨r,u,v,e,o,l,m⟩ := startB n md
  obtain ⟨b,c,he,hr,hb,hc⟩ := normalize md no e o l m
  refine infiniteThree s (val r b c)
    ⟨r,b,c,he,o,by omega,by omega,by omega,rfl⟩ (by dsimp [val]; split <;> omega) ?_
  rintro _ ⟨x,y,z,eq,hx,hy,hz,same,rfl⟩
  let next := fun (r : ZMod p) (i : Fin 3) =>
    if i=0 then (d*(7*r-4*y-4*z),d*(-4*r+y-8*z),d*(-4*r-8*y+z))
    else if i=1 then (d*(r-4*y+8*z),d*(-4*r+7*y+4*z),d*(8*r+4*y+z))
    else (d*(r+8*y-4*z),d*(8*r+y+4*z),d*(-4*r+4*y+7*z))
  have one (w : ℤ) (ew : w^2+y^2+z^2=8*(n:ℤ)+1) (ow : w%2=1) :
      ∃ (i : Fin 3) (a b c : ℤ), s (val a b c) ∧ f a b c=true ∧
       next w i = ((a:ZMod p),(b:ZMod p),(c:ZMod p)) ∧
       (i=0 → 9*a=7*w-4*y-4*z) ∧ (i=1 → 9*(b+c)=4*w+11*y+5*z) ∧
       (i=2 → 9*(b+c)=4*w+5*y+11*z) := by
    obtain ⟨a,b,c,en,ha,hb,hc,hs,H⟩ := stepB md no ew ow hy hz same
    have h : s (val a b c) := ⟨a,b,c,en,ha,hb,hc,hs,rfl⟩
    have hf := valid no en ha hb hc hs
    have conv (a b : ℤ) (e : 9*a=b) : d*(b:ZMod p)=a := by
      rw [← e]
      push_cast
      rw [← mul_assoc,hd,one_mul]
    rcases H with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
    · refine ⟨0,a,b,c,h,hf,?_,fun _ => i,by simp,by simp⟩
      have ia := conv _ _ i
      have ib := conv _ _ j
      have ic := conv _ _ k
      push_cast at ia ib ic
      simp [next,ia,ib,ic, -neg_mul]
    · refine ⟨1,a,b,c,h,hf,?_,by simp,fun _ => by omega,by simp⟩
      have ia := conv _ _ i
      have ib := conv _ _ j
      have ic := conv _ _ k
      push_cast at ia ib ic
      simp [next,ia,ib,ic, -neg_mul]
    · refine ⟨2,a,b,c,h,hf,?_,by simp,by simp,fun _ => by omega⟩
      have ia := conv _ _ i
      have ib := conv _ _ j
      have ic := conv _ _ k
      push_cast at ia ib ic
      simp [next,ia,ib,ic, -neg_mul]
  obtain ⟨i,a,b,c,H,F,I,X,Y,Z⟩ := one x eq hx
  obtain ⟨j,l,m,k,H',F',J,X',Y',Z'⟩ := one (-x) (by simpa using eq) (by omega)
  refine ⟨_,_,H,H',?_⟩
  have ee := congrArg (fun t : ℤ => (t:ZMod p)) eq
  push_cast at ee
  rw [← ee] at sq
  have tab := table x y z (valid no eq hx hy hz same) sq i j
  rw [Int.cast_neg] at J
  dsimp only [next] at I J
  simp only [I,J] at tab
  rcases tab F F' with ⟨a0,b0,c0,i0,j0⟩|⟨a0,b0,c0,pair⟩
  · simp only [val,if_pos a0,if_pos b0,if_pos c0]
    exact Or.inl (by linarith only [X i0,X' j0])
  · simp only [val,if_neg a0,if_neg b0,if_neg c0]
    rcases pair with ⟨i1,j2⟩|⟨i2,j1⟩
    · exact Or.inr (by linarith only [Y i1,Z' j2])
    · exact Or.inr (by linarith only [Z i2,Y' j1])

set_option maxHeartbeats 1000000 in
lemma exclude7_0 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) (same : y%8=z%8) :
    3*(x:ZMod 7)+6*y+2*z≠0 := by
  intro h
  have div : (3*x+6*y+2*z)%7=0 := by
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact h
  let u := (3*x+6*y+2*z)/7
  let v := (-2*x+3*y-6*z)/7
  let w := (-6*x+2*y+3*z)/7
  have hu : 7*u=3*x+6*y+2*z := by dsimp [u]; omega
  have hv : 7*v= -2*x+3*y-6*z := by dsimp [v]; omega
  have hw : 7*w= -6*x+2*y+3*z := by dsimp [w]; omega
  have norm : u^2+v^2+w^2=8*(n:ℤ)+1 := by
    have hh : 49*(u^2+v^2+w^2)=49*(x^2+y^2+z^2) := calc
      _ = (7*u)^2+(7*v)^2+(7*w)^2 := by ring
      _ = _ := by rw [hu,hv,hw]; ring
    linarith only [hh,eq]
  have ev : (v%8=0 ∧ w%8=4) ∨ (w%8=0 ∧ v%8=4) := by omega
  have turn (b c : ℤ) (e : u^2+b^2+c^2=8*(n:ℤ)+1)
      (hb : b%8=0) (hc : c%8=4) : False := by
    have result := A282058.convert (p:=1) (m:=n) (x:=u) (by omega) hb hc (by simpa using e)
    exact no (by simpa [show (8*n+1)/8=n by omega] using result)
  rcases ev with ⟨l,r⟩|⟨l,r⟩
  · exact turn v w norm l r
  · exact turn w v (by linear_combination norm) l r

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 4096 in
lemma descend7 {n : ℕ} (md : (8*n+1)%3=2) (sq : IsSquare (-(8*(n:ZMod 7)+1))) :
    IsTriPlusTwoOddSq n := by
  refine descend md sq 4 (by decide)
    (fun x y z => decide (
      3*x+6*y+2*z≠0 ∧
      -3*x+6*y+2*z≠0 ∧
      3*x+6*z+2*y≠0 ∧
      -3*x+6*z+2*y≠0)) ?_ (by decide +kernel)
  intro no x y z eq hx hy hz same
  apply decide_eq_true
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude7_0 md no (x:=x) (y:=y) (z:=z) eq hx hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude7_0 md no (x:= -x) (y:=y) (z:=z) (by simpa using eq) (by omega) hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude7_0 md no (x:=x) (y:=z) (z:=y) (by linear_combination eq) hx hz hy same.symm
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude7_0 md no (x:= -x) (y:=z) (z:=y) (by rw [neg_sq]; linear_combination eq) (by omega) hz hy same.symm

set_option maxHeartbeats 1000000 in
lemma exclude11_0 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) (same : y%8=z%8) :
    7*(x:ZMod 11)+6*y-6*z≠0 := by
  intro h
  have div : (7*x+6*y-6*z)%11=0 := by
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    exact h
  let u := (7*x+6*y-6*z)/11
  let v := (-6*x+9*y+2*z)/11
  let w := (6*x+2*y+9*z)/11
  have hu : 11*u=7*x+6*y-6*z := by dsimp [u]; omega
  have hv : 11*v= -6*x+9*y+2*z := by dsimp [v]; omega
  have hw : 11*w=6*x+2*y+9*z := by dsimp [w]; omega
  have norm : u^2+v^2+w^2=8*(n:ℤ)+1 := by
    have hh : 121*(u^2+v^2+w^2)=121*(x^2+y^2+z^2) := calc
      _ = (11*u)^2+(11*v)^2+(11*w)^2 := by ring
      _ = _ := by rw [hu,hv,hw]; ring
    linarith only [hh,eq]
  have ev : (v%8=0 ∧ w%8=4) ∨ (w%8=0 ∧ v%8=4) := by omega
  have turn (b c : ℤ) (e : u^2+b^2+c^2=8*(n:ℤ)+1)
      (hb : b%8=0) (hc : c%8=4) : False := by
    have result := A282058.convert (p:=1) (m:=n) (x:=u) (by omega) hb hc (by simpa using e)
    exact no (by simpa [show (8*n+1)/8=n by omega] using result)
  rcases ev with ⟨l,r⟩|⟨l,r⟩
  · exact turn v w norm l r
  · exact turn w v (by linear_combination norm) l r

set_option maxHeartbeats 1000000 in
lemma exclude11_1 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) (same : y%8=z%8) :
    9*(x:ZMod 11)+6*y+2*z≠0 := by
  intro h
  have div : (9*x+6*y+2*z)%11=0 := by
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    exact h
  let u := (9*x+6*y+2*z)/11
  let v := (-6*x+7*y+6*z)/11
  let w := (2*x-6*y+9*z)/11
  have hu : 11*u=9*x+6*y+2*z := by dsimp [u]; omega
  have hv : 11*v= -6*x+7*y+6*z := by dsimp [v]; omega
  have hw : 11*w=2*x-6*y+9*z := by dsimp [w]; omega
  have norm : u^2+v^2+w^2=8*(n:ℤ)+1 := by
    have hh : 121*(u^2+v^2+w^2)=121*(x^2+y^2+z^2) := calc
      _ = (11*u)^2+(11*v)^2+(11*w)^2 := by ring
      _ = _ := by rw [hu,hv,hw]; ring
    linarith only [hh,eq]
  have ev : (v%8=0 ∧ w%8=4) ∨ (w%8=0 ∧ v%8=4) := by omega
  have turn (b c : ℤ) (e : u^2+b^2+c^2=8*(n:ℤ)+1)
      (hb : b%8=0) (hc : c%8=4) : False := by
    have result := A282058.convert (p:=1) (m:=n) (x:=u) (by omega) hb hc (by simpa using e)
    exact no (by simpa [show (8*n+1)/8=n by omega] using result)
  rcases ev with ⟨l,r⟩|⟨l,r⟩
  · exact turn v w norm l r
  · exact turn w v (by linear_combination norm) l r

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 4096 in
lemma descend11 {n : ℕ} (md : (8*n+1)%3=2) (sq : IsSquare (-(8*(n:ZMod 11)+1))) :
    IsTriPlusTwoOddSq n := by
  refine descend md sq 5 (by decide)
    (fun x y z => decide (
      7*x+6*y-6*z≠0 ∧
      7*x+6*z-6*y≠0 ∧
      9*x+6*y+2*z≠0 ∧
      -9*x+6*y+2*z≠0 ∧
      9*x+6*z+2*y≠0 ∧
      -9*x+6*z+2*y≠0)) ?_ (by decide +kernel)
  intro no x y z eq hx hy hz same
  apply decide_eq_true
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude11_0 md no (x:=x) (y:=y) (z:=z) eq hx hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude11_0 md no (x:=x) (y:=z) (z:=y) (by linear_combination eq) hx hz hy same.symm
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude11_1 md no (x:=x) (y:=y) (z:=z) eq hx hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude11_1 md no (x:= -x) (y:=y) (z:=z) (by simpa using eq) (by omega) hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude11_1 md no (x:=x) (y:=z) (z:=y) (by linear_combination eq) hx hz hy same.symm
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude11_1 md no (x:= -x) (y:=z) (z:=y) (by rw [neg_sq]; linear_combination eq) (by omega) hz hy same.symm

set_option maxHeartbeats 1000000 in
lemma exclude17_0 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) (same : y%8=z%8) :
    15*(x:ZMod 17)+8*y≠0 := by
  intro h
  have div : (15*x+8*y)%17=0 := by
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    exact h
  let u := (15*x+8*y)/17
  let v := (-8*x+15*y)/17
  let w := (17*z)/17
  have hu : 17*u=15*x+8*y := by dsimp [u]; omega
  have hv : 17*v= -8*x+15*y := by dsimp [v]; omega
  have hw : 17*w=17*z := by dsimp [w]; omega
  have norm : u^2+v^2+w^2=8*(n:ℤ)+1 := by
    have hh : 289*(u^2+v^2+w^2)=289*(x^2+y^2+z^2) := calc
      _ = (17*u)^2+(17*v)^2+(17*w)^2 := by ring
      _ = _ := by rw [hu,hv,hw]; ring
    linarith only [hh,eq]
  have obs := obstruction md no eq hx hy hz
  have out := (obstruction md no norm (by omega) (by omega) (by omega)).1
  omega

set_option maxHeartbeats 1000000 in
lemma exclude17_1 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) (same : y%8=z%8) :
    9*(x:ZMod 17)+12*y-8*z≠0 := by
  intro h
  have div : (9*x+12*y-8*z)%17=0 := by
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    exact h
  let u := (9*x+12*y-8*z)/17
  let v := (-12*x+1*y-12*z)/17
  let w := (-8*x+12*y+9*z)/17
  have hu : 17*u=9*x+12*y-8*z := by dsimp [u]; omega
  have hv : 17*v= -12*x+1*y-12*z := by dsimp [v]; omega
  have hw : 17*w= -8*x+12*y+9*z := by dsimp [w]; omega
  have norm : u^2+v^2+w^2=8*(n:ℤ)+1 := by
    have hh : 289*(u^2+v^2+w^2)=289*(x^2+y^2+z^2) := calc
      _ = (17*u)^2+(17*v)^2+(17*w)^2 := by ring
      _ = _ := by rw [hu,hv,hw]; ring
    linarith only [hh,eq]
  have obs := obstruction md no eq hx hy hz
  have out := (obstruction md no norm (by omega) (by omega) (by omega)).1
  omega

set_option maxHeartbeats 1000000 in
lemma exclude17_2 {n : ℕ} (md : (8*n+1)%3=2) (no : ¬ IsTriPlusTwoOddSq n)
    {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
    (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) (same : y%8=z%8) :
    9*(x:ZMod 17)+12*y+8*z≠0 := by
  intro h
  have div : (9*x+12*y+8*z)%17=0 := by
    apply Int.emod_eq_zero_of_dvd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    exact h
  let u := (9*x+12*y+8*z)/17
  let v := (-12*x+1*y+12*z)/17
  let w := (8*x-12*y+9*z)/17
  have hu : 17*u=9*x+12*y+8*z := by dsimp [u]; omega
  have hv : 17*v= -12*x+1*y+12*z := by dsimp [v]; omega
  have hw : 17*w=8*x-12*y+9*z := by dsimp [w]; omega
  have norm : u^2+v^2+w^2=8*(n:ℤ)+1 := by
    have hh : 289*(u^2+v^2+w^2)=289*(x^2+y^2+z^2) := calc
      _ = (17*u)^2+(17*v)^2+(17*w)^2 := by ring
      _ = _ := by rw [hu,hv,hw]; ring
    linarith only [hh,eq]
  have obs := obstruction md no eq hx hy hz
  have out := (obstruction md no norm (by omega) (by omega) (by omega)).1
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 4096 in
lemma descend17 {n : ℕ} (md : (8*n+1)%3=2) (sq : IsSquare (-(8*(n:ZMod 17)+1))) :
    IsTriPlusTwoOddSq n := by
  refine descend md sq 2 (by decide)
    (fun x y z => decide (
      15*x+8*y≠0 ∧
      -15*x+8*y≠0 ∧
      15*x+8*z≠0 ∧
      -15*x+8*z≠0 ∧
      9*x+12*y-8*z≠0 ∧
      -9*x+12*y-8*z≠0 ∧
      9*x+12*z-8*y≠0 ∧
      -9*x+12*z-8*y≠0 ∧
      9*x+12*y+8*z≠0 ∧
      -9*x+12*y+8*z≠0 ∧
      9*x+12*z+8*y≠0 ∧
      -9*x+12*z+8*y≠0)) ?_ (by decide +kernel)
  intro no x y z eq hx hy hz same
  apply decide_eq_true
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_0 md no (x:=x) (y:=y) (z:=z) eq hx hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_0 md no (x:= -x) (y:=y) (z:=z) (by simpa using eq) (by omega) hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_0 md no (x:=x) (y:=z) (z:=y) (by linear_combination eq) hx hz hy same.symm
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_0 md no (x:= -x) (y:=z) (z:=y) (by rw [neg_sq]; linear_combination eq) (by omega) hz hy same.symm
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_1 md no (x:=x) (y:=y) (z:=z) eq hx hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_1 md no (x:= -x) (y:=y) (z:=z) (by simpa using eq) (by omega) hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_1 md no (x:=x) (y:=z) (z:=y) (by linear_combination eq) hx hz hy same.symm
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_1 md no (x:= -x) (y:=z) (z:=y) (by rw [neg_sq]; linear_combination eq) (by omega) hz hy same.symm
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_2 md no (x:=x) (y:=y) (z:=z) eq hx hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_2 md no (x:= -x) (y:=y) (z:=z) (by simpa using eq) (by omega) hy hz same
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_2 md no (x:=x) (y:=z) (z:=y) (by linear_combination eq) hx hz hy same.symm
  · simpa only [Int.cast_neg,mul_neg,neg_mul] using exclude17_2 md no (x:= -x) (y:=z) (z:=y) (by rw [neg_sq]; linear_combination eq) (by omega) hz hy same.symm

lemma escapeAxis {K : Type} [Field K]
    (h32 : (32:K)≠0) (h80 : (80:K)≠0)
    (x y z a : K) (hn : ¬(x=0 ∧ y=0 ∧ z=0))
    (hz : y^2+z^2=0) (ax : x=0 ∨ (y=0 ∧ z=0))
    (step : 9*a=7*x-4*y-4*z ∨ 9*a=x-4*y+8*z ∨ 9*a=x+8*y-4*z)
    (sq : a^2=x^2+y^2+z^2) : False := by
  rcases ax with hx | ⟨hy,hz'⟩
  · have ha : a=0 := by apply eq_zero_of_pow_eq_zero (n:=2); rw [sq,add_assoc,hz,hx]; ring
    rw [hx,ha] at step
    have test (u v : K) (e : 0=u*y+v*z) (ne : u^2+v^2≠0) : False := by
      have yy : (u^2+v^2)*y^2=0 := by
        linear_combination (v*z-u*y)*e + v^2*hz
      have hy : y=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp yy).resolve_left ne)
      rw [hy,zero_pow (by decide : 2≠0),zero_add] at hz
      exact hn ⟨hx,hy,eq_zero_of_pow_eq_zero hz⟩
    rcases step with s|s|s
    · exact test 4 4 (by linear_combination -s) (by convert h32 using 1; norm_num)
    · exact test (-4) 8 (by linear_combination s) (by convert h80 using 1; norm_num)
    · exact test 8 (-4) (by linear_combination s) (by convert h80 using 1; norm_num)
  · rw [hy,hz'] at sq step
    have nx : x≠0 := fun h => hn ⟨h,hy,hz'⟩
    rcases step with s|s|s
    · apply mul_ne_zero h32 (pow_ne_zero 2 nx)
      linear_combination (9*a+7*x)*s - 81*sq
    · apply mul_ne_zero h80 (pow_ne_zero 2 nx)
      linear_combination (9*a+x)*s - 81*sq
    · apply mul_ne_zero h80 (pow_ne_zero 2 nx)
      linear_combination (9*a+x)*s - 81*sq

lemma splitPrime {n p : ℕ} [Fact p.Prime] (hs : Squarefree (8*n+1))
    (md : (8*n+1)%3=2)
    (ht : (2:ZMod p)≠0) (h32 : (32:ZMod p)≠0) (h80 : (80:ZMod p)≠0)
    (sq : IsSquare (-(8*(n:ZMod p)+1)))
    (avoid : ¬ IsTriPlusTwoOddSq n → ∀ {x y z : ℤ}, x^2+y^2+z^2=8*(n:ℤ)+1 →
      x%6=3 → y%24=2 → z%24=10 → ∀ A B : ZMod p,
      A^2+B^2= -1 → (x:ZMod p)+A*y+B*z=0 → False) : IsTriPlusTwoOddSq n := by
  by_contra no
  have axis {x y z : ℤ} (eq : x^2+y^2+z^2=8*(n:ℤ)+1)
      (hx : x%6=3) (hy : y%24=2) (hz : z%24=10) :
      (y:ZMod p)^2+(z:ZMod p)^2=0 ∧
      ((x:ZMod p)=0 ∨ ((y:ZMod p)=0 ∧ (z:ZMod p)=0)) := by
    have e := congrArg (fun t : ℤ => (t:ZMod p)) eq
    push_cast at e
    exact polar ht _ _ _ (by rw [e]; exact sq) (avoid no eq hx hy hz)
  obtain ⟨x,b,c,he,ho,hb,hc⟩ := startB n md
  obtain ⟨y,z,eq,hx,hy,hz⟩ := normalize md no he ho hb hc
  obtain ⟨zero,ax⟩ := axis eq hx hy hz
  have primitive : ¬((x:ZMod p)=0 ∧ (y:ZMod p)=0 ∧ (z:ZMod p)=0) := by
    rintro ⟨xx,yy,zz⟩
    obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp xx
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp yy
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp zz
    have div : ((p*p:ℕ):ℤ) ∣ ((8*n+1:ℕ):ℤ) := by
      refine ⟨i^2+j^2+k^2,?_⟩
      push_cast
      rw [← eq,hi,hj,hk]
      ring
    have one := Nat.isUnit_iff.mp (hs p (Int.natCast_dvd_natCast.mp div))
    exact (Fact.out : p.Prime).ne_one one
  obtain ⟨a,u,v,norm,ha,hu,hv,_,step⟩ :=
    stepB md no eq ho (by omega) (by omega) (by omega)
  obtain ⟨d,e,rep,oa,od,oe⟩ := normalize md no norm ha hu hv
  have rest := (axis rep oa od oe).1
  have ee := congrArg (fun t : ℤ => (t:ZMod p)) (rep.trans eq.symm)
  push_cast at ee
  rw [add_assoc,rest,add_zero] at ee
  apply escapeAxis h32 h80 _ _ _ _ primitive zero ax _ ee
  rcases step with ⟨s,_⟩|⟨s,_⟩|⟨s,_⟩
  · left
    simpa using congrArg (fun t : ℤ => (t:ZMod p)) s
  · right; left
    simpa using congrArg (fun t : ℤ => (t:ZMod p)) s
  · right; right
    simpa using congrArg (fun t : ℤ => (t:ZMod p)) s

/- An odd sum of two squares congruent to five modulo eight has
one odd coordinate and one coordinate exactly divisible by two. -/
lemma factorFive {m : ℕ} (hm : m%8=5)
    (two : ∃ a b : ℕ, m=a^2+b^2) :
    ∃ a b : ℤ, a^2+b^2=(m:ℤ) ∧ a%2=1 ∧ b%4=2 := by
  obtain ⟨a,b,eq⟩ := two
  have e : (a:ℤ)^2+(b:ℤ)^2=m := by exact_mod_cast eq.symm
  have aa := squareEight a
  have bb := squareEight b
  have cases : ((a:ℤ)%2=1 ∧ (b:ℤ)%4=2) ∨ ((b:ℤ)%2=1 ∧ (a:ℤ)%4=2) := by
    split_ifs at aa bb <;> omega
  rcases cases with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact ⟨a,b,e,ha,hb⟩
  · exact ⟨b,a,by rwa [add_comm],hb,ha⟩

/-- Multiply two Gaussian norms in the class five modulo eight.
One of the two imaginary parts is four modulo eight. -/
lemma gaussianProduct {n k a b p : ℕ} (rep : 8*n+1=16*k^2+(a^2+b^2))
    (prime : p.Prime) (hp : p ∣ a^2+b^2) (h5 : p%8=5) : IsTriPlusTwoOddSq n := by
  obtain ⟨m,hm⟩ := hp
  have pm : 8*n+1=16*k^2+p*m := by rw [rep,hm]
  have m5 : m%8=5 := by
    have e : (p*m)%8=1 := by omega
    rw [Nat.mul_mod p m,h5] at e
    omega
  have ft : Fact p.Prime := ⟨prime⟩
  have two : ∃ u v : ℕ, m=u^2+v^2 := by
    have e := (Nat.eq_sq_add_sq_iff (n:=p*m)).mp ⟨a,b,hm.symm⟩
    rw [Nat.eq_sq_add_sq_iff]
    intro q hq h3
    obtain ⟨pq,dq,m0⟩ := Nat.mem_primeFactors.mp hq
    have fq : Fact q.Prime := ⟨pq⟩
    have ne : ¬ q ∣ p := fun h =>
      have same := (Nat.prime_dvd_prime_iff_eq pq prime).mp h
      by omega
    have good := e q (Nat.mem_primeFactors.mpr
      ⟨pq,dvd_mul_of_dvd_right dq p,mul_ne_zero prime.ne_zero m0⟩) h3
    rwa [padicValNat.mul prime.ne_zero m0,padicValNat.eq_zero_of_not_dvd ne,zero_add] at good
  obtain ⟨r,s,rs⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  obtain ⟨a,b,e,ha,hb⟩ := factorFive h5 ⟨r,s,rs.symm⟩
  obtain ⟨c,d,f,hc,hd⟩ := factorFive m5 two
  have norm : (a^2+b^2)*(c^2+d^2)+(4*(k:ℤ))^2=8*(n:ℤ)+1 := by
    rw [e,f]
    have pm' : 8*(n:ℤ)+1=16*(k:ℤ)^2+(p:ℤ)*m := by exact_mod_cast pm
    rw [pm']
    ring
  have even (x y : ℤ) (hx : x%2=1) (hy : y%4=2) : (x*y)%4=2 := by
    obtain ⟨X,hX⟩ : ∃ X, x=2*X+1 := ⟨x/2,by omega⟩
    obtain ⟨Y,hY⟩ : ∃ Y, y=4*Y+2 := ⟨y/4,by omega⟩
    rw [hX,hY]
    ring_nf
    omega
  have ad := even a d ha hd
  have bc : (b*c)%4=2 := by rw [mul_comm]; exact even c b hc hb
  have odd : (a*c)%2=1 := by rw [Int.mul_emod,ha,hc]; decide
  have ev : (b*d)%2=0 := by rw [Int.mul_emod,show b%2=0 by omega]; simp
  have get (x y : ℤ) (h : x^2+y^2+(4*(k:ℤ))^2=8*(n:ℤ)+1)
      (ox : x%2=1) (ey : y%4=0) (diff : y%8≠(4*(k:ℤ))%8) :
      IsTriPlusTwoOddSq n := by
    by_cases q : y%8=0
    · have r : (4*(k:ℤ))%8=4 := by omega
      have got := A282058.convert (p:=1) (m:=n) ox q r (by simpa using h)
      simpa [show (8*n+1)/8=n by omega] using got
    · have r : (4*(k:ℤ))%8=0 := by omega
      have s : y%8=4 := by omega
      have got := A282058.convert (p:=1) (m:=n) ox r s (by
        rw [add_right_comm]
        simpa using h)
      simpa [show (8*n+1)/8=n by omega] using got
  by_cases h : (a*d+b*c)%8=(4*(k:ℤ))%8
  · exact get (a*c+b*d) (a*d-b*c) (by linear_combination norm) (by omega) (by omega) (by omega)
  · exact get (a*c-b*d) (a*d+b*c) (by linear_combination norm) (by omega) (by omega) h

/- Each block stores ninety witnesses in base 1000000, one for each
index congruent to 2, 3 or 4 modulo five. An entry encodes (k,i,j)
as 4096*k + 64*i + j. Entries above 900000 certify a square instead.
The kernel verifies every identity before the witnesses are used. -/
lemma checkedBlock (s code : ℕ)
    (cert : ∀ i : Fin 90,
      let m := s+5*(i.val/3)+2+i.val%3
      let w := code / 1000000^i.val % 1000000
      let k := w/4096
      if 900000 ≤ w then 8*m+1=(w-900000)^2
      else m = k*(k+1)/2+(2*(w/64%64)+1)^2+(2*(w%64)+1)^2)
    (n : ℕ) (lo : s ≤ n) (hi : n < s+150) (res : 2 ≤ (n-s)%5)
    (hn : 1029<n) (hs : Squarefree (8*n+1)) : IsTriPlusTwoOddSq n := by
  let i : Fin 90 := ⟨3*((n-s)/5)+(n-s)%5-2, by omega⟩
  have em : s+5*(i.val/3)+2+i.val%3=n := by dsimp [i]; omega
  have h := cert i
  dsimp only at h
  rw [em] at h
  let w := code / 1000000^i.val % 1000000
  split at h
  · have one := Nat.isUnit_iff.mp (hs (w-900000) (by rw [h,pow_two]))
    change 8*n+1=(w-900000)^2 at h
    rw [one] at h
    omega
  · exact ⟨w/4096,w/64%64,w%64,h⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma finiteRange {n : ℕ} (hn : 1029<n) (hu : n<10030) (hs : Squarefree (8*n+1))
    (h51 : (8*n+1)%5≠1) (h54 : (8*n+1)%5≠4) : IsTriPlusTwoOddSq n := by
  let j := (n-1030)/150
  have hj : j<60 := by dsimp [j]; omega
  have lo : 1030+150*j ≤ n := by dsimp [j]; omega
  have hi : n<1030+150*j+150 := by dsimp [j]; omega
  have res : 2 ≤ (n-(1030+150*j))%5 := by
    by_contra hl
    have low : (n-(1030+150*j))%5=0 ∨ (n-(1030+150*j))%5=1 := by omega
    rcases low with h|h
    · apply h51
      omega
    · apply h54
      omega
  have use (s : ℕ) (a : s ≤ n) (b : n < s+150) (c : 2 ≤ (n-s)%5)
      (code : ℕ) := fun h => checkedBlock s code h n a b c hn hs
  generalize j = t at hj lo hi res
  interval_cases t
  · exact use _ lo hi res
      188611062155172231032976008464081935021196049168090636017100058059061711024784029071008908000716020688077839053963016592057615012496036944028816004304000208041295032848008591045518020624900095037199016528057869065679024656028688008336000144020560078094053773016464070093012368024911033230004176000080020815029134008208016719106573012623025038045581004431000335025291033039053391061901021195012750008654017099004558013003024847164165004811000715020751033293053263016655086539012559090508111050004367000271025101028879073870061964021005049613 (by decide +kernel)
  · exact use _ lo hi res
      20944012879024849016848004687000591037073033422008656000464041360012561008465082000004369049169025230028881135245127562021134033168053838017038020689012942102415016593004750000654024976028817008401000209020880078159073808016784069776012688090319028753004496000400041550028689008337045519020561049424024593016465057552127308090255029008008273000081107146012305008209082445004113115211025166033231057488061520021070029135008528016974041676012878025039045264004686000590037580028944184580066251041168012751008655110861004559114893037072029388 (by decide +kernel)
  · exact use _ lo hi res
      25421028946074001062221021325013070008974017229004878013133037074094671004941000845041615032978008466213123041106049170037519045138135818062031024786033423053585061904020690049933074128016594057935012498025231028818004306000210021135032850053839017039020626012943090828016530004751000655024658028690008338000146020562049616119245016466057998012370090511029453004178900105041551029009008210045329021261114703024913017165057744065553037328033359008973000781151692012625008529045710004433078540025167029136057425066126021071028945119181016975 (by decide +kernel)
  · exact use _ lo hi res
      53650017104057363013008024851029138004816000720020755029265053267016659020946012563025169016850004371000275090449028883008658000466041362012881008785045075004689077970037266032915123024062285040979028819008403176140041489049490024723082701058189127438024978028755054030065746020882012435008339016786004243012690024595029201004498000402020499094608008275016403021009012307090321016913004115000019155853029010008721000529041805078415053458110991057999078288037709033550057490061522151948029454008530082574086416115023025358045266057426065873 (by decide +kernel)
  · exact use _ lo hi res
      123344061970020756029139053268016660021201012564025043017105004372000276037648028884008913000721086035012755008659045076004563049809090450029456070225062160040980028820008404045713021264078226024724017168058064061715090894028756008976000784041490012436008340045395004244078353024596033425057810127566020500029329008276016404086861012308025233045776004116000020025106033107053841065938021010012945008849016914004753012818024915160394004626000530020819033488900115016723041426012627037139176523004435000339025296033043053395061969021200114705 (by decide +kernel)
  · exact use _ lo hi res
      41109013263025044045141005071000975024789033363074195127186020693012756008660016597004564012501025171028821004309000213021075032853053588016979020629012883233543016533004691000595024661028693008341000149020565077844139473016469057620012373037712094801004181000085041300033616008213082259086736078354037204111374069716065684025424029203053715062224021328049873074258017232188748013136024916094355004944000848020820094610008723016724041681012628037140082386004436000340037585033044053396066066151568049936074448176142057364049300024852029393 (by decide +kernel)
  · exact use _ lo hi res
      36950028822008406000214041365013201009105082005005009077973025172028758058193066511021076028694008342016980020566012884024598016470004692000596024981094484008278000086020885012310008214016789004118012693156302029458004501000405041619099088054223082260021266049429037523017170057557062035037713029013008978000786086292078164053461046031057939049620025235029521057493061525021139164556008533017043021329012947037839017233004755000659090260028949009041000849900125049301053333045651188558078545025551033236135250062288021455029140008469017359 (by decide +kernel)
  · exact use _ lo hi res
      53781016471058004012375037904029078004183000087152081029649008215045398020886078229025553016790058194066449025616095183008598000406021520013265009169017424005073013328037397033110005136001040041620029014184528045334107344114964024918045906135443062036025109033428054161061526021013012630008534016917004438012821025236033046004629000533021140028950053844017044041174012948024854111059004756000660025426099152053270062226021330012566008470017234004374013138090133028886004946000850041556029585074703045078020694078037025489016598069909062099 (by decide +kernel)
  · exact use _ lo hi res
      4503000407021395095058204880017299041494013203102996176338005011000915037398029015074705061591086676246026053463082453070038144144102805029206057495061527086294029460008535082580021014049622025364016918057431066513091025028951008726000534041175013076008980082770004884114901037079094230057750062480086929032983008471176465041111049175090198045143058384065878024791900135054225066069020695049558054288016599123220012503036951028823004311000215086038032855008662046033020631144080090898016535057877062100024663028695008343000151020567078420 (by decide +kernel)
  · exact use _ lo hi res
      41749012632037144046098004440000344025111033048053400065943021015049623118998016919057368012823024856029461004631000535020760029334053272016664021269012568025238017173004376000280025618028888008981000789021522012950008854017426004758013330090135029143005138001042040984028824008408045654020951078039024728016855069911066324091089028760008663000471041367012440008344045971004248077975024600033366057878127951020504029270008280016408087056012312025174082326004120000024024983033683054036065751020887012886008790016791004694012695025491094486 (by decide +kernel)
  · exact use _ lo hi res
      90264028889184659062166151893050258054101045081135446078613025556032921058070065880021460028825008409017364042066013268024729045909005076000980037970028761074390066071041813012441008345900145004249078295024601029778070294061975020505033621008281016409021586012313168403017490004121000025025429029080009298001106021333077848053783017237057624013141090455029398004949000853041304164561008600082835021206078231037208017110058386065688090900033112008918000726041495049941054290045336189198049814024920160020057815065560020824033303074643016728 (by decide +kernel)
  · exact use _ lo hi res
      8665016474004569012378090520098648004186000090041560159830008218046163041814114712037464045783069849061721037718029081073881193169041687077849139670045401057625078930025176029526069785066516021080029779008601016984021334012888025683017238004696000600025303033113009046000854021207013395009299017111005203013015024921094870004823000727020825095250054228016729086551012633037145213329004441000345090774029208053401062546086296078168250379046036057369049305024857094360058450062293020761163989008728016665087058012569037844082709004377000281 (by decide +kernel)
  · exact use _ lo hi res
      4506000410021081033623139671016985086743012889103380082774004697000601025431029018054166061594021335078424053466017239058008013143090648033876004951000855151703029780008538045974107349078551025684045274057434127128103506028954053721131670041178013396009300045720005204049625037082033686070739066136041624029590008474045529041114049178025494045146188756062040024794033432205075062294020698013206009110016602005014012506025240028826004314000218021144029145053848017048020634012952025049016538004760000664024666028698008346000154020570012761 (by decide +kernel)
  · exact use _ lo hi res
      21526049307024859017430189012066518025114094872009238001046021018012571008475016922004379012826156563028891004634000538041625094298139799045083020699114969037529016603057754062041036955028827008411000219086680209363053658082138057945050134025241028763070740062295021145028699008347017049020571012953024603016475004761000665168976094808008283000091041370012315008219045657004123077978037274033750070550127320041561029654074392177041152340049498025558045911900155066454024986033369054356065754020890013270009174016794005078012698025177098585 (by decide +kernel)
  · exact use _ lo hi res
      24668028700008348000156020572049563074266016476070678012380025496033561004188000092021400029465008220017304041371013208025369082011005016000920025749034004053595062486021653013081008985017557004889013461025812029083005269001173021716095063074393017620020891013524156310016795005332001236156690029274008603000411086617050198053786082330069723049435090458033115057563066201106969029019008794045339042006078234024923045594135193062105037910029401074710061531041498012635008539082775004443115415037402029718057435127956087124028955008921111446 (by decide +kernel)
  · exact use _ lo hi res
      53978016796069788012700090714029846004508000412041944029275074648083156021654049436025179017558900165128084090459029020009366001174041690012891008795147801004699078235025560094491057500061532021464033498008540017368041499013272091158045276005080000984025306028956139864066709021210049308053340017114058264013018037084029211004826000730086299032988008476176726021019049180090331016923058517062676024796094873008731000539020700115796054421016604058580012508036956028828004316000220041880032860054484045849020636078362037784016540070361065883 (by decide +kernel)
  · exact use _ lo hi res
      5271001175020765029910053277016669021211012573025814017115004381000285025116028893008923000731021020013526009430016924005334012828103573032925004636000540040989028829008413045723041436078554024733082459057756066139037340028765184600062614151578012445008349045977004253078363024605029148058518066520020509029339008285016413020956012317025243016860004125000029037658033689008668000476041372012955008859082012004763049755025497029466188823062170021401033180054232017305021274013209090523017178005017000921024988225493008986000794020892078744 (by decide +kernel)
  · exact use _ lo hi res
      151579012318025053242513004126000030025941029340054360066711021845012765008669017749004573013653156249229654005461001365086683094620008860046168107226049756090906082396058519061725156503029085073885062171086937077853054423045405057629078300103130033880058075061980041309029784008605082841086428115608025688046231057884065693090715029276054486131355042135013400009304045341005208050390024925160408070299065565020829033943008796016733041691012637037149045596004445000349025751033053053405061916021655143961074140017559057373013463024861029403 (by decide +kernel)
  · exact use _ lo hi res
      91224033118008988000796152154013211009115045342005019245846024926033881058203065566020830029785119196016734151899012638025689045788004446000350156186033054053406066901041692013401009305900175005209049310024862095446135260062805020766033500053278016670041819012574090843176346004382000286025308028894053725127196021212078173054613017116135961013020090333029531004828000732040990028830008414045533021339049820024734017243070236066648090269028766009051000859042325012446008350082460004254078555024606033245123036065885020510029149008286016414 (by decide +kernel)
  · exact use _ lo hi res
      140058016607058013012511036959028831004319000223152091029659008734045534020639115037025563016543058394066459024671028703008351000159020575013275009179016479005083012383090206033246004191000095041629029150008223176155237783049566025054046106201431061790090589033437054171192985042010012766008670213400004574050075025245225304123356065822021149033818053598017053041756012957102749111830004765000669025626029086054361066268021530077854119260017434057630013338090525029468005146001050041310029595008606046169021276079189025499017180058076065694 (by decide +kernel)
  · exact use _ lo hi res
      5274001178021150033183053854017054042011012958038105177301004766000670024991034009074715062554020895114846054615016799069791012703025817029723004511000415021721029469120149017625021531013529025373017435005337001241091035029023009243001051042327013085008989082970004893116053025182095321057503061535021086034135008543016990042074012894168729045279004702000606025943028959054235128151021847049311053343017751123229013655037087029786005463001367087129032991008479046043021594049183102430017498070046062109024799029214009306001114020703078174 (by decide +kernel)
  · exact use _ lo hi res
      41184013213024864045599005021000925037088034073053280061919041503012576008480177112004384049184025881028896057823062618021785033311074969017689020704013593091226016608005401001305025119900185008416000224021023049631054426016927058014012831090654028768004639000543152283028704008352111388020576079191024608016480057759062681037343029533008288000096042138012320008224045726004128078938038042029151058395066142041630033946009053148694020959078047037534016863069919062046025754033438008671000479021658050203073951017562057950013466025246164824 (by decide +kernel)
  · exact use _ lo hi res
      90144029152009308001116042455049568119898082463189019078048025565034200069920062492021469030104008672017373041376013277026008082016005085000989026071029343053600196700021975013720009624017879005528013783168221029088005591001495218070094623008863045408020896049759103006016800069792062745168476095449008608000416042012115675205846045981058649049440037916033120057568061983041885029024054553045344086431079002024928111579057887065568025628029279119453061536021532012640008544017436004448013340025501033056005148001052021405028960008799017309 (by decide +kernel)
  · exact use _ lo hi res
      9625017564005529013468287253029471005276001180041886029280008545046299021279079319025184017183057441127773090464028961008991000799041185012896008800111453004704078240025502034011058460066525021406029915008481017310041121013214025819045153005022000926024801095513120025067031020705013531009435016609005339012513036961028833004321000225086304032865054237082845020641049632090336016545058839131231024673028705008353000161020577078749054743016481135646012385090272029788004193000097041949098783008225046488021596049823037853017500070239065888 (by decide +kernel)
  · exact use _ lo hi res
      4641000545020514094305008290016418021216012322090273017120004130000034037345159839008928000736900195078750053665046046070431049824037727029153070240062620041950029789074654045728020961078049025693016865058524066144025439033758008673000481021343013405009309017247005213013151025566033440004959000863021470029344119327017374107548013278025248046236005086000990024993160794053856065761020897012960008864016801004768012705038044034201004513000417087448030105054174045664041759049441026009147551057569132123025756029025054491061601021660013721 (by decide +kernel)
  · exact use _ lo hi res
      42331049761037218082401069730063000038235033122140189066081087006050586119900045346058904078305024930030043136220061985020834095388054808016738021851012642037154017755004450000354038298029281009563001371172063078814053793046616057378049314024866030106058080131679020770164954008801016674021914012578038424017818004386000290090720028898009626001434041505049888074145045090188574116183026136032930057825062303022040028834008418017944041696013848024738082719005656001560025121028770054365065953021025012450008354016929004258012833024610029408 (by decide +kernel)
  · exact use _ lo hi res
      25631028771053730062304021535012451008355017439004259013343024611094370005151001055020515033505008291016419107359012323038109083354004131000035025313034013054366127201021217050016119583017121071003013025025821033250004833000737021725029154074018017629041824013533025058112025005341001245037728099167119710062811086050012770008674082465004578180383102817029536058715065826107929029790053602081954021344078369025694017248069858061730091229029090009056000864151712013406009310045410005214078560103580094880058778067096041314094625008610177115 (by decide +kernel)
  · exact use _ lo hi res
      74783017249057635013153025250029791004961000865021154029664008611017058021599012962025568017503004770000674091230033123009311001119106786013280009184045347005088115233024931098658123361062495020835099675074973016739041761012643037155046428004451000355037665033059053411066273042332180894054303110690057379049315024867029473070114062177020771034140053283016675021281012579091483017185004387000291025948028899008993000801021852115805053985017756058589013660037919032931005468001372040995028835008419082274303638115678024739045793070050066654 (by decide +kernel)
  · exact use _ lo hi res
      4324000228173148032868074402082275020644049890090913016548070051062686024676028708008356000164020580050588140000016484058590012388090339029728004196000100106978095263008228045539021536144223103645017440058209062114038300029410009248001056151905050651054113046302058018078625090211030108058463065891042206029155008930148889021916049571025059017820202071061795038363034014009628001436041825012771008675045730004579050144025822030171136031065827021726033633900205017630021979013534037538017883005342001246025441029091009691001499021345077859 (by decide +kernel)
  · exact use _ lo hi res
      173465049508026013046556123935062051024996029538054811065764020900013725009629016804005533012708025251098978004516000420021155034268009058017059151714012963091611083356004771000675026076029028054050061604021980114851053476017884070688013788090531034331005596001500041571030235008548045858086881114723026139045284057444128094091104028964074211062496041188013851009755082785005659079323025187033570058400262874021091029474008484016995041124012899025378045156004707000611024804094499140824062876020708013090008994016612004898012516036964028836 (by decide +kernel)
  · exact use _ lo hi res
      36965028837008421000229041508013091008995045986004899209948037412028773057828127331041890028709008357112028020581049891024613016485070498066973025124033698008293000101021028012325008229016932004133012836025506029856004644000548021410033825140001017314021664013218090276017568005026000930025633029411009376001184021537078435053668017441058019013345090148029156005153001057152923099740008931046493020964050018091168016868058844067099103899160289008676000484041380181150054748045731135650077988037284034205070434066147041635030109120156176736 (by decide +kernel)
  · exact use _ lo hi res
      140763017759058338013663090851029093005471001375152353225504054242045413020901078372090596016805069797066339156703029348008613000421151779050273074276046050069733049445103900033125057573900215041954029029008868045349042081049764024933082404135842065573037985033762054051061541107107012645008549177688004453049955025570029793057445061988021474028965185183017378021601013282024869017505005090000994037093029284009313001121086691012581008485082340004389049189090468028901058528062497238555029475008804045093020709078244025379016613058401127968 (by decide +kernel)
  · exact use _ lo hi res
      4326000230086373032870054179046368020646143460091233016550058084193946024678028710008358000166020582210329053988016486070053012390090724029221004198000102041891029984008230082914021029049637025888016933058719128539090915033699008741000549041700013600009504148702005408078945025507094245057765127587021411033508074722017315042651013219090213046431005027000931025316029157074021127204021220049573140700017124070753013028038239030363004836000740086053034143008677148448022171049828091296018075070244062434025951160799009883001691021855116251 (by decide +kernel)
  · exact use _ lo hi res
      42336013854038493045924005662001566024998034397205090062879020902114981073830016806058339012710026205030048004518000422022109029349054243018013021856013917025253017760005725001629025444029030009568001376021348012965008869017252004773013156168610165086004964000868041955161180008550045669042399078564037859045286057446066848038303028966119714061989041190049318053350083295189534079515025571030111057893066467021475029285008486017379021919013283025189017823005091000995024806095202009631001439020710012901008805016614004709012518036966028838 (by decide +kernel)
  · exact use _ lo hi res
      102566028775009948001756041510012455008359082788004263079200024615094821057830067102020519033318008295016423237793012327091551046559004135000039025126098406074405065958021030049638074596016934058910012838038367164451004646000550086629034271054814082915041446050211090278083359057766063069026079029604140194062816021983078819053670017887058973013791090150029158005599001503042526164004009124111013020966078054038430016870058212127779091424029731008678000486041382050528054116046685071071049829026142230619070245066531022046033190009251017950 (by decide +kernel)
  · exact use _ lo hi res
      54625017444057639013348091044099870005156001060041319159845008615147813041829078374037223046433069735062690037733029350205091063196042337115301074278045351058594114918024935029541059100065575020839034145008870016743021349012647037159017253004455000359025953033063009061000869021857050908075231017761057383013665024871094885005473001377020775095076053287016679042716900225038114176356004391000295038620028903119715067039087645079390053798045095070118143589025826030428124571062943021730028839008423017634022236013538024743018140005346001250 (by decide +kernel)
  · exact use _ lo hi res
      188836062182020520100060008296016424021286012328102439017190004136000040038305029223008998000806042780078183053990083297058658049639038684030113058848062500153243030429008743045543021921079201026333017825058404132511026396094247009633001441022300014045009949018204005853014108037606033255005916001820042274029159074023083170042464049575025063046116189027061799025318034082140195062309021222012775008679017126004583013030025890030176004838000742021794033828053607017698021984013602103966017888005410001314025636029095009696001504021540050021 (by decide +kernel)
  · exact use _ lo hi res
      21541013603037224017445005411001315025764033128009253001061021668144989120540017572057959013476024936164771005284001188020840033638053863016744086758012648037160279580004456000360025446033064053416062246021350114855075548017254057384013158024872034336004966000870020776030240053288016680087076012584026144083424004392000296233954028904074215062881107746013856009760045096005664079328025191032936058785063260021095028840008424016999041766012903024744147558004711000615037670028776055005066278086375012456008360213411004264050909024616029478 (by decide +kernel)
  · exact use _ lo hi res
      91680029224053736192869086312013095008999082790004903049640090344034400200805066851087584030304008744045544108316049895026208046751136418062755090280094248055006062501042655013920009824177059005728050910038559033256058405062628086184029160054563046814107238049576025064176868058532061800026271029415075296066406022175012776008680018079004584013983090663034526005791001695042275030430008935081960042021115047026334046244058214061736037925029096073896192549042148014046009950045416005854078630025891029733069800066151021795033956008616017699 (by decide +kernel)
  · exact use _ lo hi res
      53481017446057960013350025256029861005158001062021160099365008553017064021669012968038749017573004776000680091870028969009381001189041193049321053353045672189728144229026461098664071264192997022365033001008489018269041129014173037480045161005981001885024809033384054055127718020713143655075423016617201698012521025192028841004329000233021096032873120604017000020649012904103015016553004712000616024681028713008361000169020585079139204901016489124194012393900235033575004201000105173471029479008233046688086886079012025383112349059039067294 (by decide +kernel)
  · exact use _ lo hi res
      4649000553022050029925054183017954021606013858025829017510005666001570037353165217009318001126086632013541009445045991005349050595090153029161059040062502041895160613075613046499020969078057037799016873058406062120090919029416008681000489041385050848054310082025058024077993025511034211058533067421021415030115008936017319042656013223026019046118005031000935025001099999119080065769020905013731009635016809005539012713037926030368004521000425041640033830055133213221022176049449037544018080057577062056025638029033009888001696021542116256 (by decide +kernel)
  · exact use _ lo hi res
      41194049322024874082409059167062439025766029544053290066089021670012586008490017574004394013478155688028906005286001190087459095270009064045098020714144230091808016618057897063010036970028842008426000234042783078759053801046055058914049960038687028778058470131496041959028714008362045864020586078249024618016490070376128734026399033767008298000106022303012330008234018207004138014111025575033576005919001823021479029480120479017383042086013287025384083109005095000999025129034338139879065961021033013096009000016937004904012841026146029798 (by decide +kernel)
  · exact use _ lo hi res
      90154029162009573001381041705013415009319045992005223078058026147095016058788128861022051033513008682017955041386013859037800082026005667001571025321033704053610066726021225050596119973017129069866013033025512029098004841000745021416098793271010017320020906013224038498016810005032000936038308034402008618000426087586078823054438082473069738049450026210030116057578131624022114029034074727018018021924013922024938017828005730001634104096029353009636001444042150012650008554110889004458078950038054033066057450063263173536028970008873213158 (by decide +kernel)
  · exact use _ lo hi res
      54756016619058344012523036971028843004331000235151721029290009383082856020651078569025194016555070122066663024683028715008363000171020587012906008810016491004714012395038372094506004203000107041960034276008235083554041514116258037864083364135848063011026084033768054375066281021988050533119273017892058915013796025576029226005604001508021480098410054819017384021034013288090346016938005096001000038245100127008746000554108066275931053993046627058280181665900245030053057770067170042531029799054184111081021861079014025703017765070313063074 (by decide +kernel)
  · exact use _ lo hi res
      5478001382021735033195139817017639021226013543090666017130005351001255025003029609008938000746020907115050073835016811058979012715103145034656004523000427153248030560009129045738173664049451026464082474057579066154091239029035184680061611108130014176010080046691005984078378090602033450057515061547042595029354008555177886172520050343025258045291057451127784103844028971053866067044041195012970008874111464004778049770026211099938202208062948022115033003008491018019041131013923090538045163005731001635024811029863074855061994020715079395 (by decide +kernel)
  · exact use _ lo hi res
      106603012332156456045611004140000044090794095843205096061931041515050661074155178013070378143594037419164775057835062822086698033323140454111146042469180329156901149279058726062695025131029482054376062186021035049643054630016939058599012843091303030181004651000555152678094315009002046184021989116259090283017893057771067424037355099812009701001509042342049898053675046311124514115433038246029163070314131944042215029800075363148709020971050089025704016875069931066218025958034023008683000491021862013416009320017766005224013670025831029418 (by decide +kernel)
  · exact use _ lo hi res
      103146033132120419062314217384013226009130045356005034406550024940034341058218063455020844030245119019016748151914012652026149046121004460000364091240029355053420128484042025013861009765110891005669049324024876164839188649127976020780033833008875016684041834012588090858047071004396000300025641028908140200066091021545115306139690017449071141013353038879029546005161001065041004028844008428083175021354079206024748017258057899128103026591028780009066000874022495012460008364018399004268014303024620094890006111002015020524160870008300016428 (by decide +kernel)
  · exact use _ lo hi res
      9829111402005733049644090348029483058473062187152106029674008748045548021291143467025578017195058091062696090284094252009003000811042470013290009194082985005098116070038374033260071205065900086188029164054504111083042089049580025068045803070315061804026086098859054186263520021990012780008684017894004588013798037611029801005606001510042216033515053612045994021609900255038120017513069868061740025323029100009321001129021227077868075743017131057644013035025832033706004843000747021736029610008620017640086571013544025514112480005352001256 (by decide +kernel)
  · exact use _ lo hi res
      71269062633020781094955053293016685022244012589091241018148004397000301037930028909009956001764041835114860054441045101058664050599037739029738070634198178041005028845008429046503021546079334024749017450123435066538025451028781009258001066021355012461008365017259004269013163024621034215004971000875020525030119008301016429108511012333026023147691004141000045025769034088054250067046021673013735009639017577005543013481025896034405005289001193021800030309074984017704041771013608026213147563005416001320037675029228053740062569086316013925 (by decide +kernel)
  · exact use _ lo hi res
      86891014179025069047073005987001891091559034722120040259868042977012781008685082795004589078890026530095845137183065837022434034785053613018338042661014242221864177636006050001954026593029101073901063204022497077869074603018401057645014305090668030373006113002017041325225449008621083240022181079017037229018085069741065709091114029611009893001701107752050916074921045357188778143851024941094700058410062315020845095718009131016749042724012653037165082731004461000365038628033069053421066729106860050218054123111275057389049325024877030436 (by decide +kernel)
  · exact use _ lo hi res
      24686028718008366000174020590050346055076016494189034012398025197098605004206000110021101100068008238017005042154012909169064046884004717000621038058094509054060128486042788116325075745213162059235049964038692029866189924067490107943030120055139045868021674050155026024017578070061063394026404029229009386001194022308013736009640018212005544014116090349033580005924001828042851029484008749045549172714145375025388083684059361127914090285029675185320063141152362013100009004047010004908079588026467033261059045065901022371029165009195018275 (by decide +kernel)
  · exact use _ lo hi res
      54633016814058029012718090669029803004526000430041900225514008941046314021611049454037804017515057582127149090924029038009323001131042345051233053486045741136805079018025516034026057518900265021420029930008558017324043041013228025834045294005036000940025961028974075176128169021865013546009450017769005354013673025261030753005481001385021165033006008494017069022561012973102765018465004781000685024814161759010273002081020718079715140393016622124200012526036974028846004334000238041581032878075619083874020654114733037485016558059172066348 (by decide +kernel)
  · exact use _ lo hi res
      6241002145022056033326054252017960022246013864092193018150005672001576025134098414009958001766021038049646141028016942058983012846169192030121004654000558041964029485054887082605021929079209025389017833057774193003037358033772009641001449152108013101009005046695004909079905025580029166058475066476021484099498074413017388020974013292038503016878005100001004157158034407008686000494041390050283073966082030058284077998026215095656136043062825022119033198054188018023042091013927091306214119005735001639025006029421054506063521020910078445 (by decide +kernel)
  · exact use _ lo hi res
      41199013229024879083369005037000941026089029358053295067681021993012591008495017897004399013801155949028911005609001513107754094638008878045103020719049774103340016623059489063016036975028847008431000239087655078828055393147821058920051234090861028783059110061998153316028719008367047138020591115309024623016495057902066349104481029294008303000111043105012335008239046632004143276190039009034850058793066540042536030754008814177066042726078254026658045614188460062444026721034344054061061934022625014370010274018529006178014433026152030438 (by decide +kernel)
  · exact use _ lo hi res
      90159029167009006000814152109014055009959279144005863078063025581096290069935066477021485096353008687017389041391013293156141045806005101001005037295095784053615067049041710181544119915046696058285049519037614029103135278062953042600033518054189045423020911145188038504016815058857131246025326034408008623000431021230247394054761017134069743013038026216033135004846000750022120029039120169018024086574013928024943046569005736001640090925033709075810061551042473012655008559082478004463079590025517033071057455127597021421028975075304017325 (by decide +kernel)
  · exact use _ lo hi res
      251364016496070446012400037742033391004208000112153633029295008240047013086766210152025199082351059364067303025454029741120360062254021358012911008815017262004719013166156269034725004974000878086383030629009261083560041519050348026533047076188461062445037423161572055015194149042980014245010149176493006053050919038884029231123374128615086319034788054253046823021039049647090351016943136108132203026596029868008751000559022500078765119278018404124519014308090287029486006116002020041965030439009388112041021294079337026343017198058094063080 (by decide +kernel)
  · exact use _ lo hi res
      4528000432043170096228141409046189021231049456039074017135057584062700156078029040008943000751172078115055053488148460058604049839026786033901057520061552022690029805008560018594088036014498025709045296006306002210091879028976075685066414041200013421009325046316005229078383037104033455071589062318042220029359008496176940041136049200025263045168058222067493024816034028053871129121020720012975008879016624004783012528025836028848004336000240021740032880900275017644020656013548090543016560005356001260024688028720008368000176020592078829 (by decide +kernel)
  · exact use _ lo hi res
      107374014183157730112549005991001895025136095468054826062891021040049648119598016944058668012848103278164844004656000560086703094320054572046634041456050158090288177513057776197101037360029487055016062191087276050603053680046380135471050920090160029168058095067746042284030250009007046824020976078064026154016880069936063650038315029678008688000496041392013866009770082032005674078000025900030123070319127917021804030440009198017708021931013612026344017835005420001324025008100324009643001451020912014056009960016816005864012720157287029423 (by decide +kernel)
  · exact use _ lo hi res
      91690028913009326001134043108013231009135045105005039114928039012032945058223062510041009028849008433176941151919049776024753046571058414063335026724028785140269066096022628012465008369018532004273014436024625100514006244002148020529034283008305016433041839012337090863046126004145000049026091029296075306128996021995079148053808017899070128013803037934029551005611001515042855033838008816147759021359078256038759017263070638067114025646034663009071000879021550116645074160017454071083013358026471094895005166001070022375033328120804018279 (by decide +kernel)
  · exact use _ lo hi res
      8689017582004593013486090736033775005294001198042285029679053617046508087531079972025583045808059366061745287274029105073905062574041712013295009199045425005103115120025901034220058478459165021805030124008625017709042729013613026028047078005421001325025328033137054191067684021232013740009644017136005548013040024945030441004848000752020849034790204910016753022249012657037169018153004465000369026598033073009961001769022502079719055396018406057393014310024881029806006118002022020785029615053297016689021614012593025519017518004401000305 (by decide +kernel)

/- Additional candidates found by screening the hypotheses through
100000. Only the displayed witnesses are used in the proof. -/
lemma extra2 (n : ℕ) (h : n ∈ [12004, 12199, 13072, 13882, 17269, 18844, 25882, 41377]) :
    IsTriPlusTwoOddSq n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨20,32,43,by decide +kernel⟩
  · exact ⟨6,13,53,by decide +kernel⟩
  · exact ⟨12,7,56,by decide +kernel⟩
  · exact ⟨48,20,52,by decide +kernel⟩
  · exact ⟨2,12,64,by decide +kernel⟩
  · exact ⟨11,1,68,by decide +kernel⟩
  · exact ⟨0,40,69,by decide +kernel⟩
  · exact ⟨5,15,100,by decide +kernel⟩

lemma extra3 (n : ℕ) (h : n ∈ [10164, 11124, 11187, 12279, 12684, 13272, 13947, 16404, 16452,
      16899, 22239, 23814, 25887, 26334, 27429, 28344, 28872, 34812,
      76254]) :
    IsTriPlusTwoOddSq n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,32,38,by decide +kernel⟩
  · exact ⟨4,32,41,by decide +kernel⟩
  · exact ⟨17,1,52,by decide +kernel⟩
  · exact ⟨38,31,43,by decide +kernel⟩
  · exact ⟨4,17,53,by decide +kernel⟩
  · exact ⟨12,37,43,by decide +kernel⟩
  · exact ⟨14,19,55,by decide +kernel⟩
  · exact ⟨91,26,48,by decide +kernel⟩
  · exact ⟨4,39,50,by decide +kernel⟩
  · exact ⟨49,3,62,by decide +kernel⟩
  · exact ⟨9,31,67,by decide +kernel⟩
  · exact ⟨8,46,61,by decide +kernel⟩
  · exact ⟨25,39,69,by decide +kernel⟩
  · exact ⟨40,33,72,by decide +kernel⟩
  · exact ⟨13,41,71,by decide +kernel⟩
  · exact ⟨28,3,83,by decide +kernel⟩
  · exact ⟨19,5,84,by decide +kernel⟩
  · exact ⟨4,39,84,by decide +kernel⟩
  · exact ⟨7,57,125,by decide +kernel⟩


set_option maxHeartbeats 1500000 in
/-- The extra primes cover all inputs where 3 splits and at least one
of 5, 7, 11, 17, 29, 37 splits or ramifies in the quadratic field of discriminant
-4(8n+1). The bound on n is unnecessary here. -/
theorem subfamily (n : ℕ) (hs : Squarefree (8*n+1)) (md : (8*n+1)%3=2)
    (sq : IsSquare (-(8*(n:ZMod 5)+1)) ∨ IsSquare (-(8*(n:ZMod 29)+1)) ∨
      IsSquare (-(8*(n:ZMod 37)+1)) ∨ IsSquare (-(8*(n:ZMod 7)+1)) ∨
      IsSquare (-(8*(n:ZMod 11)+1)) ∨ IsSquare (-(8*(n:ZMod 17)+1))) : IsTriPlusTwoOddSq n := by
  rcases sq with h|h|h|h|h|h
  · have nz2 : (2:ZMod 5)≠0 := by decide
    have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
    by_contra no
    obtain ⟨x,b,c,he,ho,hb,hc⟩ := startB n md
    obtain ⟨y,z,eq,hx,hy,hz⟩ := normalize md no he ho hb hc
    have e := congrArg (fun t : ℤ => (t:ZMod 5)) eq
    push_cast at e
    rw [← e] at h
    have zero := (polar nz2 (x:ZMod 5) y z h
      (avoid5 md no eq hx hy hz)).1
    exact ramifiedFive md no eq hx hy hz zero
  · have nz2 : (2:ZMod 29)≠0 := by decide
    have nz32 : (32:ZMod 29)≠0 := by decide
    have nz80 : (80:ZMod 29)≠0 := by decide
    have hp : Fact (Nat.Prime 29) := ⟨by decide⟩
    exact splitPrime (p:=29) hs md nz2 nz32 nz80 h (fun no => avoid29 md no)
  · have nz2 : (2:ZMod 37)≠0 := by decide
    have nz32 : (32:ZMod 37)≠0 := by decide
    have nz80 : (80:ZMod 37)≠0 := by decide
    have hp : Fact (Nat.Prime 37) := ⟨by decide⟩
    exact splitPrime (p:=37) hs md nz2 nz32 nz80 h (fun no => avoid37 md no)
  · exact descend7 md h
  · exact descend11 md h
  · exact descend17 md h

/-- If five ramifies and three does not split, a representation of
type (0,0) with odd coordinate prime to five also suffices. -/
def H1 : Prop := ∀ n : ℕ, 10030 ≤ n → Squarefree (8*n+1) →
    (8*n+1)%5=0 → (8*n+1)%3≠2 →
    (∀ k a b p : ℕ, 8*n+1=16*k^2+(a^2+b^2) → p.Prime → p ∣ a^2+b^2 → p%8≠5) →
    ¬ (IsSquare (-(8*(n:ZMod 17)+1)) ∧ 8*(n:ZMod 17)+1≠0) →
    ¬ (IsSquare (-(8*(n:ZMod 29)+1)) ∧ 8*(n:ZMod 29)+1≠0) →
    ∃ x y z : ℤ, x^2+y^2+z^2=8*(n:ℤ)+1 ∧ x%2=1 ∧ y%4=0 ∧ z%4=0 ∧
      (x%5≠0 ∨ y%8≠z%8)

/-- Five inert and three ramified. -/
def H2 : Prop := ∀ n : ℕ, 10030 ≤ n → Squarefree (8*n+1) →
    ((8*n+1)%5=2 ∨ (8*n+1)%5=3) → (8*n+1)%3=0 →
    n ∉ [12004, 12199, 13072, 13882, 17269, 18844, 25882, 41377] →
    (∀ k a b p : ℕ, 8*n+1=16*k^2+(a^2+b^2) → p.Prime → p ∣ a^2+b^2 → p%8≠5) → IsTriPlusTwoOddSq n

/-- Both five and three inert. -/
def H3 : Prop := ∀ n : ℕ, 10030 ≤ n → Squarefree (8*n+1) →
    ((8*n+1)%5=2 ∨ (8*n+1)%5=3) → (8*n+1)%3=1 →
    n ∉ [10164, 11124, 11187, 12279, 12684, 13272, 13947, 16404, 16452,
      16899, 22239, 23814, 25887, 26334, 27429, 28344, 28872, 34812,
      76254] →
    (∀ k a b p : ℕ, 8*n+1=16*k^2+(a^2+b^2) → p.Prime → p ∣ a^2+b^2 → p%8≠5) → IsTriPlusTwoOddSq n

/-- When three splits, it remains to find a triple avoiding the forced
pair of residues, and only if all six auxiliary primes are inert. -/
def H4 : Prop := ∀ n : ℕ, 10030 ≤ n → Squarefree (8*n+1) → (8*n+1)%3=2 →
    (∀ k a b p : ℕ, 8*n+1=16*k^2+(a^2+b^2) → p.Prime → p ∣ a^2+b^2 → p%8≠5) →
    ¬ IsSquare (-(8*(n:ZMod 5)+1)) → ¬ IsSquare (-(8*(n:ZMod 29)+1)) →
    ¬ IsSquare (-(8*(n:ZMod 37)+1)) → ¬ IsSquare (-(8*(n:ZMod 7)+1)) →
    ¬ IsSquare (-(8*(n:ZMod 11)+1)) → ¬ IsSquare (-(8*(n:ZMod 17)+1)) →
    ∃ x y z : ℤ, x^2+y^2+z^2=8*(n:ℤ)+1 ∧ x%2=1 ∧ y%4=2 ∧ z%4=2 ∧
      (x%3≠0 ∨ y%24=z%24 ∨ (y+z)%24=0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282058_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn hs h51 h54
  by_cases hu : n<10030
  · exact finiteRange hn hu hs h51 h54
  have large : 10030 ≤ n := by omega
  by_contra no
  have avoid : ∀ k a b p : ℕ, 8*n+1=16*k^2+(a^2+b^2) → p.Prime → p ∣ a^2+b^2 → p%8≠5 :=
    fun _ _ _ _ eq prime hp h5 => no (gaussianProduct eq prime hp h5)
  by_cases md : (8*n+1)%3=2
  · have ns := mt (subfamily n hs md) no
    simp only [not_or] at ns
    obtain ⟨s5,s29,s37,s7,s11,s17⟩ := ns
    obtain ⟨x,y,z,eq,hx,hy,hz,ok⟩ := h4 n large hs md avoid s5 s29 s37 s7 s11 s17
    have obs := obstruction md no eq hx hy hz
    omega
  by_cases zero : (8*n+1)%5=0
  · have ns := mt (fiveFamily n zero) no
    obtain ⟨a,b⟩ := not_or.mp ns
    obtain ⟨x,y,z,eq,hx,hy,hz,ok⟩ := h1 n large hs zero md avoid a b
    have obs := obstructA zero no eq hx hy hz
    omega
  by_cases ram : (8*n+1)%3=0
  · exact no (h2 n large hs (by omega) ram (fun h => no (extra2 n h)) avoid)
  · exact no (h3 n large hs (by omega) (by omega) (fun h => no (extra3 n h)) avoid)

end OMA.R_oeis_a282058_R2_H1_R1_H2_R1
