import OMAStatements.S_mo_339767
import Mathlib.NumberTheory.Niven
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic

open OMA.S_mo_339767
open scoped TensorProduct
open TensorProduct

namespace OMA.P_mo_339767

noncomputable def tt (x a : ℝ) : ℝ ⊗[ℤ] AngleQuot :=
  x ⊗ₜ[ℤ] (QuotientAddGroup.mk a)

lemma tt_add (x a b : ℝ) : tt x (a+b) = tt x a + tt x b := by
  simp [tt, ← tmul_add, ← QuotientAddGroup.mk_add]

lemma tt_rat (x : ℝ) (q : ℚ) : tt x ((q : ℝ)*Real.pi) = 0 := by
  let n : ℤ := 2 * q.den
  have hn : (n : ℝ) ≠ 0 := by
    dsimp [n]
    positivity
  have h : n • (QuotientAddGroup.mk ((q : ℝ)*Real.pi) : AngleQuot) = 0 := by
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨q.num, ?_⟩
    simp only [zsmul_eq_mul, n, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Rat.cast_def]
    field_simp [show (q.den : ℝ) ≠ 0 by exact_mod_cast q.den_ne_zero]
    <;> ring
  unfold tt
  rw [← show n • (x / (n : ℝ)) = x by rw [zsmul_eq_mul]; field_simp [hn], smul_tmul, h, tmul_zero]

noncomputable def asp (T : Tetrahedron) : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi})

lemma asp_pi (T : Tetrahedron) : Real.pi ∈ asp T :=
  Submodule.subset_span (Or.inr rfl)

lemma asp_ang (T : Tetrahedron) (e : Fin 6) : dihedralAngle T e ∈ asp T :=
  Submodule.subset_span (Or.inl ⟨e, rfl⟩)

lemma rank_facts (T : Tetrahedron) :
    1 ≤ angleRank T ∧ angleRank T ≤ 7 ∧
      (angleRank T = 1 ↔ ∀ e : Fin 6, ∃ q : ℚ, dihedralAngle T e = (q : ℝ)*Real.pi) ∧
      (angleRank T = 1 → dehnInvariant T = 0) := by
  classical
  let s := insert Real.pi (Finset.univ.image (dihedralAngle T))
  have hs : (s : Set ℝ) = Set.range (dihedralAngle T) ∪ {Real.pi} := by ext; simp [s, or_comm]
  letI : Module.Finite ℚ (asp T) := Module.Finite.span_of_finite ℚ ((Set.finite_range _).union (Set.finite_singleton _))
  have hp : (ℚ ∙ Real.pi) ≤ asp T := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (asp_pi T))
  have h1 : 1 ≤ angleRank T := by
    have hh := Submodule.finrank_mono hp
    rw [finrank_span_singleton Real.pi_ne_zero] at hh
    exact hh
  have h7 : angleRank T ≤ 7 := by
    unfold angleRank
    rw [← hs]
    refine (finrank_span_finset_le_card s).trans ?_
    have h := Finset.card_insert_le Real.pi (Finset.univ.image (dihedralAngle T))
    have h' := Finset.card_image_le (s := (Finset.univ : Finset (Fin 6))) (f := dihedralAngle T)
    simp at h'
    change (insert Real.pi (Finset.univ.image (dihedralAngle T))).card ≤ 7
    omega
  have hr : angleRank T = 1 ↔ ∀ e : Fin 6, ∃ q : ℚ, dihedralAngle T e = (q : ℝ)*Real.pi := by
    constructor
    · intro h e
      have hh := eq_span_singleton_of_mem_of_finrank_eq_one (S := asp T) h (asp_pi T) Real.pi_ne_zero
      have he := asp_ang T e
      rw [hh, Submodule.mem_span_singleton] at he
      obtain ⟨q,hq⟩ := he
      exact ⟨q, by simpa [Rat.smul_def] using hq.symm⟩
    · intro h
      have hh : asp T ≤ ℚ ∙ Real.pi := by
        apply Submodule.span_le.mpr
        rintro a (⟨e,rfl⟩ | rfl)
        · obtain ⟨q,hq⟩ := h e
          exact Submodule.mem_span_singleton.mpr ⟨q, by simpa [Rat.smul_def] using hq.symm⟩
        · exact Submodule.mem_span_singleton_self _
      change Module.finrank ℚ (asp T) = 1
      rw [le_antisymm hh hp, finrank_span_singleton Real.pi_ne_zero]
  refine ⟨h1,h7,hr,?_⟩
  intro h
  unfold dehnInvariant
  apply Finset.sum_eq_zero
  intro e _
  obtain ⟨q,hq⟩ := hr.mp h e
  rw [hq]
  exact tt_rat _ q

lemma rank_two (T : Tetrahedron) (a : ℝ)
    (h : ∀ e, dihedralAngle T e ∈ Submodule.span ℚ ({Real.pi,a} : Set ℝ))
    (hi : ∃ e, ¬ ∃ q : ℚ, dihedralAngle T e = (q : ℝ)*Real.pi) :
    angleRank T = 2 := by
  classical
  have hs : asp T ≤ Submodule.span ℚ ({Real.pi,a} : Set ℝ) := by
    apply Submodule.span_le.mpr
    rintro x (⟨e,rfl⟩ | rfl)
    · exact h e
    · exact Submodule.subset_span (by simp)
  haveI : Module.Finite ℚ (Submodule.span ℚ ({Real.pi,a} : Set ℝ)) :=
    Module.Finite.span_of_finite ℚ (by simp)
  have h2 := Submodule.finrank_mono hs
  have hb : Module.finrank ℚ (Submodule.span ℚ ({Real.pi,a} : Set ℝ)) ≤ 2 := by
    change ({Real.pi,a} : Set ℝ).finrank ℚ ≤ 2
    simpa using (finrank_span_finset_le_card ({Real.pi,a} : Finset ℝ)).trans Finset.card_le_two
  have hf := rank_facts T
  have hn : angleRank T ≠ 1 := fun hh => hi.elim fun e he => he (hf.2.2.1.mp hh e)
  change angleRank T ≤ _ at h2
  omega

lemma not_rat_cos {a : ℝ} (q : ℚ) (h : Real.cos a = (q : ℝ))
    (hq : (q : ℝ) ∉ ({-1,-1/2,0,1/2,1} : Set ℝ)) :
    ¬ ∃ r : ℚ, a = (r : ℝ)*Real.pi := by
  intro ha
  exact hq (h ▸ niven ha ⟨q,h⟩)

def shape (u v : ℝ) : Tetrahedron :=
  ⟨(0,0,0),(u,v,v),(u+v,u+v,2*v),(u+2*v,u+2*v,u+2*v)⟩

lemma normals (u v : ℝ) (ha : 0 < u+2*v) (hb : 0 < u-v) :
    faceNormal (shape u v) 0 = ((u-v)*(u+v),-(u-v)*v,-(u-v)*v) ∧
    faceNormal (shape u v) 1 = (-(u-v)*(u+2*v),(u-v)*(u+2*v),0) ∧
    faceNormal (shape u v) 2 = (0,-(u-v)*(u+2*v),(u-v)*(u+2*v)) ∧
    faceNormal (shape u v) 3 = ((u-v)*v,(u-v)*v,-(u-v)*(u+v)) := by
  have hd : 0 < (u-v)^2*(u+2*v) := by positivity
  let T := shape u v
  let n0 := cross3 (vecSub (vert T 2) (vert T 1)) (vecSub (vert T 3) (vert T 1))
  let n1 := cross3 (vecSub (vert T 2) (vert T 0)) (vecSub (vert T 3) (vert T 0))
  let n2 := cross3 (vecSub (vert T 1) (vert T 0)) (vecSub (vert T 3) (vert T 0))
  let n3 := cross3 (vecSub (vert T 1) (vert T 0)) (vecSub (vert T 2) (vert T 0))
  have h0 : ¬ 0 < dot3 n0 (vecSub (vert T 0) (vert T 1)) := by
    simp only [n0,T,vert,shape,cross3,vecSub,dot3]
    nlinarith only [hd]
  have h1 : 0 < dot3 n1 (vecSub (vert T 1) (vert T 0)) := by
    simp only [n1,T,vert,shape,cross3,vecSub,dot3]
    nlinarith only [hd]
  have h2 : ¬ 0 < dot3 n2 (vecSub (vert T 2) (vert T 0)) := by
    simp only [n2,T,vert,shape,cross3,vecSub,dot3]
    nlinarith only [hd]
  have h3 : 0 < dot3 n3 (vecSub (vert T 3) (vert T 0)) := by
    simp only [n3,T,vert,shape,cross3,vecSub,dot3]
    nlinarith only [hd]
  have e0 : faceNormal T 0 = n0 := by
    change (if 0 < dot3 n0 (vecSub (vert T 0) (vert T 1)) then (-n0.1,-n0.2.1,-n0.2.2) else n0) = _
    exact if_neg h0
  have e1 : faceNormal T 1 = (-n1.1,-n1.2.1,-n1.2.2) := by
    change (if 0 < dot3 n1 (vecSub (vert T 1) (vert T 0)) then (-n1.1,-n1.2.1,-n1.2.2) else n1) = _
    exact if_pos h1
  have e2 : faceNormal T 2 = n2 := by
    change (if 0 < dot3 n2 (vecSub (vert T 2) (vert T 0)) then (-n2.1,-n2.2.1,-n2.2.2) else n2) = _
    exact if_neg h2
  have e3 : faceNormal T 3 = (-n3.1,-n3.2.1,-n3.2.2) := by
    change (if 0 < dot3 n3 (vecSub (vert T 3) (vert T 0)) then (-n3.1,-n3.2.1,-n3.2.2) else n3) = _
    exact if_pos h3
  refine ⟨?_,?_,?_,?_⟩
  · change faceNormal T 0 = _
    rw [e0]
    simp only [n0,T,vert,shape,cross3,vecSub]
    ext <;> ring
  · change faceNormal T 1 = _
    rw [e1]
    simp only [n1,T,vert,shape,cross3,vecSub]
    ext <;> ring
  · change faceNormal T 2 = _
    rw [e2]
    simp only [n2,T,vert,shape,cross3,vecSub]
    ext <;> ring
  · change faceNormal T 3 = _
    rw [e3]
    simp only [n3,T,vert,shape,cross3,vecSub]
    ext <;> ring

lemma hill_geom (c : ℝ) (hc : -(1/2 : ℝ) < c) (hc' : c < 1) :
    isNonDegenerate (hillTet c) ∧
    edgeLength (hillTet c) 0 = 1 ∧ edgeLength (hillTet c) 3 = 1 ∧ edgeLength (hillTet c) 5 = 1 ∧
    edgeLength (hillTet c) 1 = Real.sqrt (2+2*c) ∧ edgeLength (hillTet c) 4 = Real.sqrt (2+2*c) ∧
    edgeLength (hillTet c) 2 = Real.sqrt (3+6*c) ∧
    dihedralAngle (hillTet c) 1 = Real.pi/2 ∧ dihedralAngle (hillTet c) 4 = Real.pi/2 ∧
    dihedralAngle (hillTet c) 2 = Real.pi/3 ∧
    dihedralAngle (hillTet c) 0 = dihedralAngle (hillTet c) 5 ∧
    dihedralAngle (hillTet c) 3 = Real.pi-2*dihedralAngle (hillTet c) 0 ∧
    Real.cos (dihedralAngle (hillTet c) 0)^2 = (1+2*c)/(2*(1+c)) ∧
    0 ≤ Real.cos (dihedralAngle (hillTet c) 0) := by
  let A := Real.sqrt (1+2*c)
  let B := Real.sqrt (1-c)
  let u := (A+2*B)/3
  let v := (A-B)/3
  have hA : 0 < A := Real.sqrt_pos.2 (by linarith)
  have hB : 0 < B := Real.sqrt_pos.2 (by linarith)
  have hA2 : A^2 = 1+2*c := Real.sq_sqrt (by linarith)
  have hB2 : B^2 = 1-c := Real.sq_sqrt (by linarith)
  have hu : u^2+2*v^2=1 := by dsimp [u,v]; nlinarith only [hA2,hB2]
  have hv : 2*u*v+v^2=c := by dsimp [u,v]; nlinarith only [hA2,hB2]
  have ha : u+2*v=A := by dsimp [u,v]; ring
  have hb : u-v=B := by dsimp [u,v]; ring
  have hd : 0 < (u-v)^2*(u+2*v) := by rw [ha,hb]; positivity
  have hT : hillTet c = shape u v := rfl
  rw [hT]
  obtain ⟨n0,n1,n2,n3⟩ := normals u v (ha.symm ▸ hA) (hb.symm ▸ hB)
  let C := Real.sqrt (1+c)
  have hC : 0 < C := Real.sqrt_pos.2 (by linarith)
  have hC2 : C^2=1+c := Real.sq_sqrt (by linarith)
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have k0 : norm3 (faceNormal (shape u v) 0) = B*C := by
    rw [n0]; unfold norm3 dot3
    simp only
    rw [show ((u-v)*(u+v))*((u-v)*(u+v))+(-(u-v)*v)*(-(u-v)*v)+(-(u-v)*v)*(-(u-v)*v) = ((u-v)*C)^2 by
      rw [mul_pow]; have h : (u+v)^2+2*v^2=C^2 := by nlinarith only [hu,hv,hC2]
      linear_combination (u-v)^2*h, Real.sqrt_sq (by rw [hb]; positivity), hb]
  have k3 : norm3 (faceNormal (shape u v) 3) = B*C := by
    rw [n3]; unfold norm3 dot3
    simp only
    rw [show ((u-v)*v)*((u-v)*v)+((u-v)*v)*((u-v)*v)+(-(u-v)*(u+v))*(-(u-v)*(u+v)) = ((u-v)*C)^2 by
      rw [mul_pow]; have h : (u+v)^2+2*v^2=C^2 := by nlinarith only [hu,hv,hC2]
      linear_combination (u-v)^2*h, Real.sqrt_sq (by rw [hb]; positivity), hb]
  have k1 : norm3 (faceNormal (shape u v) 1) = B*A*Real.sqrt 2 := by
    rw [n1]; unfold norm3 dot3
    simp only
    rw [show (-(u-v)*(u+2*v))*(-(u-v)*(u+2*v))+((u-v)*(u+2*v))*((u-v)*(u+2*v))+0*0 = ((u-v)*(u+2*v)*Real.sqrt 2)^2 by
      rw [mul_pow, h22]; ring, Real.sqrt_sq (by rw [ha,hb]; positivity), ha,hb]
  have k2 : norm3 (faceNormal (shape u v) 2) = B*A*Real.sqrt 2 := by
    rw [n2]; unfold norm3 dot3
    simp only
    rw [show 0*0+(-(u-v)*(u+2*v))*(-(u-v)*(u+2*v))+((u-v)*(u+2*v))*((u-v)*(u+2*v)) = ((u-v)*(u+2*v)*Real.sqrt 2)^2 by
      rw [mul_pow, h22]; ring, Real.sqrt_sq (by rw [ha,hb]; positivity), ha,hb]
  let z := A/(C*Real.sqrt 2)
  have hz : 0 < z := by dsimp [z]; positivity
  have hzsq : z^2=(1+2*c)/(2*(1+c)) := by dsimp [z]; rw [div_pow,mul_pow,hA2,hC2,h22]; ring
  have hzle : z ≤ 1 := by
    have hh : z^2 < 1 := by rw [hzsq]; apply (div_lt_iff₀ (by linarith)).2; linarith
    nlinarith
  have d23 : -(dot3 (faceNormal (shape u v) 2) (faceNormal (shape u v) 3)) = B^2*A^2 := by
    rw [n2,n3,← ha,← hb]
    unfold dot3
    ring
  have d13 : -(dot3 (faceNormal (shape u v) 1) (faceNormal (shape u v) 3)) = 0 := by
    rw [n1,n3]; unfold dot3; ring
  have d12 : -(dot3 (faceNormal (shape u v) 1) (faceNormal (shape u v) 2)) = B^2*A^2 := by
    rw [n1,n2,← ha,← hb]; unfold dot3; ring
  have d03 : -(dot3 (faceNormal (shape u v) 0) (faceNormal (shape u v) 3)) = -B^2*c := by
    rw [n0,n3,← hb,← hv]; unfold dot3; ring
  have d02 : -(dot3 (faceNormal (shape u v) 0) (faceNormal (shape u v) 2)) = 0 := by
    rw [n0,n2]; unfold dot3; ring
  have d01 : -(dot3 (faceNormal (shape u v) 0) (faceNormal (shape u v) 1)) = B^2*A^2 := by
    rw [n0,n1,← ha,← hb]; unfold dot3; ring
  have angle (e : Fin 6) : dihedralAngle (shape u v) e =
      Real.arccos (match e with | 0 => z | 1 => 0 | 2 => 1/2 | 3 => -c/(1+c) | 4 => 0 | 5 => z) := by
    fin_cases e <;> simp only [dihedralAngle,edgeOpp]
    · rw [d23,k2,k3]
      congr 1
      dsimp [z]
      field_simp [hA.ne',hB.ne',hC.ne',h2.ne']
    · rw [d13,zero_div]
    · rw [d12,k1,k2]
      congr 1
      field_simp [hA.ne',hB.ne',h2.ne']
      nlinarith only [h22]
    · rw [d03,k0,k3]
      congr 1
      rw [← hC2]
      field_simp [hB.ne',hC.ne']
    · rw [d02,zero_div]
    · rw [d01,k0,k1]
      congr 1
      dsimp [z]
      field_simp [hA.ne',hB.ne',hC.ne',h2.ne']
  have leng (e : Fin 6) : edgeLength (shape u v) e =
      Real.sqrt (match e with | 0 => 1 | 1 => 2+2*c | 2 => 3+6*c | 3 => 1 | 4 => 2+2*c | 5 => 1) := by
    fin_cases e <;> simp only [edgeLength,edgePairs,vert,shape,vecSub,norm3,dot3] <;>
      congr 1 <;> nlinarith only [hu,hv]
  have hzcos : Real.cos (Real.arccos z) = z := Real.cos_arccos (by linarith) hzle
  have hang : Real.arccos (-c/(1+c)) = Real.pi-2*Real.arccos z := by
    apply Real.arccos_eq_of_eq_cos
    · linarith [Real.arccos_le_pi_div_two.mpr hz.le]
    · linarith [Real.arccos_nonneg z]
    · rw [Real.cos_pi_sub,Real.cos_two_mul,hzcos,hzsq]
      field_simp [show 1+c ≠ 0 by linarith]
      <;> ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold isNonDegenerate
    simp [shape,det3,dot3,cross3,vecSub]
    intro h
    nlinarith only [h,hd]
  · rw [leng]; exact Real.sqrt_one
  · rw [leng]; exact Real.sqrt_one
  · rw [leng]; exact Real.sqrt_one
  · rw [leng]
  · rw [leng]
  · rw [leng]
  · rw [angle]; exact Real.arccos_zero
  · rw [angle]; exact Real.arccos_zero
  · rw [angle]; exact Real.arccos_eq_of_eq_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) Real.cos_pi_div_three.symm
  · rw [angle,angle]
  · rw [angle,angle]; exact hang
  · rw [angle]; change Real.cos (Real.arccos z)^2 = _; rw [hzcos,hzsq]
  · rw [angle]; change 0 ≤ Real.cos (Real.arccos z); rw [hzcos]; exact hz.le

lemma rat_half (x : ℝ) : tt x (Real.pi/2) = 0 := by
  convert tt_rat x (1/2 : ℚ) using 1; norm_num; ring

lemma rat_third (x : ℝ) : tt x (Real.pi/3) = 0 := by
  convert tt_rat x (1/3 : ℚ) using 1; norm_num; ring

lemma hill_dehn (c : ℝ) (hc : -(1/2 : ℝ) < c) (hc' : c < 1) : dehnInvariant (hillTet c) = 0 := by
  obtain ⟨_,l0,l3,l5,l1,l4,l2,a1,a4,a2,a05,a3,_,_⟩ := hill_geom c hc hc'
  change ∑ e : Fin 6, tt (edgeLength (hillTet c) e) (dihedralAngle (hillTet c) e) = 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change tt (edgeLength (hillTet c) 0) (dihedralAngle (hillTet c) 0) +
    (tt (edgeLength (hillTet c) 1) (dihedralAngle (hillTet c) 1) +
    (tt (edgeLength (hillTet c) 2) (dihedralAngle (hillTet c) 2) +
    (tt (edgeLength (hillTet c) 3) (dihedralAngle (hillTet c) 3) +
    (tt (edgeLength (hillTet c) 4) (dihedralAngle (hillTet c) 4) +
    tt (edgeLength (hillTet c) 5) (dihedralAngle (hillTet c) 5))))) = 0
  rw [l0,l1,l2,l3,l4,l5,a1,a2,a3,a4,← a05,rat_half,rat_third]
  simp only [zero_add]
  rw [← tt_add, ← tt_add, show dihedralAngle (hillTet c) 0 + (Real.pi - 2 * dihedralAngle (hillTet c) 0 + dihedralAngle (hillTet c) 0) = Real.pi by ring]
  simpa using tt_rat 1 1

lemma hill_span (c : ℝ) (hc : -(1/2 : ℝ) < c) (hc' : c < 1) :
    ∀ e : Fin 6, dihedralAngle (hillTet c) e ∈
      Submodule.span ℚ ({Real.pi,dihedralAngle (hillTet c) 0} : Set ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,a1,a4,a2,a05,a3,_,_⟩ := hill_geom c hc hc'
  let S := Submodule.span ℚ ({Real.pi,dihedralAngle (hillTet c) 0} : Set ℝ)
  have hpi : Real.pi ∈ S := Submodule.subset_span (by simp)
  have hα : dihedralAngle (hillTet c) 0 ∈ S := Submodule.subset_span (by simp)
  have hh := S.smul_mem (1/2 : ℚ) hpi
  have ht := S.smul_mem (1/3 : ℚ) hpi
  have hm := S.sub_mem hpi (S.smul_mem (2 : ℚ) hα)
  have hh' : Real.pi / 2 ∈ S := by convert hh using 1; norm_num [Rat.smul_def]; ring
  have ht' : Real.pi / 3 ∈ S := by convert ht using 1; norm_num [Rat.smul_def]; ring
  have hm' : Real.pi - 2 * dihedralAngle (hillTet c) 0 ∈ S := by
    convert hm using 1; norm_num [Rat.smul_def]
  intro e
  change dihedralAngle (hillTet c) e ∈ S
  fin_cases e
  · exact hα
  · change dihedralAngle (hillTet c) 1 ∈ S
    rwa [a1]
  · change dihedralAngle (hillTet c) 2 ∈ S
    rwa [a2]
  · change dihedralAngle (hillTet c) 3 ∈ S
    rwa [a3]
  · change dihedralAngle (hillTet c) 4 ∈ S
    rwa [a4]
  · change dihedralAngle (hillTet c) 5 ∈ S
    rwa [← a05]

lemma special_rank (c : ℝ) (hc : -(1/2 : ℝ) < c) (hc' : c < 1)
    (q : ℚ) (h : 2*((1+2*c)/(2*(1+c)))-1 = (q : ℝ))
    (hq : (q : ℝ) ∉ ({-1,-1/2,0,1/2,1} : Set ℝ)) : angleRank (hillTet c) = 2 := by
  apply rank_two _ _ (hill_span c hc hc')
  refine ⟨0,?_⟩
  intro ⟨r,hr⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := hill_geom c hc hc'
  apply not_rat_cos q (a := 2*dihedralAngle (hillTet c) 0) (by rw [Real.cos_two_mul, hh, h]) hq
  exact ⟨2*r, by rw [hr]; push_cast; ring⟩

lemma reg_geom : isNonDegenerate regularTet ∧
    (∀ e : Fin 6, edgeLength regularTet e = Real.sqrt 2 ∧ dihedralAngle regularTet e = Real.arccos (1/3)) := by
  constructor
  · norm_num [isNonDegenerate,regularTet,vecSub,det3,dot3,cross3]
  intro e
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases e <;> norm_num [edgeLength,dihedralAngle,faceNormal,faceVerts,edgePairs,edgeOpp,vert,regularTet,vecSub,dot3,cross3,norm3,h]

lemma reg_rank : angleRank regularTet = 2 := by
  have h := reg_geom.2
  apply rank_two _ (Real.arccos (1/3))
  · intro e
    rw [(h e).2]
    exact Submodule.subset_span (by simp)
  · refine ⟨0,?_⟩
    rw [(h 0).2]
    exact not_rat_cos (1/3) (by norm_num [Real.cos_arccos]) (by norm_num)

lemma reg_dehn : dehnInvariant regularTet ≠ 0 := by
  let a := Real.arccos (1/3)
  have hnr : ¬ ∃ q : ℚ, a = (q : ℝ)*Real.pi :=
    not_rat_cos (1/3) (by dsimp [a]; norm_num [Real.cos_arccos]) (by norm_num)
  have hn : a ∉ ℚ ∙ Real.pi := by
    rw [Submodule.mem_span_singleton]
    simpa [Rat.smul_def, eq_comm] using hnr
  obtain ⟨f,hf,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hpi : f Real.pi = 0 := by
    have hh : f Real.pi ∈ (ℚ ∙ Real.pi).map f := ⟨_,Submodule.mem_span_singleton_self _,rfl⟩
    simpa [hp] using hh
  let g₀ : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp f.toAddMonoidHom
  have hg : AddSubgroup.zmultiples (2*Real.pi) ≤ g₀.ker := by
    rintro x ⟨k,rfl⟩
    change g₀ (k • (2*Real.pi)) = 0
    rw [map_zsmul, show g₀ (2*Real.pi) = 0 by rw [show 2*Real.pi = Real.pi + Real.pi by ring, map_add]; simp [g₀,hpi], smul_zero]
  let g : AngleQuot →ₗ[ℤ] ℝ := (QuotientAddGroup.lift _ g₀ hg).toIntLinearMap
  let F : ℝ ⊗[ℤ] AngleQuot →ₗ[ℤ] ℝ := (LinearMap.mul' ℤ ℝ).comp (TensorProduct.map LinearMap.id g)
  intro h
  have hl (e : Fin 6) := (reg_geom.2 e).1
  have ha (e : Fin 6) : dihedralAngle regularTet e = a := (reg_geom.2 e).2
  have hF : F (Real.sqrt 2 ⊗ₜ[ℤ] (QuotientAddGroup.mk a : AngleQuot)) = Real.sqrt 2 * (f a : ℝ) := by
    change LinearMap.mul' ℤ ℝ (TensorProduct.map LinearMap.id g (Real.sqrt 2 ⊗ₜ[ℤ] (QuotientAddGroup.mk a : AngleQuot))) = _
    rw [TensorProduct.map_tmul,LinearMap.mul'_apply]
    rfl
  have he : dehnInvariant regularTet = (6 : ℕ) • (Real.sqrt 2 ⊗ₜ[ℤ] (QuotientAddGroup.mk a : AngleQuot)) := by
    simp only [dehnInvariant,hl,ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [he] at h
  have hh := congrArg F h
  rw [map_nsmul,hF,map_zero] at hh
  have hn' : Real.sqrt 2 * (f a : ℝ) ≠ 0 := mul_ne_zero (by positivity) (by exact_mod_cast hf)
  exact hn' (by simpa [nsmul_eq_mul] using hh)

end OMA.P_mo_339767

open OMA.P_mo_339767

theorem OMA.solution : type_of% @OMA.S_mo_339767.main := by
  have h0 := hill_geom 0 (by norm_num) (by norm_num)
  have hs : angleRank (hillTet 0) = 1 := by
    apply (rank_facts _).2.2.1.mpr
    obtain ⟨_,_,_,_,_,_,_,a1,a4,a2,a05,a3,hc,hp⟩ := h0
    have hcos : Real.cos (dihedralAngle (hillTet 0) 0) = Real.sqrt 2 / 2 := by
      have ht : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      norm_num at hc
      nlinarith [Real.sqrt_nonneg 2, sq_nonneg (Real.cos (dihedralAngle (hillTet 0) 0) - Real.sqrt 2 / 2)]
    have ha : dihedralAngle (hillTet 0) 0 = Real.pi/4 := by
      have hd : 0 ≤ dihedralAngle (hillTet 0) 0 := Real.arccos_nonneg _
      have he : dihedralAngle (hillTet 0) 0 ≤ Real.pi := Real.arccos_le_pi _
      rw [← Real.arccos_cos hd he,hcos,← Real.cos_pi_div_four,Real.arccos_cos] <;> linarith [Real.pi_pos]
    intro e
    fin_cases e
    · exact ⟨1/4, by change dihedralAngle (hillTet 0) 0 = _; rw [ha]; norm_num; ring⟩
    · exact ⟨1/2, by change dihedralAngle (hillTet 0) 1 = _; rw [a1]; norm_num; ring⟩
    · exact ⟨1/3, by change dihedralAngle (hillTet 0) 2 = _; rw [a2]; norm_num; ring⟩
    · exact ⟨1/2, by change dihedralAngle (hillTet 0) 3 = _; rw [a3,ha]; norm_num; ring⟩
    · exact ⟨1/2, by change dihedralAngle (hillTet 0) 4 = _; rw [a4]; norm_num; ring⟩
    · exact ⟨1/4, by change dihedralAngle (hillTet 0) 5 = _; rw [← a05,ha]; norm_num; ring⟩
  refine ⟨rank_facts,⟨h0.1,hs,hill_dehn 0 (by norm_num) (by norm_num)⟩,⟨?_,?_⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,reg_geom.1,reg_geom.2,reg_rank,reg_dehn⟩
  · intro c h h'
    obtain ⟨hN,l0,l3,l5,l1,l4,l2,a1,a4,a2,a05,a3,_,_⟩ := hill_geom c h h'
    exact ⟨hN,l0,l3,l5,l1,l4,l2,a1,a4,a2,a05,a3,hill_dehn c h h'⟩
  · intro c d hc hcd hd
    obtain ⟨_,l0,_,_,_,_,l2,_⟩ := hill_geom c hc (by linarith)
    obtain ⟨_,m0,_,_,_,_,m2,_⟩ := hill_geom d (by linarith) hd
    rw [l0,l2,m0,m2,div_one,div_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · exact special_rank (1/2) (by norm_num) (by norm_num) (1/3) (by norm_num) (by norm_num)
  · exact hill_dehn (1/2) (by norm_num) (by norm_num)
  · exact special_rank (-(1/4)) (by norm_num) (by norm_num) (-1/3) (by norm_num) (by norm_num)
  · exact hill_dehn (-(1/4)) (by norm_num) (by norm_num)
