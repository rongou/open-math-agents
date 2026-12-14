import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib


noncomputable section

namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]


end
end EHP

-- ===== EHP.ElementaryCoefficients =====
section







noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def elementaryPolynomial {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) : K[X] :=
  ∏ i∈s, (1+C (a i)*X)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def elementaryCoeff {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) (k : ℕ) : K :=
  (elementaryPolynomial s a).coeff k

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryPolynomial_insert {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (i : α) (hi : i∉s) :
    elementaryPolynomial (insert i s) a=(1+C (a i)*X)*elementaryPolynomial s a := by
  exact Finset.prod_insert hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_empty {α K : Type*} [CommSemiring K] (a : α→K) (k : ℕ) :
    elementaryCoeff ∅ a k=if k=0 then 1 else 0 := by
  simp [elementaryCoeff,elementaryPolynomial,coeff_one]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_zero {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) :
    elementaryCoeff s a 0=1 := by
  classical
  simp [elementaryCoeff,elementaryPolynomial,coeff_zero_prod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_insert_succ {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (i : α) (hi : i∉s) (k : ℕ) :
    elementaryCoeff (insert i s) a (k+1)=elementaryCoeff s a (k+1)+a i*elementaryCoeff s a k := by
  unfold elementaryCoeff
  rw [elementaryPolynomial_insert s a i hi,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul]
  simp only [coeff_X_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_nonneg {α : Type*} (s : Finset α) (a : α→ℝ)
    (ha : ∀ i∈s,0 ≤ a i) (k : ℕ) : 0 ≤ elementaryCoeff s a k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => rw [elementaryCoeff_empty]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    cases k with
    | zero => rw [elementaryCoeff_zero]; positivity
    | succ k =>
      rw [elementaryCoeff_insert_succ s a i hi]
      exact add_nonneg (ih (fun j hj => ha j (mem_insert_of_mem hj)) _)
        (mul_nonneg (ha i (mem_insert_self _ _)) (ih (fun j hj => ha j (mem_insert_of_mem hj)) _))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_norm_le {α : Type*} (s : Finset α) (a : α→ℂ) (k : ℕ) :
    ‖elementaryCoeff s a k‖ ≤ elementaryCoeff s (fun i => ‖a i‖) k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [elementaryCoeff_empty]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    cases k with
    | zero => simp only [elementaryCoeff_zero,norm_one,le_refl]
    | succ k =>
      rw [elementaryCoeff_insert_succ s a i hi,
        elementaryCoeff_insert_succ s (fun j => ‖a j‖) i hi]
      exact (norm_add_le _ _).trans (add_le_add (ih _)
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryPolynomial_derivative {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) :
    (elementaryPolynomial s a).derivative=
      ∑ i∈s, C (a i)*elementaryPolynomial (s.erase i) a := by
  unfold elementaryPolynomial
  rw [derivative_prod_finset]
  simp only [derivative_add,derivative_one,derivative_mul,derivative_C,zero_mul,
    derivative_X,mul_one,one_mul,zero_add,add_zero,mul_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_weighted_erase_sum {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (k : ℕ) :
    ∑ i∈s, a i*elementaryCoeff (s.erase i) a k=(k+1:ℕ)*elementaryCoeff s a (k+1) := by
  have h := congrArg (fun P:K[X] => P.coeff k) (elementaryPolynomial_derivative s a)
  simp only [coeff_derivative,finsetSum_coeff,coeff_C_mul] at h
  simpa only [elementaryCoeff,mul_comm,Nat.cast_add,Nat.cast_one] using h.symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_erase_sum {α K : Type*} [DecidableEq α] [CommRing K]
    (s : Finset α) (a : α→K) (k : ℕ) :
    ∑ i∈s, elementaryCoeff (s.erase i) a k=((s.card:K)-k)*elementaryCoeff s a k := by
  have he (i:α) (hi:i∈s) : elementaryPolynomial s a=
      elementaryPolynomial (s.erase i) a+X*(C (a i)*elementaryPolynomial (s.erase i) a) := by
    have hh := elementaryPolynomial_insert (s.erase i) a i (notMem_erase _ _)
    rw [Finset.insert_erase hi] at hh
    rw [hh]
    ring
  have hp : C (s.card:K)*elementaryPolynomial s a=
      (∑ i∈s,elementaryPolynomial (s.erase i) a)+X*(elementaryPolynomial s a).derivative := by
    calc
      _=∑ i∈s,elementaryPolynomial s a := by simp
      _=∑ i∈s,(elementaryPolynomial (s.erase i) a+X*(C (a i)*elementaryPolynomial (s.erase i) a)) :=
        Finset.sum_congr rfl he
      _=_ := by rw [sum_add_distrib,← mul_sum,elementaryPolynomial_derivative]
  have h := congrArg (fun P:K[X] => P.coeff k) hp
  rw [coeff_C_mul,coeff_add,finsetSum_coeff] at h
  cases k with
  | zero => simpa only [elementaryCoeff,coeff_X_mul_zero,mul_zero,Nat.cast_zero,sub_zero,add_zero] using h.symm
  | succ k =>
    rw [coeff_X_mul,coeff_derivative] at h
    unfold elementaryCoeff
    push_cast at h ⊢
    linear_combination -h

end EHP

end

-- ===== EHP.ElementaryMeanBound =====
section






noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_erase_difference {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (i j : α) (hi : i∈s) (hj : j∈s) (hij : i ≠ j) (k : ℕ) :
    elementaryCoeff (s.erase i) a (k+1)-elementaryCoeff (s.erase j) a (k+1)=
      (a j-a i)*elementaryCoeff ((s.erase i).erase j) a k := by
  have hji : j∈s.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hij' : i∈s.erase j := mem_erase.mpr ⟨hij,hi⟩
  have h1 := elementaryCoeff_insert_succ ((s.erase i).erase j) a j (notMem_erase _ _) k
  have h2 := elementaryCoeff_insert_succ ((s.erase j).erase i) a i (notMem_erase _ _) k
  rw [insert_erase hji] at h1
  rw [insert_erase hij',erase_right_comm (a := j) (b := i)] at h2
  linear_combination h1-h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_erase_covariance {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (ha : ∀ i∈s,0 ≤ a i) (k : ℕ) :
    (s.card:ℝ)*(∑ i∈s,a i*elementaryCoeff (s.erase i) a k) ≤ 
      (∑ i∈s,a i)*(∑ i∈s,elementaryCoeff (s.erase i) a k) := by
  let e (i:α) := elementaryCoeff (s.erase i) a k
  have hp (i:α) (hi:i∈s) (j:α) (hj:j∈s) : (a i-a j)*(e i-e j) ≤ 0 := by
    by_cases hij : i=j
    · subst j; simp
    cases k with
    | zero => simp [e,elementaryCoeff_zero]
    | succ k =>
      dsimp only [e]
      rw [elementaryCoeff_erase_difference s a i j hi hj hij k]
      have hn := elementaryCoeff_nonneg ((s.erase i).erase j) a
        (fun l hl => ha l (mem_of_mem_erase (mem_of_mem_erase hl))) k
      nlinarith [mul_nonneg (sq_nonneg (a i-a j)) hn]
  have h := Finset.sum_nonpos (s := s) (fun i hi =>
    Finset.sum_nonpos (s := s) (fun j hj => hp i hi j hj))
  have he : (∑ i∈s,∑ j∈s,(a i-a j)*(e i-e j))=
      2*((s.card:ℝ)*(∑ i∈s,a i*e i)-(∑ i∈s,a i)*(∑ i∈s,e i)) := by
    simp_rw [sub_mul,mul_sub,sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul]
    simp_rw [← mul_sum,← sum_mul]
    ring_nf
    rw [← mul_sum]
    ring
  rw [he] at h
  change (s.card:ℝ)*(∑ i∈s,a i*e i) ≤ (∑ i∈s,a i)*(∑ i∈s,e i)
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_step_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (ha : ∀ i∈s,0 ≤ a i) (k : ℕ) :
    (s.card:ℝ)*((k:ℝ)+1)*elementaryCoeff s a (k+1) ≤ 
      ((s.card:ℝ)-k)*(∑ i∈s,a i)*elementaryCoeff s a k := by
  have h := elementaryCoeff_erase_covariance s a ha k
  rw [elementaryCoeff_weighted_erase_sum,elementaryCoeff_erase_sum] at h
  push_cast at h
  nlinarith [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_mean_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α→ℝ) (ha : ∀ i∈s,0 ≤ a i)
    (k : ℕ) (hk : k ≤ s.card) :
    elementaryCoeff s a k ≤ (s.card.choose k:ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^k := by
  have hmpos : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hS : 0 ≤ ∑ i∈s,a i := Finset.sum_nonneg ha
  induction k with
  | zero => simp [elementaryCoeff_zero]
  | succ k ih =>
    have hk' : k ≤ s.card := by omega
    have hkR : (k:ℝ) ≤ s.card := by exact_mod_cast hk'
    have hi := ih hk'
    have hstep := elementaryCoeff_step_bound s a ha k
    have hchoose : ((k:ℝ)+1)*(s.card.choose (k+1):ℝ)=
        ((s.card:ℝ)-k)*(s.card.choose k:ℝ) := by
      have hc := congrArg (fun n:ℕ => (n:ℝ)) (Nat.choose_succ_right_eq s.card k)
      push_cast [Nat.cast_sub hk'] at hc
      nlinarith [hc]
    have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg (sub_nonneg.mpr hkR) hS)
    have he : (s.card:ℝ)*((k:ℝ)+1)*
        ((s.card.choose (k+1):ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^(k+1))=
        ((s.card:ℝ)-k)*(∑ i∈s,a i)*
          ((s.card.choose k:ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^k) := by
      rw [pow_succ]
      calc
        _=(((k:ℝ)+1)*(s.card.choose (k+1):ℝ))*(∑ i∈s,a i)*
            ((∑ i∈s,a i)/(s.card:ℝ))^k := by field_simp
        _=_ := by rw [hchoose]; ring
    have hpos : 0 < (s.card:ℝ)*((k:ℝ)+1) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [he]
    exact hstep.trans hmul

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_norm_mean_bound {m:ℕ} (hm:0 < m) (w:Fin m→ℂ) (k:ℕ) (hk:k ≤ m)
    (W:ℝ) (hW:∑ i,‖w i‖ ≤ W) :
    ‖elementaryCoeff univ w k‖ ≤ (m.choose k:ℝ)*(W/(m:ℝ))^k := by
  have hs : (univ:Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hmean := elementaryCoeff_mean_bound univ hs (fun i:Fin m => ‖w i‖)
    (fun i _ => norm_nonneg _) k (by simpa using hk)
  simp only [card_univ,Fintype.card_fin] at hmean
  refine (elementaryCoeff_norm_le univ w k).trans (hmean.trans ?_)
  gcongr

end EHP

end

-- ===== EHP.ElementaryExpansion =====
section







noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryPolynomial_natDegree {α K : Type*} [CommSemiring K] [Nontrivial K]
    (s:Finset α) (a:α→K) : (elementaryPolynomial s a).natDegree ≤ s.card := by
  unfold elementaryPolynomial
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i∈s,1 := Finset.sum_le_sum fun i _ =>
      (natDegree_add_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by simp)))
    _=_ := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementary_product_expansion {α K : Type*} [CommSemiring K] [Nontrivial K]
    (s:Finset α) (a:α→K) (t:K) :
    (∏ i∈s,(1+a i*t))=∑ j∈range (s.card+1), elementaryCoeff s a j*t^j := by
  have h := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (elementaryPolynomial_natDegree s a)) t
  simpa only [elementaryPolynomial,elementaryCoeff,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementary_homogeneous_expansion {α K : Type*} [Field K]
    (s:Finset α) (a:α→K) (x y:K) (hx:x ≠ 0) :
    (∏ i∈s,(x+a i*y))=∑ j∈range (s.card+1), elementaryCoeff s a j*x^(s.card-j)*y^j := by
  classical
  calc
    _=x^s.card*(∏ i∈s,(1+a i*(y/x))) := by
      rw [← Finset.prod_const,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      field_simp
    _=x^s.card*(∑ j∈range (s.card+1),elementaryCoeff s a j*(y/x)^j) := by
      rw [elementary_product_expansion]
    _=_ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ s.card := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [div_pow,← Nat.sub_add_cancel hj',pow_add]
      field_simp
      simp only [Nat.add_sub_cancel] <;> ring

end EHP

end

-- ===== EHP.RootElementaryCoefficients =====
section







noncomputable section

open Polynomial Finset Set

namespace EHP

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monic_root_elementary_expansion (p:ℂ[X]) (hp:p.Monic)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots) :
    p=∑ j∈range (p.natDegree+1), C ((-1:ℂ)^j*elementaryCoeff univ ξ j)*X^(p.natDegree-j) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
  intro z hz
  have hz0 : z ≠ 0 := hz
  change p.eval z=_
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  have he := elementary_homogeneous_expansion (univ:Finset (Fin p.natDegree)) ξ z (-1) hz0
  simp only [card_univ,Fintype.card_fin,mul_neg_one,← sub_eq_add_neg] at he
  rw [he]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply Finset.sum_congr rfl
  intros
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monic_root_elementary_coeff (p:ℂ[X]) (hp:p.Monic)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots)
    (j:ℕ) (hj:j ≤ p.natDegree) :
    p.coeff (p.natDegree-j)=(-1:ℂ)^j*elementaryCoeff univ ξ j := by
  have he := congrArg (fun Q:ℂ[X] => Q.coeff (p.natDegree-j))
    (monic_root_elementary_expansion p hp ξ hξ)
  rw [he]
  simp only [finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp
  · intro b hb hbj
    have hb' := mem_range.mp hb
    have hne : p.natDegree-j ≠ p.natDegree-b := by omega
    simp [hne,hne.symm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monic_coefficient_root_mean_bound (p:ℂ[X]) (hp:p.Monic) (hn:0 < p.natDegree)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots)
    (j:ℕ) (hj:j ≤ p.natDegree) :
    ‖p.coeff (p.natDegree-j)‖ ≤ (p.natDegree.choose j:ℝ)*
      ((∑ i,‖ξ i‖)/(p.natDegree:ℝ))^j := by
  rw [monic_root_elementary_coeff p hp ξ hξ j hj]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact elementaryCoeff_norm_mean_bound hn ξ j hj _ le_rfl

end EHP

end

-- ===== EHP.NewtonRootCoefficientBounds =====
section







noncomputable section

open Finset Polynomial

namespace EHP


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monic_newton_coefficient_bound (G : ℂ[X]) (hG : G.Monic)
    (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (k : ℕ) (hk : k ≤ G.natDegree) :
    (k:ℝ)*‖G.coeff (G.natDegree-k)‖ ≤ 
      ∑ j∈range k, ‖G.coeff (G.natDegree-j)‖*‖∑ i, ξ i^(k-j)‖ := by
  classical
  have he (j : ℕ) (hj : j ≤ G.natDegree) : ‖G.coeff (G.natDegree-j)‖=‖G.roots.esymm j‖ := by
    rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits G) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hG.leadingCoeff,one_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have hn := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.mul_esymm_eq_sum (Fin G.natDegree) ℂ k)
  simp only [map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Fin.univ_val_map,hξ,MvPolynomial.psum,MvPolynomial.aeval_X] at hn
  rw [he k hk]
  calc
    (k:ℝ)*‖G.roots.esymm k‖ = ‖(k:ℂ)*G.roots.esymm k‖ := by simp
    _ = ‖∑ a∈(antidiagonal k).filter (fun a : ℕ×ℕ => a.1 < k),
        (-1:ℂ)^a.1*G.roots.esymm a.1*(∑ i, ξ i^a.2)‖ := by
      rw [hn,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    _ ≤ ∑ a∈(antidiagonal k).filter (fun a : ℕ×ℕ => a.1 < k),
        ‖G.roots.esymm a.1‖*‖∑ i, ξ i^a.2‖ := by
      apply (norm_sum_le _ _).trans_eq
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    _ = _ := by
      rw [Finset.sum_filter,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
      simp only [lt_irrefl,if_false,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos (mem_range.mp hj),he j ((mem_range.mp hj).le.trans hk)]


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem centered_monic_coefficient_majorant (G : ℂ[X]) (hG : G.Monic) (hc : IsCentered G)
    (hm : 0 < G.natDegree) (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (S : ℝ) (hs : ∑ i, ‖ξ i‖ ≤ S) (P B : ℕ → ℝ)
    (hP : ∀ h, 1 ≤ h → h ≤ G.natDegree → ‖∑ i, ξ i^h‖ ≤ P h)
    (h₀ : 1 ≤ B 0) (h₁ : 0 ≤ B 1)
    (hB : ∀ j, 2 ≤ j → j ≤ G.natDegree →
      min ((G.natDegree.choose j:ℝ)*(S/(G.natDegree:ℝ))^j)
        ((∑ l∈range j, B l*P (j-l))/(j:ℝ)) ≤ B j) :
    ∀ j, j ≤ G.natDegree → ‖G.coeff (G.natDegree-j)‖ ≤ B j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hj₀ : j=0
    · subst j
      simpa [G.coeff_natDegree,hG.leadingCoeff] using h₀
    by_cases hj₁ : j=1
    · subst j
      rw [show G.coeff (G.natDegree-1)=0 from hc,norm_zero]
      exact h₁
    have hj₂ : 2 ≤ j := by omega
    apply le_trans _ (hB j hj₂ hj)
    refine le_min ?_ ?_
    · apply (monic_coefficient_root_mean_bound G hG hm ξ hξ j hj).trans
      have hnn : 0 ≤ ∑ i, ‖ξ i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
      gcongr
    · apply (le_div_iff₀ (by positivity : (0:ℝ) < j)).mpr
      rw [mul_comm]
      apply (monic_newton_coefficient_bound G hG ξ hξ j hj).trans
      apply Finset.sum_le_sum
      intro l hl
      have hlj := mem_range.mp hl
      have hleft := ih l hlj (hlj.le.trans hj)
      exact mul_le_mul hleft (hP (j-l) (by omega) ((Nat.sub_le _ _).trans hj))
        (norm_nonneg _) ((norm_nonneg _).trans hleft)

end EHP

end

-- ===== EHP.PeeledPolynomialCoefficients =====
section






noncomputable section
open Polynomial Finset

namespace EHP


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def labeledPolynomial {m : ℕ} (ξ : Fin m → ℂ) : ℂ[X] := ∏ j, (X-C (ξ j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_monic {m : ℕ} (ξ : Fin m → ℂ) : (labeledPolynomial ξ).Monic :=
  monic_prod_X_sub_C ξ univ

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_degree {m : ℕ} (ξ : Fin m → ℂ) : (labeledPolynomial ξ).natDegree=m := by
  simp [labeledPolynomial]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_ofMultiset {m : ℕ} (ξ : Fin m → ℂ) :
    labeledPolynomial ξ = ofMultiset (List.ofFn ξ : Multiset ℂ) := by
  simp only [labeledPolynomial,ofMultiset_apply,Multiset.map_coe,List.map_ofFn,
    Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_roots {m : ℕ} (ξ : Fin m → ℂ) :
    (labeledPolynomial ξ).roots=(List.ofFn ξ : Multiset ℂ) := by
  rw [labeledPolynomial_ofMultiset,roots_ofMultiset]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_of_enumeration (P : ℂ[X]) (hP : P.Monic) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) : labeledPolynomial ξ=P := by
  rw [labeledPolynomial_ofMultiset,hξ]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelBinomial (m k d : ℕ) : ℤ :=
  (if d=0 then 0 else (k.choose (d-1):ℤ))-(m:ℤ)*(k.choose d:ℤ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem coeff_peeled_monomial (a : ℂ) (m k d : ℕ) :
    (((X-C ((m:ℂ)*a))*(X+C a)^k).coeff d) =
      (peelBinomial m k d:ℂ)*a^(k+1-d) := by
  cases d with
  | zero =>
    simp [sub_mul,coeff_sub,coeff_C_mul,coeff_X_add_C_pow,peelBinomial,pow_succ]
    <;> ring
  | succ d =>
    simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_X_add_C_pow,peelBinomial,
      Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul]
    by_cases hd : d+1 ≤ k
    · rw [show k+1-(d+1)=k-d by omega,show k-d=(k-(d+1))+1 by omega,pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < d+1),Nat.cast_zero]
      rw [show k+1-(d+1)=k-d by omega]
      ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peelBinomial_zero {m k d : ℕ} (h : k+1 < d) : peelBinomial m k d=0 := by
  simp [peelBinomial,show d ≠ 0 by omega,Nat.choose_eq_zero_of_lt (by omega : k < d-1),
    Nat.choose_eq_zero_of_lt (by omega : k < d)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_remove {m : ℕ} (hm : 0 < m) (ξ : Fin (m+1) → ℂ) (i : Fin (m+1)) :
    let a := ξ i/(m:ℂ)
    let J := labeledPolynomial (fun j => ξ (i.succAbove j)+a)
    labeledPolynomial ξ=(X-C ((m:ℂ)*a))*J.comp (X+C a) := by
  dsimp only
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  change (∏ j, (X-C (ξ j))) = _
  rw [Fin.prod_univ_succAbove (fun j => (X-C (ξ j))) i,
    show (m:ℂ)*(ξ i/(m:ℂ))=ξ i by field_simp]
  unfold labeledPolynomial
  rw [Polynomial.prod_comp]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [sub_comp,X_comp,C_comp,map_add]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem coeff_peeled_polynomial (J : ℂ[X]) (m : ℕ) (hd : J.natDegree=m) (a : ℂ) (d : ℕ) :
    (((X-C ((m:ℂ)*a))*J.comp (X+C a)).coeff d) =
      ∑ q∈range (m+1), J.coeff (m-q)*(peelBinomial m (m-q) d:ℂ)*a^(m-q+1-d) := by
  have hsum : J=∑ q∈range (m+1), C (J.coeff (m-q))*X^(m-q) := by
    apply (J.as_sum_range_C_mul_X_pow' (n:=m+1) (by omega)).trans
    simpa only [Nat.add_sub_cancel] using
      (sum_range_reflect (fun q => C (J.coeff q)*X^q) (m+1)).symm
  conv_lhs => rw [hsum]
  rw [Polynomial.sum_comp,mul_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro q _
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_left_comm,coeff_C_mul,coeff_peeled_monomial]
  ring

end EHP

end

-- ===== EHP.MonicIteratedDerivative =====
section





noncomputable section

open Polynomial

namespace EHP

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ)  ≠  0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ)  ≠  0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_centered (F : ℂ[X]) (hF : F.Monic)
    (hcenter : IsCentered F) (k : ℕ) (hk : k  <  F.natDegree) :
    IsCentered (monicIteratedDerivative F k) := by
  change (monicIteratedDerivative F k).coeff ((monicIteratedDerivative F k).natDegree-1) = 0
  rw [monicIteratedDerivative_natDegree F hF k hk.le,
    monicIteratedDerivative, coeff_C_mul, coeff_iterate_derivative,
    show F.natDegree-k-1+k = F.natDegree-1 by omega]
  change F.coeff (F.natDegree-1) = 0 at hcenter
  rw [hcenter, smul_zero, mul_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_identity (F : ℂ[X]) (k : ℕ) (hk : k ≤ F.natDegree) :
    derivative^[k] F = C (F.natDegree.descFactorial k : ℂ)*monicIteratedDerivative F k := by
  have hc : (F.natDegree.descFactorial k : ℂ)  ≠  0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end EHP

end

-- ===== EHP.InterpolationScalarExpressions =====
section






namespace EHP


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def interpolationRootCoefficient {𝕜 : Type*} [Field 𝕜] (m : ℕ) (A : 𝕜) (i : ℕ) : 𝕜 :=
  let S := 1000*A/433
  let D := (S+A)/((m:𝕜)-1)
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => (A^2+(S-A)*D)/2
  | 3 => (A^3+(S-A)*D^2)/3
  | j+4 => (Nat.fast_choose m (j+4):𝕜)*(S/(m:𝕜))^(j+4)


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def interpolationSliceBound {𝕜 : Type*} [Field 𝕜] (n k : ℕ) (A s H v : 𝕜) (j : ℕ) : 𝕜 :=
  s*(2*s)^(k-(j+1))*(n.descFactorial k:𝕜)*v^(n-k)/(j.factorial:𝕜)+
    (Nat.fast_choose n j:𝕜)*(H+(1000*A/433)/((n-k:ℕ):𝕜))^(n-j)


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def interpolationCoefficientBound {𝕜 : Type*} [Field 𝕜] (n k : ℕ) (A : 𝕜) (U : ℕ → 𝕜)
    (j : ℕ) : 𝕜 :=
  if j < k then U j else
    ((Nat.fast_choose n (n-j):𝕜)/(Nat.fast_choose (n-k) (n-j):𝕜))*interpolationRootCoefficient (n-k) A (n-j)

end EHP

end

-- ===== EHP.Certificates.PeeledCoefficientData =====
section





open Finset
namespace EHP.Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelCap (g : Array ℕ) (j : ℕ) : ℚ := (g[j]?.getD 0:ℚ)/10^50

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelMean (n j : ℕ) : ℚ := (Nat.fast_choose n j:ℚ)*((1000/433)/(n:ℚ))^j

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelNewton (g : Array ℕ) (j : ℕ) (h : ℚ) : ℚ :=
  (∑ i∈range j, if j-i=1 then 0 else peelCap g i*(1000/433)*h^(j-i-1))/(j:ℚ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelWeight (m k d : ℕ) : ℚ :=
  |(if d=0 then 0 else (Nat.fast_choose k (d-1):ℚ))-(m:ℚ)*Nat.fast_choose k d|


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelTranslated (m j : ℕ) (prev : Array ℕ) (h s : ℚ) : ℚ :=
  ∑ q∈range (m+1), peelCap prev q*s^q*(h/(m:ℚ))^(j-q)*peelWeight m (m-q) (m+1-j)

inductive PeelInterval where
  | newton (upper : ℚ)
  | translated (upper share scale : ℚ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def PeelInterval.upper : PeelInterval → ℚ
  | .newton h | .translated h _ _ => h

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def PeelInterval.valid (c : PeelInterval) (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) : Prop :=
  lo ≤ c.upper ∧ c.upper ≤ 1 ∧ match c with
    | .newton h => peelNewton curr j h ≤ peelCap curr j
    | .translated h b s =>
      0 ≤ b ∧ b < 1 ∧ 0 < s ∧ 1 ≤ ((m:ℚ)+1)*(b/(1+(m:ℚ)*b))*lo+(1-b)*s ∧
      peelTranslated m j prev h s ≤ peelCap curr j

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidablePeelInterval (c : PeelInterval) (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) :
    Decidable (c.valid m j prev curr lo) := by cases c <;> unfold PeelInterval.valid <;> infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelCover (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) : List PeelInterval → Bool
  | [] => decide (1 ≤ lo)
  | c::cs => decide (c.valid m j prev curr lo) && peelCover m j prev curr c.upper cs

inductive PeelCoefficientProof where
  | mean
  | intervals (cells : List PeelInterval)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def PeelCoefficientProof.valid (p : PeelCoefficientProof) (m j : ℕ) (prev curr : Array ℕ) : Prop :=
  match p with
  | .mean => peelMean (m+1) j ≤ peelCap curr j
  | .intervals cells => peelCover m j prev curr 0 cells=true

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidablePeelCoefficient (p : PeelCoefficientProof) (m j : ℕ) (prev curr : Array ℕ) :
    Decidable (p.valid m j prev curr) := by cases p <;> unfold PeelCoefficientProof.valid <;> infer_instance

end EHP.Certificates

end

namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem root_enumeration_eval_eq_zero (P : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (j : Fin m) : P.eval (ξ j) = 0 := by
  apply Polynomial.isRoot_of_mem_roots
  rw [← hξ]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  exact ⟨j, rfl⟩


end
end EHP

namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem root_radius_of_coefficient_sum (P : ℂ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (B : ℕ → ℝ) (hb : ∀ i < d, ‖P.coeff i‖ ≤ B i) (r : ℝ) (hr : 0 < r)
    (hdom : (∑ i∈range d, B i*r^i) < ‖P.coeff d‖*r^d)
    (z : ℂ) (hz : P.eval z=0) : ‖z‖ < r := by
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
      ‖P.coeff i*z^i‖ ≤ B i*r^i*t^d := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow,←hrt,mul_pow,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb i hi') (pow_nonneg hr.le i))
      (pow_le_pow_right₀ ht hi'.le) (pow_nonneg (zero_le_one.trans ht) i)
      (mul_nonneg ((norm_nonneg _).trans (hb i hi')) (pow_nonneg hr.le i))
  have hle := (norm_sum_le (range d) (fun i => P.coeff i*z^i)).trans (sum_le_sum hh)
  rw [←sum_mul,←he,←hrt,mul_pow,←mul_assoc] at hle
  exact hdom.not_ge ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hle)
end
end EHP

namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem descFactorial_choose_comm (n k j:ℕ) :
    (n-j).descFactorial k*n.choose j=n.descFactorial k*(n-k).choose j := by
  have h1 := Nat.descFactorial_mul_descFactorial (k := j) (m := j+k) (n := n) (by omega)
  have h2 := Nat.descFactorial_mul_descFactorial (k := k) (m := j+k) (n := n) (by omega)
  simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel_right] at h1 h2
  rw [Nat.descFactorial_eq_factorial_mul_choose n j] at h1
  rw [Nat.descFactorial_eq_factorial_mul_choose (n-k) j] at h2
  apply Nat.mul_left_cancel (Nat.factorial_pos j)
  calc
    _=(n-j).descFactorial k*(j.factorial*n.choose j) := by ring
    _=n.descFactorial (j+k) := h1
    _=(j.factorial*(n-k).choose j)*n.descFactorial k := h2.symm
    _=_ := by ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_coefficient_ratio (F:ℂ[X]) (k j:ℕ)
    (hk:k ≤ F.natDegree) (hj:j ≤ F.natDegree-k) :
    ((F.natDegree.choose j:ℂ)/((F.natDegree-k).choose j:ℂ))*
      (monicIteratedDerivative F k).coeff (F.natDegree-k-j)=F.coeff (F.natDegree-j) := by
  have hdf : (F.natDegree.descFactorial k:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  have hchoose : ((F.natDegree-k).choose j:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  have hindex : F.natDegree-k-j+k=F.natDegree-j := by omega
  have he : ((F.natDegree-j).descFactorial k:ℂ)*(F.natDegree.choose j:ℂ)=
      (F.natDegree.descFactorial k:ℂ)*((F.natDegree-k).choose j:ℂ) := by
    exact_mod_cast descFactorial_choose_comm F.natDegree k j
  rw [monicIteratedDerivative,coeff_C_mul,coeff_iterate_derivative,hindex,nsmul_eq_mul]
  field_simp
  linear_combination F.coeff (F.natDegree-j)*he


end
end EHP

-- ===== EHP.PeeledCoefficientMoments =====
section








noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))



set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def PeeledCoefficientBounds (m : ℕ) (g : Array ℕ) : Prop :=
  ∀ (ξ : Fin m → ℂ) (A : ℝ), 0 < A → (∑ i, ξ i)=0 →
    E _ ξ A →
    ∀ j, j ≤ m → ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (peelCap g j:ℝ)*A^j

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peelCap_nonneg (g : Array ℕ) (j : ℕ) : 0 ≤ (peelCap g j:ℝ) := by
  unfold peelCap
  positivity

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem enumeration_sum_eq {m k : ℕ} {V : Type*} [AddCommMonoid V]
    (ξ : Fin m → ℂ) (η : Fin k → ℂ) (f : ℂ → V)
    (h : (List.ofFn ξ : Multiset ℂ)=(List.ofFn η : Multiset ℂ)) :
    (∑ i, f (ξ i))=∑ i, f (η i) := by
  have hs := congrArg (fun r : Multiset ℂ => (r.map f).sum) h
  simpa only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,
    Function.comp_apply] using hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeled_coefficient_mean {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ) (j : ℕ) (hj : j ≤ m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (m.choose j:ℝ)*((∑ i, ‖ξ i‖)/(m:ℝ))^j := by
  let P := labeledPolynomial ξ
  have hd : P.natDegree=m := labeledPolynomial_degree ξ
  obtain ⟨η,hη⟩ := exists_root_enumeration P
  have he := enumeration_sum_eq η ξ (fun z => ‖z‖) (hη.trans (labeledPolynomial_roots ξ))
  have h := monic_coefficient_root_mean_bound P (labeledPolynomial_monic ξ) (by omega) η hη j (by omega)
  simpa only [hd,he] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeled_coefficient_newton {m : ℕ} (ξ : Fin m → ℂ) (j : ℕ) (hj : j ≤ m) :
    (j:ℝ)*‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ 
      ∑ q∈range j, ‖(labeledPolynomial ξ).coeff (m-q)‖*‖∑ i, ξ i^(j-q)‖ := by
  let P := labeledPolynomial ξ
  have hd : P.natDegree=m := labeledPolynomial_degree ξ
  obtain ⟨η,hη⟩ := exists_root_enumeration P
  have he (s : ℕ) : (∑ i, η i^s)=∑ i, ξ i^s :=
    enumeration_sum_eq η ξ (fun z => z^s) (hη.trans (labeledPolynomial_roots ξ))
  have h := monic_newton_coefficient_bound P (labeledPolynomial_monic ξ) η hη j (by omega)
  simpa only [he,hd] using h

include hRad in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_total_radius {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (hc : ∑ i, ξ i=0)
    (hU : E _ ξ A) :
    (∑ i, ‖ξ i‖) ≤ (1000/433)*A := (hRad _ ξ A hA hc hU).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_mean_bound {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (hr : (∑ i, ‖ξ i‖) ≤ (1000/433)*A) (j : ℕ) (hj : j ≤ m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (peelMean m j:ℝ)*A^j := by
  apply (labeled_coefficient_mean hm ξ j hj).trans
  have hq : (∑ i, ‖ξ i‖)/(m:ℝ) ≤ ((1000/433)/(m:ℝ))*A := by
    convert div_le_div_of_nonneg_right hr (by positivity : 0 ≤ (m:ℝ)) using 1 <;> first | rfl | ring
  unfold peelMean
  push_cast [←Nat.choose_eq_fast_choose]
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq j) (by positivity)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_power_bound {m : ℕ} (ξ : Fin m → ℂ) (A h : ℝ) (hA : 0 < A) (hh : 0 ≤ h)
    (hmax : ∀ i, ‖ξ i‖ ≤ h*A) (hr : (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
    (s : ℕ) (hs : 1 ≤ s) : ‖∑ i, ξ i^s‖ ≤ (1000/433)*h^(s-1)*A^s := by
  have hp (i) : ‖ξ i‖^s=‖ξ i‖*‖ξ i‖^(s-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel hs,pow_succ']
  calc
    _ ≤ ∑ i, ‖ξ i‖^s := by simpa only [norm_pow] using norm_sum_le univ (fun i => ξ i^s)
    _ ≤ ∑ i, ‖ξ i‖*(h*A)^(s-1) := sum_le_sum (fun i _ => by
      rw [hp]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax i) _) (norm_nonneg _))
    _ ≤ ((1000/433)*A)*(h*A)^(s-1) := by rw [←sum_mul]; gcongr
    _ = _ := by
      have ha : A^s=A^(s-1)*A := by conv_lhs => rw [←Nat.sub_add_cancel hs,pow_succ]
      rw [mul_pow,ha]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_newton_bound {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (g : Array ℕ) (h : ℚ) (hh : 0 ≤ h) (hc : ∑ i, ξ i=0)
    (hmax : ∀ i, ‖ξ i‖ ≤ (h:ℝ)*A) (hr : (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
    (j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m)
    (hprev : ∀ q, q < j → ‖(labeledPolynomial ξ).coeff (m-q)‖ ≤ (peelCap g q:ℝ)*A^q) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (peelNewton g j h:ℝ)*A^j := by
  let B (q : ℕ) := if j-q=1 then (0:ℚ) else peelCap g q*(1000/433)*h^(j-q-1)
  have hb (q : ℕ) (hq : q < j) :
      ‖(labeledPolynomial ξ).coeff (m-q)‖*‖∑ i, ξ i^(j-q)‖ ≤ (B q:ℝ)*A^j := by
    by_cases he : j-q=1
    · simp [B,he,hc]
    have hP := peeled_power_bound ξ A h hA (Rat.cast_nonneg.mpr hh) hmax hr (j-q) (by omega)
    have he' := mul_le_mul (hprev q hq) hP (norm_nonneg _) (mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le)
    dsimp only [B]
    rw [if_neg he]
    push_cast
    apply he'.trans_eq
    have hpow : A^q*A^(j-q)=A^j := by rw [←pow_add,Nat.add_sub_of_le hq.le]
    linear_combination ((peelCap g q:ℝ)*(1000/433)*(h:ℝ)^(j-q-1))*hpow
  have ht := (labeled_coefficient_newton ξ j hjm).trans (sum_le_sum (fun q hq => hb q (mem_range.mp hq)))
  rw [←sum_mul] at ht
  have hj' : 0 < (j:ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hj').mp
  apply ht.trans_eq
  change _=(j:ℝ)*((((∑ q∈range j,B q)/(j:ℚ):ℚ):ℝ)*A^j)
  push_cast
  field_simp [hj'.ne']

end EHP

end

-- ===== EHP.PeeledTranslationBound =====
section




noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peelWeight_cast (m k d : ℕ) :
    (peelWeight m k d:ℝ)=‖(peelBinomial m k d:ℂ)‖ := by
  rw [Complex.norm_intCast]
  by_cases hd : d=0 <;> simp [peelWeight,peelBinomial,hd,←Nat.choose_eq_fast_choose,
    Rat.cast_abs]


include hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_translation_bound {m : ℕ} (hm : 0 < m) (ξ : Fin (m+1) → ℂ)
    (hc : ∑ j, ξ j=0) (i : Fin (m+1)) (A : ℝ) (hA : 0 < A)
    (hU : E _ ξ A)
    (prev : Array ℕ) (hprev : PeeledCoefficientBounds E m prev)
    (lo hi b s : ℚ) (hx₀ : (lo:ℝ)*A ≤ ‖ξ i‖) (hx₁ : ‖ξ i‖ ≤ (hi:ℝ)*A)
    (hhi : 0 ≤ hi) (hb : 0 ≤ b) (hb₁ : b < 1) (hs : 0 < s)
    (hnum : 1 ≤ ((m:ℚ)+1)*(b/(1+(m:ℚ)*b))*lo+(1-b)*s)
    (j : ℕ) (hj : j ≤ m+1) :
    ‖(labeledPolynomial ξ).coeff (m+1-j)‖ ≤ (peelTranslated m j prev hi s:ℝ)*A^j := by
  let a := ξ i/(m:ℂ)
  let η (k : Fin m) := ξ (i.succAbove k)+a
  let J := labeledPolynomial η
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha : (m:ℂ)*a=ξ i := by dsimp [a]; field_simp
  have hη : ∑ k, η k=0 := by
    rw [Fin.sum_univ_succAbove ξ i] at hc
    simp only [η,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ha]
    rwa [add_comm]
  have hnum' := (Rat.cast_le (K:=ℝ)).mpr hnum
  push_cast at hnum'
  have hE := hPeel _ hm ξ hc i A lo b s hA hx₀ (Rat.cast_nonneg.mpr hb)
    (by exact_mod_cast hb₁ : (b:ℝ) < 1) (Rat.cast_nonneg.mpr hs.le) hnum' hU
  have hJ := hprev η ((s:ℝ)*A) (mul_pos (Rat.cast_pos.mpr hs) hA) hη hE
  have hav : ‖a‖ ≤ ((hi:ℝ)/(m:ℝ))*A := by
    simp only [a,norm_div,Complex.norm_natCast]
    convert div_le_div_of_nonneg_right hx₁ hm'.le using 1 <;> first | rfl | ring
  change ‖(labeledPolynomial ξ).coeff (m+1-j)‖ ≤ _
  rw [show labeledPolynomial ξ=(X-C ((m:ℂ)*a))*J.comp (X+C a) from labeledPolynomial_remove hm ξ i,
    coeff_peeled_polynomial J m (labeledPolynomial_degree η)]
  apply (norm_sum_le _ _).trans
  unfold peelTranslated
  push_cast only [Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast]
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  have hqm : q ≤ m := Nat.le_of_lt_succ (mem_range.mp hq)
  rw [peelWeight_cast,norm_mul,norm_mul,norm_pow]
  by_cases hqj : q ≤ j
  · have hex : m-q+1-(m+1-j)=j-q := by omega
    rw [hex]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hJ q hqm)
      (norm_nonneg (peelBinomial m (m-q) (m+1-j):ℂ)))
      (pow_le_pow_left₀ (norm_nonneg _) hav (j-q)) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg (peelCap_nonneg prev q)
        (pow_nonneg (mul_nonneg (Rat.cast_nonneg.mpr hs.le) hA.le) _)) (norm_nonneg _))
    apply hh.trans_eq
    rw [mul_pow,mul_pow]
    have hp : A^q*A^(j-q)=A^j := by rw [←pow_add,Nat.add_sub_of_le hqj]
    linear_combination ((peelCap prev q:ℝ)*(s:ℝ)^q*((hi:ℝ)/(m:ℝ))^(j-q)*
      ‖(peelBinomial m (m-q) (m+1-j):ℂ)‖)*hp
  · rw [peelBinomial_zero (by omega : (m-q)+1 < m+1-j)]
    simp

end EHP

end

-- ===== EHP.PeeledCoefficientInduction =====
section




noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem labeled_centered_coeff {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hc : ∑ k, ξ k=0) : (labeledPolynomial ξ).coeff (m-1)=0 := by
  have h := Polynomial.prod_X_sub_C_coeff_card_pred (univ : Finset (Fin m)) ξ (by simpa using hm)
  simpa only [labeledPolynomial,card_univ,Fintype.card_fin,hc,neg_zero] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem labeled_leading_coeff {m : ℕ} (ξ : Fin m → ℂ) :
    (labeledPolynomial ξ).coeff m=1 := by
  simpa only [←coeff_natDegree,labeledPolynomial_degree] using (labeledPolynomial_monic ξ).leadingCoeff

include hRad in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem normalized_maximum_radius {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hc : ∑ k, ξ k=0) (i : Fin m) (A : ℝ) (hA : 0 < A)
    (hU : E _ ξ A) :
    ‖ξ i‖ ≤ A := (hRad _ ξ A hA hc hU).1 i

include hRad in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem certify_peeled_quadratic (g : Array ℕ) (h₀ : 1 ≤ peelCap g 0) (h₂ : 1 ≤ peelCap g 2) :
    PeeledCoefficientBounds E 2 g := by
  intro ξ A hA hc hU j hj
  have hr (i : Fin 2) := normalized_maximum_radius E hRad (by decide : 2 ≤ 2) ξ hc i A hA hU
  interval_cases j
  · simpa only [Nat.sub_zero,labeled_leading_coeff,norm_one,pow_zero,mul_one] using
      (show (1:ℝ) ≤ (peelCap g 0:ℝ) by exact_mod_cast h₀)
  · rw [labeled_centered_coeff (by decide : 0 < 2) ξ hc,norm_zero]
    exact mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le
  · have hm := labeled_coefficient_mean (by decide : 0 < 2) ξ 2 le_rfl
    have hs : (∑ i, ‖ξ i‖)/(2:ℝ) ≤ A := by
      rw [Fin.sum_univ_two]
      linarith only [hr 0,hr 1]
    norm_num only [Nat.choose_self,Nat.cast_one,one_mul,Nat.cast_ofNat] at hm
    apply (hm.trans (pow_le_pow_left₀ (by positivity) hs 2)).trans
    exact le_mul_of_one_le_left (pow_pos hA _).le (by exact_mod_cast h₂)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem interval_from_cover (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ)
    (cs : List PeelInterval) (hc : peelCover m j prev curr lo cs=true)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hlo : (lo:ℝ) < r ∨ lo=0) :
    ∃ l : ℚ, ∃ c : PeelInterval, c.valid m j prev curr l ∧ (l:ℝ) ≤ r ∧ r ≤ (c.upper:ℝ) := by
  induction cs generalizing lo with
  | nil =>
    simp only [peelCover,decide_eq_true_eq] at hc
    rcases hlo with hl|hl
    · have ha : (1:ℝ) ≤ (lo:ℝ) := by exact_mod_cast hc
      linarith
    · subst lo; norm_num at hc
  | cons c cs ih =>
    simp only [peelCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases ht : r ≤ (c.upper:ℝ)
    · refine ⟨lo,c,hc.1,?_,ht⟩
      rcases hlo with hh|rfl
      · exact hh.le
      · simpa using hr₀
    · exact ih c.upper hc.2 (Or.inl (lt_of_not_ge ht))


include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem certify_peeled_row (m : ℕ) (hm : 2 ≤ m) (prev curr : Array ℕ)
    (hprev : PeeledCoefficientBounds E m prev) (h₀ : 1 ≤ peelCap curr 0)
    (proofs : ℕ → PeelCoefficientProof)
    (hcert : ∀ j, 2 ≤ j → j ≤ m+1 → (proofs j).valid m j prev curr) :
    PeeledCoefficientBounds E (m+1) curr := by
  intro ξ A hA hc hU
  have hr := peeled_total_radius E hRad ξ A hA hc hU
  obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset (Fin (m+1))) (fun i => ‖ξ i‖)
    (by exact univ_nonempty)
  let r := ‖ξ i‖/A
  have hr₀ : 0 ≤ r := div_nonneg (norm_nonneg _) hA.le
  have hr₁ : r ≤ 1 := (div_le_one hA).mpr (normalized_maximum_radius E hRad (by omega) ξ hc i A hA hU)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hz : j=0
    · subst j
      simpa only [Nat.sub_zero,labeled_leading_coeff,norm_one,pow_zero,mul_one] using
        (show (1:ℝ) ≤ (peelCap curr 0:ℝ) by exact_mod_cast h₀)
    by_cases ho : j=1
    · subst j
      rw [labeled_centered_coeff (by omega) ξ hc,norm_zero]
      exact mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le
    have hj₂ : 2 ≤ j := by omega
    have hproof := hcert j hj₂ hj
    cases he : proofs j with
    | mean =>
      rw [he] at hproof
      exact (peeled_mean_bound (by omega) ξ A hA hr j hj).trans
        (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr hproof) (pow_pos hA _).le)
    | intervals cs =>
      rw [he] at hproof
      obtain ⟨lo,c,hval,hl,hu⟩ := interval_from_cover m j prev curr 0 cs hproof r hr₀ hr₁ (Or.inr rfl)
      have hx₀ : (lo:ℝ)*A ≤ ‖ξ i‖ := (le_div_iff₀ hA).mp hl
      have hx₁ : ‖ξ i‖ ≤ (c.upper:ℝ)*A := (div_le_iff₀ hA).mp hu
      have hhi : 0 ≤ c.upper := Rat.cast_nonneg.mp (hr₀.trans hu)
      cases c with
      | newton h =>
        have hn := peeled_newton_bound ξ A hA curr h hhi hc
          (fun k => (hmax k (mem_univ _)).trans hx₁) hr j hj₂ hj
          (fun q hq => ih q hq (by omega))
        exact hn.trans (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K:=ℝ)).mpr hval.2.2) (pow_pos hA _).le)
      | translated h b s =>
        obtain ⟨_,_,hb,hb₁,hs,hnum,hcap⟩ := hval
        have ht := peeled_translation_bound E hPeel (by omega) ξ hc i A hA hU prev hprev
          lo h b s hx₀ hx₁ hhi hb hb₁ hs hnum j hj
        exact ht.trans (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K:=ℝ)).mpr hcap) (pow_pos hA _).le)

end EHP

end

-- ===== EHP.Certificates.MarkedMean =====
section




namespace EHP.Certificates


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def markedMeanCap (k : ℕ) (lo hi : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 =>
    let u := (1000/433-lo)/(k:ℚ)
    (Nat.fast_choose k (j+1):ℚ)*u^(j+1) + hi*(Nat.fast_choose k j:ℚ)*u^j

end EHP.Certificates

end

-- ===== EHP.MarkedRootCoefficientMean =====
section





noncomputable section
open Polynomial Finset
open EHP.Certificates

namespace EHP


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem marked_root_coefficient_mean {k : ℕ} (hk : 0 < k) (ξ : Fin (k+1) → ℂ)
    (i : Fin (k+1)) (A : ℝ) (hA : 0 < A)
    (hr : (∑ j, ‖ξ j‖) ≤ (1000/433)*A) (lo hi : ℚ)
    (hl : (lo:ℝ)*A ≤ ‖ξ i‖) (hh : ‖ξ i‖ ≤ (hi:ℝ)*A)
    (j : ℕ) (hj : j ≤ k+1) :
    ‖(labeledPolynomial ξ).coeff (k+1-j)‖ ≤ (markedMeanCap k lo hi j:ℝ)*A^j := by
  let η : Fin k → ℂ := fun t => ξ (i.succAbove t)
  let J := labeledPolynomial η
  have hfac : labeledPolynomial ξ = (X-C (ξ i))*J :=
    Fin.prod_univ_succAbove (fun t => X-C (ξ t)) i
  have hsum : (∑ t, ‖η t‖) ≤ (1000/433-(lo:ℝ))*A := by
    rw [Fin.sum_univ_succAbove (fun t => ‖ξ t‖) i] at hr
    dsimp only [η]
    linarith only [hr,hl]
  let u := (1000/433-(lo:ℝ))/(k:ℝ)
  have hmean : (∑ t, ‖η t‖)/(k:ℝ) ≤ u*A := by
    convert div_le_div_of_nonneg_right hsum (Nat.cast_nonneg k : (0:ℝ) ≤ k) using 1 <;> first | rfl | ring
  have hJ (s : ℕ) (hs : s ≤ k) :
      ‖J.coeff (k-s)‖ ≤ (k.choose s:ℝ)*(u*A)^s :=
    (labeled_coefficient_mean hk η s hs).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmean _) (by positivity))
  cases j with
  | zero =>
    have hlead : (labeledPolynomial ξ).coeff (k+1) = 1 := by
      simpa only [labeledPolynomial_degree] using (labeledPolynomial_monic ξ).coeff_natDegree
    simp [hlead, markedMeanCap]
  | succ j =>
    have hjk : j ≤ k := by omega
    have hprod := mul_le_mul hh (hJ j hjk) (norm_nonneg _)
      ((norm_nonneg (ξ i)).trans hh)
    rw [hfac, sub_mul, coeff_sub, coeff_C_mul, Nat.add_sub_add_right]
    simp only [markedMeanCap, ←Nat.choose_eq_fast_choose, Rat.cast_add,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
    change _ ≤ ((k.choose (j+1):ℝ)*u^(j+1)+(hi:ℝ)*k.choose j*u^j)*A^(j+1)
    by_cases hstep : j < k
    · have hd : k-j=(k-(j+1))+1 := by omega
      have hX : (X*J).coeff (k-j) = J.coeff (k-(j+1)) := by
        rw [hd,coeff_X_mul]
      rw [hX]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      apply (add_le_add (hJ (j+1) (by omega)) hprod).trans_eq
      rw [mul_pow,mul_pow,pow_succ A]
      ring
    · have heq : j=k := by omega
      subst j
      rw [Nat.sub_self,coeff_X_mul_zero,zero_sub,norm_neg,norm_mul]
      rw [Nat.sub_self] at hprod
      apply hprod.trans_eq
      rw [Nat.choose_eq_zero_of_lt (by omega : k < k+1),Nat.cast_zero,zero_mul,zero_add,mul_pow,pow_succ A]
      ring

end EHP

end

-- ===== EHP.Certificates.Generated.PeeledRoots.Degree002 =====
section





namespace EHP.Certificates.PeeledRoots




set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps2 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 100000000000000000000000000000000000000000000000000]

end EHP.Certificates.PeeledRoots

end

-- ===== EHP.Certificates.Generated.PeeledRoots.Degree003 =====
section





namespace EHP.Certificates.PeeledRoots




set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps3 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 104151916503906250000000000000000000000000000000000, 45621813707804698721893346656983290717381254387909]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover3 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (115/128), .translated (29/32) (1/2) (167/256), .translated (117/128) (1/2) (41/64), .translated (59/64) (1/2) (161/256), .translated (15/16) (1/2) (79/128), .translated (61/64) (1/2) (19/32), .translated (125/128) (3/4) (91/160), .translated (1) (3/4) (31/64)]
  | 3 => .mean
  | _ => .mean

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert3_2 : (cover3 2).valid 2 2 caps2 caps3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert3_3 : (cover3 3).valid 2 3 caps2 caps3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked3 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 3) :
    (cover3 j).valid 2 j caps2 caps3 := by
  interval_cases j
  · exact cert3_2
  · exact cert3_3

end EHP.Certificates.PeeledRoots

end

-- ===== EHP.Certificates.Generated.PeeledRoots.Degree004 =====
section





namespace EHP.Certificates.PeeledRoots




set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps4 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 94088894128799438476562500000000000000000000000000, 55807261051587915851271372362711073250297864023317, 11112414929549715515761406247641354371475298322690]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover4 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (13/16), .translated (105/128) (1/3) (11/16), .translated (53/64) (1/3) (87/128), .translated (107/128) (1/3) (43/64), .translated (109/128) (1/2) (53/80), .translated (7/8) (1/2) (51/80), .translated (117/128) (1/2) (3/5), .translated (125/128) (1/2) (43/80), .translated (1) (3/4) (41/104)]
  | 3 => .intervals [.newton (27/32), .translated (109/128) (1/2) (13/20), .translated (111/128) (1/2) (51/80), .translated (115/128) (1/2) (49/80), .translated (123/128) (1/2) (9/16), .translated (1) (2/3) (7/16)]
  | 4 => .mean
  | _ => .mean

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert4_2 : (cover4 2).valid 3 2 caps3 caps4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert4_3 : (cover4 3).valid 3 3 caps3 caps4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert4_4 : (cover4 4).valid 3 4 caps3 caps4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked4 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 4) :
    (cover4 j).valid 3 j caps3 caps4 := by
  interval_cases j
  · exact cert4_2
  · exact cert4_3
  · exact cert4_4

end EHP.Certificates.PeeledRoots

end

-- ===== EHP.Certificates.Generated.PeeledRoots.Degree005 =====
section





namespace EHP.Certificates.PeeledRoots




set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps5 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 83736082063114736229181289672851562500000000000000, 49847726917340261739799846035411855273287143956890, 22758225775717817376279359995169493752781410964870, 2102376515077858418132042493780091801642624569503]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover5 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (23/32), .translated (93/128) (1/4) (47/64), .translated (47/64) (1/4) (559/768), .translated (95/128) (1/4) (277/384), .translated (3/4) (1/4) (183/256), .translated (97/128) (1/4) (17/24), .translated (99/128) (1/4) (539/768), .translated (101/128) (1/4) (529/768), .translated (103/128) (1/4) (173/256), .translated (53/64) (1/2) (253/384), .translated (111/128) (1/2) (119/192), .translated (119/128) (1/2) (71/128), .translated (1) (1/2) (173/384)]
  | 3 => .intervals [.newton (103/128), .translated (13/16) (1/2) (253/384), .translated (107/128) (1/2) (31/48), .translated (113/128) (1/2) (233/384), .translated (31/32) (1/2) (203/384), .translated (1) (3/4) (47/128)]
  | 4 => .mean
  | 5 => .mean
  | _ => .mean

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert5_2 : (cover5 2).valid 4 2 caps4 caps5 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert5_3 : (cover5 3).valid 4 3 caps4 caps5 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert5_4 : (cover5 4).valid 4 4 caps4 caps5 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert5_5 : (cover5 5).valid 4 5 caps4 caps5 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked5 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 5) :
    (cover5 j).valid 4 j caps4 caps5 := by
  interval_cases j
  · exact cert5_2
  · exact cert5_3
  · exact cert5_4
  · exact cert5_5

end EHP.Certificates.PeeledRoots

end

-- ===== EHP.Certificates.Generated.PeeledRoots.Degree006 =====
section





namespace EHP.Certificates.PeeledRoots




set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps6 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 74090472148133116723239467835720674491222993827161, 40638419276847575057736720554272517321016166281756, 31228988387079123992321769946018896179682612356782, 5069387816063508917177957402054619506275618657174, 325210919685880736282907197976303535172929090145]

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover6 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (41/64), .translated (83/128) (1/4) (55/72), .translated (21/32) (1/4) (109/144), .translated (85/128) (1/4) (3/4), .translated (87/128) (1/4) (107/144), .translated (89/128) (1/4) (35/48), .translated (23/32) (1/4) (103/144), .translated (95/128) (1/4) (25/36), .translated (99/128) (1/4) (97/144), .translated (13/16) (2/5) (61/96), .translated (111/128) (2/5) (7/12), .translated (119/128) (2/5) (49/96), .translated (1) (1/2) (13/32)]
  | 3 => .intervals [.newton (93/128), .translated (47/64) (1/4) (11/16), .translated (95/128) (1/4) (49/72), .translated (3/4) (1/4) (97/144), .translated (49/64) (2/5) (2/3), .translated (101/128) (2/5) (31/48), .translated (53/64) (2/5) (59/96), .translated (113/128) (2/5) (9/16), .translated (121/128) (1/2) (109/224), .translated (1) (3/5) (191/512)]
  | 4 => .intervals [.newton (67/128), .translated (17/32) (1/5) (439/512), .translated (69/128) (1/5) (109/128), .translated (71/128) (1/5) (433/512), .translated (37/64) (1/5) (427/512), .translated (39/64) (1/5) (209/256), .translated (21/32) (1/4) (19/24), .translated (95/128) (1/4) (3/4), .translated (7/8) (1/4) (97/144), .translated (1) (2/5) (1/2)]
  | 5 => .mean
  | 6 => .mean
  | _ => .mean

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_2 : (cover6 2).valid 5 2 caps5 caps6 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_3 : (cover6 3).valid 5 3 caps5 caps6 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_4 : (cover6 4).valid 5 4 caps5 caps6 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_5 : (cover6 5).valid 5 5 caps5 caps6 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_6 : (cover6 6).valid 5 6 caps5 caps6 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked6 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 6) :
    (cover6 j).valid 5 j caps5 caps6 := by
  interval_cases j
  · exact cert6_2
  · exact cert6_3
  · exact cert6_4
  · exact cert6_5
  · exact cert6_6

end EHP.Certificates.PeeledRoots

end

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps7 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 66758083140877598152424942263279445727482678983834, 33898976762156075851216985026928611066394216310006, 29133093418824321026833574236355199505037628874228, 8208987850418543386084089287458709138025658200371, 902781023910540348189166313368383277029105707728, 42549890366712558240522520307695870152665584566]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps8 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 60764818713481381053191099380475823893837750650684, 33574136249354476240717284357847895830460923357394, 25000041220995293863100602809967543387871804149070, 11227901920734412328280866589706911172102639760224, 1620655589020556052003589288352614199206501120125, 133673341225713960079477836386721725437685674706, 4823662717440601908179771809567036859038888378]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps9 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 58068442544233535679162991473283955064484828353425, 33440921098100251151224968103506196034479745845224, 21662393221591783977833517467148876406742068874520, 11747964616750519698130855069465407050105923850506, 2398263243115630779501932916763522366378143742960, 263748294634953346475523250496373294443873720770, 16919957315560260872178807447804291406458411649, 482421159169739140426504931081010789110096418]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps10 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 57026903793506587058717635862995055794077415110345, 33383654992370203150100466285725948449717528105715, 19239777048013355564774229613198808839439300872273, 11015917678748892598773079365521508232231848691650, 3186338540461534842723216828044307724775917722255, 420499972347282724212895655301129359917640082119, 36417434094741575422594889315917669738825642216, 1868998413894871717864762089603164985313094289, 43163935655770709419509517080904503125013725]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps11 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 56248744976305252016609182254950981666000656119124, 33357923477568363136962108849694758274355278652402, 17404461619003541078735386951958367649540493465169, 10000122761637140480000026230766183881269756945886, 3946612078573503113620393498835031449858266773733, 593403179945938531347347981950846400318194070257, 62293006502827895375535165016884988486058583903, 4359507768411218096125352720056336236689662251, 183057223111955410292897447829365367906347355, 3493925202068127618057707095019666136818800]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps12 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 55624642596782717576531393590498516877351187550115, 33342716576441604704016484057160021650373055323126, 15948987232355007995530613332293905656326546209184, 9050217186413516400862976533274336466153883680176, 3957328187704085326613971594009477299294604482885, 774535244632943439472859233055572795951693127510, 93164843705848662369233452782858544547692110219, 7968937105966013375180348369075232618911308718, 460100294801732873855678312302265162754694499, 16099807362367306104544695650579647377517479, 258208355182950123565317802966699502462110]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps13 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 55113514602080285569554779481513720583410103720857, 33333709060588122309981663768298538034756190780175, 14706193838345847361515028589982017800956784443213, 8257385961823884940241463944655348979261705225584, 3686517518693970996869798035887280424203799351360, 958293501114320033451054766888936968314685935016, 127681670960337542207903903920181688796591659489, 12601574283999283690403259304019037207772414628, 895475166743598059364239424694904047452294520, 43386125425649545019989313039369371959445139, 1284601333145305413039299847201082843591081, 17554714365788504762962404132460784721854]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps14 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54687392233035332056783622751968510818899768129600, 33328376069970167372857575536908828465628030017983, 13656440993135509524652829287441548699360168510884, 7548247819300415959910094209941290832360543824050, 3330694883784037147044125411033402303523458299244, 1137811335854266456246297129639758424772482251253, 164675077288897296163973740726053048277763566133, 18110093180347222716812244663593208872513314213, 1493739127379348623953500879544144578729240698, 89603738782840864038481202096166556415778813, 3695304304802081162919878014523530040241621, 93782308575541993323347918039832754872513, 1105037335338902687978365438561445478538]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps15 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54326805647381926471403329234043610841959588701996, 33325280274376641501536793051229336205075378445384, 12768571621798636037063181464547418008234188045862, 6937178317147449886810180032512409766640942391910, 2993787242354185362572093134411126847258021146867, 1143180462256463112293630625547085609545049482877, 203196071839704251344361180929296456911892868502, 24332777399331618499880733324866567417385169439, 2247831630423244203222238644329475050104865538, 157312032362183791953407421396142140814953149, 8073494090951182548288807872524615900177221, 286853582908196217739875923699577754491996, 6309327678614235516108565351359897822325, 64760869167197695828674009251833695893]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps16 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54017792254963197254932646415103353836444236106443, 33323573791931469996769784532210543948120005677803, 12012534883363515357393743784155944828631788784448, 6418343122221161674091864361778805153595220342032, 2700029022021154385914470007378349962334769590050, 1065964176695761001276279533145446823758214147714, 242502106146330259993256496832530329593087864894, 31113947414207115729183538213052390248022564139, 3143730252590210884877089600048596012357938063, 247511829670654856567060382115940269711154057, 14885959732886767258892680795079163642173912, 661128074830643420629449315823377315783173, 20448946557364836913233544493052333670298, 393551704337275537206188308180375936688, 3550372621402962048987697641638784071]

end
end EHP.Certificates.PeeledRoots

namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps17 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 53750080928153775296452194998940489841537388825398, 33322741257448684276593578014668246277789122563949, 11363236515664537246147849692508977582630005601742, 5979614243170841252203822987475496435709784971793, 2426467026075059411709976145252485770045375709621, 968652705904498501294947853801882688926479524313, 281414627753825579576875948894187974360102340576, 38313656322983185512206942978373635927541489654, 4163962105472972206190131012457398280401194366, 359977457834419797746488459907890330646878025, 24451668104498016420764057866315061176937782, 1277610070982099862098798128719711012139749, 49589926484448924334768107156236963616735, 1347369283642138957608153977889878103974, 22880201121487212294663666245922396821, 182841215000257416229122212023001965]

end
end EHP.Certificates.PeeledRoots

-- ===== EHP.Certificates.Generated.PeeledRoots.Rows =====
section




namespace EHP.Certificates.PeeledRoots


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peeledRow : ℕ → Array ℕ
  | 2 => caps2
  | 3 => caps3
  | 4 => caps4
  | 5 => caps5
  | 6 => caps6
  | 7 => caps7
  | 8 => caps8
  | 9 => caps9
  | 10 => caps10
  | 11 => caps11
  | 12 => caps12
  | 13 => caps13
  | 14 => caps14
  | 15 => caps15
  | 16 => caps16
  | 17 => caps17
  | _ => #[]

end EHP.Certificates.PeeledRoots

end

-- ===== EHP.Certificates.DerivativeDescentData =====
section






open Finset
namespace EHP.Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingPiLower : ℚ := 31415926/10000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingPiUpper : ℚ := 31415927/10000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingAngleUpper (k : ℕ) : ℚ := samplingPiUpper/(2*(k:ℚ))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingSinLower (k : ℕ) : ℚ :=
  samplingPiLower/(2*(k:ℚ))-(samplingAngleUpper k)^3/6
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingCosLower (k : ℕ) : ℚ := 1-(samplingAngleUpper k)^2/2

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingUpper (n k : ℕ) : ℚ :=
  2*samplingPiUpper*((n-k:ℕ):ℚ)*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
    4*(2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))/
      (2*(n:ℚ)-1)*(95/117:ℚ)^n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentEntry (bounds : Array ℕ) (j : ℕ) : ℚ := (bounds[j]?.getD 0:ℚ)/100000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentChooseRatio (n m j : ℕ) : ℚ :=
  (Nat.fast_choose n j:ℚ)/(Nat.fast_choose m j:ℚ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentPowerBound (m h : ℕ) : ℚ :=
  if h=1 then 0 else 1+(1000/433-1)*((1000/433+1)/((m:ℚ)-1))^(h-1)


structure DerivativeDescentStep where
  k : ℕ
  radius : ℚ
  energyScale : ℚ
  sample : ℚ
  unitCoefficients : Array ℕ
  after : Array ℕ

namespace DerivativeDescentStep

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def unit (s : DerivativeDescentStep) (j : ℕ) : ℚ :=
  (s.unitCoefficients[j]?.getD 0:ℚ) / 10^50

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def rootTerm (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (j : ℕ)
    (line : ℚ := 49/60) : ℚ :=
  let fresh := s.unit j*((line/s.radius+s.sample)/(913/500))^j
  if 2 ≤ j ∧ j < old.size then
    min (descentEntry old j / descentChooseRatio n (n-s.k) j / s.radius^j) fresh
  else fresh

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def nextCap (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (j : ℕ) : ℚ :=
  let fresh := descentChooseRatio n (n-s.k) j*s.unit j*s.energyScale^j
  if 2 ≤ j ∧ j < old.size then min (descentEntry old j) fresh else fresh

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def valid (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ := 49/60) : Prop :=
  let m := n-s.k
  2 ≤ s.k ∧ s.k+5 ≤ n ∧ 0 < s.radius ∧ 0 ≤ s.sample ∧
  0 < samplingSinLower s.k ∧ 0 ≤ samplingCosLower s.k ∧ samplingUpper n s.k ≤ s.sample ∧
  ((1 ≤ s.unit 0 ∧ (∀ i : Fin (m-1), let j := (i:ℕ)+2
    min ((Nat.fast_choose m j:ℚ)*((1000/433)/(m:ℚ))^j)
      ((∑ l∈range j, s.unit l*descentPowerBound m (j-l))/(j:ℚ)) ≤ s.unit j)) ∨
    (2 ≤ m ∧ m ≤ 17 ∧ s.unitCoefficients=PeeledRoots.peeledRow m)) ∧
  (line+s.sample*s.radius ≤ (913/500:ℚ)*s.radius ∨
    (∑ i∈range m, s.rootTerm n old (m-i) line) < 1) ∧
  (line+s.sample*s.radius)/(913/500) ≤ s.energyScale ∧
  s.after.size=m+1 ∧ (∀ i : Fin (m-1), let j := (i:ℕ)+2
    s.nextCap n old j ≤ descentEntry s.after j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ) :
    Decidable (s.valid n old line) := by
  unfold valid
  infer_instance

end DerivativeDescentStep
end EHP.Certificates

end

-- ===== EHP.Certificates.RadialSamplingData =====
section




namespace EHP.Certificates

structure SamplingTrigBounds where
  sinLow : ℚ
  sinHigh : ℚ
  cosLow : ℚ

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingTrigBounds : ℕ → SamplingTrigBounds
  | 2 => ⟨7071066/10000000, 7071069/10000000, 7071066/10000000⟩
  | 3 => ⟨4999998/10000000, 5000001/10000000, 8660253/10000000⟩
  | 4 => ⟨3826833/10000000, 3826836/10000000, 9238794/10000000⟩
  | 5 => ⟨3090168/10000000, 3090171/10000000, 9510564/10000000⟩
  | _ => ⟨0,0,0⟩


structure RadialSamplingRow where
  cutoff : ℚ
  radius : ℚ
  resolvent : ℚ
  rate : ℚ

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentRadialRow : ℕ → RadialSamplingRow
  | 2 => ⟨133/100, 2827/5000, 147/100, 463/1000⟩
  | 3 => ⟨138/100, 1313/2500, 1381/1000, 381/1000⟩
  | 4 => ⟨142/100, 62/125, 1327/1000, 359/1000⟩
  | 5 => ⟨145/100, 4757/10000, 1293/1000, 389/1000⟩
  | _ => ⟨0,0,0,0⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentRadialRowAt (n k : ℕ) : RadialSamplingRow :=
  if n=9 then match k with
    | 2 => ⟨27/20,13719/25000,14309/10000,8373/20000⟩
    | 3 => ⟨139/100,51763/100000,136601/100000,43573/100000⟩
    | 4 => ⟨36/25,48231/100000,26063/20000,4613/12500⟩
    | _ => ⟨0,0,0,0⟩
  else if n=8 then match k with
    | 2 => ⟨137/100,10657/20000,139651/100000,10151/25000⟩
    | 3 => ⟨71/50,49599/100000,33157/25000,38707/100000⟩
    | _ => ⟨0,0,0,0⟩
  else descentRadialRow k

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def radialContourFraction : ℚ := 9999/10000
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def radialProductFactor : ℚ := 14143/10000

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def RadialSamplingRow.errorUpper (r : RadialSamplingRow) (n k : ℕ) : ℚ :=
  let t := samplingTrigBounds k
  samplingPiUpper*((n-k:ℕ):ℚ)*r.cutoff*
    (1/((k:ℚ)*t.sinLow)-2/samplingPiUpper+
      (2/samplingPiLower-t.cosLow/((k:ℚ)*t.sinHigh))*r.rate/(2*(n:ℚ)-1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def RadialSamplingRow.valid (r : RadialSamplingRow) (n k : ℕ) (sample : ℚ) : Prop :=
  2 ≤ k ∧ k ≤ 5 ∧ 1 < r.cutoff ∧ r.cutoff ≤ 2 ∧ 1 < radialContourFraction*r.cutoff ∧
  0 ≤ r.radius ∧ r.radius < 1 ∧ 1/(radialContourFraction*r.cutoff^2) ≤ r.radius ∧
  1/(1-r.radius^2) ≤ r.resolvent ∧ r.resolvent ≤ 2 ∧ 0 ≤ r.rate ∧ r.rate ≤ 1 ∧
  (2*r.resolvent)^k*radialProductFactor^(n-k)/(radialContourFraction*r.cutoff)^(2*n) ≤ r.rate ∧
  r.errorUpper n k ≤ sample

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidableRadialSamplingRow (r : RadialSamplingRow) (n k : ℕ) (sample : ℚ) :
    Decidable (r.valid n k sample) := by
  unfold RadialSamplingRow.valid
  infer_instance

end EHP.Certificates

end

-- ===== EHP.Certificates.ConditionalDescentData =====
section







open Finset

namespace EHP.Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingFactorLower (k : ℕ) : ℚ :=
  1/(1-(samplingPiLower/(2*(k:ℚ)))^2/6+(samplingAngleUpper k)^4/120)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentContourRate (n k : ℕ) : ℚ :=
  (2:ℚ)^k*(17/12:ℚ)^(n-k)/((999/1000:ℚ)^2*(42/25:ℚ)^2-999/1000)^n

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def rationalContourSamplingUpper (n k : ℕ) (T ρ : ℚ) : ℚ :=
  samplingPiUpper*((n-k:ℕ):ℚ)*T*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
      (2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))*
        ρ/(2*(n:ℚ)-1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def contourSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (42/25) (descentContourRate n k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentDiskRate (n k : ℕ) : ℚ :=
  (2*(5/4:ℚ))^k*(17/12:ℚ)^(n-k)/
    (((999/1000:ℚ)*(3/2))^(2*n)*(179/200:ℚ)^(n-k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def diskSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (3/2) (descentDiskRate n k)


structure DescentRadiusBand where
  upper : ℚ
  share : ℚ
  remaining : ℚ
  scale : ℚ

namespace DescentRadiusBand

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def coefficient (b : DescentRadiusBand) (m j : ℕ) (lo : ℚ) : ℚ :=
  min (min (peelCap (PeeledRoots.peeledRow m) j)
    (peelTranslated (m-1) j (PeeledRoots.peeledRow (m-1)) b.upper b.remaining)
    ) (markedMeanCap (m-1) lo b.upper j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def rootTerm (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ) (lo : ℚ) (j : ℕ) : ℚ :=
  let fresh := b.coefficient m j lo/lo^j
  if j < old.size then min fresh
    ((descentEntry old j/descentChooseRatio n m j)/(lo*b.scale)^j) else fresh

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def nextCap (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ) (j : ℕ) (lo : ℚ) : ℚ :=
  let fresh := descentChooseRatio n m j*b.coefficient m j lo*b.scale^j
  if j < old.size then min (descentEntry old j) fresh else fresh

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def valid (b : DescentRadiusBand) (n m : ℕ) (old after : Array ℕ)
    (line sample gain lo : ℚ) : Prop :=
  0 ≤ lo ∧ lo ≤ b.upper ∧ b.upper ≤ 1 ∧
  0 ≤ b.share ∧ b.share < 1 ∧ 0 < b.remaining ∧ 0 < b.scale ∧
  1 ≤ (m:ℚ)*(b.share/(1+((m-1:ℕ):ℚ)*b.share))*lo+(1-b.share)*b.remaining ∧
  (line + sample*b.upper*b.scale ≤ (913/500:ℚ)*gain*b.scale ∨
    (0 < lo ∧ (∑ i ∈ range m, b.rootTerm n m old lo (m-i)) < 1)) ∧
  (∀ i : Fin (m-1), let j := (i:ℕ)+2; b.nextCap n m old j lo ≤ descentEntry after j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidableRadiusBand (b : DescentRadiusBand) (n m : ℕ) (old after : Array ℕ) (line sample gain lo : ℚ) :
    Decidable (b.valid n m old after line sample gain lo) := by
  unfold valid
  infer_instance

end DescentRadiusBand

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentRadiusCover (n m : ℕ) (old after : Array ℕ) (line sample gain : ℚ) :
    ℚ → List DescentRadiusBand → Bool
  | lo, [] => decide (1 ≤ lo)
  | lo, b::bs => decide (b.valid n m old after line sample gain lo) &&
    descentRadiusCover n m old after line sample gain b.upper bs

structure ConditionalDescentStep where
  k : ℕ
  sample : ℚ
  gain : ℚ
  after : Array ℕ
  bands : List DescentRadiusBand

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def ConditionalDescentStep.valid (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) : Prop :=
  let m := n-s.k
  2 ≤ s.k ∧ s.k+5 ≤ n ∧ m ≤ 17 ∧ 0 ≤ s.sample ∧ 0 < s.gain ∧
  0 < samplingSinLower s.k ∧ 0 ≤ samplingCosLower s.k ∧
  ((samplingUpper n s.k ≤ s.sample ∨ (descentContourRate n s.k ≤ 1 ∧ contourSamplingUpper n s.k ≤ s.sample) ∨
    (descentDiskRate n s.k ≤ 1 ∧ diskSamplingUpper n s.k ≤ s.sample)) ∨
    (descentRadialRowAt n s.k).valid n s.k s.sample) ∧
  s.gain ≤ samplingFactorLower s.k ∧ s.after.size=m+1 ∧
  descentRadiusCover n m old s.after line s.sample s.gain 0 s.bands=true

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidableConditionalDescentStep (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ) :
    Decidable (s.valid n old line) := by unfold ConditionalDescentStep.valid; infer_instance

end EHP.Certificates

end

-- ===== EHP.Certificates.CollinearMomentData =====
section







open Finset

namespace EHP.Certificates


structure CollinearMomentRow where
  threshold : ℚ
  scale : ℚ
  radius : ℚ
  energy : ℚ
  denominator : ℕ
  coefficients : Array ℕ
  dilatedCoefficients : Array ℕ
  smallMoments : Array ℕ
  largeMoments : Array ℕ

namespace CollinearMomentRow

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def entry (w : CollinearMomentRow) (a : Array ℕ) (j : ℕ) : ℚ :=
  (a[j]?.getD 0 : ℚ) / (w.denominator : ℚ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cap (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  if j=1 then (if large then (n:ℚ) else w.threshold)
  else w.entry (if large then w.dilatedCoefficients else w.coefficients) j

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def moment (w : CollinearMomentRow) (large : Bool) (j : ℕ) : ℚ :=
  w.entry (if large then w.largeMoments else w.smallMoments) j


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def derivativeCap (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  ((n-j:ℕ):ℚ) / (n:ℚ) * w.cap n large (n-j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def amplitude (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  (1-(j:ℚ)/(n:ℚ)) * w.cap n large j

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def newtonMajorizes (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ) : Prop :=
  ∀ t : Fin N, let k := (t:ℕ)+1
    let D := w.derivativeCap n large
    let M := w.moment large
    (k:ℚ)*D k + (∑ j∈range (k-1), D (j+1)*M (k-(j+1))) ≤ M k

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def valid (w : CollinearMomentRow) (n : ℕ) : Prop :=
  3 ≤ n ∧ 0 < w.denominator ∧ 0 < w.threshold ∧ 0 < w.scale ∧
  (n:ℚ)*w.scale^(n-1) ≤ w.threshold ∧ 0 < w.radius ∧ 0 ≤ w.energy ∧
  (∀ i : Fin (n-2), let j := (i:ℕ)+2
    w.cap n false j / w.scale^(n-j) ≤ w.cap n true j) ∧
  w.newtonMajorizes n false (2*n) ∧ w.newtonMajorizes n true n ∧
  (∑ i∈range (n-1), w.derivativeCap n true (n-1-i)*w.radius^i)  <  w.radius^(n-1) ∧
  (∑ j∈range (n-1-1), w.derivativeCap n true (n-1-(j+1))^2) ≤ w.energy^2 ∧
  ((∑ j∈Ico 1 n, ∑ k∈Ico 1 n,
    w.amplitude n false j * w.amplitude n false k * w.moment false (j+k)) +
    (∑ j∈Ico 1 n, w.amplitude n false j*w.moment false j)^2 / ((n:ℚ)-1)  <  2) ∧
  (∑ j∈Ico 2 n, w.amplitude n true j *
    (w.moment true (j-1)+w.moment true (j+1)+
     w.energy*(1+(w.radius+1)^2*w.radius^(j-1)/4)))  < 
    ((n:ℚ)-1)*(((n:ℚ)-1)-w.moment true 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ) :
    Decidable (w.newtonMajorizes n large N) := by unfold newtonMajorizes; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance (w : CollinearMomentRow) (n : ℕ) : Decidable (w.valid n) := by
  unfold valid
  infer_instance

end CollinearMomentRow
end EHP.Certificates

end

-- ===== EHP.Certificates.ConditionalMomentChain =====
section





namespace EHP.Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def conditionalDescentCovers (line : ℚ) (w : CollinearMomentRow) (n : ℕ) (old : Array ℕ) :
    List ConditionalDescentStep → Bool
  | [] => decide (∀ i : Fin (n-2), let j := (i:ℕ)+2
      n-j < old.size ∧ descentEntry old (n-j) ≤ w.entry w.coefficients j)
  | s::steps => decide (s.valid n old line) && conditionalDescentCovers line w n s.after steps

end EHP.Certificates

end

-- ===== EHP.Certificates.DescentMomentChain =====
section





namespace EHP.Certificates


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentCoversAt (line : ℚ) (w : CollinearMomentRow) (n : ℕ) (old : Array ℕ) :
    List DerivativeDescentStep → Bool
  | [] => decide (∀ i : Fin (n-2), let j := (i:ℕ)+2
      n-j < old.size ∧ descentEntry old (n-j) ≤ w.entry w.coefficients j)
  | s::steps => decide (s.valid n old line) && descentCoversAt line w n s.after steps

abbrev descentCovers := descentCoversAt (49/60)

end EHP.Certificates

end

-- ===== EHP.CertifiedPeeledCoefficients =====
section





namespace EHP.Certificates.PeeledRoots
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))


include hRad in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds2 : PeeledCoefficientBounds E 2 caps2 :=
  certify_peeled_quadratic E hRad caps2 (by decide +kernel) (by decide +kernel)

include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds3 : PeeledCoefficientBounds E 3 caps3 :=
  certify_peeled_row E hRad hPeel 2 (by decide) caps2 caps3 (bounds2 E hRad)
    (by decide +kernel) cover3 checked3

include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds4 : PeeledCoefficientBounds E 4 caps4 :=
  certify_peeled_row E hRad hPeel 3 (by decide) caps3 caps4 (bounds3 E hRad hPeel)
    (by decide +kernel) cover4 checked4

include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds5 : PeeledCoefficientBounds E 5 caps5 :=
  certify_peeled_row E hRad hPeel 4 (by decide) caps4 caps5 (bounds4 E hRad hPeel)
    (by decide +kernel) cover5 checked5

include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds6 : PeeledCoefficientBounds E 6 caps6 :=
  certify_peeled_row E hRad hPeel 5 (by decide) caps5 caps6 (bounds5 E hRad hPeel)
    (by decide +kernel) cover6 checked6

include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds_for_degree (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 6) :
    PeeledCoefficientBounds E m (peeledRow m) := by
  interval_cases m
  · exact bounds2 E hRad
  · exact bounds3 E hRad hPeel
  · exact bounds4 E hRad hPeel
  · exact bounds5 E hRad hPeel
  · exact bounds6 E hRad hPeel

end EHP.Certificates.PeeledRoots

end

-- ===== EHP.DerivativeRadiusTest =====
section






noncomputable section
open Polynomial Finset
open scoped ENNReal
namespace EHP
open Certificates


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem root_normalized_coefficient_sum (G : ℂ[X]) (hG : G.Monic) (m : ℕ)
    (hd : G.natDegree=m) (z : ℂ) (hz : z ≠ 0) (hr : G.eval z=0) :
    1 ≤ ∑ i∈range m, ‖G.coeff i‖/‖z‖^(m-i) := by
  by_contra! h
  have hz' := norm_pos_iff.mpr hz
  have hsum : (∑ i∈range m, ‖G.coeff i‖/‖z‖^(m-i))*‖z‖^m =
      ∑ i∈range m, ‖G.coeff i‖*‖z‖^i := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have he : ‖z‖^m=‖z‖^(m-i)*‖z‖^i := by rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hi).le]
    rw [he]
    field_simp
  have hh := mul_lt_mul_of_pos_right h (pow_pos hz' m)
  rw [hsum,one_mul] at hh
  have hg : ‖G.coeff m‖=1 := by rw [←hd,coeff_natDegree,hG.leadingCoeff,norm_one]
  have hlt := root_radius_of_coefficient_sum G m hd.le (fun i => ‖G.coeff i‖)
    (fun _ _ => le_rfl) ‖z‖ hz' (by simpa only [hg,one_mul] using hh) z hr
  exact (lt_irrefl _) hlt

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem descent_choose_ratio_pos (n m j : ℕ) (hm : m ≤ n) (hj : j ≤ m) :
    0 < (descentChooseRatio n m j:ℝ) := by
  simp only [descentChooseRatio,←Nat.choose_eq_fast_choose,Rat.cast_div,Rat.cast_natCast]
  exact div_pos (by exact_mod_cast Nat.choose_pos (hj.trans hm)) (by exact_mod_cast Nat.choose_pos hj)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem descent_derivative_ratio (F : ℂ[X]) (n k j : ℕ) (hd : F.natDegree=n)
    (hk : k ≤ n) (hj : j ≤ n-k) :
    ‖F.coeff (n-j)‖=(descentChooseRatio n (n-k) j:ℝ)*
      ‖(monicIteratedDerivative F k).coeff (n-k-j)‖ := by
  have h := congrArg norm (monicIteratedDerivative_coefficient_ratio F k j (by omega) (by omega))
  simp only [hd,norm_mul,norm_div,Complex.norm_natCast] at h
  simpa only [descentChooseRatio,←Nat.choose_eq_fast_choose,Rat.cast_div,Rat.cast_natCast] using h.symm


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem descent_root_fraction (L e R r g t : ℝ) (j : ℕ) (hL : 0 < L) (he : 0 ≤ e)
    (hr : 0 < r) (hR : r ≤ R) (hg : 0 ≤ g)
    (ht : t ≤ g*((L+e*R)/(913/500))^j) :
    t/R^j ≤ g*((L/r+e)/(913/500))^j := by
  have hR₀ := hr.trans_le hR
  have hid : ((L+e*R)/(913/500))/R=(L/R+e)/(913/500) := by field_simp
  have hcmp := div_le_div_of_nonneg_left hL.le hr hR
  have hdiv : (L/R+e)/(913/500) ≤ (L/r+e)/(913/500) :=
    div_le_div_of_nonneg_right (add_le_add hcmp (le_refl e)) (by norm_num : (0:ℝ) ≤ 913/500)
  calc
    _ ≤ (g*((L+e*R)/(913/500))^j)/R^j := div_le_div_of_nonneg_right ht (pow_pos hR₀ _).le
    _ = g*(((L+e*R)/(913/500))/R)^j := by
      rw [div_pow ((L+e*R)/(913/500)) R j,mul_div_assoc]
    _ = g*((L/R+e)/(913/500))^j := by rw [hid]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (add_nonneg (div_nonneg hL.le hR₀.le) he) (by norm_num)) hdiv j) hg

end EHP

end

namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def CoefficientsWithin (F : ℂ[X]) (n : ℕ) (bounds : Array ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < bounds.size → ‖F.coeff (n-j)‖ ≤ (descentEntry bounds j:ℝ)

end Certificates
end
end EHP

-- ===== EHP.ConditionalBandCoefficient =====
section






noncomputable section
open Polynomial Finset Complex
open scoped ENNReal

namespace EHP.Certificates.DescentRadiusBand
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))



include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bound_labeled (b : DescentRadiusBand) {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 6)
    (ξ : Fin m → ℂ) (hc : ∑ j, ξ j=0) (i : Fin m) (A : ℝ) (hA : 0 < A)
    (hU : E _ ξ A)
    (lo : ℚ) (hlo : (lo:ℝ)*A ≤ ‖ξ i‖) (hhi : ‖ξ i‖ ≤ (b.upper:ℝ)*A)
    (hup : 0 ≤ b.upper) (hb : 0 ≤ b.share) (hb' : b.share < 1) (hs : 0 < b.remaining)
    (hnum : 1 ≤ (m:ℚ)*(b.share/(1+((m-1:ℕ):ℚ)*b.share))*lo+(1-b.share)*b.remaining)
    (j : ℕ) (hj : j ≤ m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (b.coefficient m j lo:ℝ)*A^j := by
  cases m with
  | zero => omega
  | succ t =>
    have hu := PeeledRoots.bounds_for_degree E hRad hPeel (t+1) (by omega) hm' ξ A hA hc hU j hj
    have halloc : 1 ≤ ((t:ℚ)+1)*(b.share/(1+(t:ℚ)*b.share))*lo+(1-b.share)*b.remaining := by
      simpa only [Nat.cast_succ,Nat.add_sub_cancel] using hnum
    have ht := peeled_translation_bound E hPeel (by omega : 0 < t) ξ hc i A hA hU
      (PeeledRoots.peeledRow t) (PeeledRoots.bounds_for_degree E hRad hPeel t (by omega) (by omega))
      lo b.upper b.share b.remaining hlo hhi hup hb hb' hs halloc j hj
    have hmarked := marked_root_coefficient_mean (by omega : 0 < t) ξ i A hA
      (peeled_total_radius E hRad ξ A hA hc hU) lo b.upper hlo hhi j hj
    simp only [coefficient,Nat.add_sub_cancel,Rat.cast_min,min_mul_of_nonneg _ _ (pow_pos hA j).le]
    exact le_min (le_min hu ht) hmarked

end EHP.Certificates.DescentRadiusBand

end

-- ===== EHP.ConditionalBandScale =====
section




noncomputable section
open Polynomial Finset Complex
open scoped ENNReal

namespace EHP.Certificates.DescentRadiusBand

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem root_fraction (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ)
    (lo : ℚ) (j : ℕ) (R A c : ℝ) (hlo : 0 < (lo:ℝ)) (hs : 0 < (b.scale:ℝ))
    (hA : (b.scale:ℝ) ≤ A) (hR : (lo:ℝ)*A ≤ R) (hc : 0 ≤ c)
    (hnew : c ≤ (b.coefficient m j lo:ℝ)*A^j)
    (hprevious : j < old.size → c ≤ (descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ))
    :
    c/R^j ≤ (b.rootTerm n m old lo j:ℝ) := by
  have ha := hs.trans_le hA
  have hr := (mul_pos hlo ha).trans_le hR
  have hc' : 0 ≤ (b.coefficient m j lo:ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (hc.trans hnew)) (mul_neg_of_neg_of_pos h (pow_pos ha j))
  have hfresh : c/R^j ≤ (b.coefficient m j lo:ℝ)/(lo:ℝ)^j := by
    calc
      _ ≤ ((b.coefficient m j lo:ℝ)*A^j)/R^j :=
        div_le_div_of_nonneg_right hnew (pow_pos hr j).le
      _ ≤ ((b.coefficient m j lo:ℝ)*A^j)/((lo:ℝ)*A)^j :=
        div_le_div_of_nonneg_left (mul_nonneg hc' (pow_pos ha _).le)
          (pow_pos (mul_pos hlo ha) j) (pow_le_pow_left₀ (mul_pos hlo ha).le hR j)
      _ = _ := by rw [mul_pow]; field_simp
  unfold rootTerm
  split_ifs with hjold
  · rw [Rat.cast_min]
    refine le_min (by push_cast; exact hfresh) ?_
    have hp := hprevious hjold
    have hd : (lo:ℝ)*(b.scale:ℝ) ≤ R :=
      (mul_le_mul_of_nonneg_left hA hlo.le).trans hR
    push_cast
    exact (div_le_div_of_nonneg_right hp (pow_pos hr j).le).trans
      (div_le_div_of_nonneg_left (hc.trans hp) (pow_pos (mul_pos hlo hs) j)
        (pow_le_pow_left₀ (mul_pos hlo hs).le hd j))
  · push_cast
    exact hfresh


set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bound_scale (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ)
    (lo line sample gain : ℚ) (hl : 0 < (line:ℝ)) (he : 0 ≤ (sample:ℝ))
    (hs : 0 < (b.scale:ℝ)) (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree=m) (z : ℂ) (hz : G.eval z=0) (A : ℝ) (ha : 0 < A)
    (hlo : (lo:ℝ)*A ≤ ‖z‖) (hhi : ‖z‖ ≤ (b.upper:ℝ)*A)
    (hbudget : (913/500:ℝ)*(gain:ℝ)*A ≤ (line:ℝ)+(sample:ℝ)*‖z‖)
    (hnew : ∀ j, 0 < j → j ≤ m → ‖G.coeff (m-j)‖ ≤ (b.coefficient m j lo:ℝ)*A^j)
    (hprev : ∀ j, 0 < j → j ≤ m → j < old.size →
      ‖G.coeff (m-j)‖ ≤ (descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ))
    (hchoice : line+sample*b.upper*b.scale ≤ (913/500:ℚ)*gain*b.scale ∨
      (0 < lo ∧ (∑ i ∈ range m, b.rootTerm n m old lo (m-i)) < 1)) :
    A ≤ (b.scale:ℝ) := by
  by_contra! hlarge
  rcases hchoice with hb | ⟨hpos,hr⟩
  · have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    have hdiff : 0 < (913/500:ℝ)*(gain:ℝ)-(sample:ℝ)*(b.upper:ℝ) := by
      by_contra! hno
      linarith only [h,hl,mul_nonpos_of_nonpos_of_nonneg hno hs.le]
    have hup := mul_le_mul_of_nonneg_left hhi he
    linarith only [h,hbudget,hup,mul_pos (sub_pos.mpr hlarge) hdiff]
  · have hpos' := (Rat.cast_pos (K:=ℝ)).mpr hpos
    have hR := (mul_pos hpos' ha).trans_le hlo
    have hlower := root_normalized_coefficient_sum G hG m hd z (norm_pos_iff.mp hR) hz
    have hupper := Finset.sum_le_sum (s:=range m) (fun i hmem =>
      root_fraction b n m old lo (m-i) ‖z‖ A ‖G.coeff i‖ hpos' hs hlarge.le hlo
        (norm_nonneg _) (by
          have hi := mem_range.mp hmem
          simpa only [Nat.sub_sub_self hi.le] using hnew (m-i) (by omega) (by omega))
        (by
          intro hk
          have hi := mem_range.mp hmem
          simpa only [Nat.sub_sub_self hi.le] using hprev (m-i) (by omega) (by omega) hk))
    have hstrict := (Rat.cast_lt (K:=ℝ)).mpr hr
    push_cast at hstrict
    exact (not_lt_of_ge (hlower.trans hupper)) hstrict

end EHP.Certificates.DescentRadiusBand

end

namespace EHP.Certificates
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem radius_band_exists (n m : ℕ) (old after : Array ℕ)
    (line sample gain : ℚ) (bands : List DescentRadiusBand) (lo : ℚ) (x : ℝ)
    (hstart : lo < 1) (hlo : (lo:ℝ) ≤ x) (hend : x ≤ 1)
    (hcover : descentRadiusCover n m old after line sample gain lo bands=true) :
    ∃ (b : DescentRadiusBand) (lower : ℚ), b.valid n m old after line sample gain lower ∧
      (lower:ℝ) ≤ x ∧ x ≤ (b.upper:ℝ) := by
  induction bands generalizing lo with
  | nil =>
    simp only [descentRadiusCover,decide_eq_true_eq] at hcover
    exact ((not_le_of_gt hstart) hcover).elim
  | cons b bs ih =>
    simp only [descentRadiusCover,Bool.and_eq_true,decide_eq_true_eq] at hcover
    by_cases hx : x ≤ (b.upper:ℝ)
    · exact ⟨b,lo,hcover.1,hlo,hx⟩
    · have h := (lt_of_not_ge hx).trans_le hend
      exact ih b.upper (by exact_mod_cast h) (le_of_lt (lt_of_not_ge hx)) hcover.2

include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem propagate_of_witness (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) (hlinepos : 0 < line) (hk : 2 ≤ s.k) (hkn : s.k+3 ≤ n) (hmax : n-s.k ≤ 6)
    (he : 0 ≤ s.sample) (hg : 0 < s.gain) (hgain : s.gain ≤ samplingFactorLower s.k)
    (hsize : s.after.size=n-s.k+1)
    (hcover : descentRadiusCover n (n-s.k) old s.after line s.sample s.gain 0 s.bands=true)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (energy : ∃ ξ : Fin (monicIteratedDerivative F s.k).natDegree → ℂ,
      (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F s.k).roots ∧
      ∃ (i : Fin (monicIteratedDerivative F s.k).natDegree) (A : ℝ),
      0  <  A ∧ ‖ξ i‖ ≤ A ∧ (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧ E _ ξ A ∧
      (913/500:ℝ)*(s.gain:ℝ)*A ≤ (line:ℝ)+(s.sample:ℝ)*‖ξ i‖)
    (hold : CoefficientsWithin F n old) : CoefficientsWithin F n s.after := by
  let m := n-s.k
  let G := monicIteratedDerivative F s.k
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hG := monicIteratedDerivative_monic F hF s.k (by omega)
  have hGc := monicIteratedDerivative_centered F hF hc s.k (by omega)
  have hdeg : G.natDegree=m := (monicIteratedDerivative_natDegree F hF s.k (by omega)).trans (by rw [hd])
  obtain ⟨ξ,hξ,i,A,hA,hrA,hM,hU,hid⟩ := energy
  let R := ‖ξ i‖
  have hR₀ : 0 ≤ R := norm_nonneg _
  have hl := (Rat.cast_pos (K:=ℝ)).mpr hlinepos
  have he' := (Rat.cast_nonneg (K:=ℝ)).mpr he
  obtain ⟨b,lo,hb,hstart,hend⟩ := radius_band_exists n m old s.after line s.sample s.gain
    s.bands 0 (R/A) (by decide) (by simpa only [Rat.cast_zero] using div_nonneg hR₀ hA.le)
    ((div_le_one hA).mpr hrA) hcover
  obtain ⟨hlo,horder,_,hshare,hshare',hrem,hsc,halloc,hchoice,hafter⟩ := hb
  have hstart' := (le_div_iff₀ hA).mp hstart
  have hend' := (div_le_iff₀ hA).mp hend
  have hcenter : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots G hG (by omega)).mp hGc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hnew (j : ℕ) (hj : j ≤ m) : ‖G.coeff (m-j)‖ ≤ (b.coefficient m j lo:ℝ)*A^j := by
    have hh := b.bound_labeled E hRad hPeel (m:=G.natDegree) (by omega) (by omega) ξ hcenter i A hA hU
      lo hstart' hend' (hlo.trans horder) hshare hshare' hrem (by rwa [hdeg]) j (by omega)
    rwa [labeledPolynomial_of_enumeration G hG ξ hξ,hdeg] at hh
  have hprev (j : ℕ) (hj : 0 < j) (hjm : j ≤ m) (hknown : j < old.size) :
      ‖G.coeff (m-j)‖ ≤ (descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ) := by
    have hh := hold j hj hknown
    rw [descent_derivative_ratio F n s.k j hd (by omega) hjm] at hh
    apply (le_div_iff₀ (descent_choose_ratio_pos n m j (Nat.sub_le _ _) hjm)).mpr
    simpa only [mul_comm] using hh
  have hAS := b.bound_scale n m old lo line s.sample s.gain hl he'
    (Rat.cast_pos.mpr hsc) G hG hdeg (ξ i) (root_enumeration_eval_eq_zero G ξ hξ i)
    A hA hstart' hend' hid (fun j _ => hnew j) hprev hchoice
  intro j hj hjend
  have hjm : j ≤ m := by rw [hsize] at hjend; exact Nat.le_of_lt_succ hjend
  by_cases hone : j=1
  · subst j
    rw [show F.coeff (n-1)=0 by simpa only [IsCentered,hd] using hc,norm_zero]
    unfold descentEntry
    positivity
  have hj₂ : 2 ≤ j := by omega
  have hfinal := hafter ⟨j-2,by change j-2 < m-1; omega⟩
  dsimp only at hfinal
  rw [Nat.sub_add_cancel hj₂] at hfinal
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr hfinal)
  have hc₀ : 0 ≤ (b.coefficient m j lo:ℝ) := by
    by_contra! hneg
    exact (not_lt_of_ge ((norm_nonneg _).trans (hnew j hjm)))
      (mul_neg_of_neg_of_pos hneg (pow_pos hA j))
  have hfresh : ‖F.coeff (n-j)‖ ≤ (descentChooseRatio n m j:ℝ)*(b.coefficient m j lo:ℝ)*(b.scale:ℝ)^j := by
    rw [descent_derivative_ratio F n s.k j hd (by omega) hjm,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hnew j hjm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAS j) hc₀))
      (descent_choose_ratio_pos n m j (Nat.sub_le _ _) hjm).le
  unfold DescentRadiusBand.nextCap
  split_ifs with hjold
  · rw [Rat.cast_min]
    exact le_min (hold j hj hjold) (by push_cast; exact hfresh)
  · push_cast
    exact hfresh


end
end EHP.Certificates


namespace EHP.Certificates


set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def ConditionalDescentStep.radialCheck (s : ConditionalDescentStep) (n : ℕ)
    (old : Array ℕ) (line : ℚ) (r : RadialSamplingRow) : Prop :=
  2  ≤  s.k ∧ s.k+3  ≤  n ∧ n-s.k  ≤  17 ∧ 0  ≤  s.sample ∧ 0 < s.gain ∧
  r.valid n s.k s.sample ∧ s.gain  ≤  samplingFactorLower s.k ∧ s.after.size = n-s.k+1 ∧
  descentRadiusCover n (n-s.k) old s.after line s.sample s.gain 0 s.bands = true

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
instance (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) (r : RadialSamplingRow) : Decidable (s.radialCheck n old line r) := by
  unfold ConditionalDescentStep.radialCheck
  infer_instance

end EHP.Certificates

namespace EHP.Certificates.SmallUnseededDescent



set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def seeds7 : Array ℕ := #[100000000000000, 0]


set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds7_4 : Array ℕ := #[100000000000000, 0, 144189609120436, 139530422343849]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def contour7_4 : RadialSamplingRow := ⟨3/2, 444489/1000000, 155777/125000, 374497/1000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_0 : DescentRadiusBand := ⟨7/8, 0, 1, 11087353/25000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_0 : band7_4_0.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (0) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_1 : DescentRadiusBand := ⟨113/128, 489/1024, 52544/76505, 44401811/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_1 : band7_4_1.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (7/8) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_2 : DescentRadiusBand := ⟨57/64, 251/512, 9934/14703, 22227167/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_2 : band7_4_2.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (113/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_3 : DescentRadiusBand := ⟨229/256, 515/1024, 347128/522743, 22240321/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_3 : band7_4_3.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (57/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_4 : DescentRadiusBand := ⟨115/128, 261/512, 85397/129767, 44506981/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_4 : band7_4_4.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (229/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_5 : DescentRadiusBand := ⟨231/256, 529/1024, 111988/171765, 44533351/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_5 : band7_4_5.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (115/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_6 : DescentRadiusBand := ⟨29/32, 67/128, 20641/31964, 44559753/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_6 : band7_4_6.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (231/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_7 : DescentRadiusBand := ⟨233/256, 17/32, 211/330, 22293093/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_7 : band7_4_7.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (29/32) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_8 : DescentRadiusBand := ⟨117/128, 551/1024, 318214/502799, 44612651/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_8 : band7_4_8.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (233/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_9 : DescentRadiusBand := ⟨235/256, 559/1024, 34652/55335, 22319573/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_9 : band7_4_9.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (117/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_10 : DescentRadiusBand := ⟨59/64, 71/128, 1271/2052, 22332837/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_10 : band7_4_10.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (235/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_11 : DescentRadiusBand := ⟨237/256, 9/16, 583/952, 44692233/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_11 : band7_4_11.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (59/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_12 : DescentRadiusBand := ⟨119/128, 585/1024, 291458/481583, 44718823/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_12 : band7_4_12.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (237/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_13 : DescentRadiusBand := ⟨239/256, 297/512, 10154/16985, 8949089/20000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_13 : band7_4_13.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (119/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_14 : DescentRadiusBand := ⟨15/16, 603/1024, 277058/469415, 44772099/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_14 : band7_4_14.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (239/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_15 : DescentRadiusBand := ⟨241/256, 613/1024, 5984/10275, 8959757/20000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_15 : band7_4_15.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (15/16) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_16 : DescentRadiusBand := ⟨121/128, 623/1024, 261382/455135, 22412751/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_16 : band7_4_16.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (241/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_17 : DescentRadiusBand := ⟨243/256, 317/512, 7026/12415, 11213063/25000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_17 : band7_4_17.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (121/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_18 : DescentRadiusBand := ⟨61/64, 645/1024, 244358/438503, 44879033/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_18 : band7_4_18.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (243/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_19 : DescentRadiusBand := ⟨245/256, 657/1024, 235208/429023, 22452923/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_19 : band7_4_19.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (61/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_20 : DescentRadiusBand := ⟨123/128, 335/512, 6263/11623, 11233173/25000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_20 : band7_4_20.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (245/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_21 : DescentRadiusBand := ⟨247/256, 683/1024, 215572/407495, 44959569/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_21 : band7_4_21.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (123/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_22 : DescentRadiusBand := ⟨31/32, 697/1024, 5258/10137, 44986479/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_22 : band7_4_22.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (247/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_23 : DescentRadiusBand := ⟨249/256, 713/1024, 193456/380975, 45013421/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_23 : band7_4_23.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (31/32) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_24 : DescentRadiusBand := ⟨125/128, 365/512, 719/1449, 9008079/20000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_24 : band7_4_24.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (249/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_25 : DescentRadiusBand := ⟨251/256, 187/256, 701/1449, 45067401/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_25 : band7_4_25.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (125/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_26 : DescentRadiusBand := ⟨63/64, 3/4, 301/640, 1127361/2500000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_26 : band7_4_26.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (251/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_27 : DescentRadiusBand := ⟨253/256, 99/128, 2153/4727, 5640189/12500000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_27 : band7_4_27.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (63/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_28 : DescentRadiusBand := ⟨127/128, 819/1024, 10882/24805, 5643577/12500000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_28 : band7_4_28.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (253/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_4_29 : DescentRadiusBand := ⟨1, 853/1024, 32596/77805, 45202921/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_4_29 : band7_4_29.valid 7 3 seeds7 bounds7_4 (367/500) (1/4) (1026171387/1000000000) (127/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step7_4 : ConditionalDescentStep :=
  ⟨4, 1/4, 1026171387/1000000000, bounds7_4, [band7_4_0, band7_4_1, band7_4_2, band7_4_3, band7_4_4, band7_4_5, band7_4_6, band7_4_7, band7_4_8, band7_4_9, band7_4_10, band7_4_11, band7_4_12, band7_4_13, band7_4_14, band7_4_15, band7_4_16, band7_4_17, band7_4_18, band7_4_19, band7_4_20, band7_4_21, band7_4_22, band7_4_23, band7_4_24, band7_4_25, band7_4_26, band7_4_27, band7_4_28, band7_4_29]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked7_4 : step7_4.radialCheck 7 seeds7 (367/500) contour7_4 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step7_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell7_4_0, cell7_4_1, cell7_4_2, cell7_4_3, cell7_4_4, cell7_4_5, cell7_4_6, cell7_4_7, cell7_4_8, cell7_4_9, cell7_4_10, cell7_4_11, cell7_4_12, cell7_4_13, cell7_4_14, cell7_4_15, cell7_4_16, cell7_4_17, cell7_4_18, cell7_4_19, cell7_4_20, cell7_4_21, cell7_4_22, cell7_4_23, cell7_4_24, cell7_4_25, cell7_4_26, cell7_4_27, cell7_4_28, cell7_4_29, by decide +kernel⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds7_3 : Array ℕ := #[100000000000000, 0, 85271513105918, 65977762061405, 27016430031140]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def contour7_3 : RadialSamplingRow := ⟨29/20, 59459/125000, 1292431/1000000, 381009/1000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_0 : DescentRadiusBand := ⟨207/256, 0, 1, 1017191/2000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_0 : band7_3_0.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (0) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_1 : DescentRadiusBand := ⟨209/256, 25/64, 3721/5421, 51019739/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_1 : band7_3_1.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (207/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_2 : DescentRadiusBand := ⟨105/128, 51/128, 14650/21637, 12775053/25000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_2 : band7_3_2.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (209/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_3 : DescentRadiusBand := ⟨211/256, 413/1024, 929632/1382693, 2559047/5000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_3 : band7_3_3.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (105/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_4 : DescentRadiusBand := ⟨53/64, 417/1024, 921808/1380925, 51261923/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_4 : band7_3_4.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (211/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_5 : DescentRadiusBand := ⟨213/256, 211/512, 228384/344645, 51343163/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_5 : band7_3_5.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (53/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_6 : DescentRadiusBand := ⟨107/128, 213/512, 226360/344149, 51424661/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_6 : band7_3_6.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (213/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_7 : DescentRadiusBand := ⟨215/256, 431/1024, 896864/1373981, 25753209/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_7 : band7_3_7.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (107/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_8 : DescentRadiusBand := ⟨27/32, 109/256, 55508/85701, 10317687/20000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_8 : band7_3_8.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (215/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_9 : DescentRadiusBand := ⟨217/256, 441/1024, 879232/1368301, 25835357/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_9 : band7_3_9.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (27/32) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_10 : DescentRadiusBand := ⟨109/128, 223/512, 217544/341309, 6469157/12500000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_10 : band7_3_10.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (217/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_11 : DescentRadiusBand := ⟨219/256, 451/1024, 860960/1362021, 25918031/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_11 : band7_3_11.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (109/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_12 : DescentRadiusBand := ⟨55/64, 57/128, 13306/21229, 51919133/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_12 : band7_3_12.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (219/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_13 : DescentRadiusBand := ⟨221/256, 461/1024, 842048/1355141, 6500309/12500000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_13 : band7_3_13.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (55/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_14 : DescentRadiusBand := ⟨111/128, 467/1024, 831888/1350725, 26043039/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_14 : band7_3_14.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (221/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_15 : DescentRadiusBand := ⟨223/256, 59/128, 12844/21045, 52169953/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_15 : band7_3_15.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (111/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_16 : DescentRadiusBand := ⟨7/8, 239/512, 67624/111839, 52254099/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_16 : band7_3_16.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (223/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_17 : DescentRadiusBand := ⟨225/256, 121/256, 50048/83565, 13084629/25000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_17 : band7_3_17.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (7/8) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_18 : DescentRadiusBand := ⟨113/128, 245/512, 197464/332949, 52423207/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_18 : band7_3_18.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (225/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_19 : DescentRadiusBand := ⟨227/256, 31/64, 1014/1727, 52508173/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_19 : band7_3_19.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (113/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_20 : DescentRadiusBand := ⟨57/64, 251/512, 6616/11385, 26296707/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_20 : band7_3_20.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (227/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_21 : DescentRadiusBand := ⟨229/256, 127/256, 47248/82173, 52678933/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_21 : band7_3_21.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (57/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_22 : DescentRadiusBand := ⟨115/128, 515/1024, 743696/1307621, 5276473/10000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_22 : band7_3_22.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (229/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_23 : DescentRadiusBand := ⟨231/256, 261/512, 36560/65009, 52850807/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_23 : band7_3_23.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (115/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_24 : DescentRadiusBand := ⟨29/32, 33/64, 2809/5053, 10587433/20000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_24 : band7_3_24.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (231/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_25 : DescentRadiusBand := ⟨233/256, 67/128, 11024/20069, 26511903/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_25 : band7_3_25.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (29/32) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_26 : DescentRadiusBand := ⟨117/128, 543/1024, 692368/1276093, 53110731/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_26 : band7_3_26.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (233/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_27 : DescentRadiusBand := ⟨235/256, 275/512, 169744/316869, 26598971/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_27 : band7_3_27.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (117/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_28 : DescentRadiusBand := ⟨59/64, 279/512, 166168/314317, 53285439/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_28 : band7_3_28.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (235/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_29 : DescentRadiusBand := ⟨237/256, 283/512, 162528/311669, 2134929/4000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_29 : band7_3_29.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (59/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_30 : DescentRadiusBand := ⟨119/128, 575/1024, 634576/1234301, 534613/1000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_30 : band7_3_30.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (237/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_31 : DescentRadiusBand := ⟨239/256, 583/1024, 68832/135877, 53549667/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_31 : band7_3_31.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (119/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_32 : DescentRadiusBand := ⟨15/16, 593/1024, 602640/1208093, 26819163/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_32 : band7_3_32.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (239/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_33 : DescentRadiusBand := ⟨241/256, 301/512, 29312/59713, 671591/1250000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_33 : band7_3_33.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (15/16) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_34 : DescentRadiusBand := ⟨121/128, 153/256, 35548/73645, 3363533/6250000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_34 : band7_3_34.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (241/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_35 : DescentRadiusBand := ⟨243/256, 311/512, 137744/290445, 26953037/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_35 : band7_3_35.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (121/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_36 : DescentRadiusBand := ⟨61/64, 633/1024, 532048/1142893, 26997959/50000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_36 : band7_3_36.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (243/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_37 : DescentRadiusBand := ⟨245/256, 645/1024, 511936/1121461, 54086063/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_37 : band7_3_37.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (61/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_38 : DescentRadiusBand := ⟨123/128, 657/1024, 98288/219833, 54176509/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_38 : band7_3_38.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (245/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_39 : DescentRadiusBand := ⟨247/256, 671/1024, 468832/1072061, 54267257/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_39 : band7_3_39.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (123/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_40 : DescentRadiusBand := ⟨249/256, 685/1024, 148592/347927, 5444967/10000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_40 : band7_3_40.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (247/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_41 : DescentRadiusBand := ⟨125/128, 717/1024, 394672/974725, 54541337/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_41 : band7_3_41.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (249/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_42 : DescentRadiusBand := ⟨251/256, 735/1024, 366496/933181, 54633313/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_42 : band7_3_42.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (125/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_43 : DescentRadiusBand := ⟨63/64, 189/256, 20932/55141, 68407/125000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_43 : band7_3_43.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (251/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_44 : DescentRadiusBand := ⟨253/256, 779/1024, 300736/823445, 54818199/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_44 : band7_3_44.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (63/64) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_45 : DescentRadiusBand := ⟨127/128, 807/1024, 260944/747565, 6863889/12500000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_45 : band7_3_45.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (253/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_46 : DescentRadiusBand := ⟨255/256, 421/512, 53328/161525, 55004341/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_46 : band7_3_46.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (127/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_3_47 : DescentRadiusBand := ⟨1, 445/512, 37864/123749, 55097887/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_3_47 : band7_3_47.valid 7 4 bounds7_4 bounds7_3 (367/500) (29/50) (523596541/500000000) (255/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step7_3 : ConditionalDescentStep :=
  ⟨3, 29/50, 523596541/500000000, bounds7_3, [band7_3_0, band7_3_1, band7_3_2, band7_3_3, band7_3_4, band7_3_5, band7_3_6, band7_3_7, band7_3_8, band7_3_9, band7_3_10, band7_3_11, band7_3_12, band7_3_13, band7_3_14, band7_3_15, band7_3_16, band7_3_17, band7_3_18, band7_3_19, band7_3_20, band7_3_21, band7_3_22, band7_3_23, band7_3_24, band7_3_25, band7_3_26, band7_3_27, band7_3_28, band7_3_29, band7_3_30, band7_3_31, band7_3_32, band7_3_33, band7_3_34, band7_3_35, band7_3_36, band7_3_37, band7_3_38, band7_3_39, band7_3_40, band7_3_41, band7_3_42, band7_3_43, band7_3_44, band7_3_45, band7_3_46, band7_3_47]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked7_3 : step7_3.radialCheck 7 bounds7_4 (367/500) contour7_3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step7_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell7_3_0, cell7_3_1, cell7_3_2, cell7_3_3, cell7_3_4, cell7_3_5, cell7_3_6, cell7_3_7, cell7_3_8, cell7_3_9, cell7_3_10, cell7_3_11, cell7_3_12, cell7_3_13, cell7_3_14, cell7_3_15, cell7_3_16, cell7_3_17, cell7_3_18, cell7_3_19, cell7_3_20, cell7_3_21, cell7_3_22, cell7_3_23, cell7_3_24, cell7_3_25, cell7_3_26, cell7_3_27, cell7_3_28, cell7_3_29, cell7_3_30, cell7_3_31, cell7_3_32, cell7_3_33, cell7_3_34, cell7_3_35, cell7_3_36, cell7_3_37, cell7_3_38, cell7_3_39, cell7_3_40, cell7_3_41, cell7_3_42, cell7_3_43, cell7_3_44, cell7_3_45, cell7_3_46, cell7_3_47, by decide +kernel⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def bounds7_2 : Array ℕ := #[100000000000000, 0, 85271513105918, 65977762061405, 27016430031140, 42455607183309]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def contour7_2 : RadialSamplingRow := ⟨139/100, 64703/125000, 1365999/1000000, 210397/500000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_0 : DescentRadiusBand := ⟨201/256, 0, 1, 24678693/25000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_0 : band7_2_0.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (0) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_1 : DescentRadiusBand := ⟨103/128, 185/512, 134587/204702, 103147361/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_1 : band7_2_1.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (201/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_2 : DescentRadiusBand := ⟨207/256, 389/1024, 51962/81915, 104082081/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_2 : band7_2_2.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (103/128) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_3 : DescentRadiusBand := ⟨13/16, 393/1024, 257821/409519, 26163199/25000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_3 : band7_2_3.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (207/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_4 : DescentRadiusBand := ⟨215/256, 397/1024, 85264/136477, 104146749/100000000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_4 : band7_2_4.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (13/16) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def band7_2_5 : DescentRadiusBand := ⟨1, 427/1024, 240367/407751, 6289513/6250000⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem cell7_2_5 : band7_2_5.valid 7 5 bounds7_3 bounds7_2 (367/500) (409/250) (138832971/125000000) (215/256) := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
def step7_2 : ConditionalDescentStep :=
  ⟨2, 409/250, 138832971/125000000, bounds7_2, [band7_2_0, band7_2_1, band7_2_2, band7_2_3, band7_2_4, band7_2_5]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem checked7_2 : step7_2.radialCheck 7 bounds7_3 (367/500) contour7_2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step7_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell7_2_0, cell7_2_1, cell7_2_2, cell7_2_3, cell7_2_4, cell7_2_5, by decide +kernel⟩

end EHP.Certificates.SmallUnseededDescent

open EHP EHP.Certificates EHP.Certificates.SmallUnseededDescent Polynomial Finset
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro E hRad hPeel F hF hd hc a0 a1 hE
  have hc' : IsCentered F := by change F.coeff (F.natDegree-1)=0; rwa [hd]
  have hinit : CoefficientsWithin F 7 bounds7_4 := by
    intro j hj hjn
    have hs : (bounds7_4).size = 4 := by decide
    rw [hs] at hjn
    interval_cases j <;> norm_num [descentEntry,bounds7_4,hc] <;> first | assumption | linarith | positivity
  have h3 : CoefficientsWithin F 7 bounds7_3 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,hgain,hsize,hcover⟩ := checked7_3
    refine propagate_of_witness E hRad hPeel step7_3 7 bounds7_4
      (367/500) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ hinit
    simpa [step7_3,monicIteratedDerivative] using hE 3 (by decide) (by decide)
  have c3 := h3 4 (by decide) (by decide)
  norm_num [descentEntry,bounds7_3] at c3
  have c4 := h3 3 (by decide) (by decide)
  norm_num [descentEntry,bounds7_3] at c4
  have c5 := h3 2 (by decide) (by decide)
  norm_num [descentEntry,bounds7_3] at c5
  exact ⟨by linarith only [c3], by linarith only [c4], by linarith only [c5]⟩
