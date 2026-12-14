import OMAStatements.S_mo_419898

open OMA.S_mo_419898
open scoped BigOperators
open Module

namespace OMA.P_mo_419898

def ix : J ≃ Fin 8 := (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def q : Matrix J J ℤ := fun i j =>
  if i.1 = 0 then (if j.1 = 0 ∧ i.2.1 ≠ j.2.1 ∧ i.2.2 = j.2.2 then 1 else 0)
  else if i = j then (if i.2.1 = 0 then 1 else -1) else 0

def m : Matrix J J ℤ := fun i j =>
  if i.1 = 0 ∧ j.1 = 0 ∧ i.2.1 = 1 ∧ j.2.1 = 0 then
    if i.2.2 = j.2.2 then 0 else if i.2.2 = 0 then 1 else -1
  else 0

def v (i : J) : H := fun j =>
  if i.1 = j.1 ∧ i.2.1 = j.2.1 then
    if j.2.2 = 0 then 1 else if i.2.2 = 0 then Complex.I else -Complex.I
  else 0

def p (a : Bool) (i : J) : ℤ :=
  if a then (![3,2,2,1,4,0,1,3] : Fin 8 → ℤ) (ix i)
  else (![1,4,0,3,2,2,1,3] : Fin 8 → ℤ) (ix i)

def c (i : J) : J := (i.1, if i.1 = 0 then 1-i.2.1 else i.2.1, 1-i.2.2)

noncomputable def N := monodromy m
noncomputable def F (a : Bool) (k : ℤ) := Submodule.span ℂ (v '' {i | k ≤ p a i})
noncomputable def T (z : ℂ) : H →ₗ[ℂ] H := LinearMap.id + z • N
def top (i : J) : J := (i.1, 0, i.2.2)

noncomputable def w (z : ℂ) (i : J) : H :=
  if i.1 = 0 ∧ i.2.1 = 1 then T (star z) (v (top i)) else T z (v i)

set_option maxHeartbeats 0 in
lemma N_apply (x : H) (i : J) :
    N x i = if i.1 = 0 ∧ i.2.1 = 1 then
      if i.2.2 = 0 then x (0,0,1) else -x (0,0,0) else 0 := by
  rcases i with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [N, monodromy, Matrix.mulVecLin, Matrix.mulVec, dotProduct, m,
      Fintype.sum_prod_type, Fin.sum_univ_two]

set_option maxHeartbeats 0 in
lemma pair_apply (x y : H) :
    pairing q x y = x (0,0,0)*y (0,1,0) + x (0,0,1)*y (0,1,1) +
      x (0,1,0)*y (0,0,0) + x (0,1,1)*y (0,0,1) +
      x (1,0,0)*y (1,0,0) + x (1,0,1)*y (1,0,1) -
      x (1,1,0)*y (1,1,0) - x (1,1,1)*y (1,1,1) := by
  simp [pairing,q,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma T_apply (z : ℂ) (x : H) (i : J) : T z x i = x i + z * N x i := by rfl

set_option maxHeartbeats 0 in
lemma w_conj (z : ℂ) (i : J) : conjugateVector (w z i) = w z (c i) := by
  ext j
  rcases i with ⟨a,b,d⟩; rcases j with ⟨e,f,g⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> fin_cases g <;>
    simp [conjugateVector,w,c,top,T_apply,N_apply,v,Complex.star_def]

set_option maxHeartbeats 0 in
lemma w_orth (z : ℂ) (i j : J) (h : j ≠ c i) :
    pairing q (w z i) (w z j) = 0 := by
  rcases i with ⟨a,b,d⟩; rcases j with ⟨e,f,g⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> fin_cases g <;>
    simp [c] at h <;>
    simp [pair_apply,w,top,T_apply,N_apply,v,Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

set_option maxHeartbeats 0 in
lemma w_pos (a : Bool) (z : ℂ) (hz : 0 < z.im) (i : J) :
    0 < ((Complex.I ^ (2*p a i-4)) * pairing q (w z i) (w z (c i))).re := by
  rcases i with ⟨b,d,e⟩
  cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    norm_num [p,ix,finProdFinEquiv,c,pair_apply,w,top,T_apply,N_apply,v,
      Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.I_sq,
      zpow_neg] <;> try linarith

lemma independent_of_orth (u : J → H) (d : J → J)
    (ho : ∀ i j, j ≠ d i → pairing q (u i) (u j) = 0)
    (hn : ∀ i, pairing q (u i) (u (d i)) ≠ 0)
    (hd : Function.Injective d) : LinearIndependent ℂ u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun x => pairing q x (u (d i))) hg
  simp only [pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
  have hh : (∑ j, g j * pairing q (u j) (u (d i))) = 0 := by
    simp only [pairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [Finset.sum_eq_single i] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (hn i)
  · intro j _ hj
    rw [ho j _ (fun he => hj ((hd he).symm)),mul_zero]
  · simp

lemma w_ind (z : ℂ) (hz : 0 < z.im) : LinearIndependent ℂ (w z) := by
  refine independent_of_orth _ c (w_orth z) ?_ ?_
  · intro i h
    have hp := w_pos false z hz i
    rw [h,mul_zero,Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  · intro i j h
    have hc : ∀ i, c (c i) = i := by decide
    simpa only [hc] using congrArg c h

set_option maxHeartbeats 0 in
lemma v_ind : LinearIndependent ℂ v := by
  refine independent_of_orth _ c ?_ ?_ ?_
  · rintro ⟨a,b,d⟩ ⟨e,f,g⟩ h
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> fin_cases g <;>
      simp [c] at h <;> norm_num [pair_apply,v,Complex.I_mul_I]
  · rintro ⟨a,b,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases d <;>
      norm_num [pair_apply,v,c,Complex.I_mul_I]
  · intro i j h
    have hc : ∀ i, c (c i) = i := by decide
    simpa only [hc] using congrArg c h

def bot (i : J) : J := (i.1,1,i.2.2)
def sgn (i : J) : ℂ := if i.2.2 = 0 then Complex.I else -Complex.I

set_option maxHeartbeats 0 in
lemma Nv (i : J) : N (v i) =
    if i.1 = 0 ∧ i.2.1 = 0 then sgn i • v (bot i) else 0 := by
  ext j
  rcases i with ⟨a,b,d⟩; rcases j with ⟨e,f,g⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> fin_cases g <;>
    simp [N_apply,v,bot,sgn,Complex.I_mul_I]

lemma p_top (a : Bool) (i : J) (h : i.1 = 0 ∧ i.2.1 = 1) :
    p a i ≤ p a (top i) := by
  have hh : ∀ (a : Bool) (i : J), i.1 = 0 ∧ i.2.1 = 1 → p a i ≤ p a (top i) := by decide
  exact hh a i h

lemma p_bot (a : Bool) (i : J) (h : i.1 = 0 ∧ i.2.1 = 0) :
    p a (bot i) = p a i - 1 := by
  have hh : ∀ (a : Bool) (i : J), i.1 = 0 ∧ i.2.1 = 0 → p a (bot i) = p a i - 1 := by decide
  exact hh a i h

lemma w_bottom (z : ℂ) (i : J) (h : i.1 = 0 ∧ i.2.1 = 1) :
    w z i = w z (top i) + ((star z-z)*sgn i) • T z (v i) := by
  ext j
  rcases i with ⟨a,b,d⟩; rcases j with ⟨e,f,g⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> fin_cases g <;>
    simp at h <;> simp [w,top,T_apply,N_apply,v,sgn] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma gen_mem (u : J → H) (a : Bool) (k : ℤ) (i : J) (h : k ≤ p a i) :
    u i ∈ Submodule.span ℂ (u '' {i | k ≤ p a i}) :=
  Submodule.subset_span ⟨i,h,rfl⟩

lemma span_w (a : Bool) (z : ℂ) (hz : 0 < z.im) (k : ℤ) :
    translated N z (F a) k = Submodule.span ℂ (w z '' {i | k ≤ p a i}) := by
  change (F a k).map (T z) = _
  rw [F, Submodule.map_span, Set.image_image]
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,hi,rfl⟩
  · change T z (v i) ∈ _
    by_cases h : i.1 = 0 ∧ i.2.1 = 1
    · have ht : k ≤ p a (top i) := hi.trans (p_top a i h)
      have hmem := (Submodule.span ℂ (w z '' {i | k ≤ p a i})).sub_mem
        (gen_mem (w z) a k i hi) (gen_mem (w z) a k (top i) ht)
      rw [w_bottom z i h,add_sub_cancel_left] at hmem
      have hn : (star z-z)*sgn i ≠ 0 := by
        apply mul_ne_zero
        · intro he
          have hh := congrArg Complex.im he
          simp [Complex.sub_im,Complex.star_def] at hh
          linarith
        · simp [sgn]; split_ifs <;> simp
      have hh := (Submodule.span ℂ (w z '' {i | k ≤ p a i})).smul_mem (((star z-z)*sgn i)⁻¹) hmem
      rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at hh
      exact hh
    · simpa [w,h] using gen_mem (w z) a k i hi
  · by_cases h : i.1 = 0 ∧ i.2.1 = 1
    · rw [w_bottom z i h]
      apply Submodule.add_mem
      · have ht := gen_mem (T z ∘ v) a k (top i) (hi.trans (p_top a i h))
        simpa [w,top,Function.comp_def] using ht
      · exact Submodule.smul_mem _ _ (gen_mem (T z ∘ v) a k i hi)
    · simpa [w,h,Function.comp_def] using gen_mem (T z ∘ v) a k i hi

lemma orbit (a : Bool) : IsOrbit q N (F a) := by
  refine ⟨?_,?_,0,?_⟩
  · intro k l h
    exact Submodule.span_mono (Set.image_mono (fun i hi => h.trans hi))
  · intro k
    rw [F,Submodule.map_span,Set.image_image,Submodule.span_le]
    rintro _ ⟨i,hi,rfl⟩
    change N (v i) ∈ F a (k-1)
    rw [Nv]
    split_ifs with h
    · apply Submodule.smul_mem
      apply gen_mem
      rw [p_bot a i h]
      change k ≤ p a i at hi
      omega
    · exact Submodule.zero_mem _
  · intro z hz
    let b := basisOfLinearIndependentOfCardEqFinrank (w_ind z hz) (Module.finrank_fintype_fun_eq_card ℂ).symm
    have hb : ⇑b = w z := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    refine ⟨b,c,p a,?_,?_,?_,?_⟩
    · intro i
      rw [hb]
      refine ⟨w_conj z i,?_⟩
      have h : ∀ (a : Bool) (i : J), p a i + p a (c i) = 4 := by decide
      exact h a i
    · intro k
      rw [hb]
      exact span_w a z hz k
    · rw [hb]
      exact w_orth z
    · rw [hb]
      exact w_pos a z hz

def perm : J ≃ J where
  toFun i := ix.symm ((![3,4,5,0,1,2,6,7] : Fin 8 → Fin 8) (ix i))
  invFun i := ix.symm ((![3,4,5,0,1,2,6,7] : Fin 8 → Fin 8) (ix i))
  left_inv := by decide
  right_inv := by decide

lemma rankF (a : Bool) (k : ℤ) :
    finrank ℂ (F a k) = Fintype.card {i : J // k ≤ p a i} := by
  have h := finrank_span_eq_card (v_ind.comp (fun i : {i : J // k ≤ p a i} => i.val) Subtype.val_injective)
  have he : Set.range (v ∘ (fun i : {i : J // k ≤ p a i} => i.val)) = v '' {i | k ≤ p a i} := by
    ext x
    constructor
    · rintro ⟨⟨i,hi⟩,rfl⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [he] at h
  exact h

lemma rank_eq (k : ℤ) : finrank ℂ (F false k) = finrank ℂ (F true k) := by
  rw [rankF, rankF]
  apply Fintype.card_congr (perm.symm.subtypeEquiv _)
  intro i
  have h : ∀ i, p false i = p true (perm.symm i) := by decide
  rw [h]

lemma rankB : h41 N (F true) = 0 := by
  have h : (F true 4).map N = ⊥ := by
    rw [F,Submodule.map_span,Set.image_image]
    apply le_antisymm ?_ bot_le
    rw [Submodule.span_le]
    rintro _ ⟨i,hi,rfl⟩
    change N (v i) ∈ (⊥ : Submodule ℂ H)
    have hh : ∀ i, 4 ≤ p true i → i = (1,0,0) := by decide
    rw [hh i hi,Nv]
    simp
  simp [h41,h]

lemma rankA : 0 < h41 N (F false) := by
  rw [h41,Module.finrank_pos_iff_exists_ne_zero]
  have hm4 : v (0,0,1) ∈ F false 4 := gen_mem v false 4 _ (by decide)
  have hm1 : v (0,0,1) ∈ conjugateSubspace (F false 1) := by
    change conjugateVector (v (0,0,1)) ∈ F false 1
    have h : conjugateVector (v (0,0,1)) = v (0,0,0) := by
      ext j
      rcases j with ⟨a,b,d⟩
      fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [conjugateVector,v,Complex.star_def]
    rw [h]
    exact gen_mem v false 1 _ (by decide)
  refine ⟨⟨N (v (0,0,1)), ⟨⟨_,hm4,rfl⟩,⟨_,hm1,rfl⟩⟩⟩,?_⟩
  intro h
  have hh := congrArg (fun x : H => x (0,1,1)) (congrArg Subtype.val h)
  simp [N_apply,v] at hh

end OMA.P_mo_419898

open OMA.P_mo_419898

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_419898.main := by
  refine ⟨q,m,F false,F true,?_,?_,?_,?_,rank_eq,orbit false,orbit true,?_⟩
  · decide
  · intro x hx
    ext i
    rcases i with ⟨a,b,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases d <;>
      first
      | simpa [pair_apply,Pi.single_apply] using hx (Pi.single (0,1,0) 1)
      | simpa [pair_apply,Pi.single_apply] using hx (Pi.single (0,1,1) 1)
      | simpa [pair_apply,Pi.single_apply] using hx (Pi.single (0,0,0) 1)
      | simpa [pair_apply,Pi.single_apply] using hx (Pi.single (0,0,1) 1)
      | simpa [pair_apply,Pi.single_apply] using hx (Pi.single (1,0,0) 1)
      | simpa [pair_apply,Pi.single_apply] using hx (Pi.single (1,0,1) 1)
      | simpa [pair_apply,Pi.single_apply] using hx (Pi.single (1,1,0) 1)
      | simpa [pair_apply,Pi.single_apply] using hx (Pi.single (1,1,1) 1)
  · change N.comp N = 0
    ext x i
    rcases i with ⟨a,b,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [N_apply,LinearMap.comp_apply]
  · intro x y
    change pairing q (N x) y + pairing q x (N y) = 0
    simp [pair_apply,N_apply]
  · change h41 N (F false) ≠ h41 N (F true)
    rw [rankB]
    exact rankA.ne'
