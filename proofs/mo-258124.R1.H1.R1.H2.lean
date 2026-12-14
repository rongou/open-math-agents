import OMAReductions.R_mo_258124_R1_H1_R1
import Mathlib

-- Step mo-258124.R1.H1.R1.H2: hypothesis H2 of reduction mo-258124.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_258124


namespace OMA.AuxStep
open Matrix Polynomial
variable {D : Type} [DivisionRing D] {m : ℕ}

abbrev Mat (D : Type) [DivisionRing D] (m : ℕ) := Matrix (Fin m) (Fin m) (Polynomial D)

def Reach (X A : Mat D m) : Prop :=
  (∃ B, A * B = 1) ∧ ∃ L : List (Mat D m),
    (∀ T ∈ L, ∃ (i j : Fin m) (c : Polynomial D), i ≠ j ∧ T = 1 + single i j c) ∧ X * L.prod = A

def Clean (s : Finset (Fin m)) (A : Mat D m) : Prop :=
  ∀ k ∈ s, IsUnit (A k k) ∧ ∀ j, k ≠ j → A k j = 0

noncomputable def op (A : Mat D m) (i j : Fin m) (c : Polynomial D) : Mat D m :=
  A * (1 + single i j c)

lemma same (A : Mat D m) (i j k : Fin m) (c : Polynomial D) :
    op A i j c k j = A k j + A k i * c := by
  simp [op, mul_add]

lemma other (A : Mat D m) (i j k l : Fin m) (c : Polynomial D) (h : l ≠ j) :
    op A i j c k l = A k l := by
  simp [op, mul_add, h]

variable {X A : Mat D m} {s : Finset (Fin m)} {i j : Fin m}

lemma step (hr : Reach X A) (hs : Clean s A) (hi : i ∉ s) (h : i ≠ j)
    (c : Polynomial D) : Reach X (op A i j c) ∧ Clean s (op A i j c) := by
  obtain ⟨⟨B,hB⟩,L,hL,e⟩ := hr
  refine ⟨⟨⟨(1 + single i j (-c)) * B, ?_⟩, L ++ [1 + single i j c], ?_, ?_⟩, ?_⟩
  · have eq : (1 + single i j c : Mat D m) * (1 + single i j (-c)) = 1 := by
      simp [mul_add, add_mul, h.symm, ← Matrix.single_neg, add_assoc]
    rw [op, mul_assoc A, ← mul_assoc (1 + single i j c), eq, one_mul, hB]
  · intro T ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hL T ht
    · exact ⟨i,j,c,h,List.mem_singleton.mp ht⟩
  · rw [List.prod_append, List.prod_singleton, ← mul_assoc, e, op]
  · intro k hk
    have eq (l : Fin m) : op A i j c k l = A k l := by
      by_cases hl : l = j
      · subst l
        rw [same, (hs k hk).2 i (by rintro rfl; contradiction), zero_mul, add_zero]
      exact other _ _ _ _ _ _ hl
    simp only [eq]
    exact hs k hk

lemma transfer (hr : Reach X A) (hs : Clean s A) (hi : i ∉ s) (hj : j ∉ s) :
    ∃ B, Reach X B ∧ Clean s B ∧ B i i = A i j := by
  by_cases h : i = j
  · subst j
    exact ⟨A,hr,hs,rfl⟩
  obtain ⟨r,t⟩ := step hr hs hi h (-1)
  obtain ⟨r',t'⟩ := step r t hj (Ne.symm h) 1
  exact ⟨_,r',t',by rw [same, other _ _ _ _ _ _ h, same]; simp⟩

lemma divide (p q : Polynomial D) (hq : q ≠ 0) :
    ∃ c, (p + q * c).degree < q.degree := by
  let a := C q.leadingCoeff⁻¹
  have hm : Monic (q * a) := by
    unfold Monic a
    rw [leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hq)]
  refine ⟨-(a * (p /ₘ (q * a))), ?_⟩
  rw [mul_neg, ← mul_assoc, ← sub_eq_add_neg, ← eq_sub_of_add_eq (modByMonic_add_div p (q * a))]
  exact (degree_modByMonic_lt p hm).trans_le
    ((degree_mul_le q a).trans (by simp [a]))

lemma sum_one (hr : Reach X A) (hs : Clean s A) (hi : i ∉ s) :
    ∃ b : Fin m → Polynomial D, (∀ k ∈ s, b k = 0) ∧ ∑ k, A i k * b k = 1 := by
  obtain ⟨B,hB⟩ := hr.1
  refine ⟨fun k => B k i, ?_, by rw [← Matrix.mul_apply, hB, Matrix.one_apply_eq]⟩
  intro k hk
  have e := congrArg (fun M : Mat D m => M k i) hB
  have hki : k ≠ i := by rintro rfl; contradiction
  change (A * B) k i = (1 : Mat D m) k i at e
  rw [Matrix.one_apply_ne hki, Matrix.mul_apply, Finset.sum_eq_single k] at e
  · exact (mul_eq_zero.mp e).resolve_left (hs k hk).1.ne_zero
  · intro l _ hl
    rw [(hs k hk).2 l hl.symm, zero_mul]
  · simp

lemma pivot (hr : Reach X A) (hs : Clean s A) (hi : i ∉ s) :
    ∃ B, Reach X B ∧ Clean s B ∧ IsUnit (B i i) := by
  classical
  let S : Set (WithBot ℕ) := {d | ∃ B, Reach X B ∧ Clean s B ∧ B i i ≠ 0 ∧ (B i i).degree = d}
  have hn : S.Nonempty := by
    obtain ⟨b,hb,e⟩ := sum_one hr hs hi
    have ex : ∃ j, j ∉ s ∧ A i j ≠ 0 := by
      by_contra! h
      have z (k : Fin m) : A i k * b k = 0 := by
        by_cases hk : k ∈ s
        · rw [hb k hk, mul_zero]
        rw [h k hk, zero_mul]
      simp [z] at e
    obtain ⟨j,hj,hz⟩ := ex
    obtain ⟨B,r,t,g⟩ := transfer hr hs hi hj
    exact ⟨_,B,r,t,by rw [g]; exact hz,rfl⟩
  obtain ⟨B,r,t,hz,hd⟩ := wellFounded_lt.min_mem S hn
  refine ⟨B,r,t,?_⟩
  obtain ⟨b,hb,e⟩ := sum_one r t hi
  have div : B i i ∣ (1 : Polynomial D) := by
    rw [← e]
    apply Finset.dvd_sum
    intro j _
    by_cases hj : j ∈ s
    · rw [hb j hj, mul_zero]
      exact dvd_zero _
    apply dvd_mul_of_dvd_left
    by_cases h : i = j
    · subst j
      exact dvd_refl _
    obtain ⟨c,hc⟩ := divide (B i j) (B i i) hz
    obtain ⟨r',t'⟩ := step r t hi h c
    obtain ⟨C,u,v,g⟩ := transfer r' t' hi hj
    rw [same] at g
    have z : C i i = 0 := by
      by_contra he
      have mem : (C i i).degree ∈ S := ⟨C,u,v,he,rfl⟩
      have le := wellFounded_lt.min_le mem
      rw [← hd, g] at le
      exact hc.not_ge le
    rw [g] at z
    exact ⟨-c, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left z⟩
  obtain ⟨a,ha⟩ := div
  exact IsUnit.of_mul_eq_one a ha.symm

lemma clearRow (hr : Reach X A) (hs : Clean s A) (hi : i ∉ s) (hu : IsUnit (A i i))
    (f : Finset (Fin m)) :
    ∃ B, Reach X B ∧ Clean s B ∧ IsUnit (B i i) ∧ ∀ j ∈ f, i ≠ j → B i j = 0 := by
  induction f using Finset.induction_on with
  | empty => exact ⟨A,hr,hs,hu,by simp⟩
  | @insert j f hj ih =>
    obtain ⟨B,r,t,u,e⟩ := ih
    by_cases h : i = j
    · subst j
      exact ⟨B,r,t,u,fun k hk hn => e k ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hn)) hn⟩
    obtain ⟨a,ha⟩ := u
    let c := -((↑a⁻¹ : Polynomial D) * B i j)
    obtain ⟨r',t'⟩ := step r t hi h c
    refine ⟨_,r',t',by rw [other _ _ _ _ _ _ h, ← ha]; exact a.isUnit,?_⟩
    intro k hk hn
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [same, ← ha]
      simp [c, ← mul_assoc]
    rw [other _ _ _ _ _ _ (by rintro rfl; contradiction), e k hk hn]

lemma reduceRows (x : (Mat D m)ˣ) (s : Finset (Fin m)) :
    ∃ B, Reach (x : Mat D m) B ∧ Clean s B := by
  induction s using Finset.induction_on with
  | empty => exact ⟨(x : Mat D m),⟨⟨↑x⁻¹,x.val_inv⟩,[],by simp,by simp⟩,by simp [Clean]⟩
  | @insert i s hi ih =>
    obtain ⟨A,r,t⟩ := ih
    obtain ⟨B,u,v,h⟩ := pivot r t hi
    obtain ⟨C,w,z,g,e⟩ := clearRow u v hi h Finset.univ
    refine ⟨C,w,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨g,fun j => e j (Finset.mem_univ _)⟩
    exact z k hk

end OMA.AuxStep

theorem OMA.solution : OMA.R_mo_258124_R1_H1_R1.H2 := by
  intro D _ m _ x
  obtain ⟨B,⟨_,L,hL,hB⟩,t⟩ := OMA.AuxStep.reduceRows x Finset.univ
  have u := fun i => (t i (Finset.mem_univ _)).1
  refine ⟨fun i => (u i).unit,L,hL,?_⟩
  rw [hB]
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · subst j
    rfl
  · exact (t i (Finset.mem_univ _)).2 j ‹_›
