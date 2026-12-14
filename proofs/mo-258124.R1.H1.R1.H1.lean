import OMAReductions.R_mo_258124_R1_H1_R1
import Mathlib

-- Step mo-258124.R1.H1.R1.H1: hypothesis H1 of reduction mo-258124.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_258124


namespace OMA.AuxStep
open Matrix
variable {D : Type} [DivisionRing D] {m : ℕ}
abbrev Mat (m : ℕ) (D : Type) := Matrix (Fin m) (Fin m) D

def Reach (X A : Mat m D) : Prop :=
  (∃ B, A * B = 1) ∧ ∃ L : List (Mat m D),
    (∀ T ∈ L, ∃ i j c, i ≠ j ∧ T = 1 + single i j c) ∧ X * L.prod = A

def Clean (s : Finset (Fin m)) (A : Mat m D) : Prop :=
  ∀ i ∈ s, A i i ≠ 0 ∧ ∀ j, i ≠ j → A i j = 0

variable {X A : Mat m D} {s : Finset (Fin m)} {k : Fin m}

lemma changeCol (h : Reach X A) (hs : Clean s A) {i j : Fin m}
    (hi : i ∉ s) (ne : i ≠ j) (c : D) :
    ∃ M, Reach X M ∧ Clean s M ∧ (∀ a, M a j = A a j + A a i * c) ∧
      ∀ a b, b ≠ j → M a b = A a b := by
  let T : Mat m D := 1 + single i j c
  have same : ∀ a, (A * T) a j = A a j + A a i * c := by
    intro a
    simp [T, mul_add]
  have diff : ∀ a b, b ≠ j → (A * T) a b = A a b := by
    intro a b hb
    simp [T, mul_add, mul_single_apply_of_ne c i j a b hb]
  refine ⟨A * T, ?_, ?_, same, diff⟩
  · obtain ⟨⟨B,hB⟩,L,g,r⟩ := h
    have inv : T * (1 + single i j (-c)) = 1 := by
      simp [T, mul_add, add_mul, ne.symm, ← Matrix.single_neg, add_assoc]
    refine ⟨⟨(1 + single i j (-c)) * B, by rw [mul_assoc, ← mul_assoc T, inv, one_mul, hB]⟩,
      L ++ [T], ?_, by rw [List.prod_append, List.prod_singleton, ← mul_assoc, r]⟩
    intro U hu
    rcases List.mem_append.mp hu with hu | hu
    · exact g U hu
    · exact ⟨i,j,c,ne,List.mem_singleton.mp hu⟩
  · intro a ha
    have row : ∀ b, (A * T) a b = A a b := by
      intro b
      by_cases e : b = j
      · subst b
        rw [same, (hs a ha).2 i (by rintro rfl; contradiction), zero_mul, add_zero]
      exact diff a b e
    simp only [row]
    exact hs a ha

lemma pivot (h : Reach X A) (hs : Clean s A) (hk : k ∉ s) :
    ∃ M, Reach X M ∧ Clean s M ∧ M k k ≠ 0 := by
  by_cases e : A k k = 0
  · obtain ⟨B,hB⟩ := h.1
    have entry (i : Fin m) : ∑ j, A i j * B j k = (1 : Mat m D) i k := by
      rw [← hB, mul_apply]
    have ex : ∃ i, i ∉ s ∧ A k i ≠ 0 := by
      by_contra! hn
      have z := entry k
      rw [one_apply_eq, Finset.sum_eq_zero] at z
      · exact zero_ne_one z
      intro i _
      by_cases hi : i ∈ s
      · have w := entry i
        rw [one_apply_ne (show i ≠ k by rintro rfl; contradiction),
          Finset.sum_eq_single i] at w
        · rw [(mul_eq_zero.mp w).resolve_left (hs i hi).1, mul_zero]
        · intro j _ hj
          rw [(hs i hi).2 j hj.symm, zero_mul]
        · simp
      rw [hn i hi, zero_mul]
    obtain ⟨i,hi,hn⟩ := ex
    obtain ⟨M,r,g,f,_⟩ := changeCol h hs hi (show i ≠ k by rintro rfl; contradiction) 1
    exact ⟨M,r,g,by simpa [f,e] using hn⟩
  exact ⟨A,h,hs,e⟩

lemma clearRow (h : Reach X A) (hs : Clean s A) (hk : k ∉ s) (p : A k k ≠ 0)
    (t : Finset (Fin m)) :
    ∃ M, Reach X M ∧ Clean s M ∧ M k k ≠ 0 ∧ ∀ j ∈ t, k ≠ j → M k j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨A,h,hs,p,by simp⟩
  | @insert j t hj ih =>
    obtain ⟨B,r,g,q,z⟩ := ih
    by_cases ne : k = j
    · subst j
      refine ⟨B,r,g,q,fun b hb nb => z b ?_ nb⟩
      exact (Finset.mem_insert.mp hb).resolve_left nb.symm
    obtain ⟨M,u,v,f,d⟩ := changeCol r g hk ne (-(B k k)⁻¹ * B k j)
    refine ⟨M,u,v,by rwa [d k k ne],?_⟩
    intro b hb nb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [f, ← mul_assoc, mul_neg, mul_inv_cancel₀ q, neg_mul, one_mul, add_neg_cancel]
    · rw [d k b (by rintro rfl; contradiction), z b hb nb]

lemma reduceRows (Y : (Mat m D)ˣ) (t : Finset (Fin m)) :
    ∃ M, Reach Y.val M ∧ Clean t M := by
  induction t using Finset.induction_on with
  | empty => exact ⟨Y.val,⟨⟨Y.inv,Y.val_inv⟩,[],by simp,by simp⟩,by simp [Clean]⟩
  | @insert i t hi ih =>
    obtain ⟨A,r,g⟩ := ih
    obtain ⟨B,u,v,p⟩ := pivot r g hi
    obtain ⟨M,w,c,q,z⟩ := clearRow u v hi p Finset.univ
    refine ⟨M,w,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨q,fun b => z b (Finset.mem_univ b)⟩
    exact c j hj

end OMA.AuxStep

theorem OMA.solution : OMA.R_mo_258124_R1_H1_R1.H1 := by
  intro D _ m _ X
  obtain ⟨M,⟨_,L,g,r⟩,h⟩ := OMA.AuxStep.reduceRows X Finset.univ
  have row := fun i => h i (Finset.mem_univ i)
  refine ⟨fun i => Units.mk0 _ (row i).1,L,g,?_⟩
  rw [r]
  ext i j
  by_cases e : i = j
  · subst j
    simp
  rw [Matrix.diagonal_apply_ne _ e, (row i).2 j e]
