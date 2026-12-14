import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2_H1_R1
import Mathlib

open Finset
open scoped Classical

open Erdos142

/- A block can be shifted to the initial interval without creating an
arithmetic progression. Use exactly ceil(N/M) blocks in the cover. -/
private lemma block_bound (k M t : ℕ) (F : Finset ℕ)
    (hF : (F : Set ℕ).IsAPOfLengthFree k)
    (part : ∀ x ∈ F, t<x ∧ x ≤ t+M) : F.card ≤ r k M := by
  let f := fun x : ℕ => x-t
  have shift : Set.InjOn f (F : Set ℕ) := by
    intro x hx y hy he
    have := part x hx
    have := part y hy
    dsimp [f] at he
    omega
  rw [← card_image_iff.mpr shift]
  apply le_csSup
  · refine ⟨M,?_⟩
    rintro _ ⟨G,sub,_,rfl⟩
    simpa using card_le_card sub
  refine ⟨F.image f,?_,?_,rfl⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have := part u hu
    exact mem_Icc.mpr (by dsimp [f];omega)
  · rintro T subset ⟨a,d,hcard,eq⟩
    apply hF ((fun i : ℕ => t+i) '' T)
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (subset hx)
      have h := part y hy
      simpa [f,Nat.add_sub_of_le h.1.le] using hy
    refine ⟨t+a,d,?_,?_⟩
    · have mono : Set.InjOn (fun i : ℕ => t+i) T := fun _ _ _ _ h => Nat.add_left_cancel h
      exact (ENat.card_image_of_injOn mono).trans hcard
    · rw [eq]
      ext y
      constructor
      · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
        exact ⟨j,hj,add_assoc ..⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨_,⟨j,hj,rfl⟩,(add_assoc ..).symm⟩

private lemma cover_bound (k M N : ℕ) (hm : 0<M) :
    r k N ≤ ((N-1)/M+1) * r k M := by
  apply csSup_le'
  rintro _ ⟨S,sub,free,rfl⟩
  let idx := fun x : ℕ => (x-1)/M
  let Q := range ((N-1)/M+1)
  have all : S.filter (fun x => idx x ∈ Q) = S := by
    apply filter_true_of_mem
    intro x hx
    have ub := (mem_Icc.mp (sub hx)).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right ub 1)))
  have blocks (i : ℕ) : (S.filter (fun x => idx x=i)).card ≤ r k M := by
    apply block_bound k M (i*M)
    · exact fun T ht hp => free T (fun x hx => (mem_filter.mp (ht hx)).1) hp
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    have lo := (mem_Icc.mp (sub h)).1
    rw [← e]
    dsimp only [idx]
    have left := Nat.div_mul_le_self (x-1) M
    have right := Nat.lt_mul_div_succ (x-1) hm
    rw [mul_comm,Nat.add_mul,one_mul] at right
    omega
  have count := sum_card_fiberwise_eq_card_filter S Q idx
  rw [all] at count
  calc
    S.card ≤ ∑ _ ∈ Q, r k M := count.ge.trans (sum_le_sum fun i _ => blocks i)
    _ = _ := by rw [sum_const,smul_eq_mul,show Q.card = _ from card_range _]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R2_H1_R1.H2 := by
  intro k M N _ hm h
  have bd : M*((N-1)/M+1) ≤ 2*N := by
    rw [mul_add,mul_one,mul_comm M]
    have := Nat.div_mul_le_self (N-1) M
    omega
  have a := Nat.mul_le_mul_left M (cover_bound k M N hm)
  rw [← mul_assoc] at a
  exact a.trans (Nat.mul_le_mul_right _ bd)
