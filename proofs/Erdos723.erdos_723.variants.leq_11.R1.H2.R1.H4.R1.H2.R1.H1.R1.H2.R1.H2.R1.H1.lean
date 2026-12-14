import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

/-! Classification of pair-only heavy-line graphs on six vertices with at least eleven edges. -/

namespace Erdos723PairOnlyClassify

open Finset
open scoped BigOperators

private def l0 : List (Fin 6) := [0,1,2,3,4,5]

private def allPairs : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)]

private def other2a : List (Fin 6 × Fin 6) := [(1,2), (0,3), (1,3), (2,3), (0,4), (1,4), (2,4), (3,4), (0,5), (1,5), (2,5), (3,5), (4,5)]
private def other2b : List (Fin 6 × Fin 6) := [(0,2), (1,2), (0,3), (1,3), (0,4), (1,4), (2,4), (3,4), (0,5), (1,5), (2,5), (3,5), (4,5)]

private def targets18 : List (List Nat) :=
  [[3,5,6,9,10,12,17,18,20,33,40],[3,5,6,9,10,12,17,18,33,34,48],[3,5,6,9,10,12,17,18,33,36,48],
   [3,5,6,9,10,12,17,18,20,24,33],[3,5,6,9,10,12,17,18,20,33,34],[3,5,6,9,10,12,17,18,20,40,48],
   [3,5,6,9,10,12,17,18,36,40,48],[3,5,6,9,10,17,18,33,36,40,48],[3,5,6,9,10,17,20,24,34,36,40],
   [3,5,6,9,10,12,17,18,20,24,33,34],[3,5,6,9,10,12,17,18,20,33,34,36],[3,5,6,9,10,12,17,18,20,33,34,40],
   [3,5,6,9,10,12,17,18,20,33,40,48],[3,5,6,9,10,17,20,24,34,36,40,48],[3,5,6,9,10,12,17,18,20,24,33,34,36],
   [3,5,6,9,10,12,17,18,20,33,34,40,48],[3,5,6,9,10,12,17,18,20,24,33,34,36,40],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]]

private def wit2a : List (List (List (Fin 6) × Nat)) := [
  [([3,4,5,0,1,2], 10), ([5,3,4,2,0,1], 4), ([3,5,4,2,0,1], 4), ([3,4,5,2,0,1], 4), ([5,3,4,0,2,1], 4), ([3,5,4,0,2,1], 4), ([3,4,5,0,2,1], 4), ([2,3,4,1,5,0], 7), ([5,3,4,0,1,2], 4), ([3,5,4,0,1,2], 4), ([3,4,5,0,1,2], 4), ([2,3,4,1,0,5], 7), ([2,3,4,0,1,5], 7), ([3,4,5,0,1,2], 10)],
  [(l0, 0), ([5,2,3,4,0,1], 9), ([5,3,2,4,0,1], 4), ([5,2,3,4,0,1], 4), ([5,1,2,3,4,0], 3), ([5,4,1,2,3,0], 0), ([5,1,4,2,3,0], 0), ([5,1,2,4,3,0], 0), ([5,1,2,3,0,4], 3), ([5,4,1,2,0,3], 0), ([5,1,4,2,0,3], 0), ([5,1,2,4,0,3], 0), ([5,0,1,2,3,4], 5), ([5,2,3,4,0,1], 9)],
  [(l0, 0), (l0, 0), ([4,5,3,2,0,1], 11), ([2,4,5,3,0,1], 1), ([5,4,1,3,2,0], 0), ([4,5,3,1,2,0], 0), ([3,4,5,2,1,0], 2), ([4,3,2,5,1,0], 2), ([5,4,1,3,0,2], 0), ([4,5,3,1,0,2], 0), ([3,4,5,2,0,1], 2), ([4,3,2,5,0,1], 2), ([4,5,1,0,2,3], 8), ([4,5,3,2,0,1], 11)],
  [(l0, 0), (l0, 0), (l0, 0), ([4,3,5,2,0,1], 11), ([5,1,4,3,2,0], 0), ([3,4,5,1,2,0], 2), ([4,3,5,1,2,0], 0), ([4,2,3,5,1,0], 2), ([5,1,4,3,0,2], 0), ([3,4,5,1,0,2], 2), ([4,3,5,1,0,2], 0), ([4,2,3,5,0,1], 2), ([4,1,5,0,2,3], 8), ([4,3,5,2,0,1], 11)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), ([5,2,3,0,4,1], 9), ([5,3,2,0,4,1], 4), ([5,2,3,0,4,1], 4), ([5,1,2,3,4,0], 0), ([5,1,2,0,3,4], 3), ([5,4,1,0,2,3], 0), ([5,1,4,0,2,3], 0), ([5,0,1,3,2,4], 5), ([5,1,2,0,4,3], 0), ([5,2,3,0,4,1], 9)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([4,5,3,0,2,1], 11), ([2,4,5,0,3,1], 1), ([4,3,2,1,5,0], 2), ([5,4,1,0,3,2], 0), ([4,5,3,0,1,2], 0), ([3,4,5,0,2,1], 2), ([4,5,1,2,0,3], 8), ([4,3,2,0,5,1], 2), ([4,5,3,0,2,1], 11)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([4,3,5,0,2,1], 11), ([4,2,3,1,5,0], 2), ([5,1,4,0,3,2], 0), ([3,4,5,0,1,2], 2), ([4,3,5,0,1,2], 0), ([4,1,5,2,0,3], 8), ([4,2,3,0,5,1], 2), ([4,3,5,0,2,1], 11)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([5,1,2,3,4,0], 12), ([5,0,1,3,4,2], 5), ([4,5,1,2,3,0], 8), ([4,1,5,2,3,0], 8), ([4,2,3,5,0,1], 6), ([4,2,3,0,5,1], 6), ([5,1,2,3,4,0], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([5,2,3,0,1,4], 9), ([5,3,2,0,1,4], 4), ([5,2,3,0,1,4], 4), ([5,1,2,3,0,4], 0), ([5,1,2,0,3,4], 0), ([5,2,3,0,1,4], 9)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([4,5,3,0,1,2], 11), ([2,4,5,0,1,3], 1), ([4,3,2,1,0,5], 2), ([4,3,2,0,1,5], 2), ([4,5,3,0,1,2], 11)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([4,3,5,0,1,2], 11), ([4,2,3,1,0,5], 2), ([4,2,3,0,1,5], 2), ([4,3,5,0,1,2], 11)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([5,1,2,3,0,4], 12), ([4,2,3,0,1,5], 6), ([5,1,2,3,0,4], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([5,1,2,0,3,4], 12), ([5,1,2,0,3,4], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([5,3,4,0,1,2], 14)]
]

private def wit2b : List (List (List (Fin 6) × Nat)) := [
  [([4,3,5,2,0,1], 11), ([3,4,5,2,0,1], 4), ([5,2,3,4,0,1], 4), ([2,4,5,3,0,1], 1), ([5,1,4,3,2,0], 0), ([3,4,5,1,2,0], 2), ([4,3,5,1,2,0], 0), ([4,2,3,5,1,0], 2), ([5,1,4,3,0,2], 0), ([3,4,5,1,0,2], 2), ([4,3,5,1,0,2], 0), ([4,2,3,5,0,1], 2), ([4,1,5,0,2,3], 8), ([4,3,5,2,0,1], 11)],
  [(l0, 0), ([2,5,4,3,0,1], 11), ([2,4,3,5,0,1], 1), ([2,5,3,4,0,1], 4), ([4,3,5,1,2,0], 2), ([1,5,4,3,2,0], 0), ([3,4,5,1,2,0], 0), ([1,5,3,4,2,0], 2), ([4,3,5,1,0,2], 2), ([1,5,4,3,0,2], 0), ([3,4,5,1,0,2], 0), ([1,5,3,4,0,2], 2), ([0,5,4,1,2,3], 8), ([2,5,4,3,0,1], 11)],
  [(l0, 0), (l0, 0), ([4,3,2,5,0,1], 11), ([3,4,2,5,0,1], 4), ([5,1,3,4,2,0], 0), ([3,4,1,5,2,0], 2), ([4,2,5,3,1,0], 2), ([4,3,1,5,2,0], 0), ([5,1,3,4,0,2], 0), ([3,4,1,5,0,2], 2), ([4,2,5,3,0,1], 2), ([4,3,1,5,0,2], 0), ([4,1,0,5,2,3], 8), ([4,3,2,5,0,1], 11)],
  [(l0, 0), (l0, 0), (l0, 0), ([2,5,3,4,0,1], 11), ([4,3,1,5,2,0], 2), ([1,5,3,4,2,0], 0), ([1,5,4,3,2,0], 2), ([3,4,1,5,2,0], 0), ([4,3,1,5,0,2], 2), ([1,5,3,4,0,2], 0), ([1,5,4,3,0,2], 2), ([3,4,1,5,0,2], 0), ([0,5,1,4,2,3], 8), ([2,5,3,4,0,1], 11)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), ([5,1,3,4,2,0], 12), ([2,3,1,5,4,0], 7), ([4,2,5,1,3,0], 2), ([4,2,1,5,3,0], 2), ([5,0,3,4,1,2], 5), ([4,5,2,3,1,0], 8), ([4,2,5,0,3,1], 6), ([4,2,0,5,3,1], 6), ([4,1,2,3,5,0], 8), ([5,1,3,4,2,0], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([1,5,3,4,2,0], 12), ([1,5,4,2,3,0], 2), ([1,5,2,4,3,0], 2), ([4,5,2,3,0,1], 8), ([0,5,3,4,1,2], 5), ([0,5,4,2,1,3], 6), ([0,5,2,4,1,3], 6), ([0,5,2,3,4,1], 8), ([1,5,3,4,2,0], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([3,4,5,1,2,0], 12), ([1,5,2,3,4,0], 7), ([4,2,5,0,1,3], 6), ([0,5,4,2,3,1], 6), ([3,4,5,0,1,2], 5), ([2,3,4,5,1,0], 8), ([2,3,4,1,5,0], 8), ([3,4,5,1,2,0], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([3,4,1,5,2,0], 12), ([4,2,0,5,1,3], 6), ([0,5,2,4,3,1], 6), ([2,3,4,5,0,1], 8), ([3,4,0,5,1,2], 5), ([2,3,0,5,4,1], 8), ([3,4,1,5,2,0], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([5,1,3,4,0,2], 12), ([2,3,1,5,0,4], 7), ([4,2,5,1,0,3], 2), ([4,2,1,5,0,3], 2), ([4,1,2,3,0,5], 8), ([5,1,3,4,0,2], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([1,5,3,4,0,2], 12), ([1,5,4,2,0,3], 2), ([1,5,2,4,0,3], 2), ([0,5,2,3,1,4], 8), ([1,5,3,4,0,2], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([3,4,5,1,0,2], 12), ([1,5,2,3,0,4], 7), ([2,3,4,1,0,5], 8), ([3,4,5,1,0,2], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([3,4,1,5,0,2], 12), ([2,3,0,5,1,4], 8), ([3,4,1,5,0,2], 12)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([0,5,1,4,2,3], 13), ([0,5,1,4,2,3], 13)],
  [(l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), (l0, 0), ([2,5,3,4,0,1], 15)]
]

private def applyPermList (p : List (Fin 6)) (a : Fin 6) : Fin 6 :=
  p.getD a.val 0

private def isPerm6 (p : List (Fin 6)) : Bool :=
  (List.finRange 6).all fun y => (List.finRange 6).any fun x => applyPermList p x == y

private def sameNatSet (l1 l2 : List Nat) : Bool :=
  l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)

private def pairCode (p : List (Fin 6)) (ab : Fin 6 × Fin 6) : Nat :=
  (2 : Nat) ^ (applyPermList p ab.1).val + (2 : Nat) ^ (applyPermList p ab.2).val

private def rem2a (x y : Fin 14) : List (Fin 6 × Fin 6) :=
  (List.finRange 13).filterMap fun k =>
    if k.val == x.val || k.val == y.val then none else some (other2a.getD k.val (0, 1))

private def rem2b (x y : Fin 14) : List (Fin 6 × Fin 6) :=
  (List.finRange 13).filterMap fun k =>
    if k.val == x.val || k.val == y.val then none else some (other2b.getD k.val (0, 1))

private def checkEntry (L : List (Fin 6 × Fin 6)) (w : List (Fin 6) × Nat) : Bool :=
  w.2 < 18 && isPerm6 w.1 && sameNatSet (L.map (pairCode w.1)) (targets18.getD w.2 [])

private lemma check_all_2a :
    (List.finRange 14).all (fun x =>
      (List.finRange 14).all fun y =>
        if x.val ≤ y.val then checkEntry (rem2a x y) ((wit2a.getD x.val []).getD y.val ([], 0))
        else true) = true := by
  decide +kernel

private lemma check_all_2b :
    (List.finRange 14).all (fun x =>
      (List.finRange 14).all fun y =>
        if x.val ≤ y.val then checkEntry (rem2b x y) ((wit2b.getD x.val []).getD y.val ([], 0))
        else true) = true := by
  decide +kernel

private lemma check_one :
    checkEntry (allPairs.filter (· != (0, 1))) ([4,5,0,1,2,3], 16) = true := by
  decide +kernel

private lemma check_zero :
    checkEntry allPairs (l0, 17) = true := by
  decide +kernel

private lemma isPerm6_bijective (p : List (Fin 6)) (h : isPerm6 p = true) :
    Function.Bijective (applyPermList p) := by
  have hsurj : Function.Surjective (applyPermList p) := by
    intro y
    have hy : y ∈ List.finRange 6 := List.mem_finRange y
    simp only [isPerm6, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨x, _, hx⟩ := h y hy
    exact ⟨x, hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma sameNatSet_toFinset (l1 l2 : List Nat) (h : sameNatSet l1 l2 = true) :
    l1.toFinset = l2.toFinset := by
  simp only [sameNatSet, Bool.and_eq_true, List.all_eq_true] at h
  ext n
  simp only [List.mem_toFinset]
  exact ⟨fun hn => by simpa using h.1 n hn, fun hn => by simpa using h.2 n hn⟩

private lemma pairList_image_eq (L : List (Fin 6 × Fin 6)) (hL : ∀ ab ∈ L, ab.1 ≠ ab.2)
    (p : List (Fin 6)) (hp : isPerm6 p = true) :
    let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (applyPermList p) (isPerm6_bijective p hp)
    ((L.map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset.image
      fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) =
      (L.map (pairCode p)).toFinset := by
  intro e
  ext n
  simp only [mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨X, ⟨ab, hab, rfl⟩, rfl⟩
    refine ⟨ab, hab, ?_⟩
    have hne : applyPermList p ab.1 ≠ applyPermList p ab.2 := e.injective.ne (hL ab hab)
    simp [Finset.map_insert, pairCode, e, Finset.sum_pair hne]
  · rintro ⟨ab, hab, rfl⟩
    refine ⟨{ab.1, ab.2}, ⟨ab, hab, rfl⟩, ?_⟩
    have hne : applyPermList p ab.1 ≠ applyPermList p ab.2 := e.injective.ne (hL ab hab)
    simp [Finset.map_insert, pairCode, e, Finset.sum_pair hne]

private lemma image_comp_perm (F : Finset (Finset (Fin 6))) (e0 e1 : Equiv.Perm (Fin 6)) :
    (F.image fun X => ∑ a ∈ X.map (e0.trans e1).toEmbedding, (2 : Nat)^a.val) =
    ((F.image fun X => X.map e0.toEmbedding).image fun X => ∑ a ∈ X.map e1.toEmbedding, (2 : Nat)^a.val) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro X _
  simp

private lemma exists_perm_two (a b : Fin 6) (hab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin 6), e a = 0 ∧ e b = 1 := by
  let e1 : Equiv.Perm (Fin 6) := Equiv.swap a 0
  have hb0 : e1 b ≠ 0 := by
    intro h
    exact hab (e1.injective (by simp [e1, h]))
  let e2 : Equiv.Perm (Fin 6) := Equiv.swap (e1 b) 1
  refine ⟨e1.trans e2, ?_, ?_⟩
  · simp [e1, e2, Equiv.swap_apply_of_ne_of_ne hb0.symm (by decide : (0 : Fin 6) ≠ 1)]
  · simp [e2]

private lemma exists_perm_three (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Equiv.Perm (Fin 6), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  obtain ⟨e1, ha, hb⟩ := exists_perm_two a b hab
  have hc0 : e1 c ≠ 0 := by intro h; exact hac (e1.injective (ha.trans h.symm))
  have hc1 : e1 c ≠ 1 := by intro h; exact hbc (e1.injective (hb.trans h.symm))
  let e2 : Equiv.Perm (Fin 6) := Equiv.swap (e1 c) 2
  refine ⟨e1.trans e2, ?_, ?_, ?_⟩
  · simp [e2, ha, Equiv.swap_apply_of_ne_of_ne hc0.symm (by decide : (0 : Fin 6) ≠ 2)]
  · simp [e2, hb, Equiv.swap_apply_of_ne_of_ne hc1.symm (by decide : (1 : Fin 6) ≠ 2)]
  · simp [e2]

private lemma exists_perm_four (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e : Equiv.Perm (Fin 6), e a = 0 ∧ e b = 1 ∧ e c = 2 ∧ e d = 3 := by
  obtain ⟨e1, ha, hb, hc⟩ := exists_perm_three a b c hab hac hbc
  have hd0 : e1 d ≠ 0 := by intro h; exact had (e1.injective (ha.trans h.symm))
  have hd1 : e1 d ≠ 1 := by intro h; exact hbd (e1.injective (hb.trans h.symm))
  have hd2 : e1 d ≠ 2 := by intro h; exact hcd (e1.injective (hc.trans h.symm))
  let e2 : Equiv.Perm (Fin 6) := Equiv.swap (e1 d) 3
  refine ⟨e1.trans e2, ?_, ?_, ?_, ?_⟩
  · simp [e2, ha, Equiv.swap_apply_of_ne_of_ne hd0.symm (by decide : (0 : Fin 6) ≠ 3)]
  · simp [e2, hb, Equiv.swap_apply_of_ne_of_ne hd1.symm (by decide : (1 : Fin 6) ≠ 3)]
  · simp [e2, hc, Equiv.swap_apply_of_ne_of_ne hd2.symm (by decide : (2 : Fin 6) ≠ 3)]
  · simp [e2]

private lemma allPairs_ne : ∀ ab ∈ allPairs, ab.1 ≠ ab.2 := by decide
private lemma other2a_ne : ∀ ab ∈ other2a, ab.1 ≠ ab.2 := by decide
private lemma other2b_ne : ∀ ab ∈ other2b, ab.1 ≠ ab.2 := by decide

private lemma allPairsSet_eq_powersetCard :
    (allPairs.map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset =
      Finset.powersetCard 2 (univ : Finset (Fin 6)) := by
  have hMem : ∀ a b : Fin 6, a ≠ b → (a, b) ∈ allPairs ∨ (b, a) ∈ allPairs := by
    intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
  ext X
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨ab, hab, rfl⟩
    exact Finset.card_pair (allPairs_ne ab hab)
  · intro hXc
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hXc
    rcases hMem a b hab with h | h
    · exact ⟨(a, b), h, rfl⟩
    · exact ⟨(b, a), h, by simp [pair_comm]⟩

private lemma rem_subset_ne (L : List (Fin 6 × Fin 6)) (hLen : L.length = 13) (hL : ∀ ab ∈ L, ab.1 ≠ ab.2)
    (x y : Fin 14) :
    ∀ ab ∈ (List.finRange 13).filterMap (fun k => if k.val == x.val || k.val == y.val then none else some (L.getD k.val (0, 1))),
      ab.1 ≠ ab.2 := by
  intro ab hab
  simp only [List.mem_filterMap, List.mem_finRange, true_and] at hab
  rcases hab with ⟨k, hcond⟩
  by_cases h : (k.val == x.val || k.val == y.val) = true
  · simp [h] at hcond
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcond
    subst hcond
    have hk : k.val < L.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact hL L[k.val] (List.getElem_mem hk)

private lemma mem_rem_iff (L : List (Fin 6 × Fin 6)) (_hLen : L.length = 13) (x y : Fin 14) (ab : Fin 6 × Fin 6) :
    ab ∈ (List.finRange 13).filterMap (fun k => if k.val == x.val || k.val == y.val then none else some (L.getD k.val (0, 1))) ↔
      ∃ k : Fin 13, L.getD k.val (0, 1) = ab ∧ k.val ≠ x.val ∧ k.val ≠ y.val := by
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hcond⟩
    by_cases h : (k.val == x.val || k.val == y.val) = true
    · simp [h] at hcond
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcond
      refine ⟨k, hcond, ?_, ?_⟩
      · intro heq; apply h; simp [heq]
      · intro heq; apply h; simp [heq]
  · rintro ⟨k, rfl, hkx, hky⟩
    refine ⟨k, ?_⟩
    have h : ¬ (k.val == x.val || k.val == y.val) = true := by simp [hkx, hky]
    simp [h]

set_option maxHeartbeats 800000 in
private lemma classify_pair_finset (F : Finset (Finset (Fin 6)))
    (hSub : F ⊆ Finset.powersetCard 2 (univ : Finset (Fin 6)))
    (hCard : 11 ≤ F.card) :
    ∃ (e : Equiv.Perm (Fin 6)) (idx : Fin 18),
      (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (targets18[idx.val]!).toFinset := by
  let U := Finset.powersetCard 2 (univ : Finset (Fin 6))
  have hUcard : U.card = 15 := by dsimp only [U]; rw [← allPairsSet_eq_powersetCard]; decide +kernel
  let G := U \ F
  have hGcard : G.card ≤ 4 := by
    have h := Finset.card_sdiff_of_subset hSub
    change G.card = U.card - F.card at h
    omega
  have hF_eq : F = U \ G := by
    ext X
    simp only [G, mem_sdiff]
    constructor
    · intro hX; exact ⟨hSub hX, fun h => h.2 hX⟩
    · rintro ⟨hXU, hnot⟩; by_contra hXF; exact hnot ⟨hXU, hXF⟩
  by_cases hG0 : G.card = 0
  · have hGe : G = ∅ := Finset.card_eq_zero.mp hG0
    have hFU : F = (allPairs.map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset := by
      rw [hF_eq, hGe, sdiff_empty, allPairsSet_eq_powersetCard]
    have hc := check_zero
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlt, hperm⟩, hsame⟩ := hc
    let e := Equiv.ofBijective (applyPermList l0) (isPerm6_bijective _ hperm)
    refine ⟨e, ⟨17, hlt⟩, ?_⟩
    rw [hFU, pairList_image_eq allPairs allPairs_ne _ hperm]
    have hEqT : targets18.getD 17 [] = targets18[17]! := by decide
    rw [← hEqT]
    exact sameNatSet_toFinset _ _ hsame
  · by_cases hG1 : G.card = 1
    · obtain ⟨X1, hX1⟩ := Finset.card_eq_one.mp hG1
      have hX1U : X1 ∈ U := (mem_sdiff.mp (hX1 ▸ mem_singleton_self X1)).1
      have hX1card : X1.card = 2 := (Finset.mem_powersetCard.mp hX1U).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX1card
      obtain ⟨e0, ha, hb⟩ := exists_perm_two a b hab
      let F' := F.image fun X => X.map e0.toEmbedding
      have hF' : F' = ((allPairs.filter (· != (0, 1))).map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset := by
        have hF'U : F' = U \ {{0, 1}} := by
          ext Y
          simp only [F', mem_image, hF_eq, hX1, mem_sdiff, mem_singleton, U, Finset.mem_powersetCard,
            subset_univ, true_and]
          constructor
          · rintro ⟨X, ⟨hXc, hXne⟩, rfl⟩
            refine ⟨by simpa using hXc, ?_⟩
            intro hEq
            apply hXne
            have : X.map e0.toEmbedding = ({a, b} : Finset (Fin 6)).map e0.toEmbedding := by
              rw [hEq]; simp [Finset.map_insert, ha, hb]
            exact Finset.map_injective e0.toEmbedding this
          · rintro ⟨hYc, hYne⟩
            refine ⟨Y.map e0.symm.toEmbedding, ⟨by simpa using hYc, ?_⟩, by simp [Finset.map_map]⟩
            intro hEq
            apply hYne
            have h1 := congrArg (Finset.map e0.toEmbedding) hEq
            simpa [Finset.map_map, Finset.map_insert, ha, hb] using h1
        rw [hF'U]
        dsimp only [U]
        rw [← allPairsSet_eq_powersetCard]
        decide +kernel
      have hc := check_one
      simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hlt, hperm⟩, hsame⟩ := hc
      let e1 := Equiv.ofBijective (applyPermList [4,5,0,1,2,3]) (isPerm6_bijective _ hperm)
      refine ⟨e0.trans e1, ⟨16, hlt⟩, ?_⟩
      rw [image_comp_perm]
      change (F'.image fun X => ∑ a ∈ X.map e1.toEmbedding, (2 : Nat)^a.val) = _
      rw [hF']
      have hneL : ∀ ab ∈ allPairs.filter (· != (0, 1)), ab.1 ≠ ab.2 := fun ab h =>
        allPairs_ne ab (List.mem_of_mem_filter h)
      rw [pairList_image_eq _ hneL _ hperm]
      have hEqT : targets18.getD 16 [] = targets18[16]! := by decide
      exact (sameNatSet_toFinset _ _ hsame).trans (congrArg List.toFinset hEqT)
    · have hGge2 : 1 < G.card := by omega
      obtain ⟨X1, hX1G, X2, hX2G, hX12⟩ := Finset.one_lt_card.mp hGge2
      have hX1c : X1.card = 2 := (Finset.mem_powersetCard.mp (mem_sdiff.mp hX1G).1).2
      have hX2c : X2.card = 2 := (Finset.mem_powersetCard.mp (mem_sdiff.mp hX2G).1).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX1c
      obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hX2c
      -- Split on whether {a,b} and {c,d} share a vertex
      by_cases hInter : ({a, b} ∩ {c, d} : Finset (Fin 6)).Nonempty
      · -- Shared vertex -> normalize to {0,1}, {0,2}
        obtain ⟨u, hu⟩ := hInter
        simp only [mem_inter, mem_insert, mem_singleton] at hu
        have hNorm : ∃ e0 : Equiv.Perm (Fin 6),
            ({a, b} : Finset (Fin 6)).map e0.toEmbedding = {0, 1} ∧
            ({c, d} : Finset (Fin 6)).map e0.toEmbedding = {0, 2} := by
          rcases hu with ⟨rfl | rfl, hu2⟩
          · rcases hu2 with rfl | rfl
            · have hbd : b ≠ d := fun h => hX12 (by subst h; rfl)
              obtain ⟨e0, h1, h2, h3⟩ := exists_perm_three u b d hab hcd hbd
              exact ⟨e0, by simp [Finset.map_insert, h1, h2], by simp [Finset.map_insert, h1, h3]⟩
            · have hbc : b ≠ c := fun h => hX12 (by subst h; ext x; simp; tauto)
              obtain ⟨e0, h1, h2, h3⟩ := exists_perm_three u b c hab hcd.symm hbc
              exact ⟨e0, by simp [Finset.map_insert, h1, h2], by simp [Finset.map_insert, h1, h3, pair_comm]⟩
          · rcases hu2 with rfl | rfl
            · have had : a ≠ d := fun h => hX12 (by subst h; ext x; simp; tauto)
              obtain ⟨e0, h1, h2, h3⟩ := exists_perm_three u a d hab.symm hcd had
              exact ⟨e0, by simp [Finset.map_insert, h1, h2, pair_comm], by simp [Finset.map_insert, h1, h3]⟩
            · have hac : a ≠ c := fun h => hX12 (by subst h; rfl)
              obtain ⟨e0, h1, h2, h3⟩ := exists_perm_three u a c hab.symm hcd.symm hac
              exact ⟨e0, by simp [Finset.map_insert, h1, h2, pair_comm], by simp [Finset.map_insert, h1, h3, pair_comm]⟩
        obtain ⟨e0, hE1, hE2⟩ := hNorm
        let G' := G.image fun X => X.map e0.toEmbedding
        let F' := F.image fun X => X.map e0.toEmbedding
        have h01 : ({0, 1} : Finset (Fin 6)) ∈ G' := hE1 ▸ mem_image_of_mem _ hX1G
        have h02 : ({0, 2} : Finset (Fin 6)) ∈ G' := hE2 ▸ mem_image_of_mem _ hX2G
        have hG'sub : G' ⊆ U := by
          intro Y hY
          obtain ⟨X, hXG, rfl⟩ := mem_image.mp hY
          have hXc := (Finset.mem_powersetCard.mp (mem_sdiff.mp hXG).1).2
          exact Finset.mem_powersetCard.mpr ⟨subset_univ _, by simpa using hXc⟩
        have hG'card : G'.card ≤ 4 := by
          calc G'.card ≤ G.card := Finset.card_image_le
            _ ≤ 4 := hGcard
        let R := G' \ {{0, 1}, {0, 2}}
        have hRcard : R.card ≤ 2 := by
          have hsub : ({{0, 1}, {0, 2}} : Finset (Finset (Fin 6))) ⊆ G' := by
            intro Y hY; simp only [mem_insert, mem_singleton] at hY; rcases hY with rfl | rfl <;> assumption
          have h2 : ({{0, 1}, {0, 2}} : Finset (Finset (Fin 6))).card = 2 := by decide
          have hsd := Finset.card_sdiff_of_subset hsub
          change R.card = G'.card - ({{0, 1}, {0, 2}} : Finset (Finset (Fin 6))).card at hsd
          omega
        have hOtherEq : (other2a.map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset =
            U \ {{0, 1}, {0, 2}} := by dsimp only [U]; rw [← allPairsSet_eq_powersetCard]; decide +kernel
        have hRsub : R ⊆ (other2a.map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset := by
          rw [hOtherEq]
          exact Finset.sdiff_subset_sdiff hG'sub (Subset.refl _)
        have hOtherLen : other2a.length = 13 := by decide
        have hFindIdx : ∀ Y ∈ R, ∃ k : Fin 13, ({(other2a[k.val]!).1, (other2a[k.val]!).2} : Finset (Fin 6)) = Y := by
          intro Y hY
          have hYm := List.mem_toFinset.mp (hRsub hY)
          obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hYm
          obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hab
          exact ⟨⟨k, by omega⟩, by dsimp only; rw [getElem!_pos other2a k hk, hEq]⟩
        -- Extract x ≤ y : Fin 14 representing R
        have hXY : ∃ x y : Fin 14, x.val ≤ y.val ∧
            F' = ((rem2a x y).map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset := by
          have hF'eq : F' = (U \ {{0, 1}, {0, 2}}) \ R := by
            ext Y
            have hF'U : F' = U \ G' := by
              ext Z
              simp only [F', G', mem_image, hF_eq, mem_sdiff, U, Finset.mem_powersetCard, subset_univ, true_and]
              constructor
              · rintro ⟨X, ⟨hXc, hXG⟩, rfl⟩
                refine ⟨by simpa using hXc, ?_⟩
                rintro ⟨W, hWG, hEq⟩
                exact hXG (Finset.map_injective e0.toEmbedding hEq ▸ hWG)
              · rintro ⟨hZc, hZG'⟩
                refine ⟨Z.map e0.symm.toEmbedding, ⟨by simpa using hZc, ?_⟩, by simp [Finset.map_map]⟩
                intro hGmem
                exact hZG' ⟨Z.map e0.symm.toEmbedding, hGmem, by simp [Finset.map_map]⟩
            rw [hF'U]
            simp only [R, mem_sdiff, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hYU, hYG⟩
              refine ⟨⟨hYU, ?_⟩, fun h => hYG h.1⟩
              rintro (rfl | rfl)
              · exact hYG h01
              · exact hYG h02
            · rintro ⟨⟨hYU, hYne⟩, hnotR⟩
              exact ⟨hYU, fun hYG => hnotR ⟨hYG, hYne⟩⟩
          have hOtherInj : ∀ i j : Fin 13,
              ({(other2a[i.val]!).1, (other2a[i.val]!).2} : Finset (Fin 6)) =
              {(other2a[j.val]!).1, (other2a[j.val]!).2} → i = j := by decide +kernel
          have hMake : ∀ x y : Fin 14,
              (∀ k : Fin 13, ({(other2a[k.val]!).1, (other2a[k.val]!).2} : Finset (Fin 6)) ∈ R ↔
                k.val = x.val ∨ k.val = y.val) →
              F' = ((rem2a x y).map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset := by
            intro x y hRiff
            rw [hF'eq, ← hOtherEq]
            ext Y
            simp only [mem_sdiff, List.mem_toFinset, List.mem_map, rem2a]
            constructor
            · rintro ⟨⟨ab, hab, rfl⟩, hnotR⟩
              obtain ⟨k, hkl, rfl⟩ := List.mem_iff_getElem.mp hab
              have hk13 : k < 13 := by omega
              have hpos : other2a[k]! = other2a[k] := getElem!_pos other2a k hkl
              have hne : k ≠ x.val ∧ k ≠ y.val := by
                have h := (hRiff ⟨k, hk13⟩).not.mp (by dsimp only; rw [hpos]; exact hnotR)
                push Not at h
                exact h
              refine ⟨other2a.getD k (0, 1), ?_, ?_⟩
              · rw [mem_rem_iff other2a hOtherLen x y]
                exact ⟨⟨k, hk13⟩, rfl, hne.1, hne.2⟩
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]; rfl
            · rintro ⟨ab, hab, rfl⟩
              rw [mem_rem_iff other2a hOtherLen x y] at hab
              obtain ⟨k, rfl, hkx, hky⟩ := hab
              have hkl : k.val < other2a.length := by omega
              have hgd : other2a.getD k.val (0, 1) = other2a[k.val] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]; rfl
              rw [hgd]
              refine ⟨⟨other2a[k.val], List.getElem_mem hkl, rfl⟩, ?_⟩
              have hpos : other2a[k.val]! = other2a[k.val] := getElem!_pos other2a k.val hkl
              rw [← hpos]
              exact (hRiff k).not.mpr (by push Not; exact ⟨hkx, hky⟩)
          interval_cases hRc : R.card
          · refine ⟨⟨13, by omega⟩, ⟨13, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
            intro k; have hRe := Finset.card_eq_zero.mp hRc; rw [hRe]; simp; omega
          · obtain ⟨Y1, hY1⟩ := Finset.card_eq_one.mp hRc
            obtain ⟨k1, hk1⟩ := hFindIdx Y1 (hY1 ▸ mem_singleton_self Y1)
            refine ⟨⟨k1.val, by omega⟩, ⟨13, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
            intro k
            rw [hY1, mem_singleton, ← hk1]
            constructor
            · intro h; left; exact congrArg Fin.val (hOtherInj k k1 h)
            · rintro (h | h)
              · have : k = k1 := Fin.ext h; subst this; rfl
              · dsimp only at h; omega
          · obtain ⟨Y1, Y2, hY12, hReq⟩ := Finset.card_eq_two.mp hRc
            obtain ⟨k1, hk1⟩ := hFindIdx Y1 (hReq ▸ mem_insert_self Y1 _)
            obtain ⟨k2, hk2⟩ := hFindIdx Y2 (hReq ▸ mem_insert_of_mem (mem_singleton_self Y2))
            by_cases hle : k1.val ≤ k2.val
            · refine ⟨⟨k1.val, by omega⟩, ⟨k2.val, by omega⟩, hle, hMake _ _ ?_⟩
              intro k
              rw [hReq, mem_insert, mem_singleton, ← hk1, ← hk2]
              constructor
              · rintro (h | h)
                · left; exact congrArg Fin.val (hOtherInj k k1 h)
                · right; exact congrArg Fin.val (hOtherInj k k2 h)
              · rintro (h | h)
                · left; have : k = k1 := Fin.ext h; subst this; rfl
                · right; have : k = k2 := Fin.ext h; subst this; rfl
            · refine ⟨⟨k2.val, by omega⟩, ⟨k1.val, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
              intro k
              rw [hReq, mem_insert, mem_singleton, ← hk1, ← hk2]
              constructor
              · rintro (h | h)
                · right; exact congrArg Fin.val (hOtherInj k k1 h)
                · left; exact congrArg Fin.val (hOtherInj k k2 h)
              · rintro (h | h)
                · right; have : k = k2 := Fin.ext h; subst this; rfl
                · left; have : k = k1 := Fin.ext h; subst this; rfl
        obtain ⟨x, y, hxy, hF'rem⟩ := hXY
        have hchk := check_all_2a
        simp only [List.all_eq_true] at hchk
        have hxy_chk := hchk x (List.mem_finRange x) y (List.mem_finRange y)
        simp only [hxy, ↓reduceIte, checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hxy_chk
        set w := (wit2a.getD x.val []).getD y.val ([], 0)
        obtain ⟨⟨hlt, hperm⟩, hsame⟩ := hxy_chk
        let e1 := Equiv.ofBijective (applyPermList w.1) (isPerm6_bijective w.1 hperm)
        refine ⟨e0.trans e1, ⟨w.2, hlt⟩, ?_⟩
        rw [image_comp_perm]
        change (F'.image fun X => ∑ a ∈ X.map e1.toEmbedding, (2 : Nat)^a.val) = _
        rw [hF'rem]
        rw [pairList_image_eq (rem2a x y) (rem_subset_ne other2a (by decide) other2a_ne x y) w.1 hperm]
        have hEqT : targets18.getD w.2 [] = targets18[w.2]! := by
          have hl : w.2 < targets18.length := by change w.2 < 18; exact hlt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, getElem!_pos targets18 w.2 hl]; rfl
        exact (sameNatSet_toFinset _ _ hsame).trans (congrArg List.toFinset hEqT)
      · -- Disjoint edges -> normalize to {0,1}, {2,3}
        have hac : a ≠ c := fun h => hInter ⟨a, mem_inter.mpr ⟨by simp, by simp [h]⟩⟩
        have had : a ≠ d := fun h => hInter ⟨a, mem_inter.mpr ⟨by simp, by simp [h]⟩⟩
        have hbc : b ≠ c := fun h => hInter ⟨b, mem_inter.mpr ⟨by simp, by simp [h]⟩⟩
        have hbd : b ≠ d := fun h => hInter ⟨b, mem_inter.mpr ⟨by simp, by simp [h]⟩⟩
        obtain ⟨e0, ha, hb, hc, hd⟩ := exists_perm_four a b c d hab hac had hbc hbd hcd
        have hE1 : ({a, b} : Finset (Fin 6)).map e0.toEmbedding = {0, 1} := by simp [Finset.map_insert, ha, hb]
        have hE2 : ({c, d} : Finset (Fin 6)).map e0.toEmbedding = {2, 3} := by simp [Finset.map_insert, hc, hd]
        let G' := G.image fun X => X.map e0.toEmbedding
        let F' := F.image fun X => X.map e0.toEmbedding
        have h01 : ({0, 1} : Finset (Fin 6)) ∈ G' := hE1 ▸ mem_image_of_mem _ hX1G
        have h23 : ({2, 3} : Finset (Fin 6)) ∈ G' := hE2 ▸ mem_image_of_mem _ hX2G
        have hG'sub : G' ⊆ U := by
          intro Y hY
          obtain ⟨X, hXG, rfl⟩ := mem_image.mp hY
          have hXc := (Finset.mem_powersetCard.mp (mem_sdiff.mp hXG).1).2
          exact Finset.mem_powersetCard.mpr ⟨subset_univ _, by simpa using hXc⟩
        have hG'card : G'.card ≤ 4 := le_trans Finset.card_image_le hGcard
        let R := G' \ {{0, 1}, {2, 3}}
        have hRcard : R.card ≤ 2 := by
          have hsub : ({{0, 1}, {2, 3}} : Finset (Finset (Fin 6))) ⊆ G' := by
            intro Y hY; simp only [mem_insert, mem_singleton] at hY; rcases hY with rfl | rfl <;> assumption
          have h2 : ({{0, 1}, {2, 3}} : Finset (Finset (Fin 6))).card = 2 := by decide
          have hsd := Finset.card_sdiff_of_subset hsub
          change R.card = G'.card - ({{0, 1}, {2, 3}} : Finset (Finset (Fin 6))).card at hsd
          omega
        have hOtherEq : (other2b.map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset =
            U \ {{0, 1}, {2, 3}} := by dsimp only [U]; rw [← allPairsSet_eq_powersetCard]; decide +kernel
        have hRsub : R ⊆ (other2b.map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset := by
          rw [hOtherEq]
          exact Finset.sdiff_subset_sdiff hG'sub (Subset.refl _)
        have hOtherLen : other2b.length = 13 := by decide
        have hFindIdx : ∀ Y ∈ R, ∃ k : Fin 13, ({(other2b[k.val]!).1, (other2b[k.val]!).2} : Finset (Fin 6)) = Y := by
          intro Y hY
          have hYm := List.mem_toFinset.mp (hRsub hY)
          obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hYm
          obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hab
          exact ⟨⟨k, by omega⟩, by dsimp only; rw [getElem!_pos other2b k hk, hEq]⟩
        have hXY : ∃ x y : Fin 14, x.val ≤ y.val ∧
            F' = ((rem2b x y).map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset := by
          have hF'eq : F' = (U \ {{0, 1}, {2, 3}}) \ R := by
            ext Y
            have hF'U : F' = U \ G' := by
              ext Z
              simp only [F', G', mem_image, hF_eq, mem_sdiff, U, Finset.mem_powersetCard, subset_univ, true_and]
              constructor
              · rintro ⟨X, ⟨hXc, hXG⟩, rfl⟩
                refine ⟨by simpa using hXc, ?_⟩
                rintro ⟨W, hWG, hEq⟩
                exact hXG (Finset.map_injective e0.toEmbedding hEq ▸ hWG)
              · rintro ⟨hZc, hZG'⟩
                refine ⟨Z.map e0.symm.toEmbedding, ⟨by simpa using hZc, ?_⟩, by simp [Finset.map_map]⟩
                intro hGmem
                exact hZG' ⟨Z.map e0.symm.toEmbedding, hGmem, by simp [Finset.map_map]⟩
            rw [hF'U]
            simp only [R, mem_sdiff, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hYU, hYG⟩
              refine ⟨⟨hYU, ?_⟩, fun h => hYG h.1⟩
              rintro (rfl | rfl)
              · exact hYG h01
              · exact hYG h23
            · rintro ⟨⟨hYU, hYne⟩, hnotR⟩
              exact ⟨hYU, fun hYG => hnotR ⟨hYG, hYne⟩⟩
          have hOtherInj : ∀ i j : Fin 13,
              ({(other2b[i.val]!).1, (other2b[i.val]!).2} : Finset (Fin 6)) =
              {(other2b[j.val]!).1, (other2b[j.val]!).2} → i = j := by decide +kernel
          have hMake : ∀ x y : Fin 14,
              (∀ k : Fin 13, ({(other2b[k.val]!).1, (other2b[k.val]!).2} : Finset (Fin 6)) ∈ R ↔
                k.val = x.val ∨ k.val = y.val) →
              F' = ((rem2b x y).map fun ab => ({ab.1, ab.2} : Finset (Fin 6))).toFinset := by
            intro x y hRiff
            rw [hF'eq, ← hOtherEq]
            ext Y
            simp only [mem_sdiff, List.mem_toFinset, List.mem_map, rem2b]
            constructor
            · rintro ⟨⟨ab, hab, rfl⟩, hnotR⟩
              obtain ⟨k, hkl, rfl⟩ := List.mem_iff_getElem.mp hab
              have hk13 : k < 13 := by omega
              have hpos : other2b[k]! = other2b[k] := getElem!_pos other2b k hkl
              have hne : k ≠ x.val ∧ k ≠ y.val := by
                have h := (hRiff ⟨k, hk13⟩).not.mp (by dsimp only; rw [hpos]; exact hnotR)
                push Not at h
                exact h
              refine ⟨other2b.getD k (0, 1), ?_, ?_⟩
              · rw [mem_rem_iff other2b hOtherLen x y]
                exact ⟨⟨k, hk13⟩, rfl, hne.1, hne.2⟩
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]; rfl
            · rintro ⟨ab, hab, rfl⟩
              rw [mem_rem_iff other2b hOtherLen x y] at hab
              obtain ⟨k, rfl, hkx, hky⟩ := hab
              have hkl : k.val < other2b.length := by omega
              have hgd : other2b.getD k.val (0, 1) = other2b[k.val] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]; rfl
              rw [hgd]
              refine ⟨⟨other2b[k.val], List.getElem_mem hkl, rfl⟩, ?_⟩
              have hpos : other2b[k.val]! = other2b[k.val] := getElem!_pos other2b k.val hkl
              rw [← hpos]
              exact (hRiff k).not.mpr (by push Not; exact ⟨hkx, hky⟩)
          interval_cases hRc : R.card
          · refine ⟨⟨13, by omega⟩, ⟨13, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
            intro k; have hRe := Finset.card_eq_zero.mp hRc; rw [hRe]; simp; omega
          · obtain ⟨Y1, hY1⟩ := Finset.card_eq_one.mp hRc
            obtain ⟨k1, hk1⟩ := hFindIdx Y1 (hY1 ▸ mem_singleton_self Y1)
            refine ⟨⟨k1.val, by omega⟩, ⟨13, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
            intro k
            rw [hY1, mem_singleton, ← hk1]
            constructor
            · intro h; left; exact congrArg Fin.val (hOtherInj k k1 h)
            · rintro (h | h)
              · have : k = k1 := Fin.ext h; subst this; rfl
              · dsimp only at h; omega
          · obtain ⟨Y1, Y2, hY12, hReq⟩ := Finset.card_eq_two.mp hRc
            obtain ⟨k1, hk1⟩ := hFindIdx Y1 (hReq ▸ mem_insert_self Y1 _)
            obtain ⟨k2, hk2⟩ := hFindIdx Y2 (hReq ▸ mem_insert_of_mem (mem_singleton_self Y2))
            by_cases hle : k1.val ≤ k2.val
            · refine ⟨⟨k1.val, by omega⟩, ⟨k2.val, by omega⟩, hle, hMake _ _ ?_⟩
              intro k
              rw [hReq, mem_insert, mem_singleton, ← hk1, ← hk2]
              constructor
              · rintro (h | h)
                · left; exact congrArg Fin.val (hOtherInj k k1 h)
                · right; exact congrArg Fin.val (hOtherInj k k2 h)
              · rintro (h | h)
                · left; have : k = k1 := Fin.ext h; subst this; rfl
                · right; have : k = k2 := Fin.ext h; subst this; rfl
            · refine ⟨⟨k2.val, by omega⟩, ⟨k1.val, by omega⟩, by dsimp only; omega, hMake _ _ ?_⟩
              intro k
              rw [hReq, mem_insert, mem_singleton, ← hk1, ← hk2]
              constructor
              · rintro (h | h)
                · right; exact congrArg Fin.val (hOtherInj k k1 h)
                · left; exact congrArg Fin.val (hOtherInj k k2 h)
              · rintro (h | h)
                · right; have : k = k2 := Fin.ext h; subst this; rfl
                · left; have : k = k1 := Fin.ext h; subst this; rfl
        obtain ⟨x, y, hxy, hF'rem⟩ := hXY
        have hchk := check_all_2b
        simp only [List.all_eq_true] at hchk
        have hxy_chk := hchk x (List.mem_finRange x) y (List.mem_finRange y)
        simp only [hxy, ↓reduceIte, checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hxy_chk
        set w := (wit2b.getD x.val []).getD y.val ([], 0)
        obtain ⟨⟨hlt, hperm⟩, hsame⟩ := hxy_chk
        let e1 := Equiv.ofBijective (applyPermList w.1) (isPerm6_bijective w.1 hperm)
        refine ⟨e0.trans e1, ⟨w.2, hlt⟩, ?_⟩
        rw [image_comp_perm]
        change (F'.image fun X => ∑ a ∈ X.map e1.toEmbedding, (2 : Nat)^a.val) = _
        rw [hF'rem]
        rw [pairList_image_eq (rem2b x y) (rem_subset_ne other2b (by decide) other2b_ne x y) w.1 hperm]
        have hEqT : targets18.getD w.2 [] = targets18[w.2]! := by
          have hl : w.2 < targets18.length := by change w.2 < 18; exact hlt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, getElem!_pos targets18 w.2 hl]; rfl
        exact (sameNatSet_toFinset _ _ hsame).trans (congrArg List.toFinset hEqT)

end Erdos723PairOnlyClassify

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  dsimp only
  intro H hFive hMeet hMax notBad
  classical
  let C (p : Fin 19) := univ.filter fun a : Fin 6 => H a p = true
  let S2 := univ.filter fun p : Fin 19 => 2 ≤ (C p).card
  let F := S2.image C
  have hSum : ∑ p : Fin 19, (C p).card = 30 := by
    have h1 : ∑ p : Fin 19, (C p).card = ∑ p : Fin 19, ∑ a : Fin 6, if H a p = true then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [C]
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ a : Fin 6, (∑ p : Fin 19, if H a p = true then 1 else 0) = 5 := by
      intro a
      rw [← Finset.card_filter]
      exact hFive a
    simp [h2]
  have hS2card : 11 ≤ S2.card := by
    have hSplit : ∑ p : Fin 19, (C p).card = (∑ p ∈ S2, (C p).card) + (∑ p ∈ univ \ S2, (C p).card) := by
      have hUeq : (univ : Finset (Fin 19)) = S2 ∪ (univ \ S2) := (Finset.union_sdiff_of_subset (subset_univ S2)).symm
      conv_lhs => rw [hUeq]
      rw [Finset.sum_union Finset.disjoint_sdiff]
    have hOnS2 : ∑ p ∈ S2, (C p).card = 2 * S2.card := by
      have : ∀ p ∈ S2, (C p).card = 2 := by
        intro p hp
        have h1 := (mem_filter.mp hp).2
        have h2 := hMax p
        dsimp only [C] at h1 ⊢
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hOffS2 : ∑ p ∈ univ \ S2, (C p).card ≤ (univ \ S2).card := by
      calc ∑ p ∈ univ \ S2, (C p).card ≤ ∑ _p ∈ univ \ S2, 1 := by
            apply Finset.sum_le_sum
            intro p hp
            have hnot : ¬ (2 ≤ (C p).card) := by
              intro h; exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
            omega
        _ = (univ \ S2).card := by simp
    have hCompl : S2.card + (univ \ S2).card = 19 := by
      have h := Finset.card_sdiff_of_subset (subset_univ S2)
      have hle := Finset.card_le_card (subset_univ S2)
      have hU : (univ : Finset (Fin 19)).card = 19 := by decide
      omega
    omega
  have hInj : Set.InjOn C (S2 : Set (Fin 19)) := by
    intro p hp q hq hEq
    have hp2 : (C p).card = 2 := by
      have h1 := (mem_filter.mp hp).2
      have h2 := hMax p
      dsimp only [C] at h1 ⊢
      omega
    obtain ⟨a, b, hab, hCp⟩ := Finset.card_eq_two.mp hp2
    have hap : H a p = true := by
      have h : a ∈ ({a, b} : Finset (Fin 6)) := by simp
      rw [← hCp, mem_filter] at h; exact h.2
    have hbp : H b p = true := by
      have h : b ∈ ({a, b} : Finset (Fin 6)) := by simp
      rw [← hCp, mem_filter] at h; exact h.2
    have hCq : C q = {a, b} := hEq.symm.trans hCp
    have haq : H a q = true := by
      have h : a ∈ ({a, b} : Finset (Fin 6)) := by simp
      rw [← hCq, mem_filter] at h; exact h.2
    have hbq : H b q = true := by
      have h : b ∈ ({a, b} : Finset (Fin 6)) := by simp
      rw [← hCq, mem_filter] at h; exact h.2
    have hle := Finset.card_le_one.mp (hMeet a b hab)
    exact hle p (mem_filter.mpr ⟨mem_univ p, hap, hbp⟩) q (mem_filter.mpr ⟨mem_univ q, haq, hbq⟩)
  have hFcard : 11 ≤ F.card := by
    rw [Finset.card_image_of_injOn hInj]
    exact hS2card
  have hFsub : F ⊆ Finset.powersetCard 2 (univ : Finset (Fin 6)) := by
    intro X hX
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hX
    have h1 := (mem_filter.mp hp).2
    have h2 := hMax p
    dsimp only [C] at h1
    exact Finset.mem_powersetCard.mpr ⟨subset_univ _, by dsimp only [C]; omega⟩
  obtain ⟨e, idx, hEq⟩ := Erdos723PairOnlyClassify.classify_pair_finset F hFsub hFcard
  by_cases hlt : idx.val < 3
  · exfalso
    apply notBad
    refine ⟨e, ⟨idx.val, hlt⟩, ?_⟩
    have : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by omega
    rcases this with h0 | h1 | h2
    · simpa [h0, Erdos723PairOnlyClassify.targets18] using hEq
    · simpa [h1, Erdos723PairOnlyClassify.targets18] using hEq
    · simpa [h2, Erdos723PairOnlyClassify.targets18] using hEq
  · refine ⟨e, ⟨idx.val - 3, by omega⟩, ?_⟩
    have hEq' : (Erdos723PairOnlyClassify.targets18[idx.val]!).toFinset =
        (([[3,5,6,9,10,12,17,18,20,24,33],[3,5,6,9,10,12,17,18,20,33,34],[3,5,6,9,10,12,17,18,20,40,48],[3,5,6,9,10,12,17,18,36,40,48],[3,5,6,9,10,17,18,33,36,40,48],[3,5,6,9,10,17,20,24,34,36,40],[3,5,6,9,10,12,17,18,20,24,33,34],[3,5,6,9,10,12,17,18,20,33,34,36],[3,5,6,9,10,12,17,18,20,33,34,40],[3,5,6,9,10,12,17,18,20,33,40,48],[3,5,6,9,10,17,20,24,34,36,40,48],[3,5,6,9,10,12,17,18,20,24,33,34,36],[3,5,6,9,10,12,17,18,20,33,34,40,48],[3,5,6,9,10,12,17,18,20,24,33,34,36,40],[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]] : List (List Nat))[idx.val - 3]!).toFinset := by
      have hge : 3 ≤ idx.val := by omega
      have hlt18 : idx.val < 18 := idx.isLt
      interval_cases idx.val <;> rfl
    exact hEq.trans hEq'
