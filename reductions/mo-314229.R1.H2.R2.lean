import OMAReductions.R_mo_314229_R1

/-!
Two 282-square tilings share a 350-square first board. In either case the
remaining 38 oblongs have the area of a 376-square. Together these boards
use the full inventory from 1 to 100.
Author: @tharunekam.
-/

namespace OMA.R_mo_314229_R1_H2_R2
open OMA.S_mo_314229

private lemma fits_of_rows (keys : List ℕ) (s : ℕ) (row : ℕ → ℕ × ℕ × Bool)
    (hb : keys.all (fun k => decide ((row k).1 + wd k (row k).2.2 ≤ s ∧
       (row k).2.1 + ht k (row k).2.2 ≤ s)) = true)
    (hs : keys.all (fun k => keys.all (fun l => decide (k = l ∨
       (row k).1 + wd k (row k).2.2 ≤ (row l).1 ∨
       (row l).1 + wd l (row l).2.2 ≤ (row k).1 ∨
       (row k).2.1 + ht k (row k).2.2 ≤ (row l).2.1 ∨
       (row l).2.1 + ht l (row l).2.2 ≤ (row k).2.1))) = true) :
    ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ keys.toFinset, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s) ∧
      ∀ k ∈ keys.toFinset, ∀ l ∈ keys.toFinset, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k := by
  refine ⟨fun k => (row k).1, fun k => (row k).2.1, fun k => (row k).2.2, ?_, ?_⟩
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_toFinset.mp hk))
  · intro k hk l hl hne
    have h := List.all_eq_true.mp hs k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    exact (of_decide_eq_true v).resolve_left hne

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private lemma first350 :
    let A := ([6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98] : List ℕ).toFinset
    ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ A, x k + wd k (r k) ≤ 350 ∧ y k + ht k (r k) ≤ 350) ∧
      ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k := by
  apply fits_of_rows (keys := [6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]) (s := 350) (row := fun
    | 6 => (261, 256, false)
    | 7 => (192, 256, true)
    | 11 => (254, 97, true)
    | 12 => (61, 288, false)
    | 13 => (98, 183, false)
    | 18 => (192, 90, true)
    | 23 => (187, 66, true)
    | 27 => (46, 261, false)
    | 30 => (199, 256, true)
    | 31 => (229, 256, false)
    | 38 => (74, 261, true)
    | 43 => (210, 66, false)
    | 45 => (0, 196, false)
    | 46 => (0, 241, true)
    | 50 => (61, 300, false)
    | 61 => (0, 288, true)
    | 62 => (199, 287, true)
    | 65 => (46, 196, false)
    | 66 => (187, 0, false)
    | 72 => (192, 109, false)
    | 75 => (192, 181, false)
    | 80 => (112, 183, true)
    | 81 => (268, 181, false)
    | 84 => (265, 97, false)
    | 86 => (112, 264, false)
    | 88 => (261, 262, false)
    | 89 => (98, 0, true)
    | 93 => (98, 90, false)
    | 96 => (254, 0, true)
    | 97 => (0, 0, false)
    | 98 => (0, 97, true)
    | _ => (0, 0, false))
  all_goals decide +kernel

private lemma assemble {N g : ℕ} (f : ℕ → Fin (g+2)) (t : Fin (g+2) → ℕ)
    (area : ∀ i, (∑ k ∈ (Finset.Icc 1 N).filter (fun k => f k = i), k*(k+1)) =
      (2*(t i+1)) * (2*(t i+1)))
    (pack : ∀ i, ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ (Finset.Icc 1 N).filter (fun k => f k = i), x k + wd k (r k) ≤ (2*(t i+1)) ∧ y k + ht k (r k) ≤ (2*(t i+1))) ∧
      ∀ k ∈ (Finset.Icc 1 N).filter (fun k => f k = i), ∀ l ∈ (Finset.Icc 1 N).filter (fun k => f k = i), k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k) :
    OMA.R_mo_314229_R1.H2 := by
  classical
  let A (i : Fin (g+2)) := (Finset.Icc 1 N).filter (fun k => f k = i)
  have data : ∀ i, ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ A i, x k + wd k (r k) ≤ 2*(t i+1) ∧ y k + ht k (r k) ≤ 2*(t i+1)) ∧
      ∀ k ∈ A i, ∀ l ∈ A i, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k := fun i => pack i
  choose x y r hp using data
  refine ⟨N, g, f, t, (fun k => x (f k) k), (fun k => y (f k) k),
    (fun k => r (f k) k), area, ?_, ?_⟩
  · intro k hk
    exact (hp (f k)).1 k (Finset.mem_filter.mpr ⟨hk,rfl⟩)
  · intro k hk l hl different same
    have h := (hp (f k)).2 k (Finset.mem_filter.mpr ⟨hk,rfl⟩)
      l (Finset.mem_filter.mpr ⟨hl,same.symm⟩) different
    simpa only [← same] using h

private lemma finish (A B C : Finset ℕ) (f : ℕ → Fin 3)
    (e0 : (Finset.Icc 1 100).filter (fun k => f k = 0) = A)
    (e1 : (Finset.Icc 1 100).filter (fun k => f k = 1) = B)
    (e2 : (Finset.Icc 1 100).filter (fun k => f k = 2) = C)
    (a0 : (∑ k ∈ A, k*(k+1)) = 350*350)
    (a1 : (∑ k ∈ B, k*(k+1)) = 282*282)
    (a2 : (∑ k ∈ C, k*(k+1)) = 376*376)
    (p0 : ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ A, x k + wd k (r k) ≤ 350 ∧ y k + ht k (r k) ≤ 350) ∧
      ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)
    (p1 : ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ B, x k + wd k (r k) ≤ 282 ∧ y k + ht k (r k) ≤ 282) ∧
      ∀ k ∈ B, ∀ l ∈ B, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)
    (p2 : ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ C, x k + wd k (r k) ≤ 376 ∧ y k + ht k (r k) ≤ 376) ∧
      ∀ k ∈ C, ∀ l ∈ C, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k) : OMA.R_mo_314229_R1.H2 := by
  apply assemble (N := 100) (g := 1) f (fun i => if i = 0 then 174 else if i = 1 then 140 else 187)
  · intro i
    have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl
    · rw [← e0] at a0
      exact a0
    · rw [← e1] at a1
      exact a1
    · rw [← e2] at a2
      exact a2
  · intro i
    have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl
    · rw [← e0] at p0
      exact p0
    · rw [← e1] at p1
      exact p1
    · rw [← e2] at p2
      exact p2

def H1 : Prop :=
  ∀ A ∈ ({([1, 3, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 68, 70, 74, 79, 85, 95, 100] : List ℕ).toFinset,
      ([1, 2, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 67, 71, 74, 79, 85, 95, 100] : List ℕ).toFinset} : Finset (Finset ℕ)),
  ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (r k) ≤ 282 ∧ y k + ht k (r k) ≤ 282) ∧
    ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k

def H2 : Prop :=
  ∃ A ∈ ({([2, 8, 9, 17, 22, 24, 25, 26, 32, 33, 35, 36, 37, 39, 44, 51, 52, 53, 54, 56, 58, 59, 63, 67, 69, 71, 73, 76, 77, 78, 82, 83, 87, 90, 91, 92, 94, 99] : List ℕ).toFinset,
      ([3, 8, 9, 17, 22, 24, 25, 26, 32, 33, 35, 36, 37, 39, 44, 51, 52, 53, 54, 56, 58, 59, 63, 68, 69, 70, 73, 76, 77, 78, 82, 83, 87, 90, 91, 92, 94, 99] : List ℕ).toFinset} : Finset (Finset ℕ)),
  ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (r k) ≤ 376 ∧ y k + ht k (r k) ≤ 376) ∧
    ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k

section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem main : H1 → H2 → OMA.R_mo_314229_R1.H2 := by
  intro middle chosen
  obtain ⟨A, member, rest⟩ := chosen
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact finish ([6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98] : List ℕ).toFinset
      ([1, 3, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 68, 70, 74, 79, 85, 95, 100] : List ℕ).toFinset
      ([2, 8, 9, 17, 22, 24, 25, 26, 32, 33, 35, 36, 37, 39, 44, 51, 52, 53, 54, 56, 58, 59, 63, 67, 69, 71, 73, 76, 77, 78, 82, 83, 87, 90, 91, 92, 94, 99] : List ℕ).toFinset
      (fun k => if k ∈ ([6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98] : List ℕ).toFinset then 0
                else if k ∈ ([1, 3, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 68, 70, 74, 79, 85, 95, 100] : List ℕ).toFinset then 1 else 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      first350 (middle _ (by decide +kernel)) rest
  · exact finish ([6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98] : List ℕ).toFinset
      ([1, 2, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 67, 71, 74, 79, 85, 95, 100] : List ℕ).toFinset
      ([3, 8, 9, 17, 22, 24, 25, 26, 32, 33, 35, 36, 37, 39, 44, 51, 52, 53, 54, 56, 58, 59, 63, 68, 69, 70, 73, 76, 77, 78, 82, 83, 87, 90, 91, 92, 94, 99] : List ℕ).toFinset
      (fun k => if k ∈ ([6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98] : List ℕ).toFinset then 0
                else if k ∈ ([1, 2, 4, 5, 10, 14, 15, 16, 19, 20, 21, 28, 29, 34, 40, 41, 42, 47, 48, 49, 55, 57, 60, 64, 67, 71, 74, 79, 85, 95, 100] : List ℕ).toFinset then 1 else 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      first350 (middle _ (by decide +kernel)) rest
end

end OMA.R_mo_314229_R1_H2_R2
