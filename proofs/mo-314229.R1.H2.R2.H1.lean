import OMAReductions.R_mo_314229_R1_H2_R2

-- Credit: @xiaopengu114-lang
-- The two tilings share 28 rectangles. In the other three positions
-- the 139 by 68 block with a 74 by 3 extension has two dissections.
open OMA.S_mo_314229

private def coords282 : ℕ → ℕ × ℕ × Bool
  | 1 => (203, 201, false)
  | 2 => (208, 68, true)
  | 3 => (208, 68, false)
  | 4 => (0, 86, true)
  | 5 => (4, 86, false)
  | 10 => (0, 91, true)
  | 14 => (193, 132, false)
  | 15 => (10, 86, true)
  | 16 => (25, 86, false)
  | 19 => (184, 201, true)
  | 20 => (184, 181, false)
  | 21 => (205, 181, false)
  | 28 => (0, 57, true)
  | 29 => (28, 57, false)
  | 34 => (193, 146, true)
  | 40 => (143, 181, false)
  | 41 => (0, 102, false)
  | 42 => (0, 143, true)
  | 47 => (0, 186, false)
  | 48 => (0, 233, true)
  | 49 => (143, 132, false)
  | 55 => (227, 146, true)
  | 57 => (0, 0, false)
  | 60 => (143, 221, true)
  | 64 => (143, 68, false)
  | 67 => (143, 0, true)
  | 68 => (143, 0, false)
  | 70 => (212, 0, true)
  | 71 => (210, 0, false)
  | 74 => (208, 71, true)
  | 79 => (203, 202, true)
  | 85 => (58, 0, true)
  | 95 => (48, 186, true)
  | 100 => (42, 86, false)
  | _ => (0, 0, false)

private def left282 (k : ℕ) := (coords282 k).1
private def base282 (k : ℕ) := (coords282 k).2.1
private def rot282 (k : ℕ) := (coords282 k).2.2
private def right282 (k : ℕ) := left282 k + wd k (rot282 k)
private def top282 (k : ℕ) := base282 k + ht k (rot282 k)

private def verify282 (ks : List ℕ) : Bool :=
  ks.all fun k =>
    decide (right282 k ≤ 282 ∧ top282 k ≤ 282) &&
    ks.all fun l =>
      decide (k = l ∨ right282 k ≤ left282 l ∨ right282 l ≤ left282 k ∨
        top282 k ≤ base282 l ∨ top282 l ≤ base282 k)

private theorem place282 (ks : List ℕ) (h : verify282 ks = true) :
    ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ ks.toFinset, x k + wd k (r k) ≤ 282 ∧ y k + ht k (r k) ≤ 282) ∧
      ∀ k ∈ ks.toFinset, ∀ l ∈ ks.toFinset, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k := by
  unfold verify282 at h
  refine ⟨left282, base282, rot282, ?_, ?_⟩
  · intro k hk
    have row := List.all_eq_true.mp h k (List.mem_toFinset.mp hk)
    simp only [Bool.and_eq_true] at row
    exact of_decide_eq_true row.1
  · intro k hk l hl hne
    have row := List.all_eq_true.mp h k (List.mem_toFinset.mp hk)
    simp only [Bool.and_eq_true] at row
    have sep := List.all_eq_true.mp row.2 l (List.mem_toFinset.mp hl)
    exact (of_decide_eq_true sep).resolve_left hne

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_mo_314229_R1_H2_R2.H1 := by
  intro A hA
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl
  · apply place282
    decide +kernel
  · apply place282
    decide +kernel
