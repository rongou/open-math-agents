import OMAReductions.R_mo_491521_R4

/-!
At the midpoint radius, each complementary pair of words has exactly one
representative in any Hamming ball. Complementation preserves the jump count.
The remaining two-mark case splits according to adjacency of the marked positions.
-/

namespace OMA.R_mo_491521_R4_H1_R1

open OMA.S_mo_491521

private theorem complement_twice {n : ℕ} (x : Fin n → Fin 2) :
    (fun i => 1 - (1 - x i)) = x := by
  funext i
  exact (show ∀ a : Fin 2, 1 - (1 - a) = a by decide) (x i)

private theorem complement_jumps {n : ℕ} (x : Fin n → Fin 2) :
    jumps (fun i => 1 - x i) = jumps x := by
  classical
  have different : ∀ a b : Fin 2, 1 - a ≠ 1 - b ↔ a ≠ b := by decide
  unfold jumps
  simp only [different]

private theorem complement_dist {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist (fun i => 1 - x i) y + hammingDist x y = n := by
  classical
  have opposite : ∀ a b : Fin 2, 1 - a ≠ b ↔ ¬ (a ≠ b) := by decide
  unfold hammingDist
  simp only [opposite]
  rw [add_comm, Finset.card_filter_add_card_filter_not]
  simp

/-- At the midpoint radius all centers have the same restricted volume. -/
private theorem midpoint_le {n k d : ℕ} (midpoint : n = 2 * d + 1)
    (y z : Fin n → Fin 2) : volume n k d y ≤ volume n k d z := by
  classical
  let source := Finset.univ.filter fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d
  let target := Finset.univ.filter fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x z ≤ d
  let f (x : Fin n → Fin 2) := if hammingDist x z ≤ d then x else fun i => 1 - x i
  change source.card ≤ target.card
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    have h := (Finset.mem_filter.mp (show x ∈ source from hx)).2
    change f x ∈ target
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases close : hammingDist x z ≤ d
    · simpa only [f, if_pos close] using And.intro h.1 close
    · simp only [f, if_neg close, complement_jumps]
      have complement := complement_dist x z
      exact ⟨h.1, by omega⟩
  · intro x hx w hw he
    have hxnear := (Finset.mem_filter.mp (show x ∈ source from hx)).2.2
    have hwnear := (Finset.mem_filter.mp (show w ∈ source from hw)).2.2
    by_cases hxz : hammingDist x z ≤ d <;> by_cases hwz : hammingDist w z ≤ d
    · simpa only [f, if_pos hxz, if_pos hwz] using he
    · have h : x = (fun i => 1 - w i) := by simpa only [f, if_pos hxz, if_neg hwz] using he
      have sum := complement_dist w y
      rw [← h] at sum
      omega
    · have h : (fun i => 1 - x i) = w := by simpa only [f, if_neg hxz, if_pos hwz] using he
      have sum := complement_dist x y
      rw [h] at sum
      omega
    · have h : (fun i => 1 - x i) = (fun i => 1 - w i) := by
        simpa only [f, if_neg hxz, if_neg hwz] using he
      simpa only [complement_twice] using congrArg (fun a : Fin n → Fin 2 => fun i => 1 - a i) h

/-- Below the midpoint radius, two adjacent marked positions. -/
def H1 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), 2 * d + 1 < n →
    hammingDist y (fun _ => 1) = 2 →
    (∃ i j : Fin n, j.val = i.val + 1 ∧ y i = 0 ∧ y j = 0) →
    volume n k d y ≤ volume n k d (fun _ => 1)

/-- Below the midpoint radius, two separated marked positions. -/
def H2 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), 2 * d + 1 < n →
    hammingDist y (fun _ => 1) = 2 →
    (¬ ∃ i j : Fin n, j.val = i.val + 1 ∧ y i = 0 ∧ y j = 0) →
    volume n k d y ≤ volume n k d (fun _ => 1)

theorem main : H1 → H2 → OMA.R_mo_491521_R4.H1 := by
  intro adjacent separated n k d y hd cases
  by_cases mid : n = 2 * d + 1
  · exact midpoint_le mid y (fun _ => 1)
  have two := cases.resolve_left mid
  by_cases pair : ∃ i j : Fin n, j.val = i.val + 1 ∧ y i = 0 ∧ y j = 0
  · exact adjacent n k d y (by omega) two pair
  · exact separated n k d y (by omega) two pair

end OMA.R_mo_491521_R4_H1_R1
