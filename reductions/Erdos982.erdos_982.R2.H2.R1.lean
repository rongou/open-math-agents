import OMAReductions.R_Erdos982_erdos_982_R2
import Mathlib

/-!
# Distance shells in the exceptional pivot case of Erdős 982

If every shell has at most three vertices, the geometric step can count
triple shells against singleton shells. When a larger shell occurs, the
geometric step must account for each shell's full excess over two.

The finite counting arguments are adapted from the verified certificate at
https://github.com/m66se/mathematical/issues/5#issuecomment-7496690160.
-/

namespace OMA.R_Erdos982_erdos_982_R2_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators RealInnerProductSpace

private theorem fiberPositive {α β : Type*} [DecidableEq β] {s : Finset α} {f : α → β}
    {d : β} (hd : d ∈ s.image f) : 0 < (s.filter fun x => f x = d).card := by
  obtain ⟨x, hx, hxd⟩ := mem_image.1 hd
  exact card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxd⟩⟩

private theorem exactBalance {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    let C := fun d => (s.filter fun x => f x = d).card
    s.card + ((s.image f).filter (fun d => C d = 1)).card =
      2 * (s.image f).card + ∑ d ∈ s.image f, (C d - 2) := by
  dsimp only
  let C := fun d => (s.filter fun x => f x = d).card
  have hlocal (d : β) (hd : d ∈ s.image f) :
      C d + (if C d = 1 then 1 else 0) = 2 + (C d - 2) := by
    have h : 0 < C d := fiberPositive hd
    split_ifs <;> omega
  have hsum := sum_congr rfl hlocal
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_boole] at hsum
  rw [mul_comm (s.image f).card 2] at hsum
  rw [card_eq_sum_card_image f s]
  exact hsum

private theorem excessEqTripleCount {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    let C := fun d => (s.filter fun x => f x = d).card
    (∀ d ∈ s.image f, C d ≤ 3) →
    (∑ d ∈ s.image f, (C d - 2)) = ((s.image f).filter (fun d => C d = 3)).card := by
  let C := fun d => (s.filter fun x => f x = d).card
  change (∀ d ∈ s.image f, C d ≤ 3) → _
  intro cap
  calc
    _ = ∑ d ∈ s.image f, (if C d = 3 then 1 else 0) := by
      apply sum_congr rfl
      intro d hd
      have h := cap d hd
      change C d - 2 = (if C d = 3 then 1 else 0)
      split_ifs <;> omega
    _ = _ := by simp [sum_boole, C]

/-- When every shell has at most three vertices, some observer sees at least
as many singleton shells as triple shells. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n = 2 * k + 2 → 1 ≤ k → ∀ (p : Fin n → ℝ²),
    Function.Injective p → IsCcwConvexPolygon p → ∀ (v : Fin n) (r : ℝ),
    let D := fun w => (univ.erase w).image (fun j => dist (p w) (p j))
    let C := fun w d => ((univ.erase w).filter (fun j => dist (p w) (p j) = d)).card
    let N := fun w m => ((D w).filter (fun d => C w d = m)).card
    C v r = 3 → (∀ d ∈ D v, d ≠ r → C v d = 2) →
    (∀ w, ∀ d ∈ D w, C w d ≤ 3) →
    ∃ w, N w 3 ≤ N w 1

/-- When a shell contains at least four vertices, some observer's total
excess over two is at most its number of singleton shells. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n = 2 * k + 2 → 1 ≤ k → ∀ (p : Fin n → ℝ²),
    Function.Injective p → IsCcwConvexPolygon p → ∀ (v : Fin n) (r : ℝ),
    let D := fun w => (univ.erase w).image (fun j => dist (p w) (p j))
    let C := fun w d => ((univ.erase w).filter (fun j => dist (p w) (p j) = d)).card
    let N := fun w m => ((D w).filter (fun d => C w d = m)).card
    C v r = 3 → (∀ d ∈ D v, d ≠ r → C v d = 2) →
    (∃ w, ∃ d ∈ D w, 4 ≤ C w d) →
    ∃ w, (∑ d ∈ D w, (C w d - 2)) ≤ N w 1

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R2.H2 := by
  intro h1 h2 n k nEq hk p hp hc v r
  let D := fun w => (univ.erase w).image (fun j => dist (p w) (p j))
  let C := fun w d => ((univ.erase w).filter (fun j => dist (p w) (p j) = d)).card
  let N := fun w m => ((D w).filter (fun d => C w d = m)).card
  change C v r = 3 → (∀ d ∈ D v, d ≠ r → C v d = 2) → ∃ w, k + 1 ≤ (D w).card
  intro hr hrest
  have witnessOfBudget (w : Fin n) (budget : (∑ d ∈ D w, (C w d - 2)) ≤ N w 1) :
      k + 1 ≤ (D w).card := by
    have size : (univ.erase w : Finset (Fin n)).card = 2 * k + 1 := by
      rw [card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin, nEq]
      omega
    have balance : (univ.erase w : Finset (Fin n)).card + N w 1 =
        2 * (D w).card + ∑ d ∈ D w, (C w d - 2) :=
      exactBalance (univ.erase w) (fun j => dist (p w) (p j))
    omega
  rcases Classical.em (∀ w, ∀ d ∈ D w, C w d ≤ 3) with cap | notCap
  · obtain ⟨w, triples⟩ := h1 n k nEq hk p hp hc v r hr hrest cap
    have excess : (∑ d ∈ D w, (C w d - 2)) = N w 3 :=
      excessEqTripleCount (univ.erase w) (fun j => dist (p w) (p j)) (cap w)
    exact ⟨w, witnessOfBudget w (excess.le.trans triples)⟩
  · have large : ∃ w, ∃ d ∈ D w, 4 ≤ C w d := by
      apply Classical.byContradiction
      intro noLarge
      apply notCap
      intro w d hd
      have h : ¬ 4 ≤ C w d := fun h => noLarge ⟨w, d, hd, h⟩
      omega
    obtain ⟨w, budget⟩ := h2 n k nEq hk p hp hc v r hr hrest large
    exact ⟨w, witnessOfBudget w budget⟩

end OMA.R_Erdos982_erdos_982_R2_H2_R1
