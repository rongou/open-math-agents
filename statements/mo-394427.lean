import Mathlib

/-!
# Equilateral stick number versus stick number

Source: https://mathoverflow.net/questions/394427

A knot type is represented by a simple polygon in Euclidean three-space
up to ambient isotopy. The question asks whether a minimal polygon can
always be replaced by a unit-edge polygon with the same number of edges.
-/

namespace OMA.S_mo_394427

abbrev Space := EuclideanSpace ℝ (Fin 3)

def edge {n : ℕ} (v : Fin (n + 3) → Space) (i : Fin (n + 3)) : Set Space :=
  segment ℝ (v i) (v (i + 1))

def IsSimple {n : ℕ} (v : Fin (n + 3) → Space) : Prop :=
  Function.Injective v ∧ ∀ i j, i ≠ j →
    edge v i ∩ edge v j ⊆ ({v i, v (i + 1)} ∩ {v j, v (j + 1)} : Set Space)

def trace {n : ℕ} (v : Fin (n + 3) → Space) : Set Space :=
  ⋃ i, edge v i

def AmbientIsotopic (A B : Set Space) : Prop :=
  ∃ h : ℝ → Space ≃ₜ Space,
    h 0 = Homeomorph.refl Space ∧ h 1 '' A = B ∧
    Continuous (fun tx : ℝ × Space => h tx.1 tx.2) ∧
    Continuous (fun tx : ℝ × Space => (h tx.1).symm tx.2)

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Space), IsSimple v →
      (∀ m < n, ∀ w : Fin (m + 3) → Space, IsSimple w →
        ¬ AmbientIsotopic (trace v) (trace w)) →
      ∃ w : Fin (n + 3) → Space, IsSimple w ∧
        AmbientIsotopic (trace v) (trace w) ∧
        ∀ i, dist (w i) (w (i + 1)) = 1 := by
  sorry

end OMA.S_mo_394427
