import Mathlib

/-! # Shortest Paths on fractals
Source: https://mathoverflow.net/questions/25848 -/

namespace OMA.S_mo_25848
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Time := {t : ℝ // t ∈ Set.Icc (0 : ℝ) 1}
def start : Time := ⟨0, by norm_num⟩
def finish : Time := ⟨1, by norm_num⟩
def square : Set Plane := {p | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1}
def stage (n : ℕ) : Set Plane := square \ ⋃ k : Fin n, ⋃ a : Fin (3 ^ (k : ℕ)), ⋃ b : Fin (3 ^ (k : ℕ)),
  {p | p 0 ∈ Set.Ioo (((3 * (a : ℕ) + 1 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))
                      (((3 * (a : ℕ) + 2 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1)) ∧
       p 1 ∈ Set.Ioo (((3 * (b : ℕ) + 1 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))
                      (((3 * (b : ℕ) + 2 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))}
def carpet : Set Plane := ⋂ n, stage n
/-- Budget for a curve parametrized with speed bounded by `L` on the unit interval. -/
def Fits {X : Type*} [MetricSpace X] (S : Set X) (x y : X) (L : NNReal) : Prop :=
  ∃ f : Time → X, f start = x ∧ f finish = y ∧ (∀ t, f t ∈ S) ∧
    ∀ s t, dist (f s) (f t) ≤ (L : ℝ) * dist s t
/-- Finite feasibility test, with a variable for each specified sample time. -/
def Test {X : Type*} [MetricSpace X] (S : Set X) (x y : X) (L : NNReal)
    (T : Finset Time) : Prop :=
  ∃ p : (↑(insert start (insert finish T)) : Set Time) → X,
    p ⟨start, by simp⟩ = x ∧ p ⟨finish, by simp⟩ = y ∧ (∀ t, p t ∈ S) ∧
    ∀ s t, dist (p s) (p t) ≤ (L : ℝ) * dist (s : Time) (t : Time)
theorem main :
    (∀ {X : Type*} [MetricSpace X] (K : Set X), IsCompact K →
      ∀ (S : ℕ → Set X), (∀ n, IsClosed (S n)) → Antitone S →
        (∀ n, S n ⊆ K) → ∀ x y L,
        Fits (⋂ n, S n) x y L ↔ ∀ n T, Test (S n) x y L T) ∧
    (∀ x y L, Fits carpet x y L ↔ ∀ n T, Test (stage n) x y L T) := by sorry
end OMA.S_mo_25848
