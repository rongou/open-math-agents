import Mathlib

/-! # On the zero-dimensional strata of the Fulton–MacPherson compactification
https://mathoverflow.net/questions/429172 -/
namespace OMA.S_mo_429172

abbrev Pos (n : ℕ) := Fin n → ℝ
abbrev Screen (n : ℕ) := (Fin n → Fin n → ℝ) × (Fin n → Fin n → Fin n → ℝ)
def conf (n : ℕ) : Set (Pos n) := {x | Function.Injective x}
noncomputable def screen {n : ℕ} (x : Pos n) : Screen n :=
  (fun i j => Real.sign (x j - x i), fun i j k =>
    |x i - x j| / (|x i - x j| + |x i - x k|))
noncomputable def fm (n : ℕ) : Set (Pos n × Screen n) :=
  closure ((fun x => (x, screen x)) '' conf n)
/-- Collision diagonals, order signs, and endpoint values of compactified ratios
record the ordered collision hierarchy. -/
def stratum {n : ℕ} (p : Pos n × Screen n) : Set (Pos n × Screen n) :=
  {q | q ∈ fm n ∧ (∀ i j, q.1 i = q.1 j ↔ p.1 i = p.1 j) ∧
    q.2.1 = p.2.1 ∧ ∀ i j k, (q.2.2 i j k = 0 ↔ p.2.2 i j k = 0) ∧
      (q.2.2 i j k = 1 ↔ p.2.2 i j k = 1)}

theorem main : ∀ n : ℕ, 0 < n → (conf n).Nonempty ∧
    ∀ (p : Pos n × Screen n) (hp : p ∈ fm n),
      ¬ IsOpen ({(⟨p, hp, by simp, rfl, by simp⟩ : stratum p)} : Set (stratum p)) := by sorry
end OMA.S_mo_429172
