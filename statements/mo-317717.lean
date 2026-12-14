import Mathlib
/-! # Expected minimum total matching distance
https://mathoverflow.net/questions/317717
-/
namespace OMA.S_mo_317717
open MeasureTheory Set
abbrev I (n : ℕ) := Bool × Fin n × Bool
abbrev X (n : ℕ) := I n → ℝ
noncomputable def cost {n : ℕ} (x : X n) (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, Real.sqrt ((x (true,p i,true) - x (false,i,true))^2 + (x (true,p i,false) - x (false,i,false))^2)
noncomputable def best {n : ℕ} (x : X n) := Finset.univ.inf' Finset.univ_nonempty (cost x)
def cube (n : ℕ) : Set (X n) := Set.pi univ (fun _ => Ioc 0 1)
noncomputable def center {n k : ℕ} (a : I n → Fin k) : X n := fun i => ((a i : ℝ) + 1/2) / k
noncomputable def avg (n k : ℕ) : ℝ := ∑ a : I n → Fin k, (1 / (k : ℝ)) ^ Fintype.card (I n) * best (center a)
theorem main : ∀ n k : ℕ, 0 < n → 0 < k → |(∫ x in cube n, best x) - avg n k| ≤ Real.sqrt 2 * n / k := by sorry
end OMA.S_mo_317717
