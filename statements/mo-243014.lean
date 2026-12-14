import Mathlib

/-! # Relative Leopoldt defect
https://mathoverflow.net/questions/243014 -/
namespace OMA.S_mo_243014
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev C := PadicComplex p
abbrev E (K : Type*) [Field K] [CharZero K]  := K →ₐ[ℚ] AlgebraicClosure (Padic p)
/-- Logarithm on algebraic local units, using powers eventually in the exponential disk. -/
def lg (x : AlgebraicClosure (Padic p)) : C p := Filter.limUnder Filter.atTop (fun n : ℕ => ((algebraMap _ (C p) x) ^ n.factorial - 1) / (n.factorial : C p))
variable (K : Type*) [Field K] [NumberField K]
def IndepUnits (r : ℕ) : Prop := ∃ u : Fin r → (NumberField.RingOfIntegers K)ˣ, LinearIndependent (Padic p) (fun i (s : E p K) => lg p (s ((u i).val : K)))
/- Largest possible number of independent logarithm vectors, bounded by the Dirichlet rank. -/
open Classical in
noncomputable def logRank := Nat.findGreatest (fun r => IndepUnits p K r) (Module.finrank ℚ K - 1)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F M : Type*) [Field F] [Field M] [NumberField F] [NumberField M] [Algebra F M] [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal M], Module.finrank F M = 2 → IndepUnits p F (Module.finrank ℚ F - 1) → Module.finrank ℚ M - 1 - logRank p M ≤ Module.finrank ℚ F := by sorry
end
end OMA.S_mo_243014
