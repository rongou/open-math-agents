import Mathlib

/-! # Computations of Bredon homology of S(1+σ) with Universal Coefficient S.S.
https://mathoverflow.net/questions/350956
-/
namespace OMA.S_mo_350956

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F

def rowZero (p : ℕ) : ℕ := if p = 0 then 2 else if p = 1 then 1 else p - 1

def abutment (n : ℕ) : ℕ := if n = 0 then 2 else if n = 1 then 1 else 0

/-- The two-row homological sequence has only the arrows from (p+2,0) to (p,1).
The stable pieces on diagonal p+2 are the kernel at (p+2,0) and the
cokernel at (p+1,1); convergence adds their dimensions. -/
theorem main : ∀ (d : (p : ℕ) → V (rowZero (p+2)) →ₗ[F] V (p+1)),
    (∀ p, Module.finrank F (LinearMap.ker (d p)) +
      Module.finrank F (V (p+2) ⧸ LinearMap.range (d (p+1))) = abutment (p+2)) →
    ∀ p, Function.Bijective (d p) := by sorry
end OMA.S_mo_350956
