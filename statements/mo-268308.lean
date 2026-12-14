import Mathlib
/-! # Quiver invariants as polynomials/algebraic curves
https://mathoverflow.net/questions/268308

Use a marked directed cycle in a complex quiver representation. The two
variables in the homogeneous characteristic polynomial are represented by
nested polynomial rings. -/
namespace OMA.S_mo_268308
noncomputable section
open Polynomial
variable {V : Type} [Quiver V] (d : V → ℕ)
abbrev Rep := ∀ {i j : V}, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) ℂ

def transport (A : Rep d) {i j : V} : Quiver.Path i j → Matrix (Fin (d j)) (Fin (d i)) ℂ
  | .nil => 1
  | .cons p e => A e * transport A p

def rebase (A : Rep d) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) : Rep d :=
  fun {i j} e => (g j).val * A e * (g i)⁻¹.val

def spectral {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (n+1), C (C (M.charpoly.coeff k) * X^(n-k)) * X^k

theorem main : ∀ (A : Rep d) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ)
    (v : V) (p : Quiver.Path v v), 0 < p.length → 0 < d v →
    spectral (transport d (rebase d A g) p) = spectral (transport d A p) := by sorry
end
end OMA.S_mo_268308
