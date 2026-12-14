import Mathlib

/-!
# Lieb's permanental dominance conjecture

Source: https://lefttosolve.com/p/lieb-permanental-dominance
Credit: @MechaVanguard

Let `n ≥ 1`, let `G` be a subgroup of the symmetric group on `Fin n`, let `V` be a nonzero
finite-dimensional complex representation of `G`, and let `chi` be its character. For a hermitian
positive semidefinite `A` the generalized matrix function is

`d chi A = sum over sigma in G of chi sigma * prod over i of A i (sigma i)`,

while the permanent is the same sum over all of `S_n`. Lieb (1966) asked whether

`chi e * per A ≥ d chi A`

always holds as a real inequality; this is Conjecture 42 in Minc's monograph (1978).

Both sums are complex numbers that happen to be real, so the inequality is stated on the real
parts. `chi e` is the trace of the identity, that is, the dimension of the representation.
`IsHermitianPSD` spells out positive semidefiniteness for complex matrices, since Mathlib's
`Matrix.PosSemidef` is stated for real scalars.
-/

namespace OMA.S_minc_lieb_permanental_dominance_conjecture

/-- Hermitian positive semidefinite complex matrices. -/
def IsHermitianPSD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin n → ℂ, 0 ≤ (star x ⬝ᵥ (A.mulVec x)).re

/-- The generalized matrix function of Lieb: the sum over the subgroup of the character times the
product along the permutation. -/
noncomputable def generalizedMatrixFunction {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    [Fintype ↥G] (chi : G → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : G, chi σ * ∏ i : Fin n, A i (σ.val i)

/-- The permanent, written with the same index convention as the generalized matrix function. -/
noncomputable def perC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)

/-- The character of a complex representation, as a function on the group. -/
noncomputable def reprChar {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))) [Fintype ↥G]
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (ρ : Representation ℂ G V) (A : Matrix (Fin n) (Fin n) ℂ),
      IsHermitianPSD A →
      (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
        (generalizedMatrixFunction G (reprChar V ρ) A).re := by
  sorry

end OMA.S_minc_lieb_permanental_dominance_conjecture
