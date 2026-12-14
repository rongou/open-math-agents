import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card

/-! # Spinor representation for Spin(V ⊕ V*)
Source: https://mathoverflow.net/questions/314920
Credit: @yhay81

On the exterior algebra Λ(V*) of an n-dimensional vector space V over a field k
with char(k) ≠ 2, the Clifford algebra Cl(V ⊕ V*) acts by
`ρ(v, ξ)(φ) = ι_v(φ) + ξ ∧ φ`.
The Lie algebra gl(V) ↪ so(V ⊕ V*) lifts to spin(V ⊕ V*) ⊂ Cl²(V ⊕ V*) via
`ρ_spin(A) = (1/2) ∑_{i,j} A_{ij} (a_i ∘ c_j - c_j ∘ a_i)`.
We prove:
1. The creation/annihilation operators satisfy the canonical anticommutation
   relations, so `ρ(v, ξ)² = (∑_i v_i ξ_i) · id` defines a Cl(V ⊕ V*)-module.
2. `ρ_spin(A) = ρ_ext(A) + (1/2) tr(A) · id`, where `ρ_ext(A) = -∑_{i,j} A_{ij} c_j ∘ a_i`
   is the standard gl(V)-action on Λ(V*). The `+(1/2) tr(A)` shift is precisely
   the infinitesimal action on `(det V)^{1/2}`, explaining why as a gl(V)-module
   (and Spin(V ⊕ V*)-module) the spinor representation is canonically
   `Λ(V*) ⊗ (det V)^{1/2}`.
3. `[ρ_spin(A), ρ(v, ξ)] = ρ(Av, -Aᵀξ)`, verifying that `ρ_spin(A)` implements
   the infinitesimal gl(V) ⊂ so(V ⊕ V*) action on Clifford multiplication.
-/
namespace OMA.S_mo_314920

def sgn {k : Type} [Ring k] {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : k :=
  (-1 : k) ^ (S.filter (· < i)).card

def create {k : Type} [Ring k] {n : ℕ} (i : Fin n) (φ : Finset (Fin n) → k)
    (S : Finset (Fin n)) : k :=
  if i ∈ S then sgn i S * φ (S.erase i) else 0

def annihilate {k : Type} [Ring k] {n : ℕ} (i : Fin n) (φ : Finset (Fin n) → k)
    (S : Finset (Fin n)) : k :=
  if i ∉ S then sgn i S * φ (insert i S) else 0

def cliffAct {k : Type} [Ring k] {n : ℕ} (v ξ : Fin n → k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) : k :=
  ∑ i : Fin n, v i * annihilate i φ S + ∑ j : Fin n, ξ j * create j φ S

def spinAct {k : Type} [Field k] {n : ℕ} (A : Fin n → Fin n → k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) : k :=
  (2 : k)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
    A i j * (annihilate i (create j φ) S - create j (annihilate i φ) S)

def extAct {k : Type} [Ring k] {n : ℕ} (A : Fin n → Fin n → k)
    (φ : Finset (Fin n) → k) (S : Finset (Fin n)) : k :=
  - ∑ i : Fin n, ∑ j : Fin n, A i j * create j (annihilate i φ) S

theorem main :
    ∀ (k : Type) [Field k], (2 : k) ≠ 0 →
    ∀ (n : ℕ) (v ξ : Fin n → k) (A : Fin n → Fin n → k)
      (φ : Finset (Fin n) → k) (S : Finset (Fin n)),
      (cliffAct v ξ (cliffAct v ξ φ) S = (∑ i : Fin n, v i * ξ i) * φ S) ∧
      (spinAct A φ S = extAct A φ S + (2 : k)⁻¹ * (∑ i : Fin n, A i i) * φ S) ∧
      (spinAct A (cliffAct v ξ φ) S - cliffAct v ξ (spinAct A φ) S =
        cliffAct (fun i => ∑ j : Fin n, A i j * v j)
                 (fun j => - ∑ i : Fin n, A i j * ξ i) φ S) := by
  sorry

end OMA.S_mo_314920
