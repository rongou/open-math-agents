import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_386754

open Matrix

/-!
# Bounded-Time Constructive Minkowski–Hlawka Lattice Algorithm (MO-386754)

Conway & Sloane (*Sphere Packings, Lattices and Groups*, p. 18) note that Minkowski–Hlawka
density lattices can be constructed in bounded time by searching a finite family of lattices.
We formalize the classical Rogers / prime-index sublattice algorithm over `ℤ^n`:

For a prime `p` and nonzero `a ∈ (ℤ/pℤ)^n \ {0}`, define the index-`p` sublattice
`Λ_a = { x ∈ ℤ^n | ∑ i, a i * x i ≡ 0 (mod p) }`.
1. **Exact incidence & finite averaging**: each `x ∈ ℤ^n \ pℤ^n` lies in exactly `p^{n-1} - 1`
   sublattices `Λ_a` (`a ≠ 0`), giving the exact double-counting identity
   `∑_{a ≠ 0} |S ∩ Λ_a| = |S| · (p^{n-1} - 1)`.
2. **Bounded-time existence & centrally symmetric `2p` bound**: if `|S| · (p^{n-1} - 1) < p^n - 1`,
   or if `S` is centrally symmetric (`0 ∉ S`, `-S = S`) and `|S| · (p^{n-1} - 1) < 2 · (p^n - 1)`
   (in particular `|S| ≤ 2p` for `n ≥ 2`), then finite search over `(ℤ/pℤ)^n \ {0}` finds `a ≠ 0`
   with `Λ_a ∩ S = ∅`.
3. **Prime-modulus primitive reduction (the `ζ(n)` factor)**: for any integer `k` with `¬ (p ∣ k)`,
   `k · x ∈ Λ_a ↔ x ∈ Λ_a`, so avoiding primitive vectors in a ball of radius `< p` avoids all
   nonzero vectors in that ball.
4. **Explicit generating vectors & exact covolume `p`**: for any `a` with `a k₀ ≠ 0`, the explicit
   integer matrix `genMatrix a k₀ ∈ M_n(ℤ)` has `det = p` and its `ℤ`-column span is precisely `Λ_a`.
5. **Concrete witness (`n = 2, p = 5, a = (1, 2)`)**: explicit generating matrix of determinant `5`
   whose lattice satisfies `x₀² + x₁² ≥ 5` for every nonzero `x ∈ Λ_{(1,2)}`.
-/

/-- The index-`p` sublattice `Λ_a = { x : Fin n → ℤ | ∑ i, a i * (x i : ZMod p) = 0 }`. -/
abbrev modLattice {p n : Nat} (a : Fin n → ZMod p) (x : Fin n → Int) : Prop :=
  ∑ i : Fin n, a i * (x i : ZMod p) = 0

/-- Explicit `n × n` integer generating matrix for `Λ_a` when `a k₀ ≠ 0` in `ZMod p`. -/
def genMatrix {p n : Nat} [Fact p.Prime] (a : Fin n → ZMod p) (k₀ : Fin n) :
    Matrix (Fin n) (Fin n) Int :=
  fun i j =>
    if j = k₀ then
      if i = k₀ then (p : Int) else 0
    else
      if i = j then 1
      else if i = k₀ then -(((a k₀)⁻¹ * a j).val : Int)
      else 0

theorem main :
    -- (1) Exact incidence count & double-counting identity over `(ZMod p)^n \ {0}`
    (∀ (p n : Nat) [Fact p.Prime] (S : Finset (Fin n → Int)),
        (∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0) →
        ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
          (S.filter (fun x => modLattice a x)).card =
          S.card * (p ^ (n - 1) - 1)) ∧
    -- (2) Bounded-time existence over `(ZMod p)^n \ {0}` (general & centrally symmetric `2p` bound)
    (∀ (p n : Nat) [Fact p.Prime] (S : Finset (Fin n → Int)),
        (∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0) →
        S.card * (p ^ (n - 1) - 1) < p ^ n - 1 →
        ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x) ∧
    (∀ (p n : Nat) [Fact p.Prime] (_ : 2 ≤ n) (S : Finset (Fin n → Int)),
        (∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0) →
        (∀ x ∈ S, -x ∈ S) →
        (0 : Fin n → Int) ∉ S →
        S.card ≤ 2 * p →
        ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x) ∧
    -- (3) Prime-modulus primitive reduction (the `ζ(n)` factor)
    (∀ (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (x : Fin n → Int) (k : Int),
        ¬ ((p : Int) ∣ k) →
        (modLattice a (fun i => k * x i) ↔ modLattice a x)) ∧
    -- (4) Explicit generating vectors & exact determinant `p`
    (∀ (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (k₀ : Fin n),
        a k₀ ≠ 0 →
        (genMatrix a k₀).det = (p : Int) ∧
        (∀ x : Fin n → Int,
          modLattice a x ↔ ∃ z : Fin n → Int, genMatrix a k₀ *ᵥ z = x)) ∧
    -- (5) Concrete witness: `n = 2, p = 5, a = (1, 2)` has `det = 5` and minimal squared norm `≥ 5`
    (letI : Fact (Nat.Prime 5) := ⟨by decide⟩
     let a : Fin 2 → ZMod 5 := fun i => if i.1 = 0 then 1 else 2
     (genMatrix a 0).det = 5 ∧
     ∀ x : Fin 2 → Int, modLattice a x → x ≠ 0 → 5 ≤ x 0 ^ 2 + x 1 ^ 2) := by
  sorry

end OMA.S_mo_386754
