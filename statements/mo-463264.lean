import Mathlib

namespace OMA.S_mo_463264

/-- The intersection pairing on the Picard lattice `ℤ⁸` of a degree 2 del Pezzo surface,
    with signature `(1, 7)`. -/
def inter (x y : Fin 8 → ℤ) : ℤ :=
  x 0 * y 0 - ∑ i : Fin 7, x i.succ * y i.succ

/-- The canonical class `K = -3H + E₁ + ... + E₇` in the standard basis of `Pic(X̄)`. -/
def K : Fin 8 → ℤ :=
  Fin.cons (-3) (fun _ => 1)

/-- An exceptional class (`(-1)`-curve) on a degree 2 del Pezzo surface satisfies
    `E² = -1` and `E · K = -1`. -/
def isExceptional (e : Fin 8 → ℤ) : Prop :=
  inter e e = -1 ∧ inter e K = -1

/-- Given any 7 pairwise orthogonal exceptional classes `E₀, ..., E₆` in the Picard lattice
    of a degree 2 del Pezzo surface, `H = (1/3)(-K + ∑ Eᵢ)` is an integral class in `Pic(X̄)`
    and `{H, E₀, ..., E₆}` forms an orthonormal `ℤ`-basis of `Pic(X̄)` with `H² = 1`,
    `H · Eᵢ = 0`, and explicit coordinate expansion `x = (x · H) H - ∑ (x · Eᵢ) Eᵢ`. -/
theorem main :
    ∀ (E : Fin 7 → (Fin 8 → ℤ)),
    (∀ i : Fin 7, isExceptional (E i)) →
    (∀ i j : Fin 7, i ≠ j → inter (E i) (E j) = 0) →
    ∃! H : Fin 8 → ℤ,
      (3 : ℤ) • H = -K + ∑ i : Fin 7, E i ∧
      inter H H = 1 ∧
      (∀ i : Fin 7, inter H (E i) = 0) ∧
      (∀ x : Fin 8 → ℤ, x = inter x H • H - ∑ i : Fin 7, inter x (E i) • E i) := by
  sorry

end OMA.S_mo_463264
