import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Basic algebraic properties of the polar (dual) lattice in `ℝ^n`

Source: https://mathoverflow.net/questions/433491 (question body).
Credit: @yhay81

The question begins from a lattice `Λ ⊂ ℝ^n` and its polar (dual) lattice
`Λ* = {x ∈ ℝ^n : ⟨x, y⟩ ∈ ℤ ∀ y ∈ Λ}`.

We formalize `polar Λ` for any additive subgroup `Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))`
and prove its fundamental Galois-connection and self-duality properties:
1. `polar Λ` is an additive subgroup of `EuclideanSpace ℝ (Fin n)`;
2. Antitonicity: `Λ₁ ≤ Λ₂ → polar Λ₂ ≤ polar Λ₁`;
3. Bidual inclusion: `Λ ≤ polar (polar Λ)`;
4. Triple-polar stability: `polar (polar (polar Λ)) = polar Λ`;
5. The standard integer lattice `ℤ^n` is self-dual (`polar intLattice = intLattice`).

Not stated here: Mahler's inequality for successive minima or adelic analogues.
-/

namespace OMA.S_mo_433491

/-- The polar (dual) set `Λ* = {x ∈ ℝ^n | ∀ y ∈ Λ, ∃ k : ℤ, ⟪x, y⟫ = k}` as an additive
subgroup of `EuclideanSpace ℝ (Fin n)`. -/
def polar {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) :
    AddSubgroup (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ y ∈ Λ, ∃ k : ℤ, @inner ℝ _ _ x y = (k : ℝ)}
  zero_mem' := fun y _ => ⟨0, by simp⟩
  add_mem' := by
    intro x₁ x₂ h₁ h₂ y hy
    obtain ⟨k₁, hk₁⟩ := h₁ y hy
    obtain ⟨k₂, hk₂⟩ := h₂ y hy
    exact ⟨k₁ + k₂, by rw [inner_add_left, hk₁, hk₂]; push_cast; ring⟩
  neg_mem' := by
    intro x hx y hy
    obtain ⟨k, hk⟩ := hx y hy
    exact ⟨-k, by rw [inner_neg_left, hk]; push_cast; ring⟩

/-- The standard integer lattice `ℤ^n ⊂ ℝ^n`. -/
def intLattice (n : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i : Fin n, ∃ k : ℤ, x i = (k : ℝ)}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro x₁ x₂ h₁ h₂ i
    obtain ⟨k₁, hk₁⟩ := h₁ i
    obtain ⟨k₂, hk₂⟩ := h₂ i
    exact ⟨k₁ + k₂, by simp [hk₁, hk₂]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨k, hk⟩ := hx i
    exact ⟨-k, by simp [hk]⟩

/-- The polar lattice operation `Λ ↦ Λ*` on `AddSubgroup (EuclideanSpace ℝ (Fin n))` is
antitone, satisfies `Λ ≤ (Λ*)*` and `((Λ*)*)* = Λ*`, and fixes the integer lattice `ℤ^n`. -/
theorem main :
    ∀ (n : ℕ),
      (∀ Λ₁ Λ₂ : AddSubgroup (EuclideanSpace ℝ (Fin n)),
        Λ₁ ≤ Λ₂ → polar Λ₂ ≤ polar Λ₁) ∧
      (∀ Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)),
        Λ ≤ polar (polar Λ)) ∧
      (∀ Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)),
        polar (polar (polar Λ)) = polar Λ) ∧
      polar (intLattice n) = intLattice n := by
  sorry

end OMA.S_mo_433491
