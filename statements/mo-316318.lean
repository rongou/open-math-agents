import Mathlib

namespace OMA.S_mo_316318

/-- The coordinate ring of the nodal curve `Spec (ℚ[t][X]/(X^2 - t^2))`, realized as the
subalgebra of pairs `(p, q) ∈ ℚ[t] × ℚ[t]` agreeing at `0`. -/
def NodalRing : Subalgebra (Polynomial ℚ) (Polynomial ℚ × Polynomial ℚ) where
  carrier := { p | p.1.eval 0 = p.2.eval 0 }
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' := by intro r; simp

/-- The ideal of the first irreducible component `{p = 0}` inside `NodalRing`. -/
def compIdeal : Ideal NodalRing where
  carrier := { p | p.1.1 = 0 }
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    change a.1.1 + b.1.1 = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    change c.1.1 * x.1.1 = 0
    rw [hx, mul_zero]

/-- For the finite morphism `f : Spec (NodalRing) → Spec (ℚ[t])` and the closed immersion
`j : Z → Spec (NodalRing)` of the irreducible component `Z = V(compIdeal)`, the canonical map
from the 0-dualizing module `ω_{f ∘ j} = Hom_{ℚ[t]}(NodalRing / compIdeal, ℚ[t])` to the
pullback `j^* ω_f = ω_f / (compIdeal · ω_f)` is not surjective: there exists
`φ ∈ Hom_{ℚ[t]}(NodalRing, ℚ[t])` that cannot be written as `ψ + ∑_i a_i · φ_i` with
`ψ` vanishing on `compIdeal` and `a_i ∈ compIdeal`. -/
theorem main :
    ∃ φ : NodalRing →ₗ[Polynomial ℚ] Polynomial ℚ,
      ∀ ψ : NodalRing →ₗ[Polynomial ℚ] Polynomial ℚ,
        (∀ x ∈ compIdeal, ψ x = 0) →
        ∀ (n : ℕ) (a : Fin n → compIdeal) (φs : Fin n → (NodalRing →ₗ[Polynomial ℚ] Polynomial ℚ)),
          ¬ (∀ b : NodalRing, φ b = ψ b + ∑ i : Fin n, φs i ((a i : NodalRing) * b)) := by
  sorry

end OMA.S_mo_316318
