import Mathlib

namespace OMA.S_mo_426154

/-- A morphism `A^1_C -> P^2_C` represented by a triple of complex polynomials with no common root. -/
def IsMorP2 (h : Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) : Prop :=
  ∀ z : ℂ, h.1.eval z ≠ 0 ∨ h.2.1.eval z ≠ 0 ∨ h.2.2.eval z ≠ 0

/-- The degree bound of a polynomial representative of a morphism `A^1_C -> P^2_C`. -/
noncomputable def morDeg (h : Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) : ℕ :=
  max h.1.natDegree (max h.2.1.natDegree h.2.2.natDegree)

/-- Membership in the image of the quotient map
`q : Mor(A^1_C, (P^1_C)^2) -> Mor(A^1_C, Sym^2(P^1_C)) = Mor(A^1_C, P^2_C)`
induced by the `S_2`-action swapping the two factors of `(P^1_C)^2`. -/
def InImageQ (h : Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) : Prop :=
  ∃ (a₀ a₁ b₀ b₁ c₁ c₂ : Polynomial ℂ),
    c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
    (a₀ ≠ 0 ∨ a₁ ≠ 0) ∧ (b₀ ≠ 0 ∨ b₁ ≠ 0) ∧
    c₁ * (a₀ * b₀) = c₂ * h.1 ∧
    c₁ * (a₀ * b₁ + a₁ * b₀) = c₂ * h.2.1 ∧
    c₁ * (a₁ * b₁) = c₂ * h.2.2

/-- The natural map `q : Mor(A^1_C, (P^1_C)^2) -> Mor(A^1_C, P^2_C)` is not an open morphism
in the topology of convergence with bounded degree: there is a morphism `h` in the image of `q`
and a sequence of morphisms `h_k` of uniformly bounded degree converging uniformly on all of `ℂ`
to `h` such that no `h_k` lies in the image of `q`. -/
theorem main :
    ∃ (h : Polynomial ℂ × Polynomial ℂ × Polynomial ℂ)
      (seq : ℕ → Polynomial ℂ × Polynomial ℂ × Polynomial ℂ)
      (D : ℕ),
      IsMorP2 h ∧
      InImageQ h ∧
      (∀ k, IsMorP2 (seq k)) ∧
      (∀ k, morDeg (seq k) ≤ D) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ z : ℂ,
        ‖(seq k).1.eval z - h.1.eval z‖ < ε ∧
        ‖(seq k).2.1.eval z - h.2.1.eval z‖ < ε ∧
        ‖(seq k).2.2.eval z - h.2.2.eval z‖ < ε) ∧
      (∀ k, ¬ InImageQ (seq k)) := by sorry

end OMA.S_mo_426154
