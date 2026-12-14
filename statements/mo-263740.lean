import Mathlib

namespace OMA.S_mo_263740

/-- The variety of commuting pairs in sl_2(ℂ). -/
def CommPairs : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :=
  {p | p.1.trace = 0 ∧ p.2.trace = 0 ∧ p.1 * p.2 = p.2 * p.1}

/-- Map a pair of 2×2 matrices to its 8 entries. -/
def matEntries (p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2 → ℂ
  | Sum.inl (i, j) => p.1 i j
  | Sum.inr (i, j) => p.2 i j

/-- A polynomial function on CommPairs that is invariant under simultaneous SL_2(ℂ)-conjugation. -/
def IsInvPolyOnM (f : CommPairs → ℂ) : Prop :=
  (∃ P : MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ,
    ∀ p : CommPairs, f p = MvPolynomial.eval (matEntries p.1) P) ∧
  (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p q : CommPairs),
    q.1 = (g.1 * p.1.1 * g⁻¹.1, g.1 * p.1.2 * g⁻¹.1) → f q = f p)

/-- A polynomial function on ℂ × ℂ (identified with h × h) invariant under W = {±1}. -/
def IsWInvPoly (h : ℂ × ℂ → ℂ) : Prop :=
  (∃ Q : MvPolynomial (Fin 2) ℂ,
    ∀ z : ℂ × ℂ, h z = MvPolynomial.eval ![z.1, z.2] Q) ∧
  (∀ z : ℂ × ℂ, h (-z.1, -z.2) = h z)

/-- The Cartan embedding h × h → CommPairs sending (a, b) to (diag(a, -a), diag(b, -b)). -/
def cartanPair (z : ℂ × ℂ) : CommPairs :=
  ⟨(!![z.1, 0; 0, -z.1], !![z.2, 0; 0, -z.2]), by
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.trace]
    · simp [Matrix.trace]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]⟩

/-- Chevalley restriction theorem for commuting pairs in sl_2(ℂ):
the restriction map ℂ[M]^G → ℂ[h × h]^W is a bijection (and hence a ring isomorphism). -/
theorem main :
    (∀ f₁ f₂ : CommPairs → ℂ, IsInvPolyOnM f₁ → IsInvPolyOnM f₂ →
      (∀ z : ℂ × ℂ, f₁ (cartanPair z) = f₂ (cartanPair z)) → f₁ = f₂) ∧
    (∀ h : ℂ × ℂ → ℂ, IsWInvPoly h →
      ∃ f : CommPairs → ℂ, IsInvPolyOnM f ∧ ∀ z : ℂ × ℂ, f (cartanPair z) = h z) := by
  sorry

end OMA.S_mo_263740
