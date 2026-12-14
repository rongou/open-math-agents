import Mathlib

namespace OMA.S_mo_40634

/-- The signature (p, q) Hermitian form matrix J_{p,q} = diag(I_p, -I_q). -/
def Jpq (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Membership in the indefinite unitary group U(p, q): gᴴ * J_{p,q} * g = J_{p,q}. -/
def inUpq {p q : ℕ} (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) : Prop :=
  g.conjTranspose * Jpq p q * g = Jpq p q

/-- The diagonal embedding φ : ℂˣ → GL(p + q, ℂ) sending z ↦ diag(z I_p, I_q). -/
def hodgeEmbed (p q : ℕ) (z : ℂ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (z • 1) 0 0 1

/--
Faithful formalization of MO 40634 (Groups of Hodge type, U(p, q) example):
For any p, q : ℕ, the diagonal ℂˣ-embedding φ(z) = diag(z I_p, I_q) in GL(p + q, ℂ)
is multiplicative, its U(1)-action by conjugation preserves the real form U(p, q),
and the involution θ(g) = φ(-1) * g * φ(-1)⁻¹ on U(p, q) has fixed-point subgroup
precisely the maximal compact subgroup U(p) × U(q) of block-diagonal unitary matrices.
-/
theorem main :
    ∀ (p q : ℕ),
      (∀ z w : ℂ, hodgeEmbed p q (z * w) = hodgeEmbed p q z * hodgeEmbed p q w) ∧
      hodgeEmbed p q 1 = 1 ∧
      (∀ (z : ℂ) (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ),
        star z * z = 1 → inUpq g →
          inUpq (hodgeEmbed p q z * g * hodgeEmbed p q (star z))) ∧
      (∀ g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ,
        (inUpq g ∧ hodgeEmbed p q (-1) * g * hodgeEmbed p q (-1) = g) ↔
          ∃ (A : Matrix (Fin p) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ),
            A.conjTranspose * A = 1 ∧ D.conjTranspose * D = 1 ∧
            g = Matrix.fromBlocks A 0 0 D) := by
  sorry

end OMA.S_mo_40634
