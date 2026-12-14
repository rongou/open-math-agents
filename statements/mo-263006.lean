import Mathlib

/-! # Matrix representation of the automorphisms of the octonion's algebra without Lie's theory
Source: https://mathoverflow.net/questions/263006

This formalizes the displayed assertion in the question, including its claim
that the three angles have sum `π`.  The assertion is false: the identity
automorphism is a counterexample. -/
namespace OMA.S_mo_263006
noncomputable section

/-- Cayley--Dickson coordinates `a + b ℓ` for the real octonions. -/
abbrev Oct := Quaternion ℝ × Quaternion ℝ

def octMul (x y : Oct) : Oct :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

def dot (x y : Oct) : ℝ := inner ℝ x.1 y.1 + inner ℝ x.2 y.2

def imaginary (x : Oct) : Prop := x.1.re = 0

def block (g : Oct ≃ₗ[ℝ] Oct) (a : ℝ) (x y : Oct) : Prop :=
  g x = Real.cos a • x + Real.sin a • y ∧
  g y = (-Real.sin a) • x + Real.cos a • y

def IsAut (g : Oct ≃ₗ[ℝ] Oct) : Prop :=
  g (1, 0) = (1, 0) ∧ ∀ x y, g (octMul x y) = octMul (g x) (g y)

theorem main : ∀ g : Oct ≃ₗ[ℝ] Oct, IsAut g →
    ∃ (b : Module.Basis (Fin 8) ℝ Oct) (p q r : ℝ),
      b 0 = (1, 0) ∧
      (∀ i : Fin 8, i ≠ 0 → imaginary (b i)) ∧
      (∀ i j, i ≠ j → dot (b i) (b j) = 0) ∧
      b 3 = octMul (b 1) (b 2) ∧ b 5 = octMul (b 1) (b 4) ∧
      b 6 = octMul (b 2) (b 4) ∧ b 7 = octMul (b 3) (b 4) ∧
      p + q + r = Real.pi ∧ g (b 1) = b 1 ∧
      block g p (b 2) (b 3) ∧ block g q (b 4) (b 5) ∧
      block g r (b 6) (b 7) := by sorry

end
end OMA.S_mo_263006
