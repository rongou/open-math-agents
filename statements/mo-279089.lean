import Mathlib
/-! # Translation discreteness of pseudo-Anosov elements
https://mathoverflow.net/questions/279089

For the punctured torus use SL(2,Z) and the Farey graph. Vertices are
primitive columns up to sign; equivalently use first columns of unimodular
matrices. A chain below records representatives at each vertex.
-/
namespace OMA.S_mo_279089
abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℤ
def same (a b : G) : Prop := (∀ i, a.1 i 0 = b.1 i 0) ∨ (∀ i, a.1 i 0 = -b.1 i 0)
def adj (a b : G) : Prop := |a.1 0 0 * b.1 1 0 - a.1 1 0 * b.1 0 0| = 1
def chain (a b : G) (k : ℕ) : Prop := ∃ f : ℕ → G, same (f 0) a ∧ same (f k) b ∧ ∀ i < k, adj (f i) (f (i+1))
noncomputable def dist (a b : G) : ℕ := sInf {k | chain a b k}
/-- The subadditive formula for the stable translation length. -/
noncomputable def length (g : G) : ℝ := sInf (Set.range fun k : ℕ => (dist 1 (g^(k+1)) : ℝ) / (k+1))
theorem main : ∃ f : ℕ → G, (∀ n, 2 < |(f n).1.trace| ∧ length (f n) < 2) ∧
  ∀ i j, i ≠ j → ∀ h : G, (f i).1 ≠ (h * f j * h⁻¹).1 ∧ (f i).1 ≠ -(h * f j * h⁻¹).1 := by sorry
end OMA.S_mo_279089
