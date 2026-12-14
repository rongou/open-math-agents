import Mathlib

/-!
# A 5-connected planar perfect graph

Source: https://mathoverflow.net/questions/475406 (Licheng Zhang).
Formalization: @sniffa007.

For finite simple graphs, Fáry's theorem allows planarity to be expressed
by a straight-line plane drawing. The drawing conditions follow the project's
statement for arxiv-2610.21210. The question asks about arbitrary planar graphs.
-/

namespace OMA.S_mo_475406

def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    (∀ a b v, G.Adj a b → v ≠ a → v ≠ b →
      p v ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

def FiveConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  5 < n ∧ ∀ S : Finset (Fin n), S.card < 5 →
    (G.induce {v | v ∉ S}).Connected

def IsPerfect {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Set (Fin n), (G.induce S).chromaticNumber = ((G.induce S).cliqueNum : ℕ∞)

theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    FiveConnected G ∧ IsPlanar G ∧ IsPerfect G := by
  sorry

end OMA.S_mo_475406
