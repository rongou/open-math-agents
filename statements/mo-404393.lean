import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# MathOverflow 404393: Scissor congruence for foliated polygons

We formalize scissor congruence (polygonal equidecomposability) in `ℝ²` respecting the
horizontal foliation, i.e., allowing only translations and half-turns (`180°` rotations).
By the classical Hadwiger–Glur theorem (1951), there is **no obstruction** beyond equal
area:
1. Both translation-only equidecomposability (`Equidecomp true`) and foliation-preserving
   equidecomposability (`Equidecomp false`) are symmetric and transitive (partial
   equivalence relations on subsets of `ℝ²`, and equivalence relations on polygonal
   regions), and translation-only implies foliation-preserving.
2. Any two equal-area axis-aligned horizontal rectangles are equidecomposable by
   translations alone — regardless of whether their height ratio is rational or irrational.
3. Any finite pairwise-disjoint union of horizontal rectangles reduces by translations
   alone to a single horizontal rectangle of the same total area.
4. Every triangle with a horizontal base is foliation-equidecomposable (using translations
   and half-turns) to an equal-area horizontal rectangle; consequently, any two equal-area
   horizontal-base triangles are foliation-equidecomposable.
5. In particular, the unit square `[0, 1] × [0, 1]` and the equal-area rectangle
   `[0, √2] × [0, 1/√2]` (irrational height ratio `√2`) are equidecomposable by
   translations alone.
-/

namespace OMA.S_mo_404393

/-- An open half-plane `{ (x, y) ∈ ℝ² | a * x + b * y < c }`. -/
structure HalfPlane where
  a : ℝ
  b : ℝ
  c : ℝ

/-- A convex polygonal piece given as a finite intersection of open half-planes. -/
abbrev PolyPiece := List HalfPlane

/-- The subset of `ℝ²` cut out by a convex polygonal piece. -/
def PolyPiece.set (P : PolyPiece) : Set (ℝ × ℝ) :=
  { p | ∀ h ∈ P, h.a * p.1 + h.b * p.2 < h.c }

/-- A non-degenerate line `{ (x, y) ∈ ℝ² | a * x + b * y = c }` in `ℝ²`. -/
structure Line where
  a : ℝ
  b : ℝ
  c : ℝ
  nondeg : a ≠ 0 ∨ b ≠ 0

/-- An isometry of `ℝ²` preserving the horizontal foliation: either a translation
(`sign = 1`) or a `180°` half-turn (`sign = -1`). -/
structure FoliationIso where
  sign : Int
  hsign : sign = 1 ∨ sign = -1
  tx : ℝ
  ty : ℝ

/-- Action of a foliation-preserving isometry on `ℝ²`. -/
def FoliationIso.apply (g : FoliationIso) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((g.sign : ℝ) * p.1 + g.tx, (g.sign : ℝ) * p.2 + g.ty)

/-- Polygonal equidecomposability respecting the horizontal foliation (or by translations
alone when `onlyTrans = true`), up to a finite union of non-degenerate lines. -/
def Equidecomp (onlyTrans : Bool) (X Y : Set (ℝ × ℝ)) : Prop :=
  ∃ (pieces : List (PolyPiece × FoliationIso)) (lines : List Line),
    (onlyTrans = true → ∀ pg ∈ pieces, pg.2.sign = 1) ∧
    let U : Set (ℝ × ℝ) := { p | ∀ L ∈ lines, L.a * p.1 + L.b * p.2 ≠ L.c }
    (∀ p ∈ U, p ∈ X ↔ ∃ pg ∈ pieces, p ∈ pg.1.set) ∧
    (∀ i j (hi : i < pieces.length) (hj : j < pieces.length), i ≠ j →
      ∀ p ∈ U, p ∈ (pieces[i]).1.set → p ∉ (pieces[j]).1.set) ∧
    (∀ q ∈ U, q ∈ Y ↔ ∃ pg ∈ pieces, ∃ p, p ∈ pg.1.set ∧ pg.2.apply p = q) ∧
    (∀ i j (hi : i < pieces.length) (hj : j < pieces.length), i ≠ j →
      ∀ q ∈ U, (∃ p, p ∈ (pieces[i]).1.set ∧ (pieces[i]).2.apply p = q) →
        ¬ (∃ p, p ∈ (pieces[j]).1.set ∧ (pieces[j]).2.apply p = q))

/-- Open axis-aligned rectangle `(x₀, x₀ + a) × (y₀, y₀ + b)`. -/
def openRect (x₀ y₀ a b : ℝ) : Set (ℝ × ℝ) :=
  { p | x₀ < p.1 ∧ p.1 < x₀ + a ∧ y₀ < p.2 ∧ p.2 < y₀ + b }

/-- Open triangle with horizontal base `(0, 0) -- (b, 0)` and apex `(x₀, h)`. -/
def openTri (b h x₀ : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.2 ∧ p.2 < h ∧ x₀ * p.2 < h * p.1 ∧ h * p.1 + (b - x₀) * p.2 < b * h }

theorem main :
    (∀ onlyTrans : Bool, ∀ X Y : Set (ℝ × ℝ),
      Equidecomp onlyTrans X Y → Equidecomp onlyTrans Y X) ∧
    (∀ onlyTrans : Bool, ∀ X Y Z : Set (ℝ × ℝ),
      Equidecomp onlyTrans X Y → Equidecomp onlyTrans Y Z → Equidecomp onlyTrans X Z) ∧
    (∀ X Y : Set (ℝ × ℝ), Equidecomp true X Y → Equidecomp false X Y) ∧
    (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a * b = c * d →
      Equidecomp true (openRect 0 0 a b) (openRect 0 0 c d)) ∧
    (∀ (n : ℕ) (x y a b : Fin n → ℝ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ i j, i ≠ j → Disjoint (openRect (x i) (y i) (a i) (b i))
                               (openRect (x j) (y j) (a j) (b j))) →
      Equidecomp true
        (⋃ i : Fin n, openRect (x i) (y i) (a i) (b i))
        (openRect 0 0 (∑ i : Fin n, a i * b i) 1)) ∧
    (∀ b h x₀ : ℝ, 0 < b → 0 < h →
      Equidecomp false (openTri b h x₀) (openRect 0 0 b (h / 2))) ∧
    (∀ b₁ h₁ x₁ b₂ h₂ x₂ : ℝ, 0 < b₁ → 0 < h₁ → 0 < b₂ → 0 < h₂ →
      b₁ * h₁ = b₂ * h₂ →
      Equidecomp false (openTri b₁ h₁ x₁) (openTri b₂ h₂ x₂)) ∧
    Equidecomp true (openRect 0 0 1 1) (openRect 0 0 (Real.sqrt 2) (1 / Real.sqrt 2)) := by
  sorry

end OMA.S_mo_404393
