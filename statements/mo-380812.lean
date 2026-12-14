import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

namespace OMA.S_mo_380812

/-- An additive invariant on a pretriangulated category `C` valued in an abelian group `G`,
i.e. a group homomorphism out of the Grothendieck group `K₀(C)`: additive on distinguished
triangles and negating under the shift `[1]`. -/
structure AdditiveInvariant (C : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (G : Type*) [AddCommGroup G] where
  val : C → G
  map_distTriang : ∀ {T : Triangle C}, T ∈ distTriang C → val T.obj₂ = val T.obj₁ + val T.obj₃
  map_shift_one : ∀ X : C, val (X⟦(1 : ℤ)⟧) = -val X

/-- The full subcategory of objects in `C` whose rank and degree satisfy the fixed-slope
equation `q * deg(E) = p * rk(E)` for a rational slope `p / q` (`q > 0`). In particular,
this contains the zero object and all semi-stable vector bundles of slope `p / q`. -/
def FixedSlope {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (rk deg : AdditiveInvariant C ℤ) (p q : ℤ) : ObjectProperty C :=
  fun E => q * deg.val E = p * rk.val E

/-- The set of rank-degree pairs `(r, d) ∈ ℤ × ℤ` of fixed slope `p / q`, i.e. `q * d = p * r`. -/
def FixedSlopeLattice (p q : ℤ) : Set (ℤ × ℤ) :=
  {v : ℤ × ℤ | q * v.2 = p * v.1}

/-- The set of rank-degree pairs `(r, d) ∈ ℤ × ℤ` realized by Bridgeland's tilted heart
`Coh^#(p/q) = ⟨F_{p/q}[1], T_{p/q}⟩` on an algebraic curve: positive-rank bundles of slope
`> p/q`, shifted negative-rank bundles of slope `≤ p/q`, and torsion sheaves `(0, d)` with
`d ≥ 0`. -/
def TiltedHeartLattice (p q : ℤ) : Set (ℤ × ℤ) :=
  {v : ℤ × ℤ | (0 < v.1 ∧ p * v.1 < q * v.2) ∨ (v.1 < 0 ∧ q * v.2 ≤ p * v.1) ∨ (v.1 = 0 ∧ 0 ≤ v.2)}

/-- MO 380812: Semi-stable vector bundles of fixed slope on an algebraic curve cannot form the
heart of a bounded t-structure on the derived category of perfect complexes.
(1) Universal K₀-generation: for any bounded t-structure `t` on a triangulated category `C`,
    any additive invariant vanishing on `t.heart` vanishes identically on `C`.
(2) Impossibility for fixed-slope bundles: whenever `C` carries additive rank and degree
    invariants realizing `(1, 0)` and `(1, 1)` (such as `O_X` and `O_X(1)` in `Perf(X)`),
    no bounded t-structure on `C` can have its heart contained in `FixedSlope rk deg p q`
    for any rational slope `p / q` (`q > 0`).
(3) Lattice contrast: in `ℤ × ℤ`, `FixedSlopeLattice p q` fails to generate `ℤ × ℤ`,
    whereas Bridgeland's tilted heart lattice `TiltedHeartLattice p q` generates all of `ℤ × ℤ`. -/
theorem main :
    (∀ {C : Type} [Category.{0} C] [HasZeroObject C] [HasShift C ℤ]
      [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
      [IsTriangulated C] (t : TStructure C),
      (∀ X : C, t.bounded X) →
      ∀ {G : Type} [AddCommGroup G] (χ : AdditiveInvariant C G),
      (∀ A : C, t.heart A → χ.val A = 0) →
      ∀ X : C, χ.val X = 0) ∧
    (∀ {C : Type} [Category.{0} C] [HasZeroObject C] [HasShift C ℤ]
      [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
      [IsTriangulated C] (rk deg : AdditiveInvariant C ℤ),
      (∃ O L : C, rk.val O = 1 ∧ deg.val O = 0 ∧ rk.val L = 1 ∧ deg.val L = 1) →
      ∀ (p q : ℤ), 0 < q →
      ∀ (S : ObjectProperty C), S ≤ FixedSlope rk deg p q →
      ¬ ∃ t : TStructure C, (∀ X : C, t.bounded X) ∧ t.heart = S) ∧
    (∀ (p q : ℤ), 0 < q →
      AddSubgroup.closure (FixedSlopeLattice p q) ≠ ⊤ ∧
      AddSubgroup.closure (TiltedHeartLattice p q) = ⊤) := by
  sorry

end OMA.S_mo_380812
