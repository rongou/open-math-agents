import Mathlib

/-!
# A crossing-free golden vZome realization of the 57-cell

Source: Ed Pegg, https://math.stackexchange.com/questions/69180
Model: https://www.mathpuzzle.com/57cell.vZome (4.0 beta 78, revision 842)
Direction data: https://github.com/vZome/vzome-core/blob/master/src/main/java/com/vzome/core/math/symmetry/IcosahedralSymmetry.java
Graph construction: SageMath, `graphs.PerkelGraph`.
Credit: @gearashi

The palette is frozen at the question's model: the 19 named golden icosahedral
orbits and the four numbered orbits already specified by prototypes in its XML.
Each edge is one straight strut. Edge interiors must miss every other strut
and every node. These are centerline conditions up to overall enlargement:
disjoint compact segments and nonincident points have positive separation,
and the model permits scaling. Tool menus and rendering are outside this geometric statement.
-/

namespace OMA.S_mse_69180

abbrev Vertex := Fin 3 × ZMod 19
abbrev Point := Fin 3 → ℝ

/-- Orient each Perkel edge from the lower numbered layer to the higher one. -/
def edge (u v : Vertex) : Prop :=
  let d := v.2 - u.2
  (u.1 = 0 ∧ v.1 = 1 ∧ d ∈ ({2, 5, 7} : Finset (ZMod 19))) ∨
  (u.1 = 0 ∧ v.1 = 2 ∧ d ∈ ({5, -4, -8} : Finset (ZMod 19))) ∨
  (u.1 = 1 ∧ v.1 = 2 ∧ d ∈ ({7, -4, -5} : Finset (ZMod 19)))

noncomputable def tau : ℝ := (1 + Real.sqrt 5) / 2

/-- Coordinates in the golden lattice. A common dilation clears rational denominators. -/
def inLattice (p : Point) : Prop :=
  ∀ i, ∃ a b : ℤ, p i = a + b * tau

/-- The twelve red directions at the vertices of the circumscribed icosahedron. -/
def redTips (p : Point) : Prop :=
  ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
    (p = ![a*tau, b, 0] ∨ p = ![0, a*tau, b] ∨ p = ![b, 0, a*tau])

/-- The prototype triples from the frozen icosahedral palette, in model coordinates. -/
noncomputable def prototypes : List Point :=
  let t := tau
  [![1, 0, 0], ![t, 1, 0], ![1+t, 0, -1], ![1, 1, 0], -- blue through green
   ![1, t, 0], ![1+t, 1, 0], ![t, 1, 1-t], -- orange, purple, black
   ![2-t, t, 2-t], ![t, t, 2-t], ![t-1, 3-t, 1-t], -- lavender, olive, maroon
   ![2-t, 2*t-1, 0], ![2*t-1, 1+t, 0], ![2, 2-t, 2*t-3], -- rose, navy, turquoise
   ![3*t-3, 0, 1], ![3*t-3, 2-t, 0], ![2*t-2, 2*t-2, 2], -- coral, sulfur, sand
   ![5-3*t, 1, t], ![5-3*t, 2-t, 2], ![2*t-3, 2*t-3, 5-2*t], -- apple, cinnamon, spruce
   ![11*t-19, 17-10*t, 17*t-28], ![14*t-22, 942-582*t, 40-24*t],
   ![22-14*t, 24*t-40, 942-582*t], ![10-7*t, 0, 5-3*t]]

/-- An allowed displacement has a catalog direction in some icosahedral orientation. -/
def allowed (d : Point) : Prop :=
  ∃ p ∈ prototypes, ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
    R.transpose * R = 1 ∧ (∀ x, redTips x → redTips (R.mulVec x)) ∧
    ∃ a b : ℚ, let c : ℝ := a + b * tau
               c ≠ 0 ∧ d = c • R.mulVec p

/-- Intersections of distinct closed struts can occur only at their shared nodes. -/
def clean (p : Vertex → Point) : Prop :=
  (∀ u v, edge u v → ∀ w, p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v) ∧
  ∀ u v s t, edge u v → edge s t → (u, v) ≠ (s, t) →
    ∀ x ∈ segment ℝ (p u) (p v), x ∈ segment ℝ (p s) (p t) →
      ∃ w, (w = u ∨ w = v) ∧ (w = s ∨ w = t) ∧ x = p w

theorem main : ∃ p : Vertex → Point, Function.Injective p ∧ (∀ v, inLattice (p v)) ∧
    (∀ u v, edge u v → allowed (p v - p u)) ∧ clean p := by
  sorry

end OMA.S_mse_69180
