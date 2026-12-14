import Mathlib.Topology.Algebra.Group.Basic

/-!
# Which cocycles (function classes) compute H*(BG, A) for G a compact Lie group?

Source: https://mathoverflow.net/questions/405211 (question body).
Credit: @yhay81

In the setup of the question, for a topological group `G`, an abelian group `A` (with trivial
`G`-action), and a class `F` of functions (such as continuous functions), one defines the
inhomogeneous group cochain complex and computes group cohomology `H^*_F(G; A)`.

We state the fundamental cochain complex property `d² = 0` in degrees `1 → 2 → 3` together
with preservation of continuity:
* `d₁ f (g₁, g₂) = f g₂ - f (g₁ * g₂) + f g₁`
* `d₂ c (g₁, g₂, g₃) = c (g₂, g₃) - c (g₁ * g₂, g₃) + c (g₁, g₂ * g₃) - c (g₁, g₂)`
For every group `G`, additive abelian group `A`, and `f : G → A`, `d₂ (d₁ f) = 0`.
Moreover, when `G` is a topological group and `A` is a topological additive group, `d₁` maps
continuous 1-cochains to continuous 2-cochains and `d₂` maps continuous 2-cochains to
continuous 3-cochains.

Not stated here: which classes of functions (`L^2`, `L^∞`, polynomial, piecewise smooth)
compute the Borel cohomology `H^*(BG; A)`.
-/

namespace OMA.S_mo_405211

/-- The inhomogeneous 1-to-2 group coboundary (trivial action). -/
def d1 {G A : Type} [Group G] [AddCommGroup A] (f : G → A) (p : G × G) : A :=
  f p.2 - f (p.1 * p.2) + f p.1

/-- The inhomogeneous 2-to-3 group coboundary (trivial action). -/
def d2 {G A : Type} [Group G] [AddCommGroup A] (c : G × G → A) (t : G × G × G) : A :=
  c (t.2.1, t.2.2) - c (t.1 * t.2.1, t.2.2) + c (t.1, t.2.1 * t.2.2) - c (t.1, t.2.1)

/-- The inhomogeneous coboundaries satisfy `d₂ ∘ d₁ = 0` and preserve continuity for
topological groups `G` and `A`. -/
theorem main :
    (∀ (G A : Type) [Group G] [AddCommGroup A] (f : G → A) (t : G × G × G),
      d2 (d1 f) t = 0) ∧
    (∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A],
      (∀ f : G → A, Continuous f → Continuous (d1 f)) ∧
      (∀ c : G × G → A, Continuous c → Continuous (d2 c))) := by
  sorry

end OMA.S_mo_405211
