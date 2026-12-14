import Mathlib

/-!
# From the stable 61-stem to the Kervaire problem in dimension 126

Source: https://mathoverflow.net/questions/397905 (jdc)
Credit: @Eloitor

The question asks what new step in Minami's manuscript connects Wang and Xu's
61-stem computation to dimension 126. We state the proposed implication in
the Theorem of https://arxiv.org/abs/2106.14604v1, §1, and its application
at k = 5. For Nₖ = 2^k − 1, the same hypothesis on stem 2Nₖ − 1 is used
to halve two successive Whitehead squares, including the one on S^(4Nₖ+3).

The last conclusion, divisibility on S^127, is the strong Kervaire invariant
one assertion in dimension 126 (Barratt–Jones–Mahowald, The Kervaire invariant
problem, Cor. 3.2). It implies existence of a Kervaire class of order two.
We state Minami's claim as a conjecture. The later work of Lin–Wang–Xu
(https://arxiv.org/abs/2412.10879) on existence alone does not supply this step.
-/

namespace OMA.S_mo_397905

open scoped unitInterval

/-- Sⁿ as the n-cube with its entire boundary identified to one point. -/
abbrev CubeSphere (n : ℕ) :=
  Quot (fun x y : Fin n → I => x ∈ Cube.boundary (Fin n) ∧ y ∈ Cube.boundary (Fin n))

def collapse {n : ℕ} (x : Fin n → I) : CubeSphere n := Quot.mk _ x

/-- By Freudenthal, π_(2d+2)(S^(d+2)) is already the stable d-stem.
Mathlib writes the homotopy group law multiplicatively. -/
def NoTwoTorsion (d : ℕ) : Prop :=
  ∀ a : HomotopyGroup.Pi (2 * d + 2) (CubeSphere (d + 2)) (collapse 0),
    a * a = 1 → a = 1

/-- Boundary of the product of two n-cubes. -/
abbrev ProductBoundary (n : ℕ) :=
  {p : (Fin n → I) × (Fin n → I) //
    p.1 ∈ Cube.boundary (Fin n) ∨ p.2 ∈ Cube.boundary (Fin n)}

/-- For n = d + 1, the attaching map of the top cell of Sⁿ × Sⁿ followed
by the fold Sⁿ ∨ Sⁿ → Sⁿ represents the Whitehead square of the identity.
On each face we collapse the other cube's boundary. The prescriptions agree
on the intersection. A based parametrization e of the product boundary
only affects the sign of the class, which does not affect divisibility. -/
def WhiteheadSquareIsDouble (d : ℕ) : Prop :=
  ∃ (e : CubeSphere (2 * d + 1) ≃ₜ ProductBoundary (d + 1))
    (w : GenLoop (Fin (2 * d + 1)) (CubeSphere (d + 1)) (collapse 0)),
    (e (collapse 0)).val = (0, 0) ∧
    (∀ t : Fin (2 * d + 1) → I,
      let p := (e (collapse t)).val
      (p.1 ∈ Cube.boundary (Fin (d + 1)) → w t = collapse p.2) ∧
      (p.2 ∈ Cube.boundary (Fin (d + 1)) → w t = collapse p.1)) ∧
    ∃ a : HomotopyGroup.Pi (2 * d + 1) (CubeSphere (d + 1)) (collapse 0),
      a * a = ⟦w⟧

/-- Minami's proposed transfer and the two conclusions for N₅ = 31,
where the input is Wang and Xu's vanishing of the stable 61-stem. -/
theorem main :
    (∀ k : ℕ, 3 ≤ k →
      let n := 2 ^ k - 1
      NoTwoTorsion (2 * n - 1) →
        WhiteheadSquareIsDouble (2 * n) ∧ WhiteheadSquareIsDouble (4 * n + 2)) ∧
    WhiteheadSquareIsDouble 62 ∧ WhiteheadSquareIsDouble 126 := by
  sorry

end OMA.S_mo_397905
