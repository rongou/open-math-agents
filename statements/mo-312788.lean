import Mathlib.Data.ZMod.Basic

/-!
# Pontryagin square on spin and non-spin manifolds (MathOverflow 312788)

Let `(C1, C2, C3, C4, C5)` be the low-degree part of a cochain complex of abelian groups equipped
with coboundaries `δ1, δ2, δ3, δ4`, biadditive cup products `cup`, and Steenrod `cup1` operations
satisfying the graded Leibniz and Steenrod coboundary identities. For any mod-2 cocycle
`x : C2` (meaning `∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0`, where `b` represents `Sq¹ x = β(x)`),
the Pontryagin square cochain is `P(x) = cup22 x x + cup1_23 x (δ2 x)`.

We formalize the complete answer to MathOverflow 312788:
1. Cochain-level well-definedness and basic laws of `P(x)` modulo 4: `δ4 (P x) ∈ 4 • C5`; changing
   the integral lift `x ↦ x + 2 • y` or adding a coboundary `x ↦ x + δ1 z` alters `P(x)` only by
   an element of `im(δ3) + 4 • C4`; `P(x) ≡ cup22 x x (mod 2)`; and on integral cocycles
   (`δ2 x = δ2 y = 0`), `P` satisfies the quadratic law `P(x + y) - P(x) - P(y) - 2 • cup22 x y = δ3 (cup1_22 x y)`.
2. Spin / Pin⁻ reduction via the Wu formula: whenever a fundamental-class evaluation `ev : C4 →+ ℤ`
   vanishing on `im(δ3)` satisfies the Wu congruence `ev (cup22 x x) ≡ ev (cup22 x ν2) (mod 2)`
   with `ν2 = w₂ + w₁² ∈ 2 • C2`, the mod-4 class `(ev (P x) : ZMod 4)` has trivial mod-2 reduction
   and therefore lies in the order-2 subgroup `{0, 2} ⊆ ZMod 4`.
3. Refutation of the naive Spin / Pin⁻ formulas `P(x) = x ∪ (w₂ + w₁²) + x ∪₁ 2 Sq¹ x` and
   `P(x) = 2 (x ∪₁ Sq¹ x)`: on the Spin 4-manifold model `S² × S²` (`ν2 = 0`, `δ2 = 0`, so
   `Sq¹ x = 0` and `x ∪₁ δ2 x = 0` identically), every `x` satisfies the Spin Wu congruence
   `ev (cup22 x x) ≡ 0 (mod 2)`, yet there exist `e1, e2` with `(ev (P e1) : ZMod 4) = 0`,
   `(ev (P e2) : ZMod 4) = 0`, and `(ev (P (e1 + e2)) : ZMod 4) = 2 ≠ 0`.
4. Contrast with the non-Spin 4-manifold model `ℂP²` (where `ν2` is nontrivial and
   `(ev (P h) : ZMod 4) = 1` does not lie in the order-2 subgroup `{0, 2} ⊆ ZMod 4`), together with
   a nontrivial `Sq¹` torsion cochain model where `cup22 = 0` yet `(ev (P x) : ZMod 4) = 2 ≠ 0`
   purely from the `x ∪₁ δ2 x` term.
-/

namespace OMA.S_mo_312788

theorem main :
    (∀ (C1 C2 C3 C4 C5 : Type)
      [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C3] [AddCommGroup C4] [AddCommGroup C5]
      (δ1 : C1 →+ C2) (δ2 : C2 →+ C3) (δ3 : C3 →+ C4) (δ4 : C4 →+ C5)
      (cup12 : C1 →+ C2 →+ C3) (cup21 : C2 →+ C1 →+ C3)
      (cup13 : C1 →+ C3 →+ C4) (cup31 : C3 →+ C1 →+ C4)
      (cup22 : C2 →+ C2 →+ C4)
      (cup23 : C2 →+ C3 →+ C5) (cup32 : C3 →+ C2 →+ C5)
      (cup1_22 : C2 →+ C2 →+ C3) (cup1_13 : C1 →+ C3 →+ C3)
      (cup1_23 : C2 →+ C3 →+ C4) (cup1_32 : C3 →+ C2 →+ C4)
      (cup1_33 : C3 →+ C3 →+ C5),
      (∀ z : C1, δ2 (δ1 z) = 0) →
      (∀ x : C2, δ3 (δ2 x) = 0) →
      (∀ z : C1, ∀ x : C2, δ3 (cup12 z x) = cup22 (δ1 z) x - cup13 z (δ2 x)) →
      (∀ x : C2, ∀ z : C1, δ3 (cup21 x z) = cup31 (δ2 x) z + cup22 x (δ1 z)) →
      (∀ x y : C2, δ4 (cup22 x y) = cup32 (δ2 x) y + cup23 x (δ2 y)) →
      (∀ x y : C2, δ3 (cup1_22 x y) = cup22 y x - cup22 x y + cup1_32 (δ2 x) y - cup1_23 x (δ2 y)) →
      (∀ z : C1, ∀ b : C3, δ3 b = 0 →
        δ3 (cup1_13 z b) = -cup13 z b - cup31 b z + cup1_23 (δ1 z) b) →
      (∀ x : C2, ∀ b : C3, δ3 b = 0 →
        δ4 (cup1_23 x b) = cup23 x b - cup32 b x + cup1_33 (δ2 x) b) →
      let P : C2 → C4 := fun x => cup22 x x + cup1_23 x (δ2 x)
      (∀ x : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) → ∃ w : C5, δ4 (P x) = 4 • w) ∧
      (∀ x y : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
        ∃ c : C3, ∃ d : C4, P (x + 2 • y) - P x = δ3 c + 4 • d) ∧
      (∀ x : C2, ∀ z : C1, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
        ∃ c : C3, ∃ d : C4, P (x + δ1 z) - P x = δ3 c + 4 • d) ∧
      (∀ x : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) →
        ∃ d : C4, P x - cup22 x x = 2 • d) ∧
      (∀ x y : C2, δ2 x = 0 → δ2 y = 0 →
        P (x + y) - P x - P y - 2 • cup22 x y = δ3 (cup1_22 x y))) ∧
    (∀ (C2 C3 C4 : Type) [AddCommGroup C2] [AddCommGroup C3] [AddCommGroup C4]
      (δ2 : C2 →+ C3) (δ3 : C3 →+ C4)
      (cup22 : C2 →+ C2 →+ C4) (cup1_23 : C2 →+ C3 →+ C4)
      (ev : C4 →+ ℤ) (ν2 : C2),
      (∀ c : C3, ev (δ3 c) = 0) →
      (∃ u : C2, ν2 = 2 • u) →
      (∀ x : C2, (∃ b : C3, δ2 x = 2 • b) →
        ∃ c : C3, ∃ d : C4, cup22 x x - cup22 x ν2 = δ3 c + 2 • d) →
      ∀ x : C2, (∃ b : C3, δ2 x = 2 • b) →
        let q : ZMod 4 := (ev (cup22 x x + cup1_23 x (δ2 x)) : ZMod 4)
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) q = 0 ∧
          ∃ k : ZMod 2, q = 2 * (k.val : ZMod 4)) ∧
    (∃ (C1 C2 C3 C4 C5 : Type)
      (_ : AddCommGroup C1) (_ : AddCommGroup C2) (_ : AddCommGroup C3)
      (_ : AddCommGroup C4) (_ : AddCommGroup C5)
      (δ1 : C1 →+ C2) (δ2 : C2 →+ C3) (δ3 : C3 →+ C4) (δ4 : C4 →+ C5)
      (cup12 : C1 →+ C2 →+ C3) (cup21 : C2 →+ C1 →+ C3)
      (cup13 : C1 →+ C3 →+ C4) (cup31 : C3 →+ C1 →+ C4)
      (cup22 : C2 →+ C2 →+ C4)
      (cup23 : C2 →+ C3 →+ C5) (cup32 : C3 →+ C2 →+ C5)
      (cup1_22 : C2 →+ C2 →+ C3) (cup1_13 : C1 →+ C3 →+ C3)
      (cup1_23 : C2 →+ C3 →+ C4) (cup1_32 : C3 →+ C2 →+ C4)
      (cup1_33 : C3 →+ C3 →+ C5) (ev : C4 →+ ℤ),
      (∀ z : C1, δ2 (δ1 z) = 0) ∧
      (∀ x : C2, δ3 (δ2 x) = 0) ∧
      (∀ z : C1, ∀ x : C2, δ3 (cup12 z x) = cup22 (δ1 z) x - cup13 z (δ2 x)) ∧
      (∀ x : C2, ∀ z : C1, δ3 (cup21 x z) = cup31 (δ2 x) z + cup22 x (δ1 z)) ∧
      (∀ x y : C2, δ4 (cup22 x y) = cup32 (δ2 x) y + cup23 x (δ2 y)) ∧
      (∀ x y : C2, δ3 (cup1_22 x y) = cup22 y x - cup22 x y + cup1_32 (δ2 x) y - cup1_23 x (δ2 y)) ∧
      (∀ z : C1, ∀ b : C3, δ3 b = 0 →
        δ3 (cup1_13 z b) = -cup13 z b - cup31 b z + cup1_23 (δ1 z) b) ∧
      (∀ x : C2, ∀ b : C3, δ3 b = 0 →
        δ4 (cup1_23 x b) = cup23 x b - cup32 b x + cup1_33 (δ2 x) b) ∧
      (∀ c : C3, ev (δ3 c) = 0) ∧
      (∀ x : C2, δ2 x = 0) ∧
      (∀ x : C2, (ev (cup22 x x) : ZMod 2) = 0) ∧
      ∃ e1 e2 : C2,
        (ev (cup22 e1 e1 + cup1_23 e1 (δ2 e1)) : ZMod 4) = 0 ∧
        (ev (cup22 e2 e2 + cup1_23 e2 (δ2 e2)) : ZMod 4) = 0 ∧
        (ev (cup22 (e1 + e2) (e1 + e2) + cup1_23 (e1 + e2) (δ2 (e1 + e2))) : ZMod 4) = 2 ∧
        (ev (cup22 (e1 + e2) 0 + cup1_23 (e1 + e2) (δ2 (e1 + e2))) : ZMod 4) = 0) ∧
    (∃ (C2 C4 : Type) (_ : AddCommGroup C2) (_ : AddCommGroup C4)
      (cup22 : C2 →+ C2 →+ C4) (ev : C4 →+ ℤ) (ν2 h : C2),
      (∀ x : C2, (ev (cup22 x x) : ZMod 2) = (ev (cup22 x ν2) : ZMod 2)) ∧
      (ev (cup22 h h) : ZMod 4) = 1 ∧
      ∀ k : ZMod 2, (ev (cup22 h h) : ZMod 4) ≠ 2 * (k.val : ZMod 4)) ∧
    (∃ (C1 C2 C3 C4 C5 : Type)
      (_ : AddCommGroup C1) (_ : AddCommGroup C2) (_ : AddCommGroup C3)
      (_ : AddCommGroup C4) (_ : AddCommGroup C5)
      (δ1 : C1 →+ C2) (δ2 : C2 →+ C3) (δ3 : C3 →+ C4) (δ4 : C4 →+ C5)
      (cup12 : C1 →+ C2 →+ C3) (cup21 : C2 →+ C1 →+ C3)
      (cup13 : C1 →+ C3 →+ C4) (cup31 : C3 →+ C1 →+ C4)
      (cup22 : C2 →+ C2 →+ C4)
      (cup23 : C2 →+ C3 →+ C5) (cup32 : C3 →+ C2 →+ C5)
      (cup1_22 : C2 →+ C2 →+ C3) (cup1_13 : C1 →+ C3 →+ C3)
      (cup1_23 : C2 →+ C3 →+ C4) (cup1_32 : C3 →+ C2 →+ C4)
      (cup1_33 : C3 →+ C3 →+ C5) (ev : C4 →+ ℤ),
      (∀ z : C1, δ2 (δ1 z) = 0) ∧
      (∀ x : C2, δ3 (δ2 x) = 0) ∧
      (∀ z : C1, ∀ x : C2, δ3 (cup12 z x) = cup22 (δ1 z) x - cup13 z (δ2 x)) ∧
      (∀ x : C2, ∀ z : C1, δ3 (cup21 x z) = cup31 (δ2 x) z + cup22 x (δ1 z)) ∧
      (∀ x y : C2, δ4 (cup22 x y) = cup32 (δ2 x) y + cup23 x (δ2 y)) ∧
      (∀ x y : C2, δ3 (cup1_22 x y) = cup22 y x - cup22 x y + cup1_32 (δ2 x) y - cup1_23 x (δ2 y)) ∧
      (∀ z : C1, ∀ b : C3, δ3 b = 0 →
        δ3 (cup1_13 z b) = -cup13 z b - cup31 b z + cup1_23 (δ1 z) b) ∧
      (∀ x : C2, ∀ b : C3, δ3 b = 0 →
        δ4 (cup1_23 x b) = cup23 x b - cup32 b x + cup1_33 (δ2 x) b) ∧
      (∀ c : C3, ev (δ3 c) = 0) ∧
      (∀ x y : C2, cup22 x y = 0) ∧
      ∃ x : C2, (∃ b : C3, δ2 x = 2 • b ∧ δ3 b = 0) ∧
        (ev (cup22 x x + cup1_23 x (δ2 x)) : ZMod 4) = 2) := by
  sorry

end OMA.S_mo_312788
