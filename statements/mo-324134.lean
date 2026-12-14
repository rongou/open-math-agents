import Mathlib.Data.Nat.Basic

/-!
# mo-324134: Homotopy Maurer–Cartan Elements as Perturbations of Strict Maurer–Cartan Elements

Formalizes the perturbation and twisting theory of homotopy Maurer–Cartan (MC) elements
in 3-term shifted `L_∞[1]`-algebras `(V, l₁, l₂, l₃)` over `ℚ`:
1. `QVec` (`ℚ`-vector spaces) and `LInf3` (shifted `L_∞[1]`-algebras truncated at arity 3,
   with symmetric multilinear brackets `l₁, l₂, l₃` satisfying all five Stasheff identities).
2. Strict MC elements (`l₁ x + (1/2) l₂ x x = 0`), homotopy MC curvature
   `mcCurv x = l₁ x + (1/2) l₂ x x + (1/6) l₃ x x x`, homotopy MC elements (`mcCurv x = 0`),
   and twisted operations `l₁^x`, `l₂^x`.
3. Exact perturbation expansion of `mcCurv (x + y)`, exact equivalence characterizing
   homotopy MC perturbations of strict MC elements (curved twisted MC equation with purely
   ternary curvature `(1/6) l₃ x x x`) and of homotopy MC elements (uncurved twisted MC equation).
4. Curved `L_∞` twisting identities: `(l₁^x)² y + l₂^x (mcCurv x) y = 0` and curved twisted
   Leibniz `l₁^x (l₂^x y z) + l₂^x (l₁^x y) z + l₂^x y (l₁^x z) + l₃ (mcCurv x) y z = 0`,
   yielding `(l₁^x)² = 0` and exact Leibniz whenever `x` is a homotopy MC element.
5. Explicit non-vacuous model on `ℚ × ℚ` exhibiting a non-zero strict MC element `x` that
   fails the homotopy MC equation, together with a non-zero perturbation `y` such that
   `x + y` is a homotopy MC element.
-/

namespace OMA.S_mo_324134

/-- A vector space over `ℚ` (`Rat`). -/
structure QVec where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : Rat → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_smul : ∀ a, smul 1 a = a
  mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a)

/-- A shifted `L_∞[1]`-algebra `(V, l₁, l₂, l₃)` over `ℚ` truncated at arity 3
    (with symmetric multilinear brackets satisfying the Stasheff identities of orders 1–5). -/
structure LInf3 where
  V : QVec
  l₁ : V.carrier → V.carrier
  l₂ : V.carrier → V.carrier → V.carrier
  l₃ : V.carrier → V.carrier → V.carrier → V.carrier
  l₁_add : ∀ a b, l₁ (V.add a b) = V.add (l₁ a) (l₁ b)
  l₁_smul : ∀ r a, l₁ (V.smul r a) = V.smul r (l₁ a)
  l₂_comm : ∀ a b, l₂ a b = l₂ b a
  l₂_add_left : ∀ a b c, l₂ (V.add a b) c = V.add (l₂ a c) (l₂ b c)
  l₂_smul_left : ∀ r a b, l₂ (V.smul r a) b = V.smul r (l₂ a b)
  l₃_swap12 : ∀ a b c, l₃ a b c = l₃ b a c
  l₃_swap23 : ∀ a b c, l₃ a b c = l₃ a c b
  l₃_add_1 : ∀ a b c d, l₃ (V.add a b) c d = V.add (l₃ a c d) (l₃ b c d)
  l₃_smul_1 : ∀ r a b c, l₃ (V.smul r a) b c = V.smul r (l₃ a b c)
  st1 : ∀ a, l₁ (l₁ a) = V.zero
  st2 : ∀ a b, V.add (V.add (l₁ (l₂ a b)) (l₂ (l₁ a) b)) (l₂ a (l₁ b)) = V.zero
  st3 : ∀ a b c,
    V.add
      (V.add (V.add (l₁ (l₃ a b c)) (l₃ (l₁ a) b c))
             (V.add (l₃ a (l₁ b) c) (l₃ a b (l₁ c))))
      (V.add (V.add (l₂ (l₂ a b) c) (l₂ (l₂ b c) a)) (l₂ (l₂ c a) b)) = V.zero
  st4 : ∀ a b c d,
    V.add
      (V.add (V.add (l₂ (l₃ a b c) d) (l₂ (l₃ a b d) c))
             (V.add (l₂ (l₃ a c d) b) (l₂ (l₃ b c d) a)))
      (V.add (V.add (V.add (l₃ (l₂ a b) c d) (l₃ (l₂ a c) b d))
                    (V.add (l₃ (l₂ a d) b c) (l₃ (l₂ b c) a d)))
             (V.add (l₃ (l₂ b d) a c) (l₃ (l₂ c d) a b))) = V.zero
  st5 : ∀ a b c d e,
    V.add
      (V.add (V.add (V.add (l₃ (l₃ a b c) d e) (l₃ (l₃ a b d) c e))
                    (V.add (l₃ (l₃ a b e) c d) (l₃ (l₃ a c d) b e)))
             (V.add (l₃ (l₃ a c e) b d) (l₃ (l₃ a d e) b c)))
      (V.add (V.add (l₃ (l₃ b c d) a e) (l₃ (l₃ b c e) a d))
             (V.add (l₃ (l₃ b d e) a c) (l₃ (l₃ c d e) a b))) = V.zero

/-- Strict Maurer–Cartan equation `l₁ x + (1/2) l₂ x x = 0` (ignoring `l₃`). -/
def IsStrictMC (L : LInf3) (x : L.V.carrier) : Prop :=
  L.V.add (L.l₁ x) (L.V.smul (1 / 2) (L.l₂ x x)) = L.V.zero

/-- Homotopy Maurer–Cartan curvature `mcCurv x = l₁ x + (1/2) l₂ x x + (1/6) l₃ x x x`. -/
def mcCurv (L : LInf3) (x : L.V.carrier) : L.V.carrier :=
  L.V.add (L.V.add (L.l₁ x) (L.V.smul (1 / 2) (L.l₂ x x)))
          (L.V.smul (1 / 6) (L.l₃ x x x))

/-- Homotopy Maurer–Cartan element: `mcCurv L x = 0`. -/
def IsHomotopyMC (L : LInf3) (x : L.V.carrier) : Prop :=
  mcCurv L x = L.V.zero

/-- Twisted unary operation `l₁^x y = l₁ y + l₂ x y + (1/2) l₃ x x y`. -/
def twist1 (L : LInf3) (x y : L.V.carrier) : L.V.carrier :=
  L.V.add (L.V.add (L.l₁ y) (L.l₂ x y)) (L.V.smul (1 / 2) (L.l₃ x x y))

/-- Twisted binary operation `l₂^x y z = l₂ y z + l₃ x y z`. -/
def twist2 (L : LInf3) (x y z : L.V.carrier) : L.V.carrier :=
  L.V.add (L.l₂ y z) (L.l₃ x y z)

/--
Main theorem for `mo-324134`:
1. Exact perturbation expansion of homotopy MC curvature:
   `mcCurv (x + y) = mcCurv x + l₁^x y + (1/2) l₂^x y y + (1/6) l₃ y y y`.
2. Homotopy MC perturbations of a strict MC element `x`: `x + y` is a homotopy MC element
   iff `y` solves the curved twisted MC equation with purely ternary curvature `(1/6) l₃ x x x`.
3. Homotopy MC perturbations of a homotopy MC element `x`: `x + y` is a homotopy MC element
   iff `y` solves the uncurved twisted MC equation `l₁^x y + (1/2) l₂^x y y + (1/6) l₃ y y y = 0`.
4. Curved `L_∞` twisting identities:
   - `(l₁^x)² y + l₂^x (mcCurv x) y = 0` (so `(l₁^x)² = 0` whenever `IsHomotopyMC L x`),
   - `l₁^x (l₂^x y z) + l₂^x (l₁^x y) z + l₂^x y (l₁^x z) + l₃ (mcCurv x) y z = 0`
     (so `(l₁^x, l₂^x)` satisfies the exact Leibniz rule whenever `IsHomotopyMC L x`).
5. Explicit non-vacuous model `L : LInf3` with non-zero `x, y` where `x` is a strict MC
   element that is not a homotopy MC element, while `x + y` is a homotopy MC element.
-/
theorem main :
    (∀ (L : LInf3) (x y : L.V.carrier),
      mcCurv L (L.V.add x y) =
        L.V.add (L.V.add (L.V.add (mcCurv L x) (twist1 L x y))
                         (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y))) ∧
    (∀ (L : LInf3) (x y : L.V.carrier), IsStrictMC L x →
      (IsHomotopyMC L (L.V.add x y) ↔
        L.V.add (L.V.add (L.V.add (L.V.smul (1 / 6) (L.l₃ x x x)) (twist1 L x y))
                         (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y)) = L.V.zero)) ∧
    (∀ (L : LInf3) (x y : L.V.carrier), IsHomotopyMC L x →
      (IsHomotopyMC L (L.V.add x y) ↔
        L.V.add (L.V.add (twist1 L x y) (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y)) = L.V.zero)) ∧
    (∀ (L : LInf3) (x : L.V.carrier),
      (∀ y : L.V.carrier,
        L.V.add (twist1 L x (twist1 L x y)) (twist2 L x (mcCurv L x) y) = L.V.zero) ∧
      (∀ y z : L.V.carrier,
        L.V.add (L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                                  (twist2 L x (twist1 L x y) z))
                         (twist2 L x y (twist1 L x z)))
                (L.l₃ (mcCurv L x) y z) = L.V.zero) ∧
      (IsHomotopyMC L x →
        (∀ y : L.V.carrier, twist1 L x (twist1 L x y) = L.V.zero) ∧
        (∀ y z : L.V.carrier,
          L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                           (twist2 L x (twist1 L x y) z))
                  (twist2 L x y (twist1 L x z)) = L.V.zero))) ∧
    (∃ (L : LInf3) (x y : L.V.carrier),
      x ≠ L.V.zero ∧ y ≠ L.V.zero ∧
      IsStrictMC L x ∧ ¬ IsHomotopyMC L x ∧ IsHomotopyMC L (L.V.add x y)) := by
  sorry

end OMA.S_mo_324134
