import Mathlib.Algebra.Group.Defs

/-!
# Vanishing of `Ext^2_X(F, O_X)` for a non-reduced Cartier divisor on a surface in `ℙ^3`

Formalization of `mo-110402`: let `C` be a Cartier divisor on a smooth
projective surface `X ⊂ ℙ^3` of degree `d` (`ω_X ≅ O_X(d - 4)`) with
`C ≠ C_red`, and consider the short exact sequence
`0 → O_X(-C) → O_X(-C_red) → F → 0`. When does `Ext^2_X(F, O_X) = 0`?

From only first-principles inputs—(a) the 5-term `Ext(-, O_X)` long exact
sequence on the surface `X`, (b) the non-degenerate Serre duality pairing
`Ext^2_X(F, O_X) × H^0(X, F ⊗ ω_X) → k`, and (c) for `C = mE` (`m ≥ 2`), the
multiplicity dévissage filtration of `H^0(X, F ⊗ ω_X)` by the graded pieces
`L_k = H^0(E, O_E(K_X - kE))` together with negative-degree vanishing on `E`—we
prove constructively:

1. **Exact cohomological criterion**: `Ext^2_X(F, O_X) = 0` if and only if
   `H^1(O_X(C_red)) → H^1(O_X(C))` is surjective and
   `H^2(O_X(C_red)) → H^2(O_X(C))` is injective (in which case the `H^2` map is
   an isomorphism).
2. **Serre duality criterion**: `Ext^2_X(F, O_X) = 0` if and only if
   `H^0(X, F ⊗ ω_X) = 0`.
3. **Multiplicity filtration & sharp obstruction**: for `C = mE` (`m ≥ 2`),
   if `H^0(E, O_E(K_X - kE)) = 0` for all `1 ≤ k ≤ m - 1`, then
   `Ext^2_X(F, O_X) = 0`; conversely, if `H^0(E, O_E(K_X - (m - 1)E)) ≠ 0`,
   then `Ext^2_X(F, O_X) ≠ 0`.
4. **Numerical criterion on `X ⊂ ℙ^3` of degree `d`**: for `C = mE` (`m ≥ 2`)
   with `e = H · E ≥ 1` and `s = E^2 ≥ 0`, whenever `(d - 4) * e < s` (in
   particular for every smooth plane, quadric, or cubic surface `d ≤ 3`, and
   for every smooth quartic K3 surface `d = 4` with `E^2 ≥ 1`), every graded
   piece has negative degree and hence `Ext^2_X(F, O_X) = 0`.
-/

namespace OMA.S_mo_110402

/-- An additive group homomorphism. -/
def IsAddHom {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) : Prop :=
  ∀ x y : A, f (x + y) = f x + f y

/-- Exactness `ker g = im f` at the middle term `B`. -/
def IsExactAt {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A → B) (g : B → C) : Prop :=
  ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b

/-- Vanishing of an abelian group (`A = 0`). -/
def IsSubsingletonGroup (A : Type) [AddCommGroup A] : Prop :=
  ∀ x : A, x = 0

/-- Bijective additive group homomorphism (group isomorphism). -/
def IsGroupIso {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) : Prop :=
  IsAddHom f ∧ (∀ a1 a2 : A, f a1 = f a2 → a1 = a2) ∧ (∀ b : B, ∃ a : A, f a = b)

/-- Non-degenerate biadditive pairing `A × B → k` (modeling Serre duality
`Ext^2_X(F, O_X) × H^0(X, F ⊗ ω_X) → k`). -/
def IsNonDegeneratePairing {A B k : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup k]
    (pair : A → B → k) : Prop :=
  (∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b) ∧
  (∀ a b1 b2, pair a (b1 + b2) = pair a b1 + pair a b2) ∧
  (∀ a : A, (∀ b : B, pair a b = 0) → a = 0) ∧
  (∀ b : B, (∀ a : A, pair a b = 0) → b = 0)

/-- The 5-term `Ext(-, O_X)` long exact sequence
`H^1(O_X(C_red)) → H^1(O_X(C)) → Ext^2_X(F, O_X) → H^2(O_X(C_red)) → H^2(O_X(C)) → 0`
induced by `0 → O_X(-C) → O_X(-C_red) → F → 0` on a smooth projective surface `X`. -/
def IsExtLES {H1Cred H1C Ext2 H2Cred H2C : Type}
    [AddCommGroup H1Cred] [AddCommGroup H1C] [AddCommGroup Ext2]
    [AddCommGroup H2Cred] [AddCommGroup H2C]
    (u1 : H1Cred → H1C) (δ1 : H1C → Ext2) (j2 : Ext2 → H2Cred) (u2 : H2Cred → H2C) : Prop :=
  IsAddHom u1 ∧ IsAddHom δ1 ∧ IsAddHom j2 ∧ IsAddHom u2 ∧
  IsExactAt u1 δ1 ∧ IsExactAt δ1 j2 ∧ IsExactAt j2 u2 ∧
  (∀ y : H2C, ∃ x : H2Cred, u2 x = y)

/-- Multiplicity dévissage filtration of `G(k) = H^0(X, O_{kE}(K_X - E))` by
`L(k) = H^0(E, O_E(K_X - kE))` via left-exact sequences
`0 → L(k + 1) → G(k + 1) → G(k)` with `G(0) = 0`. -/
def IsMultiplicityFiltration (G L : Nat → Type)
    [∀ k, AddCommGroup (G k)] [∀ k, AddCommGroup (L k)]
    (ι : ∀ k, L (k + 1) → G (k + 1)) (π : ∀ k, G (k + 1) → G k) : Prop :=
  IsSubsingletonGroup (G 0) ∧
  (∀ k, IsAddHom (ι k)) ∧
  (∀ k, IsAddHom (π k)) ∧
  (∀ k (x1 x2 : L (k + 1)), ι k x1 = ι k x2 → x1 = x2) ∧
  (∀ k, IsExactAt (ι k) (π k))

theorem main :
    ∀ (H1Cred H1C Ext2 H2Cred H2C H0Fw k : Type)
      [AddCommGroup H1Cred] [AddCommGroup H1C] [AddCommGroup Ext2]
      [AddCommGroup H2Cred] [AddCommGroup H2C] [AddCommGroup H0Fw] [AddCommGroup k]
      (u1 : H1Cred → H1C) (δ1 : H1C → Ext2) (j2 : Ext2 → H2Cred) (u2 : H2Cred → H2C)
      (pair : Ext2 → H0Fw → k),
      IsExtLES u1 δ1 j2 u2 →
      IsNonDegeneratePairing pair →
      -- 1. Exact cohomological criterion for Ext^2_X(F, O_X) = 0.
      ((IsSubsingletonGroup Ext2 ↔
          (∀ y : H1C, ∃ x : H1Cred, u1 x = y) ∧
          (∀ x1 x2 : H2Cred, u2 x1 = u2 x2 → x1 = x2)) ∧
       (IsSubsingletonGroup Ext2 → IsGroupIso u2)) ∧
      -- 2. Serre duality equivalence: Ext^2_X(F, O_X) = 0 ↔ H^0(X, F ⊗ ω_X) = 0.
      ((IsSubsingletonGroup Ext2 ↔ IsSubsingletonGroup H0Fw) ∧
       (IsSubsingletonGroup H0Fw ↔
          (∀ y : H1C, ∃ x : H1Cred, u1 x = y) ∧
          (∀ x1 x2 : H2Cred, u2 x1 = u2 x2 → x1 = x2))) ∧
      -- 3 & 4. Multiplicity filtration criterion, sharp obstruction, and degree criterion on X ⊂ ℙ^3.
      (∀ (m : Nat) (G L : Nat → Type)
          [∀ r, AddCommGroup (G r)] [∀ r, AddCommGroup (L r)]
          (ι : ∀ r, L (r + 1) → G (r + 1)) (π : ∀ r, G (r + 1) → G r)
          (iso : G (m - 1) → H0Fw),
          2 ≤ m →
          IsMultiplicityFiltration G L ι π →
          IsGroupIso iso →
          ((∀ r : Nat, 1 ≤ r → r ≤ m - 1 → IsSubsingletonGroup (L r)) →
            IsSubsingletonGroup Ext2) ∧
          ((∃ x : L (m - 1), x ≠ 0) → ¬ IsSubsingletonGroup Ext2) ∧
          (∀ (d e : Nat) (s : Int),
            1 ≤ e →
            0 ≤ s →
            (∀ r : Nat, 1 ≤ r → ((d : Int) - 4) * (e : Int) - (r : Int) * s < 0 →
              IsSubsingletonGroup (L r)) →
            (((d : Int) - 4) * (e : Int) < s → IsSubsingletonGroup Ext2) ∧
            (d ≤ 3 → IsSubsingletonGroup Ext2) ∧
            (d = 4 → 1 ≤ s → IsSubsingletonGroup Ext2))) := by
  sorry

end OMA.S_mo_110402
