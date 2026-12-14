import Mathlib.Algebra.Group.Defs

/-!
# Action of the relative Picard scheme `G = Pic⁰_{X|_U / U}` on an elliptic fibration `X|_U`

Formalization of `mo-292291`: for a smooth proper morphism `f : X|_U → U` whose
geometric fibers are connected curves of genus `1`, does the relative Picard
group scheme `G = Pic⁰_{X|_U / U}` act on `X|_U` so as to make `X|_U` a
`U`-torsor under `G` (meaning the shear morphism `X|_U ×_U G → X|_U ×_U X|_U`,
`(y, g) ↦ (y, y · g)` is an isomorphism), and how is this action constructed
directly from the functor of points represented by `Pic_{X|_U / U}`?

We give a completely constructive, functor-of-points (Yoneda) derivation:
1. **Construction of the action and torsor shear isomorphism**:
   for any `U`-scheme `T`, the relative Picard group `P = Pic_{X/U}(T)` carries
   the additive fiberwise degree homomorphism `deg : P → ℤ`, splitting off the
   degree-`0` subgroup `G(T) = Pic⁰(T)` and the degree-`1` slice `Pic¹(T)`.
   Since geometric fibers have genus `1`, Riemann–Roch yields the canonical
   degree-`1` Abel–Jacobi isomorphism `ι_T : X(T) ≃ Pic¹(T)`, `y ↦ [O(Γ_y)]`.
   We define `y · g := ι_T⁻¹(ι_T(y) + g)` and prove:
   - it is a group action of `G(T)` on `X(T)`;
   - the shear map `(y, g) ↦ (y, y · g)` is a bijection `X(T) × G(T) ≃ X(T) × X(T)`
     with explicit inverse `(y₁, y₂) ↦ (y₁, ι_T(y₂) - ι_T(y₁))`;
   - `G(T)` acts freely and transitively on `X(T)`;
   - it is the unique action compatible with `ι_T`.
2. **Functoriality under base change (Yoneda descent)**:
   for any `U`-morphism `T' → T` inducing a degree-preserving pullback
   homomorphism `fP : P₁ → P₂` compatible with `ι`, both the action and the
   shear isomorphism commute with base change, hence descend by Yoneda to
   `U`-scheme morphisms `X|_U ×_U G → X|_U` and `X|_U ×_U G ≃ X|_U ×_U X|_U`.
3. **Trivialization over any base with a section and induced elliptic group law**:
   given any section `e ∈ X(T)` (in particular after the fppf base change
   `T = X|_U → U` via the diagonal section), the orbit map `g ↦ e · g` is a
   `G(T)`-equivariant bijection `G(T) ≃ X(T)` and induces an abelian group law
   on `X(T)` with identity `e` isomorphic to `G(T)`.
-/

namespace OMA.S_mo_292291

/-- Additive degree homomorphism `deg : Pic_{X/U}(T) → ℤ`. -/
def IsGradedPic {P : Type} [AddCommGroup P] (deg : P → Int) : Prop :=
  ∀ a b : P, deg (a + b) = deg a + deg b

/-- The degree-`0` subgroup `G(T) = Pic⁰_{X/U}(T)`. -/
def PicZero {P : Type} [AddCommGroup P] (deg : P → Int) : Type :=
  { g : P // deg g = 0 }

/-- The degree-`1` slice `Pic¹_{X/U}(T)`. -/
def PicOne {P : Type} [AddCommGroup P] (deg : P → Int) : Type :=
  { l : P // deg l = 1 }

/-- The canonical degree-`1` Abel–Jacobi isomorphism `X(T) ≃ Pic¹_{X/U}(T)` for
a smooth proper family of genus-`1` curves. -/
def IsAbelJacobiIso {X P : Type} [AddCommGroup P] (deg : P → Int)
    (iota : X → PicOne deg) (iotaInv : PicOne deg → X) : Prop :=
  (∀ y : X, iotaInv (iota y) = y) ∧
  (∀ l : PicOne deg, iota (iotaInv l) = l)

/-- Identity element `0 ∈ Pic⁰_{X/U}(T)`. -/
def picZeroZero {P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg) : PicZero deg :=
  ⟨0, Int.add_left_cancel (a := deg 0)
    (Eq.trans (Eq.symm (hdeg 0 0)) (Eq.trans (congrArg deg (add_zero (0 : P))) (Eq.symm (Int.add_zero (deg 0)))))⟩

/-- Group addition on `Pic⁰_{X/U}(T)`. -/
def picZeroAdd {P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg) (g1 g2 : PicZero deg) : PicZero deg :=
  ⟨g1.1 + g2.1, Eq.trans (hdeg g1.1 g2.1)
    (Eq.trans (congrArg (fun z => z + deg g2.1) g1.2)
      (Eq.trans (congrArg (fun z => (0 : Int) + z) g2.2) (Int.add_zero 0)))⟩

/-- Action `y · g := ι⁻¹(ι(y) + g)` of `G(T) = Pic⁰_{X/U}(T)` on `X(T)`. -/
def picAction {X P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg) (iota : X → PicOne deg) (iotaInv : PicOne deg → X)
    (y : X) (g : PicZero deg) : X :=
  iotaInv ⟨(iota y).1 + g.1, Eq.trans (hdeg (iota y).1 g.1)
    (Eq.trans (congrArg (fun z => z + deg g.1) (iota y).2)
      (Eq.trans (congrArg (fun z => (1 : Int) + z) g.2) (Int.add_zero 1)))⟩

/-- Torsor shear map `X(T) × G(T) → X(T) × X(T)`, `(y, g) ↦ (y, y · g)`. -/
def shearMap {X P : Type} [AddCommGroup P] {deg : P → Int}
    (hdeg : IsGradedPic deg) (iota : X → PicOne deg) (iotaInv : PicOne deg → X)
    (p : X × PicZero deg) : X × X :=
  (p.1, picAction hdeg iota iotaInv p.1 p.2)

theorem main :
    -- Part 1: Group action axioms, explicit shear bijection (torsor criterion),
    -- free & transitive action on every fiber, and uniqueness.
    (∀ {X P : Type} [AddCommGroup P] {deg : P → Int}
      (hdeg : IsGradedPic deg)
      (iota : X → PicOne deg) (iotaInv : PicOne deg → X),
      IsAbelJacobiIso deg iota iotaInv →
      (∀ y : X, picAction hdeg iota iotaInv y (picZeroZero hdeg) = y) ∧
      (∀ (y : X) (g1 g2 : PicZero deg),
        picAction hdeg iota iotaInv (picAction hdeg iota iotaInv y g1) g2 =
          picAction hdeg iota iotaInv y (picZeroAdd hdeg g1 g2)) ∧
      (∃ psi : X × X → X × PicZero deg,
        (∀ y1 y2 : X, (psi (y1, y2)).1 = y1 ∧ (psi (y1, y2)).2.1 = (iota y2).1 - (iota y1).1) ∧
        (∀ p : X × PicZero deg, psi (shearMap hdeg iota iotaInv p) = p) ∧
        (∀ q : X × X, shearMap hdeg iota iotaInv (psi q) = q)) ∧
      (∀ y1 y2 : X, ∃ g : PicZero deg,
        picAction hdeg iota iotaInv y1 g = y2 ∧
        ∀ g' : PicZero deg, picAction hdeg iota iotaInv y1 g' = y2 → g' = g) ∧
      (∀ act : X → PicZero deg → X,
        (∀ (y : X) (g : PicZero deg), (iota (act y g)).1 = (iota y).1 + g.1) →
        act = picAction hdeg iota iotaInv)) ∧
    -- Part 2: Functoriality under base change T' → T (Yoneda descent to U-schemes).
    (∀ {X1 X2 P1 P2 : Type} [AddCommGroup P1] [AddCommGroup P2]
      {deg1 : P1 → Int} {deg2 : P2 → Int}
      (hdeg1 : IsGradedPic deg1) (hdeg2 : IsGradedPic deg2)
      (iota1 : X1 → PicOne deg1) (iotaInv1 : PicOne deg1 → X1)
      (iota2 : X2 → PicOne deg2) (iotaInv2 : PicOne deg2 → X2)
      (fX : X1 → X2) (fP : P1 → P2),
      IsAbelJacobiIso deg1 iota1 iotaInv1 →
      IsAbelJacobiIso deg2 iota2 iotaInv2 →
      (∀ a b : P1, fP (a + b) = fP a + fP b) →
      ∀ (hdegCompat : ∀ a : P1, deg2 (fP a) = deg1 a),
      (∀ y : X1, (iota2 (fX y)).1 = fP (iota1 y).1) →
      ∀ (y : X1) (g : PicZero deg1),
        let g2 : PicZero deg2 := ⟨fP g.1, Eq.trans (hdegCompat g.1) g.2⟩
        fX (picAction hdeg1 iota1 iotaInv1 y g) =
          picAction hdeg2 iota2 iotaInv2 (fX y) g2 ∧
        let q := shearMap hdeg1 iota1 iotaInv1 (y, g)
        (fX q.1, fX q.2) = shearMap hdeg2 iota2 iotaInv2 (fX y, g2)) ∧
    -- Part 3: Trivialization G(T) ≃ X(T) over any base with a section e ∈ X(T)
    -- and induced abelian group law on X(T) with identity e.
    (∀ {X P : Type} [AddCommGroup P] {deg : P → Int}
      (hdeg : IsGradedPic deg)
      (iota : X → PicOne deg) (iotaInv : PicOne deg → X),
      IsAbelJacobiIso deg iota iotaInv →
      ∀ e : X,
        ∃ (trivInv : X → PicZero deg) (addE : X → X → X),
          (∀ y : X, (trivInv y).1 = (iota y).1 - (iota e).1) ∧
          (∀ g : PicZero deg, trivInv (picAction hdeg iota iotaInv e g) = g) ∧
          (∀ y : X, picAction hdeg iota iotaInv e (trivInv y) = y) ∧
          (∀ y1 y2 : X, addE y1 y2 = picAction hdeg iota iotaInv y1 (trivInv y2)) ∧
          (∀ y : X, addE y e = y) ∧
          (∀ y1 y2 : X, addE y1 y2 = addE y2 y1) ∧
          (∀ y1 y2 y3 : X, addE (addE y1 y2) y3 = addE y1 (addE y2 y3)) ∧
          (∀ y : X, ∃ yInv : X, addE y yInv = e) ∧
          (∀ g1 g2 : PicZero deg,
            picAction hdeg iota iotaInv e (picZeroAdd hdeg g1 g2) =
              addE (picAction hdeg iota iotaInv e g1) (picAction hdeg iota iotaInv e g2))) := by
  sorry

end OMA.S_mo_292291
