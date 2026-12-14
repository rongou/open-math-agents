import Mathlib.Logic.Equiv.Defs

/-!
# MO-171417: Canonical Adjoint Action of a Semidirect Product

Formalizes the canonical construction of the adjoint action
`Ad^{H ⋊_φ G} : H ⋊_φ G → Aut_Lie(h ⋊_{dφ} g)` on a semidirect product of groups
and Lie algebras over an arbitrary commutative ring `R`:
1. General semidirect product group laws (`IsGrpLaws`) for `H ⋊_φ G` and general
   semidirect product Lie algebra laws (`IsLieAlgLaws`: module laws, bilinearity,
   alternating bracket, Jacobi identity) for `h ⋊_{dφ} g`.
2. Canonical block-upper-triangular adjoint representation
   `semidirectAdMap D (h, g) (Y, X) = (Ad^H(h)(Φ(g)(Y)) + Γ(h)(Ad^G(g)(X)), Ad^G(g)(X))`
   built from `Ad^G`, `Ad^H`, the differential action `Φ : G → Aut_Lie(h)`,
   the infinitesimal derivation action `dφ : g → Der_Lie(h)`, and the Maurer-Cartan
   1-cocycle `Γ : H → Hom_R(g, h)`:
   - `semidirectAdMap D (h, g)` is an `R`-linear Lie algebra automorphism of `h ⋊_{dφ} g`
     with explicit inverse `semidirectAdMap D ((h, g)⁻¹)`.
   - `semidirectAdMap D` is a group homomorphism from `H ⋊_φ G`.
   - Uniqueness from its restrictions to `H × {1}` and `{1} × G`.
   - Direct-product specialization when `Φ = id` and `Γ = 0`.
3. Concrete positive and negative witnesses on the discrete Heisenberg semidirect
   product `H_3(ℤ) = ℤ² ⋊ ℤ`:
   - Positive witness: `heisRawData` is valid, has non-abelian bracket
     `[((0, 0), 1), ((0, 1), 0)] = ((1, 0), 0)`, and yields the exact Heisenberg
     adjoint action `((y₁ + n * y₂ - b * x, y₂), x)`.
   - Negative witness: `heisRawData` and `heisZeroGammaRawData` share identical
     `Ad^G`, `Ad^H`, `Φ`, and `dφ`, yet produce distinct adjoint actions at
     `((0, 1), 0)` on `((0, 0), 1)`, showing `Ad^G`, `Ad^H`, and `Φ` alone do not
     determine `Ad^{H ⋊_φ G}` without the 1-cocycle `Γ`.
-/

namespace OMA.S_mo_171417

/-- Algebraic operations of a commutative ring. -/
structure RawCommRing : Type 1 where
  car : Type
  zero : car
  one : car
  add : car → car → car
  neg : car → car
  mul : car → car → car

/-- Commutative ring axioms. -/
structure IsCommRing (R : RawCommRing) : Prop where
  add_assoc : ∀ a b c : R.car, R.add (R.add a b) c = R.add a (R.add b c)
  zero_add : ∀ a : R.car, R.add R.zero a = a
  add_neg : ∀ a : R.car, R.add a (R.neg a) = R.zero
  add_comm : ∀ a b : R.car, R.add a b = R.add b a
  mul_assoc : ∀ a b c : R.car, R.mul (R.mul a b) c = R.mul a (R.mul b c)
  one_mul : ∀ a : R.car, R.mul R.one a = a
  mul_comm : ∀ a b : R.car, R.mul a b = R.mul b a
  left_distrib : ∀ a b c : R.car, R.mul a (R.add b c) = R.add (R.mul a b) (R.mul a c)

/-- Algebraic operations of a group. -/
structure RawGrp : Type 1 where
  car : Type
  one : car
  mul : car → car → car
  inv : car → car

/-- Group axioms. -/
structure IsGrp (G : RawGrp) : Prop where
  mul_assoc : ∀ a b c : G.car, G.mul (G.mul a b) c = G.mul a (G.mul b c)
  one_mul : ∀ a : G.car, G.mul G.one a = a
  mul_one : ∀ a : G.car, G.mul a G.one = a
  inv_mul : ∀ a : G.car, G.mul (G.inv a) a = G.one
  mul_inv : ∀ a : G.car, G.mul a (G.inv a) = G.one

/-- Raw group action `φ : G → (H → H)`. -/
structure RawGrpAction (G H : RawGrp) : Type where
  act : G.car → H.car → H.car

/-- Axioms for a group action by group automorphisms. -/
structure IsGrpAction {G H : RawGrp} (φ : RawGrpAction G H) : Prop where
  act_one : ∀ h : H.car, φ.act G.one h = h
  act_mul : ∀ (g₁ g₂ : G.car) (h : H.car), φ.act (G.mul g₁ g₂) h = φ.act g₁ (φ.act g₂ h)
  act_map_one : ∀ g : G.car, φ.act g H.one = H.one
  act_map_mul : ∀ (g : G.car) (h₁ h₂ : H.car),
    φ.act g (H.mul h₁ h₂) = H.mul (φ.act g h₁) (φ.act g h₂)
  act_map_inv : ∀ (g : G.car) (h : H.car), φ.act g (H.inv h) = H.inv (φ.act g h)

/-- Semidirect product group operations on `H × G`. -/
def semidirectGrp {G H : RawGrp} (φ : RawGrpAction G H) : RawGrp where
  car := H.car × G.car
  one := (H.one, G.one)
  mul := fun p q => (H.mul p.1 (φ.act p.2 q.1), G.mul p.2 q.2)
  inv := fun p => (φ.act (G.inv p.2) (H.inv p.1), G.inv p.2)

/-- Algebraic operations of a Lie algebra over `R`. -/
structure RawLieAlg (R : RawCommRing) : Type 1 where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car
  smul : R.car → car → car
  br : car → car → car

/-- Subtraction in a `RawLieAlg`. -/
def lieSub {R : RawCommRing} (L : RawLieAlg R) (x y : L.car) : L.car :=
  L.add x (L.neg y)

/-- Lie algebra axioms over `R`. -/
structure IsLieAlg {R : RawCommRing} (L : RawLieAlg R) : Prop where
  add_assoc : ∀ x y z : L.car, L.add (L.add x y) z = L.add x (L.add y z)
  zero_add : ∀ x : L.car, L.add L.zero x = x
  add_neg : ∀ x : L.car, L.add x (L.neg x) = L.zero
  add_comm : ∀ x y : L.car, L.add x y = L.add y x
  smul_add : ∀ (r : R.car) (x y : L.car), L.smul r (L.add x y) = L.add (L.smul r x) (L.smul r y)
  add_smul : ∀ (r s : R.car) (x : L.car), L.smul (R.add r s) x = L.add (L.smul r x) (L.smul s x)
  mul_smul : ∀ (r s : R.car) (x : L.car), L.smul (R.mul r s) x = L.smul r (L.smul s x)
  one_smul : ∀ x : L.car, L.smul R.one x = x
  br_add_left : ∀ x y z : L.car, L.br (L.add x y) z = L.add (L.br x z) (L.br y z)
  br_add_right : ∀ x y z : L.car, L.br x (L.add y z) = L.add (L.br x y) (L.br x z)
  br_smul_left : ∀ (r : R.car) (x y : L.car), L.br (L.smul r x) y = L.smul r (L.br x y)
  br_smul_right : ∀ (r : R.car) (x y : L.car), L.br x (L.smul r y) = L.smul r (L.br x y)
  br_self : ∀ x : L.car, L.br x x = L.zero
  jacobi : ∀ x y z : L.car,
    L.add (L.add (L.br x (L.br y z)) (L.br y (L.br z x))) (L.br z (L.br x y)) = L.zero

/-- `f : L₁ → L₂` is an `R`-linear Lie algebra homomorphism. -/
structure IsLieHom {R : RawCommRing} (L₁ L₂ : RawLieAlg R) (f : L₁.car → L₂.car) : Prop where
  map_add : ∀ x y : L₁.car, f (L₁.add x y) = L₂.add (f x) (f y)
  map_smul : ∀ (r : R.car) (x : L₁.car), f (L₁.smul r x) = L₂.smul r (f x)
  map_br : ∀ x y : L₁.car, f (L₁.br x y) = L₂.br (f x) (f y)

/-- Raw derivation action `dφ : g → (h → h)`. -/
structure RawLieDerAction {R : RawCommRing} (gLie hLie : RawLieAlg R) : Type where
  act : gLie.car → hLie.car → hLie.car

/-- Axioms for a Lie algebra homomorphism `dφ : g → Der_Lie(h)`. -/
structure IsLieDerAction {R : RawCommRing} {gLie hLie : RawLieAlg R}
    (dphi : RawLieDerAction gLie hLie) : Prop where
  act_add_left : ∀ (x₁ x₂ : gLie.car) (y : hLie.car),
    dphi.act (gLie.add x₁ x₂) y = hLie.add (dphi.act x₁ y) (dphi.act x₂ y)
  act_smul_left : ∀ (r : R.car) (x : gLie.car) (y : hLie.car),
    dphi.act (gLie.smul r x) y = hLie.smul r (dphi.act x y)
  act_add_right : ∀ (x : gLie.car) (y₁ y₂ : hLie.car),
    dphi.act x (hLie.add y₁ y₂) = hLie.add (dphi.act x y₁) (dphi.act x y₂)
  act_smul_right : ∀ (r : R.car) (x : gLie.car) (y : hLie.car),
    dphi.act x (hLie.smul r y) = hLie.smul r (dphi.act x y)
  act_der : ∀ (x : gLie.car) (y₁ y₂ : hLie.car),
    dphi.act x (hLie.br y₁ y₂) = hLie.add (hLie.br (dphi.act x y₁) y₂) (hLie.br y₁ (dphi.act x y₂))
  act_br : ∀ (x₁ x₂ : gLie.car) (y : hLie.car),
    dphi.act (gLie.br x₁ x₂) y = lieSub hLie (dphi.act x₁ (dphi.act x₂ y)) (dphi.act x₂ (dphi.act x₁ y))

/-- Semidirect product Lie algebra operations on `h × g`. -/
def semidirectLie {R : RawCommRing} {gLie hLie : RawLieAlg R}
    (dphi : RawLieDerAction gLie hLie) : RawLieAlg R where
  car := hLie.car × gLie.car
  zero := (hLie.zero, gLie.zero)
  add := fun p q => (hLie.add p.1 q.1, gLie.add p.2 q.2)
  neg := fun p => (hLie.neg p.1, gLie.neg p.2)
  smul := fun r p => (hLie.smul r p.1, gLie.smul r p.2)
  br := fun p q =>
    (lieSub hLie (hLie.add (hLie.br p.1 q.1) (dphi.act p.2 q.1)) (dphi.act q.2 p.1),
     gLie.br p.2 q.2)

/-- Complete raw data for the adjoint action of a semidirect product `H ⋊_φ G`. -/
structure RawSemidirectAdjointData : Type 1 where
  R : RawCommRing
  G : RawGrp
  H : RawGrp
  φ : RawGrpAction G H
  gLie : RawLieAlg R
  hLie : RawLieAlg R
  dphi : RawLieDerAction gLie hLie
  adG : G.car → gLie.car → gLie.car
  adH : H.car → hLie.car → hLie.car
  Phi : G.car → hLie.car → hLie.car
  gamma : H.car → gLie.car → hLie.car

/-- Coherence, equivariance, 1-cocycle, and Maurer-Cartan compatibility axioms. -/
structure IsValidAdjointData (D : RawSemidirectAdjointData) : Prop where
  ring_ok : IsCommRing D.R
  G_ok : IsGrp D.G
  H_ok : IsGrp D.H
  φ_ok : IsGrpAction D.φ
  gLie_ok : IsLieAlg D.gLie
  hLie_ok : IsLieAlg D.hLie
  dphi_ok : IsLieDerAction D.dphi
  adG_hom : ∀ g : D.G.car, IsLieHom D.gLie D.gLie (D.adG g)
  adG_one : ∀ x : D.gLie.car, D.adG D.G.one x = x
  adG_mul : ∀ (g₁ g₂ : D.G.car) (x : D.gLie.car),
    D.adG (D.G.mul g₁ g₂) x = D.adG g₁ (D.adG g₂ x)
  adH_hom : ∀ h : D.H.car, IsLieHom D.hLie D.hLie (D.adH h)
  adH_one : ∀ y : D.hLie.car, D.adH D.H.one y = y
  adH_mul : ∀ (h₁ h₂ : D.H.car) (y : D.hLie.car),
    D.adH (D.H.mul h₁ h₂) y = D.adH h₁ (D.adH h₂ y)
  Phi_hom : ∀ g : D.G.car, IsLieHom D.hLie D.hLie (D.Phi g)
  Phi_one : ∀ y : D.hLie.car, D.Phi D.G.one y = y
  Phi_mul : ∀ (g₁ g₂ : D.G.car) (y : D.hLie.car),
    D.Phi (D.G.mul g₁ g₂) y = D.Phi g₁ (D.Phi g₂ y)
  Phi_adH_equiv : ∀ (g : D.G.car) (h : D.H.car) (y : D.hLie.car),
    D.Phi g (D.adH h y) = D.adH (D.φ.act g h) (D.Phi g y)
  Phi_dphi_equiv : ∀ (g : D.G.car) (x : D.gLie.car) (y : D.hLie.car),
    D.Phi g (D.dphi.act x y) = D.dphi.act (D.adG g x) (D.Phi g y)
  gamma_add : ∀ (h : D.H.car) (x₁ x₂ : D.gLie.car),
    D.gamma h (D.gLie.add x₁ x₂) = D.hLie.add (D.gamma h x₁) (D.gamma h x₂)
  gamma_smul : ∀ (h : D.H.car) (r : D.R.car) (x : D.gLie.car),
    D.gamma h (D.gLie.smul r x) = D.hLie.smul r (D.gamma h x)
  gamma_one : ∀ x : D.gLie.car, D.gamma D.H.one x = D.hLie.zero
  gamma_cocycle : ∀ (h₁ h₂ : D.H.car) (x : D.gLie.car),
    D.gamma (D.H.mul h₁ h₂) x = D.hLie.add (D.adH h₁ (D.gamma h₂ x)) (D.gamma h₁ x)
  gamma_equiv : ∀ (g : D.G.car) (h : D.H.car) (x : D.gLie.car),
    D.gamma (D.φ.act g h) (D.adG g x) = D.Phi g (D.gamma h x)
  gamma_br_mixed : ∀ (h : D.H.car) (x : D.gLie.car) (y : D.hLie.car),
    D.hLie.add (D.hLie.br (D.gamma h x) (D.adH h y)) (D.dphi.act x (D.adH h y)) =
      D.adH h (D.dphi.act x y)
  gamma_mc : ∀ (h : D.H.car) (x₁ x₂ : D.gLie.car),
    D.hLie.add (D.hLie.br (D.gamma h x₁) (D.gamma h x₂))
      (lieSub D.hLie (D.dphi.act x₁ (D.gamma h x₂)) (D.dphi.act x₂ (D.gamma h x₁))) =
      D.gamma h (D.gLie.br x₁ x₂)

/-- Canonical block-upper-triangular adjoint action on `h ⋊_{dφ} g`. -/
def semidirectAdMap (D : RawSemidirectAdjointData) :
    (D.H.car × D.G.car) → (D.hLie.car × D.gLie.car) → (D.hLie.car × D.gLie.car) :=
  fun hg yx =>
    (D.hLie.add (D.adH hg.1 (D.Phi hg.2 yx.1)) (D.gamma hg.1 (D.adG hg.2 yx.2)),
     D.adG hg.2 yx.2)

/-- Standard integer commutative ring `ℤ`. -/
abbrev intRing : RawCommRing where
  car := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul

/-- Additive integer group `(ℤ, +)`. -/
abbrev intAddGrp : RawGrp where
  car := Int
  one := 0
  mul := Int.add
  inv := Int.neg

/-- Additive group `(ℤ², +)`. -/
abbrev int2AddGrp : RawGrp where
  car := Int × Int
  one := (0, 0)
  mul := fun a b => (a.1 + b.1, a.2 + b.2)
  inv := fun a => (-a.1, -a.2)

/-- Abelian 1D Lie algebra `ℤ`. -/
abbrev intAbLie : RawLieAlg intRing where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  br := fun _ _ => 0

/-- Abelian 2D Lie algebra `ℤ²`. -/
abbrev int2AbLie : RawLieAlg intRing where
  car := Int × Int
  zero := (0, 0)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  smul := fun r a => (r * a.1, r * a.2)
  br := fun _ _ => (0, 0)

/-- Unipotent shear action of `ℤ` on `ℤ²` defining the discrete Heisenberg group `H_3(ℤ)`. -/
abbrev heisGrpAction : RawGrpAction intAddGrp int2AddGrp where
  act := fun n a => (a.1 + n * a.2, a.2)

/-- Infinitesimal derivation action `dφ(x)(y₁, y₂) = (x * y₂, 0)` for `h_3(ℤ)`. -/
abbrev heisDerAction : RawLieDerAction intAbLie int2AbLie where
  act := fun x y => (x * y.2, 0)

/-- Discrete Heisenberg semidirect adjoint data with exact Maurer-Cartan 1-cocycle `Γ(a, b)(x) = (-b * x, 0)`. -/
abbrev heisRawData : RawSemidirectAdjointData where
  R := intRing
  G := intAddGrp
  H := int2AddGrp
  φ := heisGrpAction
  gLie := intAbLie
  hLie := int2AbLie
  dphi := heisDerAction
  adG := fun _ x => x
  adH := fun _ y => y
  Phi := fun n y => (y.1 + n * y.2, y.2)
  gamma := fun h x => (-h.2 * x, 0)

/-- Comparison data with identical `Ad^G`, `Ad^H`, `Φ`, `dφ` but zero cocycle `Γ = 0`. -/
abbrev heisZeroGammaRawData : RawSemidirectAdjointData where
  R := intRing
  G := intAddGrp
  H := int2AddGrp
  φ := heisGrpAction
  gLie := intAbLie
  hLie := int2AbLie
  dphi := heisDerAction
  adG := fun _ x => x
  adH := fun _ y => y
  Phi := fun n y => (y.1 + n * y.2, y.2)
  gamma := fun _ _ => (0, 0)

/-- Part 1: Semidirect product group and Lie algebra laws hold in full generality. -/
def part1_semidirect_structures : Prop :=
  (∀ (G H : RawGrp) (φ : RawGrpAction G H),
    IsGrp G → IsGrp H → IsGrpAction φ → IsGrp (semidirectGrp φ)) ∧
  (∀ (R : RawCommRing) (gLie hLie : RawLieAlg R) (dphi : RawLieDerAction gLie hLie),
    IsCommRing R → IsLieAlg gLie → IsLieAlg hLie → IsLieDerAction dphi →
    IsLieAlg (semidirectLie dphi))

/-- Part 2: Canonical adjoint action is a Lie-automorphism group homomorphism, unique from
    its restrictions to `H × {1}` and `{1} × G`, and specializes on direct products. -/
def part2_canonical_adjoint : Prop :=
  ∀ D : RawSemidirectAdjointData, IsValidAdjointData D →
    (∀ hg : D.H.car × D.G.car,
      IsLieHom (semidirectLie D.dphi) (semidirectLie D.dphi) (semidirectAdMap D hg)) ∧
    (∀ yx : D.hLie.car × D.gLie.car,
      semidirectAdMap D (semidirectGrp D.φ).one yx = yx) ∧
    (∀ (p q : D.H.car × D.G.car) (yx : D.hLie.car × D.gLie.car),
      semidirectAdMap D ((semidirectGrp D.φ).mul p q) yx =
        semidirectAdMap D p (semidirectAdMap D q yx)) ∧
    (∀ (p : D.H.car × D.G.car) (yx : D.hLie.car × D.gLie.car),
      semidirectAdMap D p (semidirectAdMap D ((semidirectGrp D.φ).inv p) yx) = yx ∧
      semidirectAdMap D ((semidirectGrp D.φ).inv p) (semidirectAdMap D p yx) = yx) ∧
    (∀ A : (D.H.car × D.G.car) → (D.hLie.car × D.gLie.car) → (D.hLie.car × D.gLie.car),
      (∀ p q yx, A ((semidirectGrp D.φ).mul p q) yx = A p (A q yx)) →
      (∀ h yx, A (h, D.G.one) yx = semidirectAdMap D (h, D.G.one) yx) →
      (∀ g yx, A (D.H.one, g) yx = semidirectAdMap D (D.H.one, g) yx) →
      ∀ p yx, A p yx = semidirectAdMap D p yx) ∧
    ((∀ g y, D.Phi g y = y) → (∀ h x, D.gamma h x = D.hLie.zero) →
      ∀ (h : D.H.car) (g : D.G.car) (y : D.hLie.car) (x : D.gLie.car),
        semidirectAdMap D (h, g) (y, x) = (D.adH h y, D.adG g x))

/-- Part 3: Concrete positive and negative witnesses on the discrete Heisenberg group `H_3(ℤ)`. -/
def part3_heisenberg_witnesses : Prop :=
  IsValidAdjointData heisRawData ∧
  IsValidAdjointData heisZeroGammaRawData ∧
  (∀ (a b n y₁ y₂ x : Int),
    semidirectAdMap heisRawData ((a, b), n) ((y₁, y₂), x) = ((y₁ + n * y₂ - b * x, y₂), x)) ∧
  ((semidirectLie heisDerAction).br ((0, 0), 1) ((0, 1), 0) = ((1, 0), 0) ∧
   (semidirectLie heisDerAction).br ((0, 0), 1) ((0, 1), 0) ≠ (semidirectLie heisDerAction).zero) ∧
  (semidirectAdMap heisRawData ((0, 1), 0) ((0, 0), 1) ≠
   semidirectAdMap heisZeroGammaRawData ((0, 1), 0) ((0, 0), 1))

theorem main : part1_semidirect_structures ∧ part2_canonical_adjoint ∧ part3_heisenberg_witnesses := by
  sorry

end OMA.S_mo_171417
