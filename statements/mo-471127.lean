import Mathlib.Logic.Equiv.Defs

/-!
# MO-471127: Monoidal Class vs. Gauge Class vs. Grothendieck Class

Formalizes the three canonical equivalence classes of pointed fusion categories
`Vec_G^ω` (parametrized by a fusion group `G`, an abelian coefficient group `A`,
and a pentagon 3-cocycle `ω : G × G × G → A`):
1. **Gauge equivalence** (`GaugeEquiv`): on a fixed fusion group `G`, two 3-cocycles
   `ω₁, ω₂` differ by a 3-coboundary `dη` for some 2-cochain `η : G × G → A`
   (i.e. `[ω₁] = [ω₂]` in `H³(G, A)`).
2. **Monoidal equivalence** (`MonoidalEquiv`): there exists a fusion-group isomorphism
   `σ : G₁ ≅ G₂` and a 2-cochain `η : G₁ × G₁ → A` witnessing `σ* ω₂ - ω₁ = dη`.
3. **Grothendieck equivalence** (`GrothendieckEquiv`): there exists a fusion-group
   isomorphism `σ : G₁ ≅ G₂` (preserving the fusion ring `ℤ[G]` structure constants
   `N_{a,b}^c = δ_{a·b, c}`).

Main theorem establishes:
- **Part 1 (General Hierarchy & Cohomological Invariant)**:
  - All three relations (`GaugeEquiv`, `MonoidalEquiv`, `GrothendieckEquiv`) are
    genuine equivalence relations (reflexive, symmetric, transitive).
  - Strict implication chain: `GaugeEquiv → MonoidalEquiv → GrothendieckEquiv`.
  - On any cyclic group `ℤ/nℤ`, the cohomological trace
    `cyclicTrace n A ω = ∑_{j=0}^{n-1} ω(1, j, 1)` vanishes identically on every
    3-coboundary `dη` and is therefore a complete gauge-class invariant.
- **Part 2 (Strict Separation Witnesses)**:
  - **Grothendieck ≠ Monoidal**: On `G = ℤ/2ℤ, A = ℤ/2ℤ`, the trivial 3-cocycle
    `vecZ2Triv` and the anomalous semion 3-cocycle `vecZ2Semion` are both valid
    3-cocycles, are `GrothendieckEquiv`, and are `¬ MonoidalEquiv` (and `¬ GaugeEquiv`).
  - **Monoidal ≠ Gauge**: On `G = ℤ/5ℤ, A = ℤ/5ℤ`, the 3-cocycles `vecZ5_1` and
    `vecZ5_4` are both valid 3-cocycles, ARE `MonoidalEquiv` (via `x ↦ 2x mod 5`),
    yet are `¬ GaugeEquiv` (separated by `cyclicTrace 5`).
-/

namespace OMA.S_mo_471127

/-- Raw group operations. -/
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

/-- Raw abelian group (written additively) for F-symbol coefficients. -/
structure RawAbGrp : Type 1 where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car

/-- Abelian group axioms. -/
structure IsAbGrp (A : RawAbGrp) : Prop where
  add_assoc : ∀ a b c : A.car, A.add (A.add a b) c = A.add a (A.add b c)
  zero_add : ∀ a : A.car, A.add A.zero a = a
  add_neg : ∀ a : A.car, A.add a (A.neg a) = A.zero
  add_comm : ∀ a b : A.car, A.add a b = A.add b a

/-- Subtraction in an additive abelian group `A`. -/
def abSub (A : RawAbGrp) (x y : A.car) : A.car :=
  A.add x (A.neg y)

/-- Group isomorphism `σ : G₁ ≅ G₂`. -/
structure GrpIso (G₁ G₂ : RawGrp) : Type where
  toFun : G₁.car → G₂.car
  invFun : G₂.car → G₁.car
  left_inv : ∀ x : G₁.car, invFun (toFun x) = x
  right_inv : ∀ y : G₂.car, toFun (invFun y) = y
  map_mul : ∀ x y : G₁.car, toFun (G₁.mul x y) = G₂.mul (toFun x) (toFun y)

/-- 3-coboundary `dη(a, b, c) = η(b, c) - η(a·b, c) + η(a, b·c) - η(a, b)`. -/
def coboundary (G : RawGrp) (A : RawAbGrp) (η : G.car → G.car → A.car)
    (a b c : G.car) : A.car :=
  A.add
    (abSub A (η b c) (η (G.mul a b) c))
    (abSub A (η a (G.mul b c)) (η a b))

/-- Pentagon equation / 3-cocycle condition for `ω : G × G × G → A`:
    `ω(b,c,d) - ω(ab,c,d) + ω(a,bc,d) - ω(a,b,cd) + ω(a,b,c) = 0`. -/
def IsThreeCocycle (G : RawGrp) (A : RawAbGrp) (ω : G.car → G.car → G.car → A.car) : Prop :=
  ∀ a b c d : G.car,
    A.add
      (A.add
        (abSub A (ω b c d) (ω (G.mul a b) c d))
        (abSub A (ω a (G.mul b c) d) (ω a b (G.mul c d))))
      (ω a b c) = A.zero

/-- Pointed fusion category data `(G, ω)` with coefficients in `A`. -/
structure PointedFusion (A : RawAbGrp) : Type 1 where
  G : RawGrp
  ω : G.car → G.car → G.car → A.car

/-- Validity of a pointed fusion category `(G, ω)`. -/
def IsValidPointedFusion {A : RawAbGrp} (C : PointedFusion A) : Prop :=
  IsGrp C.G ∧ IsThreeCocycle C.G A C.ω

/-- Pullback of a 3-cochain along a map `f : G₁ → G₂`. -/
def pullback3 {G₁ G₂ : RawGrp} {A : RawAbGrp} (f : G₁.car → G₂.car)
    (ω : G₂.car → G₂.car → G₂.car → A.car) : G₁.car → G₁.car → G₁.car → A.car :=
  fun a b c => ω (f a) (f b) (f c)

/-- **Gauge equivalence** on a fixed fusion group `G`: `ω₂ - ω₁ = dη`. -/
def GaugeEquiv (G : RawGrp) (A : RawAbGrp)
    (ω₁ ω₂ : G.car → G.car → G.car → A.car) : Prop :=
  ∃ η : G.car → G.car → A.car,
    ∀ a b c : G.car, abSub A (ω₂ a b c) (ω₁ a b c) = coboundary G A η a b c

/-- **Monoidal equivalence** between pointed fusion categories `C₁, C₂`:
    a fusion-group isomorphism `σ : G₁ ≅ G₂` with `σ* ω₂` gauge-equivalent to `ω₁`. -/
def MonoidalEquiv {A : RawAbGrp} (C₁ C₂ : PointedFusion A) : Prop :=
  ∃ σ : GrpIso C₁.G C₂.G, GaugeEquiv C₁.G A C₁.ω (pullback3 σ.toFun C₂.ω)

/-- **Grothendieck equivalence** between pointed fusion categories `C₁, C₂`:
    an isomorphism of fusion rings `ℤ[G₁] ≅ ℤ[G₂]` induced by `σ : G₁ ≅ G₂`. -/
def GrothendieckEquiv {A : RawAbGrp} (C₁ C₂ : PointedFusion A) : Prop :=
  Nonempty (GrpIso C₁.G C₂.G)

/-- Finite cyclic group `ℤ/nℤ` as a `RawGrp` (for `n ≥ 1`, represented on `Fin n`). -/
abbrev cyclicGrp (n : Nat) (hn : 0 < n) : RawGrp where
  car := Fin n
  one := ⟨0, hn⟩
  mul := fun a b => ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  inv := fun a => ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩

/-- Finite cyclic abelian group `ℤ/nℤ` as a `RawAbGrp`. -/
abbrev cyclicAbGrp (n : Nat) (hn : 0 < n) : RawAbGrp where
  car := Fin n
  zero := ⟨0, hn⟩
  add := fun a b => ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  neg := fun a => ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩

/-- Sum of `f 0, ..., f (k - 1)` in an additive abelian group `A`. -/
def abFinSum (A : RawAbGrp) (f : Nat → A.car) : Nat → A.car
  | 0 => A.zero
  | k + 1 => A.add (abFinSum A f k) (f k)

/-- Cohomological trace `I_n(ω) = ∑_{j=0}^{n-1} ω(1, j, 1)` on `ℤ/nℤ`. -/
def cyclicTrace (n : Nat) (hn : 0 < n) (A : RawAbGrp)
    (ω : Fin n → Fin n → Fin n → A.car) : A.car :=
  abFinSum A (fun j => ω ⟨1 % n, Nat.mod_lt _ hn⟩ ⟨j % n, Nat.mod_lt _ hn⟩ ⟨1 % n, Nat.mod_lt _ hn⟩) n

/-- Witness 1a: Ordinary `Vec_{ℤ/2ℤ}` with trivial 3-cocycle. -/
abbrev vecZ2Triv : PointedFusion (cyclicAbGrp 2 (by decide)) where
  G := cyclicGrp 2 (by decide)
  ω := fun _ _ _ => ⟨0, by decide⟩

/-- Witness 1b: Anomalous semion `Vec_{ℤ/2ℤ}^ω` with `ω(1, 1, 1) = 1`. -/
abbrev vecZ2Semion : PointedFusion (cyclicAbGrp 2 (by decide)) where
  G := cyclicGrp 2 (by decide)
  ω := fun a b c => ⟨(a.val * b.val * c.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- Witness 2a: `Vec_{ℤ/5ℤ}^{ω_1}` with generator 3-cocycle `ω_1(a, b, c) = a * ((b + c) / 5) mod 5`. -/
abbrev vecZ5_1 : PointedFusion (cyclicAbGrp 5 (by decide)) where
  G := cyclicGrp 5 (by decide)
  ω := fun a b c => ⟨(a.val * ((b.val + c.val) / 5)) % 5, Nat.mod_lt _ (by decide)⟩

/-- Witness 2b: `Vec_{ℤ/5ℤ}^{ω_4}` with `ω_4(a, b, c) = 4 * a * ((b + c) / 5) mod 5`. -/
abbrev vecZ5_4 : PointedFusion (cyclicAbGrp 5 (by decide)) where
  G := cyclicGrp 5 (by decide)
  ω := fun a b c => ⟨(4 * a.val * ((b.val + c.val) / 5)) % 5, Nat.mod_lt _ (by decide)⟩

/-- Part 1: Equivalence relation properties, strict inclusion hierarchy
    (`GaugeEquiv → MonoidalEquiv → GrothendieckEquiv`), and cyclic trace invariance. -/
def part1_hierarchy_and_invariants : Prop :=
  (∀ (G : RawGrp) (A : RawAbGrp), IsAbGrp A →
    (∀ ω, GaugeEquiv G A ω ω) ∧
    (∀ ω₁ ω₂, GaugeEquiv G A ω₁ ω₂ → GaugeEquiv G A ω₂ ω₁) ∧
    (∀ ω₁ ω₂ ω₃, GaugeEquiv G A ω₁ ω₂ → GaugeEquiv G A ω₂ ω₃ → GaugeEquiv G A ω₁ ω₃)) ∧
  (∀ (A : RawAbGrp), IsAbGrp A →
    (∀ C : PointedFusion A, MonoidalEquiv C C) ∧
    (∀ C₁ C₂ : PointedFusion A, MonoidalEquiv C₁ C₂ → MonoidalEquiv C₂ C₁) ∧
    (∀ C₁ C₂ C₃ : PointedFusion A, MonoidalEquiv C₁ C₂ → MonoidalEquiv C₂ C₃ → MonoidalEquiv C₁ C₃)) ∧
  (∀ (A : RawAbGrp),
    (∀ C : PointedFusion A, GrothendieckEquiv C C) ∧
    (∀ C₁ C₂ : PointedFusion A, GrothendieckEquiv C₁ C₂ → GrothendieckEquiv C₂ C₁) ∧
    (∀ C₁ C₂ C₃ : PointedFusion A, GrothendieckEquiv C₁ C₂ → GrothendieckEquiv C₂ C₃ → GrothendieckEquiv C₁ C₃)) ∧
  (∀ (G : RawGrp) (A : RawAbGrp) (ω₁ ω₂ : G.car → G.car → G.car → A.car),
    GaugeEquiv G A ω₁ ω₂ → MonoidalEquiv ⟨G, ω₁⟩ ⟨G, ω₂⟩) ∧
  (∀ (A : RawAbGrp) (C₁ C₂ : PointedFusion A),
    MonoidalEquiv C₁ C₂ → GrothendieckEquiv C₁ C₂) ∧
  (∀ (n : Nat) (hn : 0 < n) (A : RawAbGrp), IsAbGrp A →
    ∀ ω₁ ω₂ : Fin n → Fin n → Fin n → A.car,
      GaugeEquiv (cyclicGrp n hn) A ω₁ ω₂ →
      cyclicTrace n hn A ω₁ = cyclicTrace n hn A ω₂)

/-- Part 2: Strict separation witnesses showing both reverse implications fail:
    `Grothendieck ⊬ Monoidal` (on `ℤ/2ℤ`) and `Monoidal ⊬ Gauge` (on `ℤ/5ℤ`). -/
def part2_strict_separations : Prop :=
  IsValidPointedFusion vecZ2Triv ∧
  IsValidPointedFusion vecZ2Semion ∧
  GrothendieckEquiv vecZ2Triv vecZ2Semion ∧
  ¬ MonoidalEquiv vecZ2Triv vecZ2Semion ∧
  ¬ GaugeEquiv (cyclicGrp 2 (by decide)) (cyclicAbGrp 2 (by decide)) vecZ2Triv.ω vecZ2Semion.ω ∧
  IsValidPointedFusion vecZ5_1 ∧
  IsValidPointedFusion vecZ5_4 ∧
  MonoidalEquiv vecZ5_1 vecZ5_4 ∧
  ¬ GaugeEquiv (cyclicGrp 5 (by decide)) (cyclicAbGrp 5 (by decide)) vecZ5_1.ω vecZ5_4.ω

theorem main : part1_hierarchy_and_invariants ∧ part2_strict_separations := by
  sorry

end OMA.S_mo_471127
