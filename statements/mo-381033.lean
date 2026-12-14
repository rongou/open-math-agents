import Mathlib.Logic.Equiv.Defs

/-!
# MO-381033: Poisson Monads and Poisson Algebra Objects at the Monoidal Unit

Formalizes the notion of a **Poisson monad** on the symmetric monoidal category
of `R`-modules (via Kock's bilinear-lift presentation of symmetric monoidal monads)
and proves that evaluating any Poisson monad at the monoidal unit `I = R` canonically
returns a Poisson algebra object over `R`:
1. **General Structure (`part1_unit_evaluation`)**:
   - A `RawPoissonMonad R` equips an endofunctor `T` on `R`-modules with monad
     operations `(eta, mu)`, a symmetric monoidal bilinear lift `lift₂`, and a
     Poisson bracket bilinear lift `br₂` satisfying naturality, associativity,
     symmetry, unitality, skew-symmetry, Jacobi, and Leibniz derivation laws.
   - For ANY commutative ring `R` and ANY valid Poisson monad `T`, evaluating `T`
     at the monoidal unit `unitMod R` produces a genuine Poisson algebra
     `evalAtUnit R T` (`IsPoissonAlg`: commutative associative unital `R`-algebra,
     alternating Jacobi Lie algebra, and Leibniz rule).
   - Functoriality: every morphism of Poisson monads `α : T₁ ⇒ T₂` evaluates at
     `unitMod R` to a Poisson algebra homomorphism `IsPoissonHom`.
2. **General Construction (`part2_symplectic_monad`)**:
   - For ANY commutative ring `R`, the endofunctor `T(M) = M⁴` modeling
     `R[q, p]/(q², p²) ⊗_R M` with bracket `{q, p} = qp` defines a valid
     `RawPoissonMonad R` (`sympPoissonMonad R`) whose evaluation at `unitMod R`
     is a valid Poisson algebra over `R`.
3. **Concrete Positive and Negative Witnesses over `ℤ` (`part3_witnesses`)**:
   - Positive: `evalAtUnit intRing (sympPoissonMonad intRing)` has non-trivial
     bracket `{(0, 1, 0, 0), (0, 0, 1, 0)} = (0, 0, 0, 1) ≠ 0`.
   - Negative: `badLieMonad intRing` shares the exact same monad and symmetric
     monoidal structure with a valid Lie bracket on `unitMod intRing`, yet fails
     the Leibniz derivation law and is therefore not a Poisson algebra.
-/

namespace OMA.S_mo_381033

/-- Raw operations of a commutative ring. -/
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

/-- Raw operations of an `R`-module. -/
structure RawMod (R : RawCommRing) : Type 1 where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car
  smul : R.car → car → car

/-- `R`-module axioms. -/
structure IsMod {R : RawCommRing} (M : RawMod R) : Prop where
  add_assoc : ∀ x y z : M.car, M.add (M.add x y) z = M.add x (M.add y z)
  zero_add : ∀ x : M.car, M.add M.zero x = x
  add_neg : ∀ x : M.car, M.add x (M.neg x) = M.zero
  add_comm : ∀ x y : M.car, M.add x y = M.add y x
  smul_add : ∀ (r : R.car) (x y : M.car), M.smul r (M.add x y) = M.add (M.smul r x) (M.smul r y)
  add_smul : ∀ (r s : R.car) (x : M.car), M.smul (R.add r s) x = M.add (M.smul r x) (M.smul s x)
  mul_smul : ∀ (r s : R.car) (x : M.car), M.smul (R.mul r s) x = M.smul r (M.smul s x)
  one_smul : ∀ x : M.car, M.smul R.one x = x

/-- Monoidal unit module `I = R`. -/
abbrev unitMod (R : RawCommRing) : RawMod R where
  car := R.car
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul

/-- `R`-linear map predicate. -/
structure IsLinMap {R : RawCommRing} (M N : RawMod R) (f : M.car → N.car) : Prop where
  map_add : ∀ x y : M.car, f (M.add x y) = N.add (f x) (f y)
  map_smul : ∀ (r : R.car) (x : M.car), f (M.smul r x) = N.smul r (f x)

/-- `R`-bilinear map predicate. -/
structure IsBilinMap {R : RawCommRing} (M₁ M₂ N : RawMod R)
    (f : M₁.car → M₂.car → N.car) : Prop where
  map_add_left : ∀ (x₁ x₂ : M₁.car) (y : M₂.car),
    f (M₁.add x₁ x₂) y = N.add (f x₁ y) (f x₂ y)
  map_smul_left : ∀ (r : R.car) (x : M₁.car) (y : M₂.car),
    f (M₁.smul r x) y = N.smul r (f x y)
  map_add_right : ∀ (x : M₁.car) (y₁ y₂ : M₂.car),
    f x (M₂.add y₁ y₂) = N.add (f x y₁) (f x y₂)
  map_smul_right : ∀ (r : R.car) (x : M₁.car) (y : M₂.car),
    f x (M₂.smul r y) = N.smul r (f x y)

/-- Raw operations of a Poisson algebra over `R`. -/
structure RawPoissonAlg (R : RawCommRing) : Type 1 where
  mod : RawMod R
  one : mod.car
  mul : mod.car → mod.car → mod.car
  br : mod.car → mod.car → mod.car

/-- Lie algebra axioms on a `RawPoissonAlg` (independent of multiplication). -/
structure IsLieStructure {R : RawCommRing} (P : RawPoissonAlg R) : Prop where
  br_bilin : IsBilinMap P.mod P.mod P.mod P.br
  br_self : ∀ x : P.mod.car, P.br x x = P.mod.zero
  jacobi : ∀ x y z : P.mod.car,
    P.mod.add (P.mod.add (P.br x (P.br y z)) (P.br y (P.br z x))) (P.br z (P.br x y)) = P.mod.zero

/-- Full Poisson algebra axioms over `R`: commutative unital `R`-algebra, Lie algebra,
    and Leibniz derivation identity. -/
structure IsPoissonAlg {R : RawCommRing} (P : RawPoissonAlg R) : Prop where
  mod_ok : IsMod P.mod
  mul_bilin : IsBilinMap P.mod P.mod P.mod P.mul
  mul_assoc : ∀ x y z : P.mod.car, P.mul (P.mul x y) z = P.mul x (P.mul y z)
  mul_comm : ∀ x y : P.mod.car, P.mul x y = P.mul y x
  one_mul : ∀ x : P.mod.car, P.mul P.one x = x
  lie_ok : IsLieStructure P
  leibniz : ∀ x y z : P.mod.car,
    P.br x (P.mul y z) = P.mod.add (P.mul (P.br x y) z) (P.mul y (P.br x z))

/-- Poisson algebra homomorphism predicate. -/
structure IsPoissonHom {R : RawCommRing} (P₁ P₂ : RawPoissonAlg R)
    (f : P₁.mod.car → P₂.mod.car) : Prop where
  lin : IsLinMap P₁.mod P₂.mod f
  map_one : f P₁.one = P₂.one
  map_mul : ∀ x y : P₁.mod.car, f (P₁.mul x y) = P₂.mul (f x) (f y)
  map_br : ∀ x y : P₁.mod.car, f (P₁.br x y) = P₂.br (f x) (f y)

/-- Raw data of a Poisson monad on `R`-modules (Kock bilinear-lift presentation). -/
structure RawPoissonMonad (R : RawCommRing) : Type 2 where
  obj : RawMod R → RawMod R
  map : ∀ {M N : RawMod R}, (M.car → N.car) → (obj M).car → (obj N).car
  eta : ∀ M : RawMod R, M.car → (obj M).car
  mu : ∀ M : RawMod R, (obj (obj M)).car → (obj M).car
  lift₂ : ∀ {M₁ M₂ N : RawMod R}, (M₁.car → M₂.car → N.car) →
    (obj M₁).car → (obj M₂).car → (obj N).car
  br₂ : ∀ {M₁ M₂ N : RawMod R}, (M₁.car → M₂.car → N.car) →
    (obj M₁).car → (obj M₂).car → (obj N).car

/-- Full axioms for a Poisson monad on `R`-modules. -/
structure IsPoissonMonad (R : RawCommRing) (T : RawPoissonMonad R) : Prop where
  obj_mod : ∀ M : RawMod R, IsMod M → IsMod (T.obj M)
  map_lin : ∀ {M N : RawMod R} {f : M.car → N.car},
    IsMod M → IsMod N → IsLinMap M N f → IsLinMap (T.obj M) (T.obj N) (T.map f)
  map_id : ∀ (M : RawMod R) (x : (T.obj M).car), T.map (fun a : M.car => a) x = x
  map_comp : ∀ {M N K : RawMod R} (f : M.car → N.car) (g : N.car → K.car) (x : (T.obj M).car),
    T.map (fun a => g (f a)) x = T.map g (T.map f x)
  eta_lin : ∀ M : RawMod R, IsMod M → IsLinMap M (T.obj M) (T.eta M)
  eta_nat : ∀ {M N : RawMod R} (f : M.car → N.car),
    IsMod M → IsMod N → IsLinMap M N f → ∀ x : M.car,
    T.map f (T.eta M x) = T.eta N (f x)
  mu_lin : ∀ M : RawMod R, IsMod M → IsLinMap (T.obj (T.obj M)) (T.obj M) (T.mu M)
  mu_assoc : ∀ (M : RawMod R), IsMod M → ∀ (x : (T.obj (T.obj (T.obj M))).car),
    T.mu M (T.mu (T.obj M) x) = T.mu M (T.map (T.mu M) x)
  mu_eta_left : ∀ (M : RawMod R), IsMod M → ∀ (x : (T.obj M).car),
    T.mu M (T.eta (T.obj M) x) = x
  mu_eta_right : ∀ (M : RawMod R), IsMod M → ∀ (x : (T.obj M).car),
    T.mu M (T.map (T.eta M) x) = x
  lift₂_bilin : ∀ {M₁ M₂ N : RawMod R} {f : M₁.car → M₂.car → N.car},
    IsMod M₁ → IsMod M₂ → IsMod N → IsBilinMap M₁ M₂ N f →
    IsBilinMap (T.obj M₁) (T.obj M₂) (T.obj N) (T.lift₂ f)
  lift₂_assoc : ∀ {M₁ M₂ M₃ N₁₂ N₂₃ N : RawMod R}
    (f₁₂ : M₁.car → M₂.car → N₁₂.car) (g₁ : N₁₂.car → M₃.car → N.car)
    (f₂₃ : M₂.car → M₃.car → N₂₃.car) (g₂ : M₁.car → N₂₃.car → N.car),
    IsMod M₁ → IsMod M₂ → IsMod M₃ → IsMod N₁₂ → IsMod N₂₃ → IsMod N →
    IsBilinMap M₁ M₂ N₁₂ f₁₂ → IsBilinMap N₁₂ M₃ N g₁ →
    IsBilinMap M₂ M₃ N₂₃ f₂₃ → IsBilinMap M₁ N₂₃ N g₂ →
    (∀ a b c, g₁ (f₁₂ a b) c = g₂ a (f₂₃ b c)) →
    ∀ x y z, T.lift₂ g₁ (T.lift₂ f₁₂ x y) z = T.lift₂ g₂ x (T.lift₂ f₂₃ y z)
  lift₂_comm : ∀ {M₁ M₂ N : RawMod R} (f : M₁.car → M₂.car → N.car)
    (g : M₂.car → M₁.car → N.car),
    IsMod N → (∀ a b, f a b = g b a) →
    ∀ x y, T.lift₂ f x y = T.lift₂ g y x
  lift₂_eta_left : ∀ {M₁ M₂ N : RawMod R} (f : M₁.car → M₂.car → N.car)
    (a : M₁.car) (y : (T.obj M₂).car),
    IsMod M₁ → IsMod M₂ → IsMod N → IsBilinMap M₁ M₂ N f →
    T.lift₂ f (T.eta M₁ a) y = T.map (fun b => f a b) y
  br₂_bilin : ∀ {M₁ M₂ N : RawMod R} {f : M₁.car → M₂.car → N.car},
    IsMod M₁ → IsMod M₂ → IsMod N → IsBilinMap M₁ M₂ N f →
    IsBilinMap (T.obj M₁) (T.obj M₂) (T.obj N) (T.br₂ f)
  br₂_self : ∀ {M N : RawMod R} (f : M.car → M.car → N.car),
    IsMod M → IsMod N → IsBilinMap M M N f →
    (∀ a b, f a b = f b a) →
    ∀ x : (T.obj M).car, T.br₂ f x x = (T.obj N).zero
  br₂_jacobi : ∀ {M N : RawMod R} (f : M.car → M.car → M.car) (g : M.car → M.car → N.car),
    IsMod M → IsMod N → IsBilinMap M M M f → IsBilinMap M M N g →
    (∀ a b c, g a (f b c) = g b (f c a)) →
    (∀ a b, f a b = f b a) →
    ∀ x y z : (T.obj M).car,
      (T.obj N).add
        ((T.obj N).add (T.br₂ g x (T.br₂ f y z)) (T.br₂ g y (T.br₂ f z x)))
        (T.br₂ g z (T.br₂ f x y)) = (T.obj N).zero
  br₂_leibniz : ∀ {M₁ M₂ M₃ N₁₂ N₂₃ N₁₃ N : RawMod R}
    (f₂₃ : M₂.car → M₃.car → N₂₃.car) (g₁ : M₁.car → N₂₃.car → N.car)
    (f₁₂ : M₁.car → M₂.car → N₁₂.car) (g₂ : N₁₂.car → M₃.car → N.car)
    (f₁₃ : M₁.car → M₃.car → N₁₃.car) (g₃ : M₂.car → N₁₃.car → N.car),
    IsMod M₁ → IsMod M₂ → IsMod M₃ → IsMod N₁₂ → IsMod N₂₃ → IsMod N₁₃ → IsMod N →
    IsBilinMap M₂ M₃ N₂₃ f₂₃ → IsBilinMap M₁ N₂₃ N g₁ →
    IsBilinMap M₁ M₂ N₁₂ f₁₂ → IsBilinMap N₁₂ M₃ N g₂ →
    IsBilinMap M₁ M₃ N₁₃ f₁₃ → IsBilinMap M₂ N₁₃ N g₃ →
    (∀ a b c, g₁ a (f₂₃ b c) = g₂ (f₁₂ a b) c) →
    (∀ a b c, g₁ a (f₂₃ b c) = g₃ b (f₁₃ a c)) →
    ∀ x y z,
      T.br₂ g₁ x (T.lift₂ f₂₃ y z) =
        (T.obj N).add (T.lift₂ g₂ (T.br₂ f₁₂ x y) z) (T.lift₂ g₃ y (T.br₂ f₁₃ x z))

/-- Morphism of Poisson monads `α : T₁ ⇒ T₂`. -/
structure IsPoissonMonadHom {R : RawCommRing} (T₁ T₂ : RawPoissonMonad R)
    (α : ∀ M : RawMod R, (T₁.obj M).car → (T₂.obj M).car) : Prop where
  comp_lin : ∀ M : RawMod R, IsMod M → IsLinMap (T₁.obj M) (T₂.obj M) (α M)
  comp_eta : ∀ (M : RawMod R) (x : M.car), α M (T₁.eta M x) = T₂.eta M x
  comp_lift₂ : ∀ {M₁ M₂ N : RawMod R} (f : M₁.car → M₂.car → N.car) x y,
    α N (T₁.lift₂ f x y) = T₂.lift₂ f (α M₁ x) (α M₂ y)
  comp_br₂ : ∀ {M₁ M₂ N : RawMod R} (f : M₁.car → M₂.car → N.car) x y,
    α N (T₁.br₂ f x y) = T₂.br₂ f (α M₁ x) (α M₂ y)

/-- Canonical evaluation of a Poisson monad `T` at the monoidal unit `I = R`. -/
abbrev evalAtUnit (R : RawCommRing) (T : RawPoissonMonad R) : RawPoissonAlg R where
  mod := T.obj (unitMod R)
  one := T.eta (unitMod R) R.one
  mul := T.lift₂ R.mul
  br := T.br₂ R.mul

/-- Four-component product module `M⁴` representing `R[q, p]/(q², p²) ⊗_R M`. -/
abbrev quadMod {R : RawCommRing} (M : RawMod R) : RawMod R where
  car := M.car × M.car × M.car × M.car
  zero := (M.zero, M.zero, M.zero, M.zero)
  add := fun x y => (M.add x.1 y.1, M.add x.2.1 y.2.1, M.add x.2.2.1 y.2.2.1, M.add x.2.2.2 y.2.2.2)
  neg := fun x => (M.neg x.1, M.neg x.2.1, M.neg x.2.2.1, M.neg x.2.2.2)
  smul := fun r x => (M.smul r x.1, M.smul r x.2.1, M.smul r x.2.2.1, M.smul r x.2.2.2)

/-- Truncated symplectic Poisson monad `T(M) = R[q, p]/(q², p²) ⊗_R M` with `{q, p} = qp`. -/
abbrev sympPoissonMonad (R : RawCommRing) : RawPoissonMonad R where
  obj := quadMod
  map := fun f x => (f x.1, f x.2.1, f x.2.2.1, f x.2.2.2)
  eta := fun M x => (x, M.zero, M.zero, M.zero)
  mu := fun M x =>
    (x.1.1,
     M.add x.1.2.1 x.2.1.1,
     M.add x.1.2.2.1 x.2.2.1.1,
     M.add (M.add x.1.2.2.2 x.2.2.2.1) (M.add x.2.1.2.2.1 x.2.2.1.2.1))
  lift₂ := fun {_ _ N} f x y =>
    (f x.1 y.1,
     N.add (f x.1 y.2.1) (f x.2.1 y.1),
     N.add (f x.1 y.2.2.1) (f x.2.2.1 y.1),
     N.add (N.add (f x.1 y.2.2.2) (f x.2.2.2 y.1))
       (N.add (f x.2.1 y.2.2.1) (f x.2.2.1 y.2.1)))
  br₂ := fun {_ _ N} f x y =>
    (N.zero, N.zero, N.zero, N.add (f x.2.1 y.2.2.1) (N.neg (f x.2.2.1 y.2.1)))

/-- Counterexample monad with identical multiplication but non-Leibniz Lie bracket. -/
abbrev badLieMonad (R : RawCommRing) : RawPoissonMonad R where
  obj := quadMod
  map := (sympPoissonMonad R).map
  eta := (sympPoissonMonad R).eta
  mu := (sympPoissonMonad R).mu
  lift₂ := (sympPoissonMonad R).lift₂
  br₂ := fun {_ _ N} f x y =>
    (N.zero, N.zero, N.zero, N.add (f x.1 y.2.1) (N.neg (f x.2.1 y.1)))

/-- Standard integer commutative ring `ℤ`. -/
abbrev intRing : RawCommRing where
  car := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul

/-- Part 1: Evaluating any Poisson monad at the monoidal unit `I = R` yields a Poisson algebra
    object, and every Poisson monad morphism yields a Poisson algebra homomorphism. -/
def part1_unit_evaluation : Prop :=
  (∀ (R : RawCommRing) (T : RawPoissonMonad R),
    IsCommRing R → IsPoissonMonad R T → IsPoissonAlg (evalAtUnit R T)) ∧
  (∀ (R : RawCommRing) (T₁ T₂ : RawPoissonMonad R)
    (α : ∀ M : RawMod R, (T₁.obj M).car → (T₂.obj M).car),
    IsCommRing R → IsPoissonMonadHom T₁ T₂ α →
    IsPoissonHom (evalAtUnit R T₁) (evalAtUnit R T₂) (α (unitMod R)))

/-- Part 2: For any commutative ring `R`, `sympPoissonMonad R` is a valid Poisson monad
    and evaluates at `unitMod R` to a Poisson algebra. -/
def part2_symplectic_monad : Prop :=
  ∀ R : RawCommRing, IsCommRing R →
    IsPoissonMonad R (sympPoissonMonad R) ∧
    IsPoissonAlg (evalAtUnit R (sympPoissonMonad R))

/-- Part 3: Concrete positive (non-trivial bracket) and negative (Lie-but-not-Poisson)
    witnesses over `ℤ`. -/
def part3_witnesses : Prop :=
  (evalAtUnit intRing (sympPoissonMonad intRing)).br (0, 1, 0, 0) (0, 0, 1, 0) = (0, 0, 0, 1) ∧
  (evalAtUnit intRing (sympPoissonMonad intRing)).br (0, 1, 0, 0) (0, 0, 1, 0) ≠
    (evalAtUnit intRing (sympPoissonMonad intRing)).mod.zero ∧
  IsLieStructure (evalAtUnit intRing (badLieMonad intRing)) ∧
  ¬ IsPoissonAlg (evalAtUnit intRing (badLieMonad intRing))

theorem main : part1_unit_evaluation ∧ part2_symplectic_monad ∧ part3_witnesses := by
  sorry

end OMA.S_mo_381033
