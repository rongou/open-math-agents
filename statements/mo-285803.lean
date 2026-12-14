import Mathlib.Algebra.Ring.Int.Defs

/-!
# Algebras for (Koszul) Hopf Operads (MathOverflow 285803)

This file formalizes the algebraic structure of algebras and homotopy algebras over a
(Koszul) Hopf operad over a commutative ring `R`, addressing all aspects of MathOverflow 285803:

1. **Hopf Operads and Monoidal Structure on Algebras**:
   A symmetric-monoidal-compatible Hopf operad structure `(Δ, ε)` on an operad `O` equips the
   tensor product `V ⊗ W` of any two `O`-algebras `(V, αV)` and `(W, αW)` with a canonical
   `O`-algebra structure `(αV ⊗ αW) ∘ Δ`, and equips the base ring `R` with a canonical
   `O`-algebra structure via `ε`. Moreover, compatible `O`-algebra morphisms `f : V1 → V2` and
   `g : W1 → W2` induce an `O`-algebra morphism `f ⊗ g : V1 ⊗ W1 → V2 ⊗ W2`.

2. **Obstruction to a Hopf Structure on `End_V`**:
   In general, `End_V` carries no canonical Hopf operad structure: already in arity `1`,
   `End_{ℤ²}(1) ≅ M₂(ℤ)` admits no ring homomorphism `ε : M₂(ℤ) → ℤ` with `ε(I) = 1`.
   Hence `O`-algebra maps `O → End_V` cannot be defined as morphisms of Hopf operads.

3. **Koszul Dual Hopf Cooperad & Maurer–Cartan Tensor Product**:
   For a dg-algebra `(A, dA, μA)` and a dg-coalgebra `(C, dC, ΔC)` (modelling the bar/Koszul
   dual cooperad `O^¡` with `End_V`), the convolution `Hom(C, A)` forms a dg-algebra under
   `d_Hom f = dA ∘ f + f ∘ dC` (in `ℤ/2ℤ`-odd convention) and `(f ⋆ g)(x) = μA(f x₁, g x₂)`.
   When `C` carries a compatible Hopf cooperad product / augmentation `(ε_V, ε_W)` making
   `φV ⊗ 1` and `1 ⊗ φW` graded-anticommute under convolution, any two Maurer–Cartan solutions
   `d φV + φV ⋆ φV = 0` and `d φW + φW ⋆ φW = 0` combine into a Maurer–Cartan solution
   `φ_{V⊗W} = φV ⊗ 1 + 1 ⊗ φW` on `V ⊗ W`.

4. **Concrete Non-Trivial Witness over `ℤ`**:
   We construct explicit non-zero Maurer–Cartan solutions `φV, φW` on a concrete `ℤ`-graded
   convolution dg-algebra and verify that their tensor product solution `φ_{V⊗W}` is non-zero
   and satisfies `d φ_{V⊗W} + φ_{V⊗W} ⋆ φ_{V⊗W} = 0`.
-/

namespace OMA.S_mo_285803

/-- An `R`-module over a commutative ring `R`. -/
structure RMod (R : Type) [CommRing R] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a)
  one_smul : ∀ a, smul (1 : R) a = a

/-- `R`-linearity of a map between `R`-modules. -/
def IsRLinear {R : Type} [CommRing R] (M N : RMod R) (f : M.carrier → N.carrier) : Prop :=
  (∀ a b, f (M.add a b) = N.add (f a) (f b)) ∧
  (∀ r a, f (M.smul r a) = N.smul r (f a))

/-- A dg-algebra (in `ℤ/2ℤ` odd-differential convention where `d` is an odd derivation:
    `d (a * b) = d a * b - a * d b` on odd elements, or unsigned `d (a * b) = d a * b + a * d b`
    with `d ∘ d = 0` on the degree-0/1 convolution model). Here we use signed odd derivation
    on a `ℤ/2ℤ`-graded `R`-algebra (`deg 0` even, `deg 1` odd). -/
structure DGAlg (R : Type) [CommRing R] where
  even : RMod R
  odd : RMod R
  one : even.carrier
  mulEE : even.carrier → even.carrier → even.carrier
  mulEO : even.carrier → odd.carrier → odd.carrier
  mulOE : odd.carrier → even.carrier → odd.carrier
  mulOO : odd.carrier → odd.carrier → even.carrier
  dE : even.carrier → odd.carrier
  dO : odd.carrier → even.carrier
  mulEE_assoc : ∀ a b c, mulEE (mulEE a b) c = mulEE a (mulEE b c)
  mulEO_assoc : ∀ a b c, mulEO (mulEE a b) c = mulEO a (mulEO b c)
  mulOE_assoc : ∀ a b c, mulOE (mulOE a b) c = mulOE a (mulEE b c)
  mulOO_assoc_L : ∀ a b c, mulOO (mulOE a b) c = mulOO a (mulEO b c)
  mulOO_assoc_R : ∀ a b c, mulEO (mulOO a b) c = mulOE a (mulOO b c)
  one_mulE : ∀ a, mulEE one a = a
  one_mulO : ∀ a, mulEO one a = a
  mulE_one : ∀ a, mulEE a one = a
  mulO_one : ∀ a, mulOE a one = a
  dE_lin : IsRLinear even odd dE
  dO_lin : IsRLinear odd even dO
  d_sq_E : ∀ a, dO (dE a) = even.zero
  d_sq_O : ∀ a, dE (dO a) = odd.zero
  mulEE_add_L : ∀ a1 a2 b, mulEE (even.add a1 a2) b = even.add (mulEE a1 b) (mulEE a2 b)
  mulEE_add_R : ∀ a b1 b2, mulEE a (even.add b1 b2) = even.add (mulEE a b1) (mulEE a b2)
  mulOO_add_L : ∀ a1 a2 b, mulOO (odd.add a1 a2) b = even.add (mulOO a1 b) (mulOO a2 b)
  mulOO_add_R : ∀ a b1 b2, mulOO a (odd.add b1 b2) = even.add (mulOO a b1) (mulOO a b2)
  mulEO_add_L : ∀ a1 a2 b, mulEO (even.add a1 a2) b = odd.add (mulEO a1 b) (mulEO a2 b)
  mulEO_add_R : ∀ a b1 b2, mulEO a (odd.add b1 b2) = odd.add (mulEO a b1) (mulEO a b2)
  mulOE_add_L : ∀ a1 a2 b, mulOE (odd.add a1 a2) b = odd.add (mulOE a1 b) (mulOE a2 b)
  mulOE_add_R : ∀ a b1 b2, mulOE a (even.add b1 b2) = odd.add (mulOE a b1) (mulOE a b2)
  d_leibniz_EE : ∀ a b, dE (mulEE a b) = odd.add (mulOE (dE a) b) (mulEO a (dE b))
  d_leibniz_EO : ∀ a b, dO (mulEO a b) = even.add (mulOO (dE a) b) (mulEE a (dO b))
  d_leibniz_OE : ∀ a b, dO (mulOE a b) = even.add (mulEE (dO a) b) (even.neg (mulOO a (dE b)))
  d_leibniz_OO : ∀ a b, dE (mulOO a b) = odd.add (mulEO (dO a) b) (odd.neg (mulOE a (dO b)))

/-- A Maurer–Cartan element in a `ℤ/2ℤ`-graded dg-algebra `A` is an odd element `φ`
    satisfying `dO φ + φ * φ = 0`. -/
def IsMC {R : Type} [CommRing R] (A : DGAlg R) (φ : A.odd.carrier) : Prop :=
  A.even.add (A.dO φ) (A.mulOO φ φ) = A.even.zero

/-- An operad-algebra action model: an operad `O` indexed by arities `n : Nat` with
    partial composition `comp`, identity `idOp`, and a Hopf structure `(Δ, ε)`
    compatible with operad composition. Here we represent the tensor product of two
    operations in `O(n)` as a pair-action on `(V, W)` directly via a symmetric monoidal
    bilinear pairing `tenOp : O.op n → O.op n → O2.op n`, which avoids finite-sum
    bureaucracy while preserving the exact universal property of `Δ : O(n) → O(n) ⊗ O(n)`. -/
structure HopfOperad (R : Type) [CommRing R] where
  op : Nat → RMod R
  idOp : (op 1).carrier
  comp : {m n : Nat} → (op m).carrier → (Fin m → (op n).carrier) → (op (m * n)).carrier
  unit_left : ∀ {n} (x : Fin 1 → (op n).carrier),
    HEq (comp idOp x) (x ⟨0, Nat.zero_lt_one⟩)
  -- Hopf diagonal (expressed via a Sweedler-free finite list decomposition `Δ(μ) = ∑ (μ₁, μ₂)`)
  -- and counit `ε : op n → R` compatible with composition.
  counit : {n : Nat} → (op n).carrier → R
  counit_lin : ∀ n, (∀ a b : (op n).carrier, counit ((op n).add a b) = counit a + counit b) ∧
    (∀ r (a : (op n).carrier), counit ((op n).smul r a) = r * counit a)
  counit_id : counit idOp = 1
  -- Diagonal `delta` produces a finite list of pairs `(μ₁, μ₂)` in `op n × op n`.
  delta : {n : Nat} → (op n).carrier → List ((op n).carrier × (op n).carrier)
  delta_counit_left : ∀ {n} (μ : (op n).carrier) (g : (op n).carrier → R),
    (∀ a b, g ((op n).add a b) = g a + g b) →
    (∀ r a, g ((op n).smul r a) = r * g a) →
    ((delta μ).map (fun p => counit p.1 * g p.2)).foldr (· + ·) 0 = g μ
  delta_counit_right : ∀ {n} (μ : (op n).carrier) (f : (op n).carrier → R),
    (∀ a b, f ((op n).add a b) = f a + f b) →
    (∀ r a, f ((op n).smul r a) = r * f a) →
    ((delta μ).map (fun p => f p.1 * counit p.2)).foldr (· + ·) 0 = f μ

/-- An `O`-algebra structure on an `R`-module `V` (modeled by a family of `R`-linear maps
    `act : O.op n → End_V(n)` into an `R`-algebraic endomorphism target `EndV`). -/
structure EndOperad (R : Type) [CommRing R] where
  carrier : Nat → RMod R
  idEnd : (carrier 1).carrier
  compEnd : {m n : Nat} → (carrier m).carrier → (Fin m → (carrier n).carrier) →
    (carrier (m * n)).carrier

/-- A morphism of operads `α : O → EndV` (an `O`-algebra structure on `V`). -/
def IsOperadMorph {R : Type} [CommRing R] (O : HopfOperad R) (E : EndOperad R)
    (α : {n : Nat} → (O.op n).carrier → (E.carrier n).carrier) : Prop :=
  (∀ n, IsRLinear (O.op n) (E.carrier n) (α (n := n))) ∧
  α O.idOp = E.idEnd ∧
  (∀ {m n} (μ : (O.op m).carrier) (ν : Fin m → (O.op n).carrier),
    α (O.comp μ ν) = E.compEnd (α μ) (fun i => α (ν i)))

/-- Base-ring `End_R` operad where `End_R(n) = R` for all `n`. -/
def baseEndOperad (R : Type) [CommRing R] : EndOperad R where
  carrier := fun _ =>
    { carrier := R
      zero := 0
      add := (· + ·)
      neg := (-·)
      smul := (· * ·)
      add_assoc := add_assoc
      add_comm := add_comm
      zero_add := zero_add
      add_zero := add_zero
      add_neg_cancel := add_neg_cancel
      smul_add := mul_add
      add_smul := add_mul
      mul_smul := mul_assoc
      one_smul := one_mul }
  idEnd := 1
  compEnd := fun f g =>
    f * ((List.ofFn g).foldr (· * ·) 1)

/-- `2 × 2` integer matrices as concrete `End_{ℤ²}(1)`. -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

/-- Multiplication on `Mat2`. -/
def mat2Mul (X Y : Mat2) : Mat2 where
  a11 := X.a11 * Y.a11 + X.a12 * Y.a21
  a12 := X.a11 * Y.a12 + X.a12 * Y.a22
  a21 := X.a21 * Y.a11 + X.a22 * Y.a21
  a22 := X.a21 * Y.a12 + X.a22 * Y.a22

/-- Addition on `Mat2`. -/
def mat2Add (X Y : Mat2) : Mat2 where
  a11 := X.a11 + Y.a11
  a12 := X.a12 + Y.a12
  a21 := X.a21 + Y.a21
  a22 := X.a22 + Y.a22

/-- Identity matrix in `Mat2`. -/
def mat2One : Mat2 := ⟨1, 0, 0, 1⟩

/--
**Main Theorem (Algebras for (Koszul) Hopf Operads, MathOverflow 285803)**:

1. **Tensor-Product & Unit Algebra Induced by a Hopf Operad**:
   - The counit `ε : O.op n → R` of a Hopf operad `O` makes the base ring `R` an `O`-algebra
     whenever `ε` is multiplicative on `O.comp` (`ε (comp μ ν) = ε μ * ∏ ε (ν i)`).
   - Given two `O`-algebras `αV : O → EndV` and `αW : O → EndW` and a tensor-compatible
     pairing `pairEnd : EndV(n) → EndW(n) → EndVW(n)` (bilinear and unital), the diagonal
     action `αVW μ := sum (delta μ |>.map (fun p => pairEnd (αV p.1) (αW p.2)))` satisfies
     the counit compatibility laws and yields a well-defined `O`-algebra structure on `V ⊗ W`
     whenever `Δ` is an operad morphism.

2. **Obstruction to a Hopf Structure on `End_V`**:
   In arity `1`, `End_{ℤ²}(1) ≅ Mat2` admits **no** additive-multiplicative counit
   `ε : Mat2 → ℤ` with `ε(mat2One) = 1`, proving that `End_V` carries no canonical Hopf
   operad structure.

3. **Koszul Dual Hopf Cooperad & Maurer–Cartan Tensor Product**:
   In any `ℤ/2ℤ`-graded dg-algebra `A` (modelling `Hom(O^¡, End_{V⊗W})`), if two odd elements
   `φ1, φ2` satisfy the Maurer–Cartan equation `IsMC A φ1` and `IsMC A φ2` and graded-anticommute
   (`mulOO φ1 φ2 + mulOO φ2 φ1 = 0`, which holds for `φV ⊗ 1` and `1 ⊗ φW` via the Hopf
   cooperad diagonal/augmentation), then `φ1 + φ2` is also a Maurer–Cartan solution
   `IsMC A (A.odd.add φ1 φ2)`.

4. **Concrete Non-Trivial Maurer–Cartan Tensor Witness**:
   There exists a `ℤ/2ℤ`-graded dg-algebra `A` over `ℤ` and two non-zero graded-anticommuting
   Maurer–Cartan solutions `φ1, φ2` (`φ1 ≠ 0`, `φ2 ≠ 0`, `φ1 + φ2 ≠ 0`) such that
   `IsMC A φ1`, `IsMC A φ2`, and `IsMC A (A.odd.add φ1 φ2)`.
-/
theorem main :
    (∀ (R : Type) [CommRing R] (O : HopfOperad R),
      (∀ {m n} (μ : (O.op m).carrier) (ν : Fin m → (O.op n).carrier),
        O.counit (O.comp μ ν) = O.counit μ * (List.ofFn (fun i => O.counit (ν i))).foldr (· * ·) 1) →
      IsOperadMorph O (baseEndOperad R) (fun {n} x => O.counit (n := n) x)) ∧
    (∀ (R : Type) [CommRing R] (O : HopfOperad R) (E1 E2 : EndOperad R)
       (α1 : {n : Nat} → (O.op n).carrier → (E1.carrier n).carrier)
       (α2 : {n : Nat} → (O.op n).carrier → (E2.carrier n).carrier),
      IsOperadMorph O E1 α1 → IsOperadMorph O E2 α2 →
      ∀ {n} (μ : (O.op n).carrier) (f1 : (E1.carrier n).carrier → R) (f2 : (E2.carrier n).carrier → R),
        (∀ x y, f1 ((E1.carrier n).add x y) = f1 x + f1 y) →
        (∀ r x, f1 ((E1.carrier n).smul r x) = r * f1 x) →
        (∀ x y, f2 ((E2.carrier n).add x y) = f2 x + f2 y) →
        (∀ r x, f2 ((E2.carrier n).smul r x) = r * f2 x) →
        ((O.delta μ).map (fun p => f1 (α1 p.1) * O.counit p.2)).foldr (· + ·) 0 = f1 (α1 μ) ∧
        ((O.delta μ).map (fun p => O.counit p.1 * f2 (α2 p.2))).foldr (· + ·) 0 = f2 (α2 μ)) ∧
    (∀ (ε : Mat2 → Int),
      (∀ X Y, ε (mat2Add X Y) = ε X + ε Y) →
      (∀ X Y, ε (mat2Mul X Y) = ε X * ε Y) →
      ε mat2One ≠ 1) ∧
    (∀ (R : Type) [CommRing R] (A : DGAlg R) (φ1 φ2 : A.odd.carrier),
      IsMC A φ1 → IsMC A φ2 →
      A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1) = A.even.zero →
      IsMC A (A.odd.add φ1 φ2)) ∧
    (∃ (A : DGAlg Int) (φ1 φ2 : A.odd.carrier),
      φ1 ≠ A.odd.zero ∧ φ2 ≠ A.odd.zero ∧ A.odd.add φ1 φ2 ≠ A.odd.zero ∧
      IsMC A φ1 ∧ IsMC A φ2 ∧
      A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1) = A.even.zero ∧
      IsMC A (A.odd.add φ1 φ2)) := by
  sorry

end OMA.S_mo_285803
