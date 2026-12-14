import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_397092

/-!
# Birkhoff's theorem with language expansion (MO 397092)

Formalization of universal algebra, Birkhoff's HSP closure for equational varieties,
and language expansions by implicitly equationally definable operations:
1. Every equational variety is closed under homomorphic images (H), subalgebras (S),
   and arbitrary direct products (P).
2. For any variety V and any system of base-signature equations Phi(x_0, ..., x_{k-1}, y)
   that is functional (at most one solution y) on V, the expanded variety W_Phi in
   Sigma cup {f_Phi} has a full and faithful forgetful functor to V (every Sigma-homomorphism
   automatically preserves f_Phi, and the expansion on any algebra is unique), its essential
   image NearSubvariety V Phi is always closed under H and P, and NearSubvariety V Phi is
   HSP-closed (a subvariety of V) if and only if it is closed under subalgebras (S).
3. Groups inside Monoids: implicit inverse satisfies functionality (hence fullness and
   H, P closure), but fails S (witnessed by (N, +, 0) inside (Z, +, 0)).
4. Commutative von Neumann regular rings inside Commutative Rings: implicit pseudo-inverse
   (x^2 y = x and y^2 x = y) satisfies functionality (hence fullness and H, P closure),
   but fails S (witnessed by Z inside Q).
5. Boolean algebras inside Bounded Distributive Lattices: implicit complement satisfies
   functionality (hence fullness and H, P closure), but fails S (witnessed by the 3-element
   chain inside the 4-element Boolean algebra Bool x Bool).
-/

/-- A finitary algebraic signature. -/
structure Signature where
  Op : Type
  arity : Op → ℕ

/-- An algebra over a finitary signature. -/
structure Alg (L : Signature) where
  carrier : Type
  eval : (op : L.Op) → (Fin (L.arity op) → carrier) → carrier

/-- A homomorphism of algebras over a signature. -/
structure AlgHom {L : Signature} (A B : Alg L) where
  toFun : A.carrier → B.carrier
  map_op : ∀ (op : L.Op) (v : Fin (L.arity op) → A.carrier),
    toFun (A.eval op v) = B.eval op (fun i => toFun (v i))

/-- Terms over a signature in `n` variables. -/
inductive Term (L : Signature) (n : ℕ) : Type
  | var : Fin n → Term L n
  | app : (op : L.Op) → (Fin (L.arity op) → Term L n) → Term L n

/-- Evaluation of a term in an algebra under a variable assignment. -/
def evalTerm {L : Signature} {n : ℕ} (A : Alg L) (env : Fin n → A.carrier) :
    Term L n → A.carrier
  | .var i => env i
  | .app op args => A.eval op (fun i => evalTerm A env (args i))

/-- A universally quantified identity (equation) over a signature. -/
structure Equation (L : Signature) where
  nvars : ℕ
  lhs : Term L nvars
  rhs : Term L nvars

/-- Satisfaction of an equation by an algebra. -/
def Satisfies {L : Signature} (A : Alg L) (e : Equation L) : Prop :=
  ∀ env : Fin e.nvars → A.carrier, evalTerm A env e.lhs = evalTerm A env e.rhs

/-- The equational variety defined by an indexed family of equations. -/
def Variety (L : Signature) (E : Type) (eqs : E → Equation L) : Alg L → Prop :=
  fun A => ∀ e : E, Satisfies A (eqs e)

/-- `B` is a homomorphic image of `A`. -/
def IsHomImage {L : Signature} (A B : Alg L) : Prop :=
  ∃ f : AlgHom A B, Function.Surjective f.toFun

/-- `A` embeds as a subalgebra of `B`. -/
def IsSubAlg {L : Signature} (A B : Alg L) : Prop :=
  ∃ f : AlgHom A B, Function.Injective f.toFun

/-- Direct product of an indexed family of algebras. -/
def AlgProd {L : Signature} (I : Type) (F : I → Alg L) : Alg L where
  carrier := ∀ i : I, (F i).carrier
  eval op v i := (F i).eval op (fun j => v j i)

/-- Closure under homomorphic images (H). -/
def ClosedH {L : Signature} (C : Alg L → Prop) : Prop :=
  ∀ A B : Alg L, C A → IsHomImage A B → C B

/-- Closure under subalgebras (S). -/
def ClosedS {L : Signature} (C : Alg L → Prop) : Prop :=
  ∀ A B : Alg L, C B → IsSubAlg A B → C A

/-- Closure under arbitrary direct products (P). -/
def ClosedP {L : Signature} (C : Alg L → Prop) : Prop :=
  ∀ (I : Type) (F : I → Alg L), (∀ i, C (F i)) → C (AlgProd I F)

/-- Birkhoff HSP closure condition. -/
def IsHSPClosed {L : Signature} (C : Alg L → Prop) : Prop :=
  ClosedH C ∧ ClosedS C ∧ ClosedP C

/-- Expand a signature by adjoining one new `k`-ary operation symbol (`none`). -/
def ExpandSig (L : Signature) (k : ℕ) : Signature where
  Op := Option L.Op
  arity
    | none => k
    | some op => L.arity op

/-- Forgetful functor (reduct) from `ExpandSig L k`-algebras to `L`-algebras. -/
def reduct {L : Signature} {k : ℕ} (A : Alg (ExpandSig L k)) : Alg L where
  carrier := A.carrier
  eval op v := A.eval (some op) v

/-- Append an output value `y` to a `k`-tuple of inputs `xs`. -/
def extendEnv {α : Type} {k : ℕ} (xs : Fin k → α) (y : α) : Fin (k + 1) → α :=
  fun j => if h : j.val < k then xs ⟨j.val, h⟩ else y

/-- A system of base-signature equations implicitly specifying a `k`-ary operation. -/
structure ImplicitOpSpec (L : Signature) (k : ℕ) where
  Idx : Type
  lhs : Idx → Term L (k + 1)
  rhs : Idx → Term L (k + 1)

/-- Whether `y` satisfies the implicit equational specification at input tuple `xs`. -/
def SatisfiesSpec {L : Signature} {k : ℕ} (S : ImplicitOpSpec L k) (A : Alg L)
    (xs : Fin k → A.carrier) (y : A.carrier) : Prop :=
  ∀ i : S.Idx, evalTerm A (extendEnv xs y) (S.lhs i) = evalTerm A (extendEnv xs y) (S.rhs i)

/-- Functionality (uniqueness of solutions) of an implicit specification on a class `V`. -/
def IsFunctionalOn {L : Signature} {k : ℕ} (V : Alg L → Prop) (S : ImplicitOpSpec L k) : Prop :=
  ∀ A : Alg L, V A → ∀ (xs : Fin k → A.carrier) (y₁ y₂ : A.carrier),
    SatisfiesSpec S A xs y₁ → SatisfiesSpec S A xs y₂ → y₁ = y₂

/-- The expanded variety in `ExpandSig L k` where the new operation satisfies `S`. -/
def ExpandedVariety {L : Signature} {k : ℕ} (V : Alg L → Prop) (S : ImplicitOpSpec L k)
    (A : Alg (ExpandSig L k)) : Prop :=
  V (reduct A) ∧ ∀ xs : Fin k → A.carrier, SatisfiesSpec S (reduct A) xs (A.eval none xs)

/-- The essential image (near-subvariety) inside `V`: base algebras admitting solutions to `S`. -/
def NearSubvariety {L : Signature} {k : ℕ} (V : Alg L → Prop) (S : ImplicitOpSpec L k)
    (A : Alg L) : Prop :=
  V A ∧ ∀ xs : Fin k → A.carrier, ∃ y : A.carrier, SatisfiesSpec S A xs y

/-! ### Example 1: Groups inside Monoids -/

/-- Operations of monoids. -/
inductive MonOp : Type
  | mul
  | one

/-- Signature of monoids. -/
def monoidSig : Signature where
  Op := MonOp
  arity
    | .mul => 2
    | .one => 0

/-- Helper constructors for binary and nullary terms. -/
def binTerm {L : Signature} {n : ℕ} (op : L.Op) (_ : L.arity op = 2)
    (t₁ t₂ : Term L n) : Term L n :=
  .app op (fun i => if i.val = 0 then t₁ else t₂)

def nullTerm {L : Signature} {n : ℕ} (op : L.Op) (h : L.arity op = 0) : Term L n :=
  .app op (fun i => Fin.elim0 (h ▸ i))

def unTerm {L : Signature} {n : ℕ} (op : L.Op) (_ : L.arity op = 1)
    (t : Term L n) : Term L n :=
  .app op (fun _ => t)

/-- Defining equations of monoids. -/
def monoidEqs : Fin 3 → Equation monoidSig
  | ⟨0, _⟩ => ⟨3,
      binTerm .mul rfl (binTerm .mul rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩),
      binTerm .mul rfl (.var ⟨0, by omega⟩) (binTerm .mul rfl (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))⟩
  | ⟨1, _⟩ => ⟨1,
      binTerm .mul rfl (nullTerm .one rfl) (.var ⟨0, by omega⟩),
      .var ⟨0, by omega⟩⟩
  | ⟨2, _⟩ => ⟨1,
      binTerm .mul rfl (.var ⟨0, by omega⟩) (nullTerm .one rfl),
      .var ⟨0, by omega⟩⟩

/-- Variety of monoids. -/
def monoidVariety : Alg monoidSig → Prop := Variety monoidSig (Fin 3) monoidEqs

/-- Implicit specification of two-sided inverse (`x * y = 1` and `y * x = 1`). -/
def groupSpec : ImplicitOpSpec monoidSig 1 where
  Idx := Fin 2
  lhs
    | ⟨0, _⟩ => binTerm .mul rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
    | ⟨1, _⟩ => binTerm .mul rfl (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)
  rhs
    | ⟨0, _⟩ => nullTerm .one rfl
    | ⟨1, _⟩ => nullTerm .one rfl

/-! ### Example 2: Commutative von Neumann regular rings inside Commutative Rings -/

/-- Operations of commutative rings with unit. -/
inductive RingOp : Type
  | add
  | zero
  | neg
  | mul
  | one

/-- Signature of commutative rings. -/
def commRingSig : Signature where
  Op := RingOp
  arity
    | .add => 2
    | .zero => 0
    | .neg => 1
    | .mul => 2
    | .one => 0

/-- Defining equations of commutative rings with unit. -/
def commRingEqs : Fin 8 → Equation commRingSig
  | ⟨0, _⟩ => ⟨3,
      binTerm .add rfl (binTerm .add rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩),
      binTerm .add rfl (.var ⟨0, by omega⟩) (binTerm .add rfl (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))⟩
  | ⟨1, _⟩ => ⟨2,
      binTerm .add rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
      binTerm .add rfl (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)⟩
  | ⟨2, _⟩ => ⟨1,
      binTerm .add rfl (nullTerm .zero rfl) (.var ⟨0, by omega⟩),
      .var ⟨0, by omega⟩⟩
  | ⟨3, _⟩ => ⟨1,
      binTerm .add rfl (unTerm .neg rfl (.var ⟨0, by omega⟩)) (.var ⟨0, by omega⟩),
      nullTerm .zero rfl⟩
  | ⟨4, _⟩ => ⟨3,
      binTerm .mul rfl (binTerm .mul rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩),
      binTerm .mul rfl (.var ⟨0, by omega⟩) (binTerm .mul rfl (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))⟩
  | ⟨5, _⟩ => ⟨2,
      binTerm .mul rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
      binTerm .mul rfl (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)⟩
  | ⟨6, _⟩ => ⟨1,
      binTerm .mul rfl (nullTerm .one rfl) (.var ⟨0, by omega⟩),
      .var ⟨0, by omega⟩⟩
  | ⟨7, _⟩ => ⟨3,
      binTerm .mul rfl (.var ⟨0, by omega⟩) (binTerm .add rfl (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)),
      binTerm .add rfl (binTerm .mul rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
                       (binTerm .mul rfl (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))⟩

/-- Variety of commutative rings with unit. -/
def commRingVariety : Alg commRingSig → Prop := Variety commRingSig (Fin 8) commRingEqs

/-- Implicit specification of the unique von Neumann pseudo-inverse (`x^2 y = x`, `y^2 x = y`). -/
def vnrSpec : ImplicitOpSpec commRingSig 1 where
  Idx := Fin 2
  lhs
    | ⟨0, _⟩ => binTerm .mul rfl (binTerm .mul rfl (.var ⟨0, by omega⟩) (.var ⟨0, by omega⟩)) (.var ⟨1, by omega⟩)
    | ⟨1, _⟩ => binTerm .mul rfl (binTerm .mul rfl (.var ⟨1, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨0, by omega⟩)
  rhs
    | ⟨0, _⟩ => .var ⟨0, by omega⟩
    | ⟨1, _⟩ => .var ⟨1, by omega⟩

/-! ### Example 3: Boolean algebras inside Bounded Distributive Lattices -/

/-- Operations of bounded distributive lattices. -/
inductive BdlOp : Type
  | meet
  | join
  | bot
  | top

/-- Signature of bounded distributive lattices. -/
def bdlSig : Signature where
  Op := BdlOp
  arity
    | .meet => 2
    | .join => 2
    | .bot => 0
    | .top => 0

/-- Defining equations of bounded distributive lattices. -/
def bdlEqs : Fin 11 → Equation bdlSig
  | ⟨0, _⟩ => ⟨3,
      binTerm .meet rfl (binTerm .meet rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩),
      binTerm .meet rfl (.var ⟨0, by omega⟩) (binTerm .meet rfl (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))⟩
  | ⟨1, _⟩ => ⟨2,
      binTerm .meet rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
      binTerm .meet rfl (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)⟩
  | ⟨2, _⟩ => ⟨1,
      binTerm .meet rfl (.var ⟨0, by omega⟩) (.var ⟨0, by omega⟩),
      .var ⟨0, by omega⟩⟩
  | ⟨3, _⟩ => ⟨3,
      binTerm .join rfl (binTerm .join rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (.var ⟨2, by omega⟩),
      binTerm .join rfl (.var ⟨0, by omega⟩) (binTerm .join rfl (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))⟩
  | ⟨4, _⟩ => ⟨2,
      binTerm .join rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
      binTerm .join rfl (.var ⟨1, by omega⟩) (.var ⟨0, by omega⟩)⟩
  | ⟨5, _⟩ => ⟨1,
      binTerm .join rfl (.var ⟨0, by omega⟩) (.var ⟨0, by omega⟩),
      .var ⟨0, by omega⟩⟩
  | ⟨6, _⟩ => ⟨2,
      binTerm .meet rfl (.var ⟨0, by omega⟩) (binTerm .join rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)),
      .var ⟨0, by omega⟩⟩
  | ⟨7, _⟩ => ⟨2,
      binTerm .join rfl (.var ⟨0, by omega⟩) (binTerm .meet rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)),
      .var ⟨0, by omega⟩⟩
  | ⟨8, _⟩ => ⟨3,
      binTerm .meet rfl (.var ⟨0, by omega⟩) (binTerm .join rfl (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)),
      binTerm .join rfl (binTerm .meet rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
                        (binTerm .meet rfl (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))⟩
  | ⟨9, _⟩ => ⟨1,
      binTerm .meet rfl (.var ⟨0, by omega⟩) (nullTerm .top rfl),
      .var ⟨0, by omega⟩⟩
  | ⟨10, _⟩ => ⟨1,
      binTerm .join rfl (.var ⟨0, by omega⟩) (nullTerm .bot rfl),
      .var ⟨0, by omega⟩⟩

/-- Variety of bounded distributive lattices. -/
def bdlVariety : Alg bdlSig → Prop := Variety bdlSig (Fin 11) bdlEqs

/-- Implicit specification of Boolean complement (`x ∧ y = ⊥` and `x ∨ y = ⊤`). -/
def boolSpec : ImplicitOpSpec bdlSig 1 where
  Idx := Fin 2
  lhs
    | ⟨0, _⟩ => binTerm .meet rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
    | ⟨1, _⟩ => binTerm .join rfl (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
  rhs
    | ⟨0, _⟩ => nullTerm .bot rfl
    | ⟨1, _⟩ => nullTerm .top rfl

/--
Main theorem for MO 397092 (Birkhoff's theorem with language expansion):
1. Every equational variety is HSP-closed.
2. For any equational variety V and functional implicit operation specification S,
   the forgetful functor from the expanded variety W_S to V is full (every base-signature
   homomorphism preserves the expanded operation) and unique on objects; the essential image
   NearSubvariety V S is closed under H and P; and NearSubvariety V S is HSP-closed
   if and only if it is closed under subalgebras (S).
3. Groups inside Monoids: functional implicit inverse, not closed under subalgebras.
4. Commutative von Neumann regular rings inside Commutative Rings: functional implicit
   pseudo-inverse, not closed under subalgebras.
5. Boolean algebras inside Bounded Distributive Lattices: functional implicit complement,
   not closed under subalgebras.
-/
theorem main :
    (∀ (L : Signature) (E : Type) (eqs : E → Equation L),
      IsHSPClosed (Variety L E eqs)) ∧
    (∀ (L : Signature) (E : Type) (eqs : E → Equation L) (k : ℕ) (S : ImplicitOpSpec L k),
      IsFunctionalOn (Variety L E eqs) S →
      (∀ (A B : Alg (ExpandSig L k)),
        ExpandedVariety (Variety L E eqs) S A →
        ExpandedVariety (Variety L E eqs) S B →
        ∀ (f : AlgHom (reduct A) (reduct B)) (xs : Fin k → A.carrier),
          f.toFun (A.eval none xs) = B.eval none (fun i => f.toFun (xs i))) ∧
      (∀ (A₁ A₂ : Alg (ExpandSig L k)),
        ExpandedVariety (Variety L E eqs) S A₁ →
        ExpandedVariety (Variety L E eqs) S A₂ →
        reduct A₁ = reduct A₂ →
        A₁ = A₂) ∧
      ClosedH (NearSubvariety (Variety L E eqs) S) ∧
      ClosedP (NearSubvariety (Variety L E eqs) S) ∧
      (IsHSPClosed (NearSubvariety (Variety L E eqs) S) ↔
        ClosedS (NearSubvariety (Variety L E eqs) S))) ∧
    (IsFunctionalOn monoidVariety groupSpec ∧
      ¬ ClosedS (NearSubvariety monoidVariety groupSpec)) ∧
    (IsFunctionalOn commRingVariety vnrSpec ∧
      ¬ ClosedS (NearSubvariety commRingVariety vnrSpec)) ∧
    (IsFunctionalOn bdlVariety boolSpec ∧
      ¬ ClosedS (NearSubvariety bdlVariety boolSpec)) := by
  sorry

end OMA.S_mo_397092
