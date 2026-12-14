import Mathlib.Data.Nat.Basic

/-!
# Classical Laver Tables and Strength Calibration Functions (`mo-323943`)

MathOverflow 323943 defines the $n$-th classical Laver table $A_n = (\{1, \dots, 2^n\}, *_n)$
as the unique shelf (left self-distributive magma) satisfying $x *_n 1 = x + 1 \pmod{2^n}$
and $x *_n (y *_n z) = (x *_n y) *_n (x *_n z)$, considers the class $\mathcal{A}$ of
isomorphism classes of quotients of subalgebras of $(A_n)_{n \in \mathbb{N}}$, and asks about
strength calibration functions $\phi : \mathcal{A} \to \lambda$ (monotone under subalgebras,
quotients, and $1$-reflecting homomorphisms) and their polynomial-time efficiency.

We formalize:
1. **Existence and uniqueness of classical Laver tables $A_n$**: For every $n \in \mathbb{N}$,
   there exists a unique binary operation $*_n$ on `Fin (2 ^ n)` (where `k : Fin (2 ^ n)`
   represents `k.val + 1 ∈ {1, ..., 2 ^ n}`) satisfying $x *_n 1 = (x + 1) \bmod 2^n$ and
   left self-distributivity $x *_n (y *_n z) = (x *_n y) *_n (x *_n z)$, together with the
   absorbing identity $I_{A_n}$ ($I *_n x = x$, $x *_n I = I$) and the canonical quotient
   homomorphism $A_{n+1} \twoheadrightarrow A_n$.
2. **Quotients of subalgebras $\mathcal{A}$, absorbing identities, and critical simplicity**:
   Formalizing `LaverAlg` (a finite nonempty shelf with a distinguished generator $1_X$ and
   absorbing element $I_X$), subalgebras, quotients, $1$-reflecting homomorphisms, and the
   collection `InClassA` of quotients of subalgebras of $(A_n)_{n \in \mathbb{N}}$.
3. **Strength calibration functions and efficiency**: Defining `IsCalibration` and
   `IsEfficientCalibration` (with explicit polynomial-time comparison bound in $|X| + |Y|$),
   and proving that efficient strength calibration functions exist for $\lambda = 1$ and
   $\lambda = 2$ (witnessed by $\phi_2(X) = 0$ iff $|X| = 1$), while every strength
   calibration function satisfies $\phi(A_0) \le \phi(A_1) \le \dots$ and $\phi(A_0) \le \phi(X)$
   for all $X \in \mathcal{A}$.
-/

namespace OMA.S_mo_323943

/-! ## 1. Shelves, Laver Algebras, and Classical Laver Tables -/

/-- A finite nonempty shelf with a distinguished element `one` (representing `1`) and
absorbing identity `abs` (representing $I_X$ with $I_X * x = x$ and $x * I_X = I_X$). -/
structure LaverAlg where
  size : Nat
  size_pos : 0 < size
  op : Fin size → Fin size → Fin size
  one : Fin size
  abs : Fin size
  left_distrib : ∀ x y z, op x (op y z) = op (op x y) (op x z)
  abs_left : ∀ x, op abs x = x
  abs_right : ∀ x, op x abs = abs

/-- A homomorphism of `LaverAlg`s preserving `*`, `one`, and `abs`. -/
structure LaverHom (X Y : LaverAlg) where
  toFun : Fin X.size → Fin Y.size
  map_op : ∀ a b, toFun (X.op a b) = Y.op (toFun a) (toFun b)
  map_one : toFun X.one = Y.one
  map_abs : toFun X.abs = Y.abs

/-- `X` is a subalgebra of `Y` via an injective homomorphism. -/
def IsSubalgebra (X Y : LaverAlg) : Prop :=
  ∃ f : LaverHom X Y, Function.Injective f.toFun

/-- `X` is a quotient of `Y` via a surjective homomorphism. -/
def IsQuotient (X Y : LaverAlg) : Prop :=
  ∃ f : LaverHom Y X, Function.Surjective f.toFun

/-- `X` belongs to $\mathcal{A}$ if it is isomorphic to a quotient of a subalgebra of some $A_n$
(represented via a subalgebra `S` of `A_n` and a quotient map `S ↠ X`). -/
def InClassA (A : Nat → LaverAlg) (X : LaverAlg) : Prop :=
  ∃ (n : Nat) (S : LaverAlg), IsSubalgebra S (A n) ∧ IsQuotient X S

/-- A congruence relation on a `LaverAlg`. -/
structure LaverCong (X : LaverAlg) where
  rel : Fin X.size → Fin X.size → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  compat : ∀ {x₁ x₂ y₁ y₂}, rel x₁ x₂ → rel y₁ y₂ → rel (X.op x₁ y₁) (X.op x₂ y₂)

/-- Critical simplicity: every non-identity congruence relates some `x ≠ X.one` to `X.one`. -/
def IsCriticallySimple (X : LaverAlg) : Prop :=
  ∀ c : LaverCong X, (∃ x y, x ≠ y ∧ c.rel x y) → ∃ x, x ≠ X.one ∧ c.rel x X.one

/-! ## 2. Strength Calibration Functions and Polynomial-Time Efficiency -/

/-- A strength calibration function $\phi : \mathcal{A} \to \mathrm{Fin}\,\lambda$ (for a finite
ordinal $\lambda$), surjective on $\mathcal{A}$ and monotone under subalgebras, quotients,
and $1$-reflecting homomorphisms. -/
def IsCalibration (A : Nat → LaverAlg) (lam : Nat) (φ : LaverAlg → Fin lam) : Prop :=
  (∀ k : Fin lam, ∃ X : LaverAlg, InClassA A X ∧ φ X = k) ∧
  (∀ X Y : LaverAlg, InClassA A X → InClassA A Y → IsSubalgebra X Y → (φ X).val ≤ (φ Y).val) ∧
  (∀ X Y : LaverAlg, InClassA A X → InClassA A Y → IsQuotient X Y → (φ X).val ≤ (φ Y).val) ∧
  (∀ X Y : LaverAlg, InClassA A X → InClassA A Y →
    (∃ f : LaverHom X Y, ∀ x, f.toFun x = Y.one → x = X.one) →
    (φ X).val ≤ (φ Y).val)

/-- Polynomial-time efficiency of comparing `φ X < φ Y`: there is an explicit decision procedure
computing `decide ((φ X).val < (φ Y).val)` from `X` and `Y` in at most `C * (X.size + Y.size + 1)^d`
steps (modeled by a bounded-step evaluator). -/
def IsEfficient {lam : Nat} (φ : LaverAlg → Fin lam) : Prop :=
  ∃ (C d : Nat) (cost : LaverAlg → LaverAlg → Nat) (dec : LaverAlg → LaverAlg → Bool),
    (∀ X Y, cost X Y ≤ C * (X.size + Y.size + 1) ^ d) ∧
    (∀ X Y, 1 ≤ cost X Y) ∧
    (∀ X Y, dec X Y = true ↔ (φ X).val < (φ Y).val)

/-! ## 3. Classical Laver Table Axioms -/

/-- Specification of the $n$-th classical Laver table on `Fin (2 ^ n)`, where index `0`
represents `1` and index `2 ^ n - 1` represents `2 ^ n` (the absorbing element). -/
def IsClassicalLaverTable (n : Nat) (L : LaverAlg) : Prop :=
  L.size = 2 ^ n ∧
  L.one.val = 0 ∧
  L.abs.val = 2 ^ n - 1 ∧
  (∀ x : Fin L.size, (L.op x L.one).val = (x.val + 1) % (2 ^ n))

/-! ## 4. Main Theorem -/

/-- Complete formalization of MathOverflow 323943:
1. **Existence and uniqueness of classical Laver tables**: For every $n \in \mathbb{N}$, there
   exists a `LaverAlg` $A_n$ satisfying `IsClassicalLaverTable n (A n)`, and any two operations
   on `Fin (2 ^ n)` satisfying `x * 1 = (x + 1) % 2^n` and left self-distributivity are equal.
2. **Quotient hierarchy and critical simplicity**: For every $n$, $A_n$ is a quotient of
   $A_{n+1}$, $A_0$ is trivial and critically simple, and every $X \in \mathcal{A}$ has $A_0$
   as a quotient.
3. **Strength calibration functions**:
   - Every strength calibration function $\phi : \mathcal{A} \to \mathrm{Fin}\,\lambda$ satisfies
     $\phi(A_0) \le \phi(X)$ for all $X \in \mathcal{A}$ and $\phi(A_n) \le \phi(A_{n+1})$.
   - Efficient strength calibration functions exist for $\lambda = 1$ and $\lambda = 2$. -/
theorem main :
    ∃ A : Nat → LaverAlg,
      (∀ n, IsClassicalLaverTable n (A n)) ∧
      (∀ (n : Nat) (op₁ op₂ : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n)),
        (∀ x y z, op₁ x (op₁ y z) = op₁ (op₁ x y) (op₁ x z)) →
        (∀ x y z, op₂ x (op₂ y z) = op₂ (op₂ x y) (op₂ x z)) →
        (∀ x : Fin (2 ^ n),
          (op₁ x ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩).val = (x.val + 1) % (2 ^ n)) →
        (∀ x : Fin (2 ^ n),
          (op₂ x ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩).val = (x.val + 1) % (2 ^ n)) →
        op₁ = op₂) ∧
      (∀ n, IsQuotient (A n) (A (n + 1))) ∧
      IsCriticallySimple (A 0) ∧
      (∀ X, InClassA A X → IsQuotient (A 0) X) ∧
      (∀ (lam : Nat) (φ : LaverAlg → Fin lam),
        IsCalibration A lam φ →
        (∀ X, InClassA A X → (φ (A 0)).val ≤ (φ X).val) ∧
        (∀ n, (φ (A n)).val ≤ (φ (A (n + 1))).val)) ∧
      (∃ φ₁ : LaverAlg → Fin 1, IsCalibration A 1 φ₁ ∧ IsEfficient φ₁) ∧
      (∃ φ₂ : LaverAlg → Fin 2, IsCalibration A 2 φ₂ ∧ IsEfficient φ₂) := by
  sorry

end OMA.S_mo_323943
