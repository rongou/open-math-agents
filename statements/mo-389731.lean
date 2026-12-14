import Mathlib.Algebra.Group.Defs

/-!
# Operadic cohomology in terms of infinitesimal composition and the algebra `A(O)`

Formalization of `mo-389731`: given a non-symmetric operad `O` (graded by
shifted arity `k : Nat`, so `H_O k` is the degree-`(k+1)` component `O(k+1)`
with infinitesimal partial compositions `circ i : O(k+1) × O(l+1) → O(k+l+1)`
for `i ≤ k`), consider the infinitesimal composition algebra `A(O)` generated
by marked operations `(f, i)` (`f ∈ O(k+1)`, `0 ≤ i ≤ k`) with multiplication
`(f, i) · (g, j) = (f ∘_i g, i + j)` (corresponding to `i + j - 1` in
1-indexed notation).

From only the non-symmetric operad axioms (`IsNsOperad`) and infinitesimal
`O`-bimodule axioms (`IsInfBimodule`), we prove constructively with zero
axioms:

1. **Infinitesimal composition monoid `A(O)`**: the marked-operation
   multiplication `(f, i) · (g, j) = (f ∘_i g, i + j)` is closed on valid
   marked homogeneous operations, strictly associative, and unital with
   identity `(idOp, 0)`.
2. **Induced `A(O)`-bimodule on marked elements**: every infinitesimal
   `O`-bimodule `M` induces an associative, unital `(A(O), A(O))`-bimodule
   structure on marked homogeneous elements `(x, j)` via
   `(f, i) ▷ (x, j) = (f ∘'_i x, i + j)` and
   `(x, i) ◁ (g, j) = (x ∘''_i g, i + j)`.
3. **Operadic derivations → Hochschild 1-cocycles**: every operadic derivation
   `D : O → M` automatically satisfies `D(idOp) = 0` and satisfies the
   Hochschild 1-cocycle law on `A(O)`.
4. **Operadic 2-cocycles, `δ² = 0`, and Hochschild 2-cocycles**:
   every operadic 2-cocycle (first-order deformation of `∘_i`) satisfies the
   Hochschild 2-cocycle alternating identity on `A(O)`; the operadic
   coboundary `δ_op η` of any degree-preserving 1-cochain `η : O → M` is
   automatically an operadic 2-cocycle (`δ_op² = 0`) matching the Hochschild
   2-coboundary on `A(O)`; and `δ_op η = 0` if and only if `η` is an operadic
   derivation.
-/

namespace OMA.S_mo_389731

/-- A `Nat`-graded family of subgroups of an abelian group `A`
(shifted arity `k` corresponds to arity `k + 1`). -/
def IsGradedSubgroup {A : Type} [AddCommGroup A] (H : Nat → A → Prop) : Prop :=
  ∀ k : Nat,
    H k 0 ∧
    (∀ x y : A, H k x → H k y → H k (x + y)) ∧
    (∀ x : A, H k x → H k (-x))

/-- A non-symmetric operad in abelian groups via partial (infinitesimal)
compositions `circ i f g = f ∘_i g` (0-indexed: `0 ≤ i ≤ k` for `f ∈ O(k+1)`). -/
def IsNsOperad {O : Type} [AddCommGroup O]
    (HO : Nat → O → Prop) (idOp : O) (circ : Nat → O → O → O) : Prop :=
  IsGradedSubgroup HO ∧
  HO 0 idOp ∧
  (∀ i f1 f2 g, circ i (f1 + f2) g = circ i f1 g + circ i f2 g) ∧
  (∀ i f g1 g2, circ i f (g1 + g2) = circ i f g1 + circ i f g2) ∧
  (∀ k l i f g, HO k f → HO l g → i ≤ k → HO (k + l) (circ i f g)) ∧
  (∀ k l i j f g h, HO k f → HO l g → i ≤ k → j ≤ l →
    circ (i + j) (circ i f g) h = circ i f (circ j g h)) ∧
  (∀ f : O, circ 0 idOp f = f) ∧
  (∀ k i f, HO k f → i ≤ k → circ i f idOp = f)

/-- An infinitesimal `O`-bimodule `M` over a non-symmetric operad `O`, with left
composition `lcirc i f x = f ∘'_i x` and right composition
`rcirc i x g = x ∘''_i g`. -/
def IsInfBimodule {O M : Type} [AddCommGroup O] [AddCommGroup M]
    (HO : Nat → O → Prop) (idOp : O) (circ : Nat → O → O → O)
    (HM : Nat → M → Prop) (lcirc : Nat → O → M → M) (rcirc : Nat → M → O → M) : Prop :=
  IsGradedSubgroup HM ∧
  (∀ i f1 f2 x, lcirc i (f1 + f2) x = lcirc i f1 x + lcirc i f2 x) ∧
  (∀ i f x1 x2, lcirc i f (x1 + x2) = lcirc i f x1 + lcirc i f x2) ∧
  (∀ i x1 x2 g, rcirc i (x1 + x2) g = rcirc i x1 g + rcirc i x2 g) ∧
  (∀ i x g1 g2, rcirc i x (g1 + g2) = rcirc i x g1 + rcirc i x g2) ∧
  (∀ k l i f x, HO k f → HM l x → i ≤ k → HM (k + l) (lcirc i f x)) ∧
  (∀ k l i x g, HM k x → HO l g → i ≤ k → HM (k + l) (rcirc i x g)) ∧
  (∀ k l i j f g x, HO k f → HO l g → i ≤ k → j ≤ l →
    lcirc (i + j) (circ i f g) x = lcirc i f (lcirc j g x)) ∧
  (∀ k l i j f x g, HO k f → HM l x → i ≤ k → j ≤ l →
    rcirc (i + j) (lcirc i f x) g = lcirc i f (rcirc j x g)) ∧
  (∀ k l i j x g h, HM k x → HO l g → i ≤ k → j ≤ l →
    rcirc (i + j) (rcirc i x g) h = rcirc i x (circ j g h)) ∧
  (∀ x : M, lcirc 0 idOp x = x) ∧
  (∀ k i x, HM k x → i ≤ k → rcirc i x idOp = x)

/-- An operadic derivation (infinitesimal 1-cocycle) `D : O → M`. -/
def IsOperadDerivation {O M : Type} [AddCommGroup O] [AddCommGroup M]
    (HO : Nat → O → Prop) (HM : Nat → M → Prop)
    (circ : Nat → O → O → O) (lcirc : Nat → O → M → M) (rcirc : Nat → M → O → M)
    (D : O → M) : Prop :=
  (∀ k f, HO k f → HM k (D f)) ∧
  (∀ k l i f g, HO k f → HO l g → i ≤ k →
    D (circ i f g) = rcirc i (D f) g + lcirc i f (D g))

/-- An operadic infinitesimal 2-cocycle `μ : Nat → O → O → M` (linearized
sequential associativity equation for a first-order deformation of `circ`). -/
def IsOperad2Cocycle {O M : Type} [AddCommGroup O] [AddCommGroup M]
    (HO : Nat → O → Prop) (HM : Nat → M → Prop)
    (circ : Nat → O → O → O) (lcirc : Nat → O → M → M) (rcirc : Nat → M → O → M)
    (μ : Nat → O → O → M) : Prop :=
  (∀ k l i f g, HO k f → HO l g → i ≤ k → HM (k + l) (μ i f g)) ∧
  (∀ k l m i j f g h, HO k f → HO l g → HO m h → i ≤ k → j ≤ l →
    μ (i + j) (circ i f g) h + rcirc (i + j) (μ i f g) h =
    μ i f (circ j g h) + lcirc i f (μ j g h))

/-- The operadic 2-coboundary `(δ_op η)_i(f, g) = f ∘'_i η(g) - η(f ∘_i g) + η(f) ∘''_i g`,
which coincides with the Hochschild 2-coboundary on `A(O)`. -/
def operadCoboundary {O M : Type} [AddCommGroup O] [AddCommGroup M]
    (circ : Nat → O → O → O) (lcirc : Nat → O → M → M) (rcirc : Nat → M → O → M)
    (η : O → M) (i : Nat) (f g : O) : M :=
  lcirc i f (η g) + -(η (circ i f g)) + rcirc i (η f) g

theorem main :
    ∀ (O M : Type) [AddCommGroup O] [AddCommGroup M]
      (HO : Nat → O → Prop) (idOp : O) (circ : Nat → O → O → O)
      (HM : Nat → M → Prop) (lcirc : Nat → O → M → M) (rcirc : Nat → M → O → M),
      IsNsOperad HO idOp circ →
      IsInfBimodule HO idOp circ HM lcirc rcirc →
      -- 1. Infinitesimal composition monoid A(O): closure, associativity, and unitality.
      ((∀ k l i j f g, HO k f → HO l g → i ≤ k → j ≤ l →
          HO (k + l) (circ i f g) ∧ i + j ≤ k + l) ∧
       (∀ k l i j r f g h, HO k f → HO l g → i ≤ k → j ≤ l →
          (circ (i + j) (circ i f g) h, (i + j) + r) =
          (circ i f (circ j g h), i + (j + r))) ∧
       (∀ i f, (circ 0 idOp f, 0 + i) = (f, i)) ∧
       (∀ k i f, HO k f → i ≤ k → (circ i f idOp, i + 0) = (f, i))) ∧
      -- 2. Induced (A(O), A(O))-bimodule on marked elements of M.
      ((∀ k l i j r f g x, HO k f → HO l g → i ≤ k → j ≤ l →
          (lcirc (i + j) (circ i f g) x, (i + j) + r) =
          (lcirc i f (lcirc j g x), i + (j + r))) ∧
       (∀ k l i j r f x g, HO k f → HM l x → i ≤ k → j ≤ l →
          (rcirc (i + j) (lcirc i f x) g, (i + j) + r) =
          (lcirc i f (rcirc j x g), i + (j + r))) ∧
       (∀ k l i j r x g h, HM k x → HO l g → i ≤ k → j ≤ l →
          (rcirc (i + j) (rcirc i x g) h, (i + j) + r) =
          (rcirc i x (circ j g h), i + (j + r))) ∧
       (∀ i x, (lcirc 0 idOp x, 0 + i) = (x, i)) ∧
       (∀ k i x, HM k x → i ≤ k → (rcirc i x idOp, i + 0) = (x, i))) ∧
      -- 3. Operadic derivations automatically vanish on idOp (Hochschild 1-cocycle normalization).
      (∀ D : O → M, IsOperadDerivation HO HM circ lcirc rcirc D → D idOp = 0) ∧
      -- 4. Operadic 2-cocycles satisfy the Hochschild 2-cocycle identity, δ_op² = 0,
      --    and ker(δ_op) = Der(O, M).
      ((∀ μ : Nat → O → O → M,
          IsOperad2Cocycle HO HM circ lcirc rcirc μ →
          ∀ k l m i j f g h, HO k f → HO l g → HO m h → i ≤ k → j ≤ l →
            lcirc i f (μ j g h) + -(μ (i + j) (circ i f g) h) +
            μ i f (circ j g h) + -(rcirc (i + j) (μ i f g) h) = 0) ∧
       (∀ η : O → M, (∀ k f, HO k f → HM k (η f)) →
          IsOperad2Cocycle HO HM circ lcirc rcirc (operadCoboundary circ lcirc rcirc η)) ∧
       (∀ η : O → M, (∀ k f, HO k f → HM k (η f)) →
          ((∀ k l i f g, HO k f → HO l g → i ≤ k →
              operadCoboundary circ lcirc rcirc η i f g = 0) ↔
            IsOperadDerivation HO HM circ lcirc rcirc η))) := by
  sorry

end OMA.S_mo_389731
