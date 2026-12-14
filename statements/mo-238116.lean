import Mathlib.Logic.Basic

/-!
# MathOverflow 238116: Topological vs. Operator K-Theory for Commutative C*-Algebras

Bridging topological `K₀` (Grothendieck group of vector bundles / finitely generated projective
`C(X)`-modules via Serre–Swan) and operator `K₀` (Murray–von Neumann / unitary equivalence classes
of self-adjoint projections in `M_∞(A)`) requires three algebraic pillars:
1. **Kaplansky Projection Theorem**: Every idempotent `e` (`e² = e`) in a unital `∗`-ring whose
   positive element `z = 1 + (e - e*)(e* - e)` is invertible is equivalent (both algebraically and
   by similarity `v e v⁻¹ = p`, with identical right ideal `p R = e R`) to the self-adjoint
   projection `p = e e* z⁻¹`.
2. **Projective Modules ↔ Algebraic Equivalence ↔ Murray–von Neumann Equivalence**:
   For idempotents `e, f`, right `R`-module isomorphism `e R ≅ f R` holds if and only if
   `e ~_alg f` (`∃ x y, x y = e ∧ y x = f`). For self-adjoint projections `p, q`, Murray–von
   Neumann equivalence `p ~_MvN q` (`∃ v, v* v = p ∧ v v* = q`) implies `p ~_alg q`, and
   conversely `p ~_alg q` implies `p ~_MvN q` whenever `x x*` admits a self-adjoint commuting
   inverse square root `b` in `p R p` (automatic in any `C*`-algebra by functional calculus).
3. **Commutative Monoid Structure for `K₀`**: Murray–von Neumann equivalence on projections is an
   equivalence relation, and block-diagonal direct sum `p ⊕ q` in `M₂(R)` preserves `~_MvN` and is
   unitarily commutative (`U (p ⊕ q) U* = q ⊕ p`), yielding the commutative monoid `V(A)` whose
   Grothendieck group is `K₀(A)`.
4. **Explicit `M₂(K)` Non-Self-Adjoint Idempotent Witness**: Over any commutative ring `K` with
   `1/2` and `1 ≠ 0`, `e = [[1, 1], [0, 0]]` is a non-self-adjoint idempotent (`e* ≠ e`) whose
   Kaplansky element is `z = 2 I` and whose Kaplansky projection is `p = [[1, 0], [0, 0]]`,
   explicitly witnessing `e ~_alg p` and similarity `v e u = p`.
-/

namespace OMA.S_mo_238116

/-- Unital associative `∗`-ring `(R, 0, 1, +, -, *, star)`. -/
structure StarRingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  star : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  star_invol : ∀ a, star (star a) = a
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)

/-- Commutative unital ring `K`. -/
structure CommRingData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Idempotent predicate `e * e = e`. -/
def IsIdemp {R : Type} (S : StarRingData R) (e : R) : Prop :=
  S.mul e e = e

/-- Self-adjoint projection predicate `p* = p ∧ p * p = p`. -/
def IsProj {R : Type} (S : StarRingData R) (p : R) : Prop :=
  S.star p = p ∧ S.mul p p = p

/-- Unitary element predicate `u* * u = 1 ∧ u * u* = 1`. -/
def IsUnitary {R : Type} (S : StarRingData R) (u : R) : Prop :=
  S.mul (S.star u) u = S.one ∧ S.mul u (S.star u) = S.one

/-- Kaplansky positive element `z(e) = 1 + (e - e*)(e* - e)` for an idempotent `e`. -/
def kaplanskyZ {R : Type} (S : StarRingData R) (e : R) : R :=
  S.add S.one (S.mul (S.add e (S.neg (S.star e))) (S.add (S.star e) (S.neg e)))

/-- Algebraic equivalence of idempotents `e ~_alg f`: `∃ x y, x y = e ∧ y x = f`. -/
def AlgEquiv {R : Type} (S : StarRingData R) (e f : R) : Prop :=
  ∃ x y : R, S.mul x y = e ∧ S.mul y x = f

/-- Murray–von Neumann equivalence of projections `p ~_MvN q`: `∃ v, v* v = p ∧ v v* = q`. -/
def MvNEquiv {R : Type} (S : StarRingData R) (p q : R) : Prop :=
  ∃ v : R, S.mul (S.star v) v = p ∧ S.mul v (S.star v) = q

/-- Right `R`-module isomorphism between principal projective modules `e R ≅ f R`. -/
def RightModIso {R : Type} (S : StarRingData R) (e f : R) : Prop :=
  ∃ (φ ψ : R → R),
    (∀ r, S.mul f (φ r) = φ r) ∧
    (∀ r, S.mul e (ψ r) = ψ r) ∧
    (∀ r t, φ (S.mul r t) = S.mul (φ r) t) ∧
    (∀ r t, ψ (S.mul r t) = S.mul (ψ r) t) ∧
    (∀ r, S.mul e r = r → ψ (φ r) = r) ∧
    (∀ r, S.mul f r = r → φ (ψ r) = r)

/-- `2 × 2` matrices over a ring `R`. -/
structure Mat2 (R : Type) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

/-- Block diagonal direct sum `p ⊕ q = diag(p, q)` in `Mat2 R`. -/
def diag2 {R : Type} (S : StarRingData R) (p q : R) : Mat2 R :=
  ⟨p, S.zero, S.zero, q⟩

/-- Swap matrix `[[0, 1], [1, 0]]` in `Mat2 R`. -/
def swapMat2 {R : Type} (S : StarRingData R) : Mat2 R :=
  ⟨S.zero, S.one, S.one, S.zero⟩

/-- `2 × 2` matrix `∗`-ring over a `∗`-ring `S` (conjugate transpose involution). -/
def mat2StarRing {R : Type} (S : StarRingData R) : StarRingData (Mat2 R) where
  zero := ⟨S.zero, S.zero, S.zero, S.zero⟩
  one := ⟨S.one, S.zero, S.zero, S.one⟩
  add := fun X Y => ⟨S.add X.a11 Y.a11, S.add X.a12 Y.a12, S.add X.a21 Y.a21, S.add X.a22 Y.a22⟩
  neg := fun X => ⟨S.neg X.a11, S.neg X.a12, S.neg X.a21, S.neg X.a22⟩
  mul := fun X Y =>
    ⟨S.add (S.mul X.a11 Y.a11) (S.mul X.a12 Y.a21),
     S.add (S.mul X.a11 Y.a12) (S.mul X.a12 Y.a22),
     S.add (S.mul X.a21 Y.a11) (S.mul X.a22 Y.a21),
     S.add (S.mul X.a21 Y.a12) (S.mul X.a22 Y.a22)⟩
  star := fun X => ⟨S.star X.a11, S.star X.a21, S.star X.a12, S.star X.a22⟩
  add_assoc := fun X Y Z => by
    cases X; cases Y; cases Z
    simp [S.add_assoc]
  zero_add := fun X => by
    cases X; simp [S.zero_add]
  add_comm := fun X Y => by
    cases X; cases Y; simp [S.add_comm]
  add_neg := fun X => by
    cases X; simp [S.add_neg]
  mul_assoc := fun X Y Z => by
    have swap4 : ∀ a b c d, S.add (S.add a b) (S.add c d) = S.add (S.add a c) (S.add b d) :=
      fun a b c d => by
        rw [S.add_assoc, ← S.add_assoc b c d, S.add_comm b c, S.add_assoc c b d, ← S.add_assoc]
    cases X; cases Y; cases Z
    dsimp
    congr 1 <;>
      (rw [S.right_distrib, S.right_distrib, S.left_distrib, S.left_distrib,
           S.mul_assoc, S.mul_assoc, S.mul_assoc, S.mul_assoc]; exact swap4 _ _ _ _)
  one_mul := fun X => by
    have hzm : ∀ a, S.mul S.zero a = S.zero := fun a => by
      have h := S.right_distrib S.zero S.zero a
      rw [S.zero_add] at h
      have h1 := congrArg (S.add (S.neg (S.mul S.zero a))) h
      rw [S.add_comm (S.neg _) (S.mul S.zero a), S.add_neg,
          ← S.add_assoc, S.add_comm (S.neg _) (S.mul S.zero a), S.add_neg, S.zero_add] at h1
      exact h1.symm
    have haz : ∀ a, S.add a S.zero = a := fun a => by rw [S.add_comm, S.zero_add]
    cases X
    dsimp
    congr 1 <;> rw [S.one_mul, hzm]
    · exact haz _
    · exact haz _
    · exact S.zero_add _
    · exact S.zero_add _
  mul_one := fun X => by
    have hmz : ∀ a, S.mul a S.zero = S.zero := fun a => by
      have h := S.left_distrib a S.zero S.zero
      rw [S.zero_add] at h
      have h1 := congrArg (S.add (S.neg (S.mul a S.zero))) h
      rw [S.add_comm (S.neg _) (S.mul a S.zero), S.add_neg,
          ← S.add_assoc, S.add_comm (S.neg _) (S.mul a S.zero), S.add_neg, S.zero_add] at h1
      exact h1.symm
    have haz : ∀ a, S.add a S.zero = a := fun a => by rw [S.add_comm, S.zero_add]
    cases X
    dsimp
    congr 1 <;> rw [S.mul_one, hmz]
    · exact haz _
    · exact S.zero_add _
    · exact haz _
    · exact S.zero_add _
  left_distrib := fun X Y Z => by
    have swap4 : ∀ a b c d, S.add (S.add a b) (S.add c d) = S.add (S.add a c) (S.add b d) :=
      fun a b c d => by
        rw [S.add_assoc, ← S.add_assoc b c d, S.add_comm b c, S.add_assoc c b d, ← S.add_assoc]
    cases X; cases Y; cases Z
    dsimp
    congr 1 <;> (rw [S.left_distrib, S.left_distrib]; exact swap4 _ _ _ _)
  right_distrib := fun X Y Z => by
    have swap4 : ∀ a b c d, S.add (S.add a b) (S.add c d) = S.add (S.add a c) (S.add b d) :=
      fun a b c d => by
        rw [S.add_assoc, ← S.add_assoc b c d, S.add_comm b c, S.add_assoc c b d, ← S.add_assoc]
    cases X; cases Y; cases Z
    dsimp
    congr 1 <;> (rw [S.right_distrib, S.right_distrib]; exact swap4 _ _ _ _)
  star_invol := fun X => by
    cases X; simp [S.star_invol]
  star_add := fun X Y => by
    cases X; cases Y; simp [S.star_add]
  star_mul := fun X Y => by
    cases X; cases Y; simp [S.star_add, S.star_mul]

/-- View a commutative ring `K` as a `∗`-ring with trivial involution `a* = a`. -/
def commStarRing {K : Type} (R : CommRingData K) : StarRingData K where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  star := id
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_neg := R.add_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => by rw [R.mul_comm, R.one_mul]
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  star_invol := fun _ => rfl
  star_add := fun _ _ => rfl
  star_mul := fun a b => R.mul_comm a b

/-- Main theorem resolving MathOverflow 238116. -/
theorem main :
    -- Part 1: Kaplansky projection theorem (every idempotent is equivalent & similar to a projection)
    (∀ (R : Type) (S : StarRingData R) (e zinv : R),
      IsIdemp S e →
      S.mul (kaplanskyZ S e) zinv = S.one →
      S.mul zinv (kaplanskyZ S e) = S.one →
      let z := kaplanskyZ S e
      let p := S.mul (S.mul e (S.star e)) zinv
      let u := S.add (S.add S.one (S.neg e)) p
      let v := S.add (S.add S.one (S.neg p)) e
      S.star z = z ∧
      S.mul e z = S.mul z e ∧
      IsProj S p ∧
      S.mul e p = p ∧
      S.mul p e = e ∧
      AlgEquiv S e p ∧
      S.mul u v = S.one ∧
      S.mul v u = S.one ∧
      S.mul (S.mul v e) u = p) ∧
    -- Part 2: Projective module isomorphism ↔ algebraic equivalence ↔ Murray–von Neumann equivalence
    (∀ (R : Type) (S : StarRingData R),
      -- (2a) e R ≅ f R ↔ e ~_alg f for all idempotents e, f
      (∀ e f, IsIdemp S e → IsIdemp S f → (RightModIso S e f ↔ AlgEquiv S e f)) ∧
      -- (2b) p ~_MvN q → p ~_alg q for all projections p, q
      (∀ p q, IsProj S p → IsProj S q → MvNEquiv S p q → AlgEquiv S p q) ∧
      -- (2c) Algebraic equivalence + commuting self-adjoint inverse square root → MvN equivalence
      (∀ p q x y b,
        IsProj S p → IsProj S q →
        S.mul x y = p → S.mul y x = q →
        S.mul p x = x → S.mul x q = x →
        S.star b = b → S.mul p b = b → S.mul b p = b →
        S.mul b (S.mul x (S.star x)) = S.mul (S.mul x (S.star x)) b →
        S.mul (S.mul b b) (S.mul x (S.star x)) = p →
        MvNEquiv S p q)) ∧
    -- Part 3: MvN equivalence is an equivalence relation & block-diagonal sum is unitarily commutative
    (∀ (R : Type) (S : StarRingData R),
      (∀ p, IsProj S p → MvNEquiv S p p) ∧
      (∀ p q, MvNEquiv S p q → MvNEquiv S q p) ∧
      (∀ p q r, IsProj S p → IsProj S q → IsProj S r →
        MvNEquiv S p q → MvNEquiv S q r → MvNEquiv S p r) ∧
      (∀ p q, IsProj S p → IsProj S q → IsProj (mat2StarRing S) (diag2 S p q)) ∧
      (∀ p₁ p₂ q₁ q₂, MvNEquiv S p₁ q₁ → MvNEquiv S p₂ q₂ →
        MvNEquiv (mat2StarRing S) (diag2 S p₁ p₂) (diag2 S q₁ q₂)) ∧
      (IsUnitary (mat2StarRing S) (swapMat2 S) ∧
        ∀ p q, (mat2StarRing S).mul
          ((mat2StarRing S).mul (swapMat2 S) (diag2 S p q))
          ((mat2StarRing S).star (swapMat2 S)) = diag2 S q p ∧
        (IsProj S p → IsProj S q →
          MvNEquiv (mat2StarRing S) (diag2 S p q) (diag2 S q p)))) ∧
    -- Part 4: Explicit M₂(K) non-self-adjoint idempotent witness e = [[1, 1], [0, 0]]
    (∀ (K : Type) (R : CommRingData K) (half : K),
      R.mul half (R.add R.one R.one) = R.one →
      R.one ≠ R.zero →
      let M := mat2StarRing (commStarRing R)
      let e : Mat2 K := ⟨R.one, R.one, R.zero, R.zero⟩
      let p : Mat2 K := ⟨R.one, R.zero, R.zero, R.zero⟩
      let zinv : Mat2 K := ⟨half, R.zero, R.zero, half⟩
      IsIdemp M e ∧
      M.star e ≠ e ∧
      M.mul (kaplanskyZ M e) zinv = M.one ∧
      M.mul zinv (kaplanskyZ M e) = M.one ∧
      M.mul (M.mul e (M.star e)) zinv = p ∧
      IsProj M p ∧
      AlgEquiv M e p) := by
  sorry

end OMA.S_mo_238116
