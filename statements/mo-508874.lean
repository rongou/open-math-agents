import Mathlib.Logic.Basic

namespace OMA.S_mo_508874

/-!
# Numerical Equivalence on a Smooth Proper DM Stack and Its Coarse Moduli Space (MO 508874)

Let `π : X_stack → X_coarse` be the coarse moduli space of a smooth proper `n`-dimensional
Deligne–Mumford stack over a field `K` (e.g., `K = Q` for rational Chow groups `A_*(-)_Q`).
By Vistoli (1989), pushforward `π_* : A_k(X_stack) ≃ A_k(X_coarse)` is an isomorphism and
the smooth stack carries a bilinear intersection pairing
`⟨α, β⟩ = deg_stack(α · β) : A_k(X_stack) × A_{n - k}(X_stack) → K`.

There are two natural notions of numerical equivalence:
1. **Stack intersection numerical equivalence** on `A_k(X_stack)`:
   `α` is stack-numerically trivial iff `⟨α, β⟩ = 0` for all `β ∈ A_{n - k}(X_stack)`,
   yielding `N_int(k) = A_k(X_stack) / I_int(k)`.
2. **Fulton Ch. 19 operational / Chern-class numerical equivalence** on `A_k(X_coarse)`:
   `x` is coarse-numerically trivial iff `deg_coarse(c ∩ x) = 0` for all operational classes
   `c ∈ A^k(X_coarse)` (polynomials in Chern classes of vector bundles on `X_coarse`),
   yielding `N_op(k) = A_k(X_coarse) / I_op(k)`.

This formalization establishes:
1. **Universal Non-Degeneracy of `N_int` & Canonical Surjection `N_int(k) ↠ N_op(k)`**:
   Via the projection formula `deg_coarse(c ∩ π_* α) = d · deg_stack(α · π^* c)` (with
   nonzero generic-stabilizer degree factor `d ∈ K^×`), stack-numerical triviality ALWAYS
   implies coarse-numerical triviality. The intersection pairing always descends to a
   left- and right-nondegenerate pairing `N_int(k) × N_int(n - k) → K`, and `π_*` induces
   a canonical surjection `q_k : N_int(k) ↠ N_op(k)`.
2. **Exact Equivalence Criterion for Questions 1 & 2**:
   The following are equivalent:
   (a) The two notions of numerical equivalence coincide under `π_*` (`q_k` is a bijection).
   (b) The intersection pairing descends to a well-defined left-nondegenerate pairing on
       `N_op(k) × N_int(n - k) → K`.
   (c) Operational pullbacks `π^* A^k(X_coarse)` separate `N_int(k)` (which holds in
       particular whenever `π^* : A^k(X_coarse) → A_{n - k}(X_stack)` is surjective,
       as for projective coarse moduli spaces with quotient singularities).
3. **Concrete Separation Witnesses (Projective Coincidence vs. Insufficient-Chern-Class Failure)**:
   - On a concrete 2-dimensional DM-stack Chow datum over `F_3` with stabilizer factor `d = 2`
     and surjective operational pullback, `q_1 : N_int(1) ≃ N_op(1)` is a bijection and the
     induced pairing on `N_op(1) × N_op(1) → F_3` is strictly non-degenerate.
   - On a concrete 2-dimensional DM-stack Chow datum over `F_3` where operational classes on
     `X_coarse` span only a proper subspace of `A_1(X_stack)`, `q_1 : N_int(1) ↠ N_op(1)` is
     strictly NOT injective and the intersection pairing does NOT descend to `N_op(1) × N_int(1)`.
-/

/-! ### Core Concrete Algebraic Structures -/

/-- A concrete commutative ring (instantiated as a coefficient field such as `Q` or `F_3`). -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A concrete `K`-module (modeling rational Chow groups `A_k(-)_Q`). -/
structure KMod (K : CRing) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : K.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul K.one x = x
  mul_smul : ∀ r s x, smul (K.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (K.add r s) x = add (smul r x) (smul s x)

/-- A `K`-linear homomorphism `M → N`. -/
structure KModHom {K : CRing} (M N : KMod K) where
  fn : M.carrier → N.carrier
  map_add : ∀ x y, fn (M.add x y) = N.add (fn x) (fn y)
  map_smul : ∀ r x, fn (M.smul r x) = N.smul r (fn x)

/-- A `K`-module isomorphism `M ≅ N`. -/
structure KModIso {K : CRing} (M N : KMod K) where
  toHom : KModHom M N
  invHom : KModHom N M
  left_inv : ∀ x, invHom.fn (toHom.fn x) = x
  right_inv : ∀ y, toHom.fn (invHom.fn y) = y

/-! ### Chow & Operational Intersection Data for `π : X_stack → X_coarse` -/

/-- Concrete Chow-theoretic intersection data for a smooth proper `n`-dimensional DM stack
`X_stack` and its coarse moduli space `π : X_stack → X_coarse` in complementary degrees
`(k, n - k)` over a coefficient ring `K`:
- `A_stack_k`, `A_stack_c`: stack Chow groups `A_k(X_stack)`, `A_{n - k}(X_stack)`.
- `A_coarse_k`: coarse Chow group `A_k(X_coarse)`, with Vistoli isomorphism `piPush : A_stack_k ≅ A_coarse_k`.
- `Op_coarse_k`: operational Chern-class group `A^k(X_coarse)` with pullback `piPull : Op_coarse_k → A_stack_c`
  (modeling `c ↦ π^* c ∩ [X_stack]`) and coarse degree pairing `opDeg : Op_coarse_k → A_coarse_k → K`
  (modeling `(c, x) ↦ deg_coarse(c ∩ x)`).
- `interDeg : A_stack_k → A_stack_c → K`: bilinear stack intersection pairing `deg_stack(α · β)`.
- `degFactor`, `degFactorInv`: invertible generic-stabilizer degree factor `d ∈ K^×` relating
  `opDeg c (piPush α) = d · interDeg α (piPull c)` (the projection formula). -/
structure DMCoarseChowData (K : CRing) where
  A_stack_k : KMod K
  A_stack_c : KMod K
  A_coarse_k : KMod K
  Op_coarse_k : KMod K
  piPush : KModIso A_stack_k A_coarse_k
  piPull : KModHom Op_coarse_k A_stack_c
  interDeg : A_stack_k.carrier → A_stack_c.carrier → K.carrier
  interDeg_add_left : ∀ α1 α2 β,
    interDeg (A_stack_k.add α1 α2) β = K.add (interDeg α1 β) (interDeg α2 β)
  interDeg_add_right : ∀ α β1 β2,
    interDeg α (A_stack_c.add β1 β2) = K.add (interDeg α β1) (interDeg α β2)
  interDeg_smul_left : ∀ r α β,
    interDeg (A_stack_k.smul r α) β = K.mul r (interDeg α β)
  interDeg_smul_right : ∀ r α β,
    interDeg α (A_stack_c.smul r β) = K.mul r (interDeg α β)
  opDeg : Op_coarse_k.carrier → A_coarse_k.carrier → K.carrier
  opDeg_add_right : ∀ c x1 x2,
    opDeg c (A_coarse_k.add x1 x2) = K.add (opDeg c x1) (opDeg c x2)
  degFactor : K.carrier
  degFactorInv : K.carrier
  degFactor_inv : K.mul degFactorInv degFactor = K.one
  proj_formula : ∀ (c : Op_coarse_k.carrier) (α : A_stack_k.carrier),
    opDeg c (piPush.toHom.fn α) = K.mul degFactor (interDeg α (piPull.fn c))

/-! ### Stack-Intersection vs. Fulton Operational Numerical Equivalence Quotients -/

/-- Stack intersection numerical triviality on `A_k(X_stack)`: `∀ β, ⟨α, β⟩ = 0`. -/
def IsStackNumTriv {K : CRing} (D : DMCoarseChowData K) (α : D.A_stack_k.carrier) : Prop :=
  ∀ β : D.A_stack_c.carrier, D.interDeg α β = K.zero

/-- Complementary stack intersection numerical triviality on `A_{n - k}(X_stack)`: `∀ α, ⟨α, β⟩ = 0`. -/
def IsCompNumTriv {K : CRing} (D : DMCoarseChowData K) (β : D.A_stack_c.carrier) : Prop :=
  ∀ α : D.A_stack_k.carrier, D.interDeg α β = K.zero

/-- Fulton Ch. 19 operational numerical triviality on `A_k(X_coarse)`: `∀ c, deg_coarse(c ∩ x) = 0`. -/
def IsCoarseNumTriv {K : CRing} (D : DMCoarseChowData K) (x : D.A_coarse_k.carrier) : Prop :=
  ∀ c : D.Op_coarse_k.carrier, D.opDeg c x = K.zero

/-- Stack numerical equivalence relation on `A_k(X_stack)`. -/
def StackNumRel {K : CRing} (D : DMCoarseChowData K) (α1 α2 : D.A_stack_k.carrier) : Prop :=
  IsStackNumTriv D (D.A_stack_k.add α1 (D.A_stack_k.neg α2))

/-- Complementary stack numerical equivalence relation on `A_{n - k}(X_stack)`. -/
def CompNumRel {K : CRing} (D : DMCoarseChowData K) (β1 β2 : D.A_stack_c.carrier) : Prop :=
  IsCompNumTriv D (D.A_stack_c.add β1 (D.A_stack_c.neg β2))

/-- Fulton operational numerical equivalence relation on `A_k(X_coarse)`. -/
def CoarseNumRel {K : CRing} (D : DMCoarseChowData K) (x1 x2 : D.A_coarse_k.carrier) : Prop :=
  IsCoarseNumTriv D (D.A_coarse_k.add x1 (D.A_coarse_k.neg x2))

/-- Stack numerical Chow group `N_int(k) = A_k(X_stack) / ~_int`. -/
def NInt {K : CRing} (D : DMCoarseChowData K) : Type := Quot (StackNumRel D)

/-- Complementary stack numerical Chow group `N_int(n - k) = A_{n - k}(X_stack) / ~_int`. -/
def NIntComp {K : CRing} (D : DMCoarseChowData K) : Type := Quot (CompNumRel D)

/-- Fulton operational numerical Chow group `N_op(k) = A_k(X_coarse) / ~_op`. -/
def NOp {K : CRing} (D : DMCoarseChowData K) : Type := Quot (CoarseNumRel D)

/-- Concrete finite field `F_3` (where stabilizer factor `d = 2` is invertible since `2 * 2 = 1`). -/
def f3Ring : CRing where
  carrier := Fin 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide

/-- Main theorem answering MO 508874:
1. For any smooth proper DM-stack / coarse-moduli Chow datum `D`:
   - Stack-numerical triviality implies coarse-numerical triviality under `π_*`, inducing a
     canonical surjection `q : NInt D ↠ NOp D` with `q [α] = [π_* α]`.
   - The stack intersection pairing descends to a left- and right-nondegenerate pairing
     `pairInt : NInt D → NIntComp D → K` with `pairInt [α] [β] = interDeg α β`.
2. **Exact Equivalence Criterion** for Questions 1 & 2: the following are equivalent:
   - (a) `q : NInt D → NOp D` is injective (hence a bijection: the two notions of numerical
     equivalence coincide under `π_*`).
   - (b) The intersection pairing descends to a well-defined pairing
     `pairOp : NOp D → NIntComp D → K` satisfying `pairOp [π_* α] [β] = interDeg α β`
     (which is then automatically left- and right-nondegenerate).
   - (c) Operational pullbacks separate `NInt D`:
     `∀ α, (∀ c, interDeg α (piPull c) = 0) → ∀ β, interDeg α β = 0`.
   Moreover, whenever `piPull : Op_coarse_k → A_stack_c` is surjective (the projective /
   quotient-singularity case), (a)–(c) automatically hold.
3. **Concrete Separation Witnesses over `F_3` (with stabilizer factor `d = 2`)**:
   - (a) There exists a concrete `DMCoarseChowData f3Ring` with surjective `piPull` where
     `NInt D ≃ NOp D` is a bijection and the descended pairing `NOp D × NIntComp D → F_3`
     is non-degenerate and non-trivial.
   - (b) There exists a concrete `DMCoarseChowData f3Ring` where operational classes miss a
     cycle class: `q : NInt D ↠ NOp D` is NOT injective (two distinct classes in `NInt D`
     collapse in `NOp D`), and NO well-defined pairing `pairOp : NOp D → NIntComp D → F_3`
     satisfies `pairOp [π_* α] [β] = interDeg α β`. -/
theorem main :
    -- Part 1: Universal non-degenerate pairing on NInt × NIntComp & canonical surjection q : NInt ↠ NOp
    (∀ {K : CRing} (D : DMCoarseChowData K),
       (∀ α, IsStackNumTriv D α → IsCoarseNumTriv D (D.piPush.toHom.fn α)) ∧
       (∃ q : NInt D → NOp D,
          (∀ α, q (Quot.mk (StackNumRel D) α) = Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α)) ∧
          (∀ y : NOp D, ∃ x : NInt D, q x = y)) ∧
       (∃ pairInt : NInt D → NIntComp D → K.carrier,
          (∀ α β, pairInt (Quot.mk (StackNumRel D) α) (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
          (∀ x1 x2 : NInt D, (∀ y : NIntComp D, pairInt x1 y = pairInt x2 y) → x1 = x2) ∧
          (∀ y1 y2 : NIntComp D, (∀ x : NInt D, pairInt x y1 = pairInt x y2) → y1 = y2))) ∧
    -- Part 2: Exact equivalence criterion between Questions 1 & 2, plus surjectivity sufficiency
    (∀ {K : CRing} (D : DMCoarseChowData K),
       ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
        (∃ pairOp : NOp D → NIntComp D → K.carrier,
           ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                         (Quot.mk (CompNumRel D) β) = D.interDeg α β)) ∧
       ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
        (∀ α, (∀ c, D.interDeg α (D.piPull.fn c) = K.zero) → IsStackNumTriv D α)) ∧
       ((∀ β : D.A_stack_c.carrier, ∃ c : D.Op_coarse_k.carrier, D.piPull.fn c = β) →
        ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α)) ∧
    -- Part 3a: Concrete coincidence witness over F_3 (d = 2, surjective piPull)
    (∃ D : DMCoarseChowData f3Ring,
       (∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) ↔ IsStackNumTriv D α) ∧
       (∃ pairOp : NOp D → NIntComp D → f3Ring.carrier,
          (∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                         (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
          (∀ x1 x2 : NOp D, (∀ y : NIntComp D, pairOp x1 y = pairOp x2 y) → x1 = x2) ∧
          (∃ x y, pairOp x y ≠ f3Ring.zero))) ∧
    -- Part 3b: Concrete strict-failure witness over F_3 (insufficient operational classes)
    (∃ D : DMCoarseChowData f3Ring,
       (∃ α : D.A_stack_k.carrier,
          IsCoarseNumTriv D (D.piPush.toHom.fn α) ∧ ¬ IsStackNumTriv D α) ∧
       (¬ ∃ pairOp : NOp D → NIntComp D → f3Ring.carrier,
          ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                        (Quot.mk (CompNumRel D) β) = D.interDeg α β)) := by
  sorry

end OMA.S_mo_508874
