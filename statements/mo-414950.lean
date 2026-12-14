import Mathlib.Logic.Equiv.Defs

/-!
# Universal Property of dg-Algebras (MathOverflow 414950)

We formalize the categorical and derived-algebraic characterization of the inclusion
$\operatorname{Alg}_k \hookrightarrow \operatorname{dgAlg}_k^{\le 0}$ over a field $k$:

1. **Fully faithful inclusion & $H^0$-reflection**: The inclusion $\iota : \operatorname{Alg}_k \hookrightarrow
   \operatorname{dgAlg}_k^{\le 0}$ (concentrated in cohomological degree $0$) is fully faithful,
   admits a left adjoint $H^0 : \operatorname{dgAlg}_k^{\le 0} \to \operatorname{Alg}_k$ with
   $H^0(\iota(A)) \cong A$, and preserves binary products and equalizers.
2. **Obstructions to the naive Yoneda / limit / chain-enrichment attempts**:
   - Limits of ordinary $k$-algebras remain concentrated in degree $0$, whereas there exists
     $R \in \operatorname{dgAlg}_k^{\le 0}$ with $H^{-1}(R) \neq 0$ not quasi-isomorphic to any $\iota(A)$.
   - Unrestricted Yoneda cocompletion in $\operatorname{Fun}(\operatorname{Alg}_k^{\mathrm{op}}, \mathrm{Set})$
     overshoots: $y(k) \sqcup y(k)$ is not representable by any $k$-algebra.
   - Hom-sets of unital $k$-algebras cannot be enriched in $\operatorname{Vect}_k$ or $\operatorname{Ch}_k$
     via pointwise addition: for any nonzero $B$, neither the zero map nor the pointwise sum of two
     unital $k$-algebra homomorphisms $A \to B$ is a unital $k$-algebra homomorphism.
3. **True 1-categorical universal property (Lawvere / finite-product-preserving presheaves)**:
   $\operatorname{Alg}_k$ is equivalent to the category of finite-product-preserving presheaves on
   the category $\operatorname{FreeAlg}_k$ of finitely generated free associative $k$-algebras.
4. **Derived / simplicial universal property & Moore chain comparison**:
   Replacing $\mathrm{Set}$ by simplicial sets $\mathrm{sSet}$ yields an equivalence of categories
   $\operatorname{sAlg}_k \simeq \operatorname{Fun}^{\times}(\operatorname{FreeAlg}_k^{\mathrm{op}}, \mathrm{sSet})$
   compatible with the fully faithful constant inclusion $\operatorname{Alg}_k \hookrightarrow \operatorname{sAlg}_k$
   and its $\pi_0$-reflection, together with the alternating Moore chain functor
   $C_* : \operatorname{sAlg}_k \to \operatorname{Ch}_k^{\le 0}$ whose $H^0$ recovers $\pi_0$ and
   which sends constant simplicial algebras to complexes quasi-isomorphic to $\iota(A)$.
-/

namespace OMA.S_mo_414950

/-- A field `k`. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  exists_mul_inv : ∀ a, a ≠ zero → ∃ b, mul a b = one

/-- An associative unital `k`-algebra. -/
structure KAlg (k : FieldData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_one : ∀ a, smul k.one a = a
  smul_mul : ∀ c d a, smul (k.mul c d) a = smul c (smul d a)
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (k.add c d) a = add (smul c a) (smul d a)
  mul_smul_left : ∀ c a b, mul (smul c a) b = smul c (mul a b)
  mul_smul_right : ∀ c a b, mul a (smul c b) = smul c (mul a b)

/-- A unital `k`-algebra homomorphism. -/
structure KAlgHom {k : FieldData} (A B : KAlg k) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (A.smul c x) = B.smul c (toFun x)

/-- Composition of `k`-algebra homomorphisms. -/
def KAlgHom.comp {k : FieldData} {A B C : KAlg k}
    (g : KAlgHom B C) (f : KAlgHom A B) : KAlgHom A C where
  toFun a := g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]
  map_smul c x := by rw [f.map_smul, g.map_smul]

/-- Identity `k`-algebra homomorphism. -/
def KAlgHom.id {k : FieldData} (A : KAlg k) : KAlgHom A A where
  toFun a := a
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_smul _ _ := rfl

/-- An isomorphism of `k`-algebras. -/
structure KAlgIso {k : FieldData} (A B : KAlg k) where
  toHom : KAlgHom A B
  invHom : KAlgHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- The base field `k` viewed as a `k`-algebra. -/
def baseKAlg (k : FieldData) : KAlg k where
  Carrier := k.Carrier
  zero := k.zero
  one := k.one
  add := k.add
  neg := k.neg
  mul := k.mul
  smul := k.mul
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_left_neg := k.add_left_neg
  add_comm := k.add_comm
  mul_assoc := k.mul_assoc
  one_mul := k.one_mul
  mul_one a := by rw [k.mul_comm, k.one_mul]
  left_distrib := k.left_distrib
  right_distrib a b c := by rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]
  smul_one := k.one_mul
  smul_mul := k.mul_assoc
  smul_add := k.left_distrib
  add_smul c d a := by rw [k.mul_comm, k.left_distrib, k.mul_comm a c, k.mul_comm a d]
  mul_smul_left := k.mul_assoc
  mul_smul_right c a b := by rw [← k.mul_assoc, k.mul_comm a c, k.mul_assoc]

/-- A cochain complex of `k`-vector spaces concentrated in cohomological degrees `≤ 0`,
indexed by `n : Nat` representing cohomological degree `-n`. -/
structure ChLe0 (k : FieldData) where
  Carrier : Nat → Type
  zero : ∀ n, Carrier n
  add : ∀ n, Carrier n → Carrier n → Carrier n
  neg : ∀ n, Carrier n → Carrier n
  smul : ∀ n, k.Carrier → Carrier n → Carrier n
  add_assoc : ∀ n a b c, add n (add n a b) c = add n a (add n b c)
  zero_add : ∀ n a, add n (zero n) a = a
  add_left_neg : ∀ n a, add n (neg n a) a = zero n
  add_comm : ∀ n a b, add n a b = add n b a
  smul_one : ∀ n a, smul n k.one a = a
  smul_mul : ∀ n c d a, smul n (k.mul c d) a = smul n c (smul n d a)
  smul_add : ∀ n c a b, smul n c (add n a b) = add n (smul n c a) (smul n c b)
  add_smul : ∀ n c d a, smul n (k.add c d) a = add n (smul n c a) (smul n d a)
  d : ∀ n, Carrier (n + 1) → Carrier n
  d_zero : ∀ n, d n (zero (n + 1)) = zero n
  d_add : ∀ n x y, d n (add (n + 1) x y) = add n (d n x) (d n y)
  d_smul : ∀ n c x, d n (smul (n + 1) c x) = smul n c (d n x)
  d_comp : ∀ n x, d n (d (n + 1) x) = zero n

/-- Sign factor `(-1)^p · x` in a cochain complex. -/
def ChLe0.signPow {k : FieldData} (C : ChLe0 k) (p : Nat) {n : Nat} (x : C.Carrier n) : C.Carrier n :=
  if p % 2 = 0 then x else C.neg n x

/-- Morphism of cochain complexes in degrees `≤ 0`. -/
structure ChLe0Hom {k : FieldData} (C D : ChLe0 k) where
  map : ∀ n, C.Carrier n → D.Carrier n
  map_zero : ∀ n, map n (C.zero n) = D.zero n
  map_add : ∀ n x y, map n (C.add n x y) = D.add n (map n x) (map n y)
  map_smul : ∀ n c x, map n (C.smul n c x) = D.smul n c (map n x)
  map_d : ∀ n x, map n (C.d n x) = D.d n (map (n + 1) x)

/-- Cocycle predicate in cohomological degree `-(n + 1)`. -/
def IsCocycle {k : FieldData} (C : ChLe0 k) (n : Nat) (x : C.Carrier (n + 1)) : Prop :=
  C.d n x = C.zero n

/-- Coboundary predicate in cohomological degree `-n`. -/
def IsCoboundary {k : FieldData} (C : ChLe0 k) (n : Nat) (x : C.Carrier n) : Prop :=
  ∃ y : C.Carrier (n + 1), C.d n y = x

/-- Nonvanishing cohomology `H^{-(n+1)}(C) ≠ 0`. -/
def HasNonzeroNegCohom {k : FieldData} (C : ChLe0 k) (n : Nat) : Prop :=
  ∃ x : C.Carrier (n + 1), IsCocycle C n x ∧ ¬ IsCoboundary C (n + 1) x

/-- A morphism `f : C → D` is a quasi-isomorphism if it induces bijections on `H^0`
and on `H^{-(n+1)}` for all `n : Nat`. -/
def IsQuasiIso {k : FieldData} {C D : ChLe0 k} (f : ChLe0Hom C D) : Prop :=
  (∀ y : D.Carrier 0, ∃ x : C.Carrier 0,
    IsCoboundary D 0 (D.add 0 (f.map 0 x) (D.neg 0 y))) ∧
  (∀ x : C.Carrier 0, IsCoboundary D 0 (f.map 0 x) → IsCoboundary C 0 x) ∧
  (∀ n (y : D.Carrier (n + 1)), IsCocycle D n y →
    ∃ x : C.Carrier (n + 1), IsCocycle C n x ∧
      IsCoboundary D (n + 1) (D.add (n + 1) (f.map (n + 1) x) (D.neg (n + 1) y))) ∧
  (∀ n (x : C.Carrier (n + 1)), IsCocycle C n x →
    IsCoboundary D (n + 1) (f.map (n + 1) x) → IsCoboundary C (n + 1) x)

/-- A differential graded `k`-algebra concentrated in cohomological degrees `≤ 0`. -/
structure DGAlgLe0 (k : FieldData) extends ChLe0 k where
  one : Carrier 0
  mul : ∀ p q, Carrier p → Carrier q → Carrier (p + q)
  mul_assoc : ∀ p q r (a : Carrier p) (b : Carrier q) (c : Carrier r),
    cast (congrArg Carrier (Nat.add_assoc p q r)) (mul (p + q) r (mul p q a b) c) =
      mul p (q + r) a (mul q r b c)
  one_mul : ∀ p (a : Carrier p),
    cast (congrArg Carrier (Nat.zero_add p)) (mul 0 p one a) = a
  mul_one : ∀ p (a : Carrier p), mul p 0 a one = a
  left_distrib : ∀ p q a b c,
    mul p q a (add q b c) = add (p + q) (mul p q a b) (mul p q a c)
  right_distrib : ∀ p q a b c,
    mul p q (add p a b) c = add (p + q) (mul p q a c) (mul p q b c)
  mul_smul_left : ∀ p q c a b,
    mul p q (smul p c a) b = smul (p + q) c (mul p q a b)
  mul_smul_right : ∀ p q c a b,
    mul p q a (smul q c b) = smul (p + q) c (mul p q a b)
  leibniz_right0 : ∀ p (a : Carrier (p + 1)) (b : Carrier 0),
    d p (mul (p + 1) 0 a b) = mul p 0 (d p a) b
  leibniz_left0 : ∀ q (a : Carrier 0) (b : Carrier (q + 1)),
    d q (cast (congrArg Carrier (Nat.zero_add (q + 1))) (mul 0 (q + 1) a b)) =
      cast (congrArg Carrier (Nat.zero_add q)) (mul 0 q a (d q b))
  leibniz_pos : ∀ p q (a : Carrier (p + 1)) (b : Carrier (q + 1)),
    d (p + q + 1) (cast (congrArg Carrier (Nat.succ_add p (q + 1))) (mul (p + 1) (q + 1) a b)) =
      add (p + q + 1) (mul p (q + 1) (d p a) b)
        (toChLe0.signPow (p + 1) (cast (congrArg Carrier (Nat.succ_add p q)) (mul (p + 1) q a (d q b))))

/-- Morphism of dg-`k`-algebras concentrated in degrees `≤ 0`. -/
structure DGAlgLe0Hom {k : FieldData} (R S : DGAlgLe0 k) extends ChLe0Hom R.toChLe0 S.toChLe0 where
  map_one : map 0 R.one = S.one
  map_mul : ∀ p q a b, map (p + q) (R.mul p q a b) = S.mul p q (map p a) (map q b)

/-- Fully faithful inclusion `ι : Alg_k ↪ dgAlg_k^{≤ 0}` concentrating an algebra in degree `0`. -/
def iotaAlg (k : FieldData) (A : KAlg k) : DGAlgLe0 k where
  Carrier
    | 0 => A.Carrier
    | _ + 1 => PUnit
  zero
    | 0 => A.zero
    | _ + 1 => PUnit.unit
  add
    | 0, x, y => A.add x y
    | _ + 1, _, _ => PUnit.unit
  neg
    | 0, x => A.neg x
    | _ + 1, _ => PUnit.unit
  smul
    | 0, c, x => A.smul c x
    | _ + 1, _, _ => PUnit.unit
  add_assoc
    | 0, a, b, c => A.add_assoc a b c
    | _ + 1, _, _, _ => rfl
  zero_add
    | 0, a => A.zero_add a
    | _ + 1, _ => rfl
  add_left_neg
    | 0, a => A.add_left_neg a
    | _ + 1, _ => rfl
  add_comm
    | 0, a, b => A.add_comm a b
    | _ + 1, _, _ => rfl
  smul_one
    | 0, a => A.smul_one a
    | _ + 1, _ => rfl
  smul_mul
    | 0, c, d, a => A.smul_mul c d a
    | _ + 1, _, _, _ => rfl
  smul_add
    | 0, c, a, b => A.smul_add c a b
    | _ + 1, _, _, _ => rfl
  add_smul
    | 0, c, d, a => A.add_smul c d a
    | _ + 1, _, _, _ => rfl
  d
    | 0, _ => A.zero
    | _ + 1, _ => PUnit.unit
  d_zero
    | 0 => rfl
    | _ + 1 => rfl
  d_add
    | 0, _, _ => (A.zero_add A.zero).symm
    | _ + 1, _, _ => rfl
  d_smul
    | 0, c, _ => by
        have h : A.add (A.smul c A.zero) (A.smul c A.zero) = A.smul c A.zero := by
          rw [← A.smul_add, A.zero_add]
        have h0 : A.smul c A.zero = A.zero := by
          calc A.smul c A.zero
              = A.add A.zero (A.smul c A.zero) := (A.zero_add _).symm
            _ = A.add (A.add (A.neg (A.smul c A.zero)) (A.smul c A.zero)) (A.smul c A.zero) := by
                rw [A.add_left_neg]
            _ = A.add (A.neg (A.smul c A.zero)) (A.add (A.smul c A.zero) (A.smul c A.zero)) :=
                A.add_assoc _ _ _
            _ = A.add (A.neg (A.smul c A.zero)) (A.smul c A.zero) := by rw [h]
            _ = A.zero := A.add_left_neg _
        exact h0.symm
    | _ + 1, _, _ => rfl
  d_comp
    | 0, _ => rfl
    | _ + 1, _ => rfl
  one := A.one
  mul
    | 0, 0, a, b => A.mul a b
    | 0, _ + 1, _, _ => PUnit.unit
    | _ + 1, 0, _, _ => PUnit.unit
    | _ + 1, _ + 1, _, _ => PUnit.unit
  mul_assoc
    | 0, 0, 0, a, b, c => A.mul_assoc a b c
    | 0, 0, _ + 1, _, _, _ => rfl
    | 0, _ + 1, 0, _, _, _ => rfl
    | 0, _ + 1, _ + 1, _, _, _ => rfl
    | _ + 1, 0, 0, _, _, _ => rfl
    | _ + 1, 0, _ + 1, _, _, _ => rfl
    | _ + 1, _ + 1, 0, _, _, _ => rfl
    | _ + 1, _ + 1, _ + 1, _, _, _ => rfl
  one_mul
    | 0, a => A.one_mul a
    | _ + 1, _ => rfl
  mul_one
    | 0, a => A.mul_one a
    | _ + 1, _ => rfl
  left_distrib
    | 0, 0, a, b, c => A.left_distrib a b c
    | 0, _ + 1, _, _, _ => rfl
    | _ + 1, 0, _, _, _ => rfl
    | _ + 1, _ + 1, _, _, _ => rfl
  right_distrib
    | 0, 0, a, b, c => A.right_distrib a b c
    | 0, _ + 1, _, _, _ => rfl
    | _ + 1, 0, _, _, _ => rfl
    | _ + 1, _ + 1, _, _, _ => rfl
  mul_smul_left
    | 0, 0, c, a, b => A.mul_smul_left c a b
    | 0, _ + 1, _, _, _ => rfl
    | _ + 1, 0, _, _, _ => rfl
    | _ + 1, _ + 1, _, _, _ => rfl
  mul_smul_right
    | 0, 0, c, a, b => A.mul_smul_right c a b
    | 0, _ + 1, _, _, _ => rfl
    | _ + 1, 0, _, _, _ => rfl
    | _ + 1, _ + 1, _, _, _ => rfl
  leibniz_right0
    | 0, _, b => by
        have h : A.add (A.mul A.zero b) (A.mul A.zero b) = A.mul A.zero b := by
          rw [← A.right_distrib, A.zero_add]
        have h0 : A.mul A.zero b = A.zero := by
          calc A.mul A.zero b
              = A.add A.zero (A.mul A.zero b) := (A.zero_add _).symm
            _ = A.add (A.add (A.neg (A.mul A.zero b)) (A.mul A.zero b)) (A.mul A.zero b) := by
                rw [A.add_left_neg]
            _ = A.add (A.neg (A.mul A.zero b)) (A.add (A.mul A.zero b) (A.mul A.zero b)) :=
                A.add_assoc _ _ _
            _ = A.add (A.neg (A.mul A.zero b)) (A.mul A.zero b) := by rw [h]
            _ = A.zero := A.add_left_neg _
        exact h0.symm
    | _ + 1, _, _ => rfl
  leibniz_left0
    | 0, a, _ => by
        have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
          rw [← A.left_distrib, A.zero_add]
        have h0 : A.mul a A.zero = A.zero := by
          calc A.mul a A.zero
              = A.add A.zero (A.mul a A.zero) := (A.zero_add _).symm
            _ = A.add (A.add (A.neg (A.mul a A.zero)) (A.mul a A.zero)) (A.mul a A.zero) := by
                rw [A.add_left_neg]
            _ = A.add (A.neg (A.mul a A.zero)) (A.add (A.mul a A.zero) (A.mul a A.zero)) :=
                A.add_assoc _ _ _
            _ = A.add (A.neg (A.mul a A.zero)) (A.mul a A.zero) := by rw [h]
            _ = A.zero := A.add_left_neg _
        exact h0.symm
    | _ + 1, _, _ => rfl
  leibniz_pos
    | _, _, _, _ => rfl

/-- Action of `ι` on `k`-algebra homomorphisms. -/
def iotaHom {k : FieldData} {A B : KAlg k} (f : KAlgHom A B) :
    DGAlgLe0Hom (iotaAlg k A) (iotaAlg k B) where
  map
    | 0, x => f.toFun x
    | _ + 1, _ => PUnit.unit
  map_zero
    | 0 => f.map_zero
    | _ + 1 => rfl
  map_add
    | 0, x, y => f.map_add x y
    | _ + 1, _, _ => rfl
  map_smul
    | 0, c, x => f.map_smul c x
    | _ + 1, _, _ => rfl
  map_d
    | 0, _ => f.map_zero
    | _ + 1, _ => rfl
  map_one := f.map_one
  map_mul
    | 0, 0, a, b => f.map_mul a b
    | 0, _ + 1, _, _ => rfl
    | _ + 1, 0, _, _ => rfl
    | _ + 1, _ + 1, _, _ => rfl

/-- Presheaves on `Alg_k`: contravariant functors `Alg_k^{op} → Type`. -/
structure AlgPSh (k : FieldData) where
  Obj : KAlg k → Type
  map : ∀ {A B : KAlg k}, KAlgHom A B → Obj B → Obj A
  map_id : ∀ (A : KAlg k) (x : Obj A), map (KAlgHom.id A) x = x
  map_comp : ∀ {A B C : KAlg k} (g : KAlgHom B C) (f : KAlgHom A B) (x : Obj C),
    map (KAlgHom.comp g f) x = map f (map g x)

/-- Isomorphism of presheaves on `Alg_k`. -/
structure AlgPShIso {k : FieldData} (F G : AlgPSh k) where
  toFun : ∀ A, F.Obj A → G.Obj A
  invFun : ∀ A, G.Obj A → F.Obj A
  left_inv : ∀ A x, invFun A (toFun A x) = x
  right_inv : ∀ A y, toFun A (invFun A y) = y
  nat_to : ∀ {A B} (f : KAlgHom A B) (x : F.Obj B), toFun A (F.map f x) = G.map f (toFun B x)

/-- Representable presheaf `y(R) = Hom_{Alg_k}(-, R)`. -/
def yonedaAlg (k : FieldData) (R : KAlg k) : AlgPSh k where
  Obj A := KAlgHom A R
  map f h := KAlgHom.comp h f
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Coproduct of two presheaves on `Alg_k`. -/
def algPShCoprod {k : FieldData} (F G : AlgPSh k) : AlgPSh k where
  Obj A := Sum (F.Obj A) (G.Obj A)
  map f
    | Sum.inl x => Sum.inl (F.map f x)
    | Sum.inr y => Sum.inr (G.map f y)
  map_id A
    | Sum.inl x => congrArg Sum.inl (F.map_id A x)
    | Sum.inr y => congrArg Sum.inr (G.map_id A y)
  map_comp g f
    | Sum.inl x => congrArg Sum.inl (F.map_comp g f x)
    | Sum.inr y => congrArg Sum.inr (G.map_comp g f y)

/-- Data of the finitely generated free associative `k`-algebras `T_k(k^n)` (`n : Nat`),
equipped with their universal property. -/
structure FreeAlgSystem (k : FieldData) where
  alg : Nat → KAlg k
  gen : ∀ n, Fin n → (alg n).Carrier
  lift : ∀ {n} (A : KAlg k), (Fin n → A.Carrier) → KAlgHom (alg n) A
  lift_gen : ∀ {n} (A : KAlg k) (v : Fin n → A.Carrier) (i : Fin n),
    (lift A v).toFun (gen n i) = v i
  lift_unique : ∀ {n} {A : KAlg k} (f g : KAlgHom (alg n) A),
    (∀ i : Fin n, f.toFun (gen n i) = g.toFun (gen n i)) → f = g

/-- The `i`-th coordinate inclusion `T_k(k^1) → T_k(k^n)` sending the generator to `gen n i`. -/
def FreeAlgSystem.coordHom {k : FieldData} (F : FreeAlgSystem k) (n : Nat) (i : Fin n) :
    KAlgHom (F.alg 1) (F.alg n) :=
  F.lift (F.alg n) (fun _ => F.gen n i)

/-- A finite-product-preserving presheaf on `FreeAlg_k`: a contravariant functor
`FreeAlg_k^{op} → Type` whose evaluation at `n` is naturally equivalent to `Fin n → Obj 1`
via the coordinate projections `coordHom n i`. -/
structure ProdPresPSh {k : FieldData} (F : FreeAlgSystem k) where
  Obj : Nat → Type
  map : ∀ {m n}, KAlgHom (F.alg m) (F.alg n) → Obj n → Obj m
  map_id : ∀ n (x : Obj n), map (KAlgHom.id (F.alg n)) x = x
  map_comp : ∀ {l m n} (g : KAlgHom (F.alg m) (F.alg n)) (f : KAlgHom (F.alg l) (F.alg m)) (x : Obj n),
    map (KAlgHom.comp g f) x = map f (map g x)
  equivFin : ∀ n, Obj n ≃ (Fin n → Obj 1)
  equivFin_apply : ∀ n (x : Obj n) (i : Fin n), equivFin n x i = map (F.coordHom n i) x

/-- Natural transformation of finite-product-preserving presheaves on `FreeAlg_k`. -/
structure ProdPresPShHom {k : FieldData} {F : FreeAlgSystem k} (X Y : ProdPresPSh F) where
  app : ∀ n, X.Obj n → Y.Obj n
  nat : ∀ {m n} (f : KAlgHom (F.alg m) (F.alg n)) (x : X.Obj n),
    app m (X.map f x) = Y.map f (app n x)

/-- Natural isomorphism of finite-product-preserving presheaves on `FreeAlg_k`. -/
structure ProdPresPShIso {k : FieldData} {F : FreeAlgSystem k} (X Y : ProdPresPSh F) where
  toHom : ProdPresPShHom X Y
  invHom : ProdPresPShHom Y X
  left_inv : ∀ n x, invHom.app n (toHom.app n x) = x
  right_inv : ∀ n y, toHom.app n (invHom.app n y) = y

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j, i ≤ j → toFun i ≤ toFun j

/-- Identity morphism in `Δ`. -/
def MonoMap.id (n : Nat) : MonoMap n n where
  toFun i := i
  mono _ _ h := h

/-- Composition in `Δ`. -/
def MonoMap.comp {l m n : Nat} (g : MonoMap m n) (f : MonoMap l m) : MonoMap l n where
  toFun i := g.toFun (f.toFun i)
  mono _ _ h := g.mono _ _ (f.mono _ _ h)

/-- A simplicial `k`-algebra: a contravariant functor `Δ^{op} → Alg_k`. -/
structure SAlg (k : FieldData) where
  obj : Nat → KAlg k
  map : ∀ {m n}, MonoMap m n → KAlgHom (obj n) (obj m)
  map_id : ∀ n (x : (obj n).Carrier), (map (MonoMap.id n)).toFun x = x
  map_comp : ∀ {l m n} (g : MonoMap m n) (f : MonoMap l m) (x : (obj n).Carrier),
    (map (MonoMap.comp g f)).toFun x = (map f).toFun ((map g).toFun x)

/-- Morphism of simplicial `k`-algebras. -/
structure SAlgHom {k : FieldData} (A B : SAlg k) where
  level : ∀ n, KAlgHom (A.obj n) (B.obj n)
  nat : ∀ {m n} (θ : MonoMap m n) (x : (A.obj n).Carrier),
    (level m).toFun ((A.map θ).toFun x) = (B.map θ).toFun ((level n).toFun x)

/-- Isomorphism of simplicial `k`-algebras. -/
structure SAlgIso {k : FieldData} (A B : SAlg k) where
  toHom : SAlgHom A B
  invHom : SAlgHom B A
  left_inv : ∀ n x, (invHom.level n).toFun ((toHom.level n).toFun x) = x
  right_inv : ∀ n y, (toHom.level n).toFun ((invHom.level n).toFun y) = y

/-- Constant simplicial `k`-algebra associated to an ordinary `k`-algebra. -/
def constSAlg {k : FieldData} (A : KAlg k) : SAlg k where
  obj _ := A
  map _ := KAlgHom.id A
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Action of `constSAlg` on `k`-algebra homomorphisms. -/
def constSAlgHom {k : FieldData} {A B : KAlg k} (f : KAlgHom A B) :
    SAlgHom (constSAlg A) (constSAlg B) where
  level _ := f
  nat _ _ := rfl

/-- Levelwise finite-product-preserving simplicial presheaves
`Fun^{×}(FreeAlg_k^{op}, sSet)`. -/
structure ProdPresSPSh {k : FieldData} (F : FreeAlgSystem k) where
  level : Nat → ProdPresPSh F
  smap : ∀ {m n}, MonoMap m n → ProdPresPShHom (level n) (level m)
  smap_id : ∀ n r x, (smap (MonoMap.id n)).app r x = x
  smap_comp : ∀ {l m n} (g : MonoMap m n) (f : MonoMap l m) (r : Nat) (x : (level n).Obj r),
    (smap (MonoMap.comp g f)).app r x = (smap f).app r ((smap g).app r x)

/-- Morphism in `Fun^{×}(FreeAlg_k^{op}, sSet)`. -/
structure ProdPresSPShHom {k : FieldData} {F : FreeAlgSystem k} (X Y : ProdPresSPSh F) where
  app : ∀ n, ProdPresPShHom (X.level n) (Y.level n)
  snat : ∀ {m n} (θ : MonoMap m n) (r : Nat) (x : (X.level n).Obj r),
    (app m).app r ((X.smap θ).app r x) = (Y.smap θ).app r ((app n).app r x)

/-- Isomorphism in `Fun^{×}(FreeAlg_k^{op}, sSet)`. -/
structure ProdPresSPShIso {k : FieldData} {F : FreeAlgSystem k} (X Y : ProdPresSPSh F) where
  toHom : ProdPresSPShHom X Y
  invHom : ProdPresSPShHom Y X
  left_inv : ∀ n r x, (invHom.app n).app r ((toHom.app n).app r x) = x
  right_inv : ∀ n r y, (toHom.app n).app r ((invHom.app n).app r y) = y

/-- Main theorem (MO 414950): Over any field `k`,
1. The inclusion `ι : Alg_k ↪ dgAlg_k^{≤ 0}` is fully faithful, admits an `H^0`-reflection
   left adjoint `H^0 : dgAlg_k^{≤ 0} → Alg_k` with `H^0(ι(A)) ≅ A`, and preserves binary
   products and equalizers.
2. The naive Yoneda / limit / chain-enrichment attempts fail:
   - There exists `R ∈ dgAlg_k^{≤ 0}` with `H^{-1}(R) ≠ 0`, not quasi-isomorphic to any `ι(A)`.
   - In `AlgPSh k`, `y(k) ⊔ y(k)` is not isomorphic to `y(R)` for any `R ∈ Alg_k`.
   - For any nonzero `k`-algebra `B`, neither the zero map nor the pointwise sum of two unital
     `k`-algebra homomorphisms `A → B` is a unital `k`-algebra homomorphism.
3. There exists a free associative `k`-algebra system `FreeAlg_k` such that `Alg_k` is
   categorically equivalent to `Fun^{×}(FreeAlg_k^{op}, Set)`.
4. Replacing `Set` by `sSet`, `sAlg_k` is categorically equivalent to
   `Fun^{×}(FreeAlg_k^{op}, sSet)`, `constSAlg : Alg_k ↪ sAlg_k` is fully faithful with
   `π₀`-reflection, and the alternating Moore chain functor `C_* : sAlg_k → Ch_k^{≤ 0}`
   sends `constSAlg A` to a complex quasi-isomorphic to `ι(A)` and satisfies
   `H^0(C_*(S)) ≅ π₀(S)`. -/
theorem main : ∀ (k : FieldData),
    -- (1a) Full faithfulness of ι : Alg_k ↪ dgAlg_k^{≤ 0}
    (∀ (A B : KAlg k),
      (∀ f g : KAlgHom A B, iotaHom f = iotaHom g → f = g) ∧
      (∀ φ : DGAlgLe0Hom (iotaAlg k A) (iotaAlg k B), ∃ f : KAlgHom A B, iotaHom f = φ)) ∧
    -- (1b) Left adjoint H^0 reflection with counit H^0(ι(A)) ≅ A
    (∃ (H0 : DGAlgLe0 k → KAlg k)
       (unit : ∀ R, DGAlgLe0Hom R (iotaAlg k (H0 R))),
      (∀ (R : DGAlgLe0 k) (A : KAlg k) (φ : DGAlgLe0Hom R (iotaAlg k A)),
        ∃! ψ : KAlgHom (H0 R) A,
          ∀ n x, (iotaHom ψ).map n ((unit R).map n x) = φ.map n x) ∧
      (∀ A : KAlg k, Nonempty (KAlgIso (H0 (iotaAlg k A)) A))) ∧
    -- (1c) ι preserves binary products and equalizers
    (∀ (A B : KAlg k), ∃ (P : KAlg k) (p₁ : KAlgHom P A) (p₂ : KAlgHom P B),
      ∀ (R : DGAlgLe0 k) (f : DGAlgLe0Hom R (iotaAlg k A)) (g : DGAlgLe0Hom R (iotaAlg k B)),
        ∃! h : DGAlgLe0Hom R (iotaAlg k P),
          (∀ n x, (iotaHom p₁).map n (h.map n x) = f.map n x) ∧
          (∀ n x, (iotaHom p₂).map n (h.map n x) = g.map n x)) ∧
    (∀ (A B : KAlg k) (u v : KAlgHom A B), ∃ (E : KAlg k) (e : KAlgHom E A),
      (∀ x, u.toFun (e.toFun x) = v.toFun (e.toFun x)) ∧
      (∀ (R : DGAlgLe0 k) (h : DGAlgLe0Hom R (iotaAlg k A)),
        (∀ n x, (iotaHom u).map n (h.map n x) = (iotaHom v).map n (h.map n x)) →
        ∃! t : DGAlgLe0Hom R (iotaAlg k E),
          ∀ n x, (iotaHom e).map n (t.map n x) = h.map n x)) ∧
    -- (2a) Obstruction: R ∈ dgAlg_k^{≤ 0} with H^{-1}(R) ≠ 0, not quasi-isomorphic to any ι(A)
    (∃ R : DGAlgLe0 k,
      HasNonzeroNegCohom R.toChLe0 0 ∧
      (∀ (A : KAlg k) (f : DGAlgLe0Hom R (iotaAlg k A)), ¬ IsQuasiIso f.toChLe0Hom) ∧
      (∀ (A : KAlg k) (f : DGAlgLe0Hom (iotaAlg k A) R), ¬ IsQuasiIso f.toChLe0Hom)) ∧
    -- (2b) Obstruction: y(k) ⊔ y(k) in AlgPSh k is not representable
    (∀ R : KAlg k,
      ¬ Nonempty (AlgPShIso (algPShCoprod (yonedaAlg k (baseKAlg k)) (yonedaAlg k (baseKAlg k)))
        (yonedaAlg k R))) ∧
    -- (2c) Enrichment obstruction: unital k-algebra homs have no zero map or pointwise sum when B ≠ 0
    (∀ (A B : KAlg k), B.zero ≠ B.one →
      (¬ ∃ f : KAlgHom A B, ∀ a, f.toFun a = B.zero) ∧
      (∀ f g : KAlgHom A B, ¬ ∃ h : KAlgHom A B, ∀ a, h.toFun a = B.add (f.toFun a) (g.toFun a))) ∧
    -- (3) & (4) Free algebra system, Lawvere equivalence Alg_k ≃ Fun^×(FreeAlg_k^op, Set),
    -- simplicial equivalence sAlg_k ≃ Fun^×(FreeAlg_k^op, sSet), and Moore chain comparison
    (∃ F : FreeAlgSystem k,
      -- (3) 1-categorical equivalence Alg_k ≃ ProdPresPSh F
      (∃ (Y : KAlg k → ProdPresPSh F) (E : ProdPresPSh F → KAlg k),
        (∀ A, Nonempty (KAlgIso (E (Y A)) A)) ∧
        (∀ X, Nonempty (ProdPresPShIso (Y (E X)) X))) ∧
      -- (4a) Simplicial equivalence sAlg_k ≃ ProdPresSPSh F
      (∃ (Ys : SAlg k → ProdPresSPSh F) (Es : ProdPresSPSh F → SAlg k),
        (∀ S, Nonempty (SAlgIso (Es (Ys S)) S)) ∧
        (∀ X, Nonempty (ProdPresSPShIso (Ys (Es X)) X))) ∧
      -- (4b) constSAlg is fully faithful and admits π₀-reflection; Moore chain comparison
      (∀ (A B : KAlg k),
        (∀ f g : KAlgHom A B, constSAlgHom f = constSAlgHom g → f = g) ∧
        (∀ φ : SAlgHom (constSAlg A) (constSAlg B), ∃ f : KAlgHom A B, constSAlgHom f = φ)) ∧
      (∃ (pi0 : SAlg k → KAlg k) (q : ∀ S, KAlgHom (S.obj 0) (pi0 S))
         (moore : SAlg k → ChLe0 k) (e0 : ∀ S, (S.obj 0).Carrier ≃ (moore S).Carrier 0),
        (∀ (S : SAlg k) (A : KAlg k) (φ : SAlgHom S (constSAlg A)),
          ∃! ψ : KAlgHom (pi0 S) A, ∀ x, ψ.toFun ((q S).toFun x) = (φ.level 0).toFun x) ∧
        (∀ A : KAlg k, Nonempty (KAlgIso (pi0 (constSAlg A)) A)) ∧
        (∀ S : SAlg k,
          (∀ y : (pi0 S).Carrier, ∃ x : (S.obj 0).Carrier, (q S).toFun x = y) ∧
          (∀ x : (S.obj 0).Carrier, (q S).toFun x = (pi0 S).zero ↔
            IsCoboundary (moore S) 0 (e0 S x))) ∧
        (∀ A : KAlg k, ∃ φ : ChLe0Hom (moore (constSAlg A)) (iotaAlg k A).toChLe0,
          IsQuasiIso φ))) := by
  sorry

end OMA.S_mo_414950
