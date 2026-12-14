import Mathlib.Algebra.Ring.Defs

/-!
# Formalization of MathOverflow 388798:
# What's the relationship between spherical twist functors and tilting?

Given a commutative ring `k`, an associative unital `k`-algebra `A`, and a
`k`-algebra augmentation `ε : A → k` (with kernel two-sided ideal `I = ker ε`
and simple `(A, A)`-bimodule `S = A / I ≅ k`), we formalize:

1. **General Bimodule & Evaluation Identification**: For every cochain complex
   `F` of right `A`-modules, there are canonical cochain isomorphisms
   `ψ : Hom_A(S, F) ⊗_k S ≃ Hom_A(S, F)` and `α : Hom_A(A, F) ≃ F` identifying
   the Seidel-Thomas base-ring evaluation map `ev : Hom_A(S, F) ⊗_k S → F`
   strictly with the precomposition map `ε* : Hom_A(S, F) → Hom_A(A, F)`, and
   hence identifying the spherical twist `Φ_S(F) = Cone(ev)` with `Cone(ε*)`.
2. **Equivalence with Derived Tilting**: Whenever `F` is a cochain complex of
   injective right `A`-modules, there is a canonical quasi-isomorphism of
   cochain complexes of right `A`-modules `θ_F : Φ_S(F) → Hom_A(I, F)`
   compatible with the triangle maps (`θ_F ∘ in_2 = ι* ∘ α⁻¹`).
3. **Naturality**: The quasi-isomorphism `θ_F` is strictly natural in `F` for
   all cochain maps `g : F → G` between complexes of injective right `A`-modules.
4. **Cohomology Exactness**: The spherical twist triangle induces an exact
   sequence in cohomology at `H^n(F)` and `H^n(Φ_S(F))` for every `n : Int`.
5. **Preprojective Algebra Instantiation**: For every finite graph `G` and every
   vertex `i : Fin G.V`, the preprojective algebra `Π_G` carries a canonical
   `k`-algebra augmentation `ε_i : Π_G → k` sending the stationary idempotent
   `e_i` to `1` and all other paths (`e_j` for `j ≠ i` and all paths of length
   `≥ 1`) to `0`, so Parts 1-4 apply directly to `(Π_G, I_i, S_i)`.
-/

namespace OMA.S_mo_388798

/-- A unital associative algebra over a commutative ring `k`. -/
structure KAlg (k : Type) [CommRing k] where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  smul : k → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_add : ∀ (c : k) (x y : carrier), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ (c d : k) (x : carrier), smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ (c d : k) (x : carrier), smul (c * d) x = smul c (smul d x)
  one_smul : ∀ (x : carrier), smul 1 x = x
  smul_mul_left : ∀ (c : k) (x y : carrier), smul c (mul x y) = mul (smul c x) y
  smul_mul_right : ∀ (c : k) (x y : carrier), smul c (mul x y) = mul x (smul c y)

/-- A `k`-algebra augmentation `ε : A → k`, whose kernel is a two-sided ideal `I`
    with quotient `(A, A)`-bimodule `S = A / I ≅ k`. -/
structure Augmentation (k : Type) [CommRing k] (A : KAlg k) where
  eps : A.carrier → k
  map_zero : eps A.zero = 0
  map_one : eps A.one = 1
  map_add : ∀ x y, eps (A.add x y) = eps x + eps y
  map_mul : ∀ x y, eps (A.mul x y) = eps x * eps y
  map_smul : ∀ c x, eps (A.smul c x) = c * eps x

/-- A right module over a `k`-algebra `A` (with compatible `k`-module structure). -/
structure RightMod (k : Type) [CommRing k] (A : KAlg k) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  act : carrier → A.carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)
  one_smul : ∀ x, smul 1 x = x
  act_add : ∀ x y r, act (add x y) r = add (act x r) (act y r)
  add_act : ∀ x r s, act x (A.add r s) = add (act x r) (act x s)
  act_mul : ∀ x r s, act x (A.mul r s) = act (act x r) s
  act_one : ∀ x, act x A.one = x
  act_smul_left : ∀ c x r, act (smul c x) r = smul c (act x r)
  act_smul_right : ∀ c x r, act x (A.smul c r) = smul c (act x r)

/-- A homomorphism of right `A`-modules (preserving addition, `k`-action, and right `A`-action). -/
structure RightModHom {k : Type} [CommRing k] {A : KAlg k}
    (M N : RightMod k A) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (M.smul c x) = N.smul c (toFun x)
  map_act : ∀ x r, toFun (M.act x r) = N.act (toFun x) r

/-- Categorical definition of an injective right `A`-module: every morphism from a
    submodule (via an injective homomorphism) extends along the inclusion. -/
def IsInjectiveMod {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A) : Prop :=
  ∀ (X Y : RightMod k A) (j : RightModHom X Y),
    Function.Injective j.toFun →
    ∀ (f : RightModHom X M), ∃ (g : RightModHom Y M), ∀ x, g.toFun (j.toFun x) = f.toFun x

/-- The simple right `A`-module `S = A / ker ε ≅ k` with right action via `ε`. -/
def augSimpleMod {k : Type} [CommRing k] {A : KAlg k} (aug : Augmentation k A) :
    RightMod k A where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  act := fun c r => c * aug.eps r
  add_assoc := _root_.add_assoc
  zero_add := _root_.zero_add
  add_zero := _root_.add_zero
  add_comm := _root_.add_comm
  add_neg_cancel := _root_.add_neg_cancel
  smul_add := _root_.mul_add
  add_smul := _root_.add_mul
  mul_smul := _root_.mul_assoc
  one_smul := _root_.one_mul
  act_add := fun x y r => _root_.add_mul x y (aug.eps r)
  add_act := fun x r s => by rw [aug.map_add, _root_.mul_add]
  act_mul := fun x r s => by rw [aug.map_mul, _root_.mul_assoc]
  act_one := fun x => by rw [aug.map_one, _root_.mul_one]
  act_smul_left := fun c x r => _root_.mul_assoc c x (aug.eps r)
  act_smul_right := fun c x r => by
    rw [aug.map_smul, ← _root_.mul_assoc, _root_.mul_comm x c, _root_.mul_assoc]

/-- The regular right `A`-module `A`. -/
def regRightMod {k : Type} [CommRing k] (A : KAlg k) : RightMod k A where
  carrier := A.carrier
  zero := A.zero
  add := A.add
  neg := A.neg
  smul := A.smul
  act := A.mul
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  add_neg_cancel := A.add_neg_cancel
  smul_add := A.smul_add
  add_smul := A.add_smul
  mul_smul := A.mul_smul
  one_smul := A.one_smul
  act_add := A.right_distrib
  add_act := A.left_distrib
  act_mul := fun x r s => (A.mul_assoc x r s).symm
  act_one := A.mul_one
  act_smul_left := fun c x r => (A.smul_mul_left c x r).symm
  act_smul_right := fun c x r => (A.smul_mul_right c x r).symm

/-- The kernel two-sided ideal `I = ker ε` as a right `A`-module. -/
def idealRightMod {k : Type} [CommRing k] {A : KAlg k} (aug : Augmentation k A) :
    RightMod k A where
  carrier := { r : A.carrier // aug.eps r = 0 }
  zero := ⟨A.zero, aug.map_zero⟩
  add := fun x y => ⟨A.add x.val y.val, by rw [aug.map_add, x.property, y.property, _root_.add_zero]⟩
  neg := fun x => ⟨A.neg x.val, by
    have h0 : aug.eps (A.add x.val (A.neg x.val)) = 0 := by rw [A.add_neg_cancel, aug.map_zero]
    rw [aug.map_add, x.property, _root_.zero_add] at h0; exact h0⟩
  smul := fun c x => ⟨A.smul c x.val, by rw [aug.map_smul, x.property, MulZeroClass.mul_zero]⟩
  act := fun x r => ⟨A.mul x.val r, by rw [aug.map_mul, x.property, MulZeroClass.zero_mul]⟩
  add_assoc := fun x y z => Subtype.ext (A.add_assoc x.val y.val z.val)
  zero_add := fun x => Subtype.ext (A.zero_add x.val)
  add_zero := fun x => Subtype.ext (A.add_zero x.val)
  add_comm := fun x y => Subtype.ext (A.add_comm x.val y.val)
  add_neg_cancel := fun x => Subtype.ext (A.add_neg_cancel x.val)
  smul_add := fun c x y => Subtype.ext (A.smul_add c x.val y.val)
  add_smul := fun c d x => Subtype.ext (A.add_smul c d x.val)
  mul_smul := fun c d x => Subtype.ext (A.mul_smul c d x.val)
  one_smul := fun x => Subtype.ext (A.one_smul x.val)
  act_add := fun x y r => Subtype.ext (A.right_distrib x.val y.val r)
  add_act := fun x r s => Subtype.ext (A.left_distrib x.val r s)
  act_mul := fun x r s => Subtype.ext (A.mul_assoc x.val r s).symm
  act_one := fun x => Subtype.ext (A.mul_one x.val)
  act_smul_left := fun c x r => Subtype.ext (A.smul_mul_left c x.val r).symm
  act_smul_right := fun c x r => Subtype.ext (A.smul_mul_right c x.val r).symm

/-- Right `A`-module `Hom_A(S, M)` with right `A`-action induced by the left `A`-action on `S`. -/
def homFromSimple {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) : RightMod k A where
  carrier := RightModHom (augSimpleMod aug) M
  zero :=
    { toFun := fun _ => M.zero
      map_add := fun _ _ => (M.add_zero M.zero).symm
      map_smul := fun c _ => by
        have h0 : M.smul c M.zero = M.zero := by
          have h1 := M.smul_add c M.zero M.zero
          rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        exact h0.symm
      map_act := fun _ r => by
        have h0 : M.act M.zero r = M.zero := by
          have h1 := M.act_add M.zero M.zero r
          rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        exact h0.symm }
  add := fun f g =>
    { toFun := fun x => M.add (f.toFun x) (g.toFun x)
      map_add := fun x y => by
        rw [f.map_add, g.map_add, M.add_assoc, ← M.add_assoc (f.toFun y),
            M.add_comm (f.toFun y) (g.toFun x), M.add_assoc (g.toFun x), ← M.add_assoc]
      map_smul := fun c x => by rw [f.map_smul, g.map_smul, M.smul_add]
      map_act := fun x r => by rw [f.map_act, g.map_act, M.act_add] }
  neg := fun f =>
    { toFun := fun x => M.neg (f.toFun x)
      map_add := fun x y => by
        rw [f.map_add]
        have h : M.add (M.add (f.toFun x) (f.toFun y))
            (M.add (M.neg (f.toFun x)) (M.neg (f.toFun y))) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (f.toFun y), M.add_comm (f.toFun y),
              M.add_assoc (M.neg (f.toFun x)), M.add_neg_cancel, M.add_zero, M.add_neg_cancel]
        have h2 := congrArg (M.add (M.neg (M.add (f.toFun x) (f.toFun y)))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.add _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm
      map_smul := fun c x => by
        rw [f.map_smul]
        have h : M.add (M.smul c (f.toFun x)) (M.smul c (M.neg (f.toFun x))) = M.zero := by
          rw [← M.smul_add, M.add_neg_cancel]
          have h1 := M.smul_add c M.zero M.zero
          rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h2 := congrArg (M.add (M.neg (M.smul c (f.toFun x)))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.smul _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm
      map_act := fun x r => by
        rw [f.map_act]
        have h : M.add (M.act (f.toFun x) r) (M.act (M.neg (f.toFun x)) r) = M.zero := by
          rw [← M.act_add, M.add_neg_cancel]
          have h1 := M.act_add M.zero M.zero r
          rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h2 := congrArg (M.add (M.neg (M.act (f.toFun x) r))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.act _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm }
  smul := fun c f =>
    { toFun := fun x => M.smul c (f.toFun x)
      map_add := fun x y => by rw [f.map_add, M.smul_add]
      map_smul := fun d x => by
        rw [f.map_smul, ← M.mul_smul, ← M.mul_smul, _root_.mul_comm c d]
      map_act := fun x r => by rw [f.map_act, M.act_smul_left] }
  act := fun f r =>
    { toFun := fun (x : k) => f.toFun (aug.eps r * x)
      map_add := fun (x y : k) => by
        change f.toFun (aug.eps r * (x + y)) = M.add (f.toFun (aug.eps r * x)) (f.toFun (aug.eps r * y))
        rw [_root_.mul_add]; exact f.map_add (aug.eps r * x) (aug.eps r * y)
      map_smul := fun c (x : k) => by
        change f.toFun (aug.eps r * (c * x)) = M.smul c (f.toFun (aug.eps r * x))
        rw [← _root_.mul_assoc, _root_.mul_comm (aug.eps r) c, _root_.mul_assoc]
        exact f.map_smul c (aug.eps r * x)
      map_act := fun (x : k) s => by
        change f.toFun (aug.eps r * (x * aug.eps s)) = M.act (f.toFun (aug.eps r * x)) s
        rw [← _root_.mul_assoc]; exact f.map_act (aug.eps r * x) s }
  add_assoc := fun f g h => by cases f; cases g; cases h; congr 1; funext x; exact M.add_assoc _ _ _
  zero_add := fun f => by cases f; congr 1; funext x; exact M.zero_add _
  add_zero := fun f => by cases f; congr 1; funext x; exact M.add_zero _
  add_comm := fun f g => by cases f; cases g; congr 1; funext x; exact M.add_comm _ _
  add_neg_cancel := fun f => by cases f; congr 1; funext x; exact M.add_neg_cancel _
  smul_add := fun c f g => by cases f; cases g; congr 1; funext x; exact M.smul_add _ _ _
  add_smul := fun c d f => by cases f; congr 1; funext x; exact M.add_smul _ _ _
  mul_smul := fun c d f => by cases f; congr 1; funext x; exact M.mul_smul _ _ _
  one_smul := fun f => by cases f; congr 1; funext x; exact M.one_smul _
  act_add := fun f g r => by cases f; cases g; congr 1
  add_act := fun f r s => by
    cases f with | mk fn hadd hsmul hact =>
    congr 1; funext (x : k)
    change fn (aug.eps (A.add r s) * x) = M.add (fn (aug.eps r * x)) (fn (aug.eps s * x))
    rw [aug.map_add, _root_.add_mul]; exact hadd (aug.eps r * x) (aug.eps s * x)
  act_mul := fun f r s => by
    cases f with | mk fn _ _ _ =>
    congr 1; funext (x : k)
    change fn (aug.eps (A.mul r s) * x) = fn (aug.eps r * (aug.eps s * x))
    rw [aug.map_mul, _root_.mul_assoc]
  act_one := fun f => by
    cases f with | mk fn _ _ _ =>
    congr 1; funext (x : k)
    change fn (aug.eps A.one * x) = fn x
    rw [aug.map_one, _root_.one_mul]
  act_smul_left := fun c f r => by cases f; congr 1
  act_smul_right := fun c f r => by
    cases f with | mk fn _ hsmul _ =>
    congr 1; funext (x : k)
    change fn (aug.eps (A.smul c r) * x) = M.smul c (fn (aug.eps r * x))
    rw [aug.map_smul, _root_.mul_assoc]; exact hsmul c (aug.eps r * x)

/-- Right `A`-module `Hom_A(A, M)` with right `A`-action `(φ · r)(x) = φ(r * x)`. -/
def homFromReg {k : Type} [CommRing k] (A : KAlg k) (M : RightMod k A) : RightMod k A where
  carrier := RightModHom (regRightMod A) M
  zero :=
    { toFun := fun _ => M.zero
      map_add := fun _ _ => (M.add_zero M.zero).symm
      map_smul := fun c _ => by
        have h1 := M.smul_add c M.zero M.zero; rw [M.add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2
      map_act := fun _ r => by
        have h1 := M.act_add M.zero M.zero r; rw [M.add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2 }
  add := fun f g =>
    { toFun := fun x => M.add (f.toFun x) (g.toFun x)
      map_add := fun x y => by
        rw [f.map_add, g.map_add, M.add_assoc, ← M.add_assoc (f.toFun y),
            M.add_comm (f.toFun y) (g.toFun x), M.add_assoc (g.toFun x), ← M.add_assoc]
      map_smul := fun c x => by rw [f.map_smul, g.map_smul, M.smul_add]
      map_act := fun x r => by rw [f.map_act, g.map_act, M.act_add] }
  neg := fun f =>
    { toFun := fun x => M.neg (f.toFun x)
      map_add := fun x y => by
        rw [f.map_add]
        have h : M.add (M.add (f.toFun x) (f.toFun y))
            (M.add (M.neg (f.toFun x)) (M.neg (f.toFun y))) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (f.toFun y), M.add_comm (f.toFun y),
              M.add_assoc (M.neg (f.toFun x)), M.add_neg_cancel, M.add_zero, M.add_neg_cancel]
        have h2 := congrArg (M.add (M.neg (M.add (f.toFun x) (f.toFun y)))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.add _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm
      map_smul := fun c x => by
        rw [f.map_smul]
        have h : M.add (M.smul c (f.toFun x)) (M.smul c (M.neg (f.toFun x))) = M.zero := by
          rw [← M.smul_add, M.add_neg_cancel]
          have h1 := M.smul_add c M.zero M.zero; rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h2 := congrArg (M.add (M.neg (M.smul c (f.toFun x)))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.smul _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm
      map_act := fun x r => by
        rw [f.map_act]
        have h : M.add (M.act (f.toFun x) r) (M.act (M.neg (f.toFun x)) r) = M.zero := by
          rw [← M.act_add, M.add_neg_cancel]
          have h1 := M.act_add M.zero M.zero r; rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h2 := congrArg (M.add (M.neg (M.act (f.toFun x) r))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.act _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm }
  smul := fun c f =>
    { toFun := fun x => M.smul c (f.toFun x)
      map_add := fun x y => by rw [f.map_add, M.smul_add]
      map_smul := fun d x => by
        rw [f.map_smul, ← M.mul_smul, ← M.mul_smul, _root_.mul_comm c d]
      map_act := fun x r => by rw [f.map_act, M.act_smul_left] }
  act := fun f r =>
    { toFun := fun (x : A.carrier) => f.toFun (A.mul r x)
      map_add := fun (x y : A.carrier) => by
        change f.toFun (A.mul r (A.add x y)) = M.add (f.toFun (A.mul r x)) (f.toFun (A.mul r y))
        rw [A.left_distrib]; exact f.map_add (A.mul r x) (A.mul r y)
      map_smul := fun c (x : A.carrier) => by
        change f.toFun (A.mul r (A.smul c x)) = M.smul c (f.toFun (A.mul r x))
        rw [← A.smul_mul_right]; exact f.map_smul c (A.mul r x)
      map_act := fun (x : A.carrier) s => by
        change f.toFun (A.mul r (A.mul x s)) = M.act (f.toFun (A.mul r x)) s
        rw [← A.mul_assoc]; exact f.map_act (A.mul r x) s }
  add_assoc := fun f g h => by cases f; cases g; cases h; congr 1; funext x; exact M.add_assoc _ _ _
  zero_add := fun f => by cases f; congr 1; funext x; exact M.zero_add _
  add_zero := fun f => by cases f; congr 1; funext x; exact M.add_zero _
  add_comm := fun f g => by cases f; cases g; congr 1; funext x; exact M.add_comm _ _
  add_neg_cancel := fun f => by cases f; congr 1; funext x; exact M.add_neg_cancel _
  smul_add := fun c f g => by cases f; cases g; congr 1; funext x; exact M.smul_add _ _ _
  add_smul := fun c d f => by cases f; congr 1; funext x; exact M.add_smul _ _ _
  mul_smul := fun c d f => by cases f; congr 1; funext x; exact M.mul_smul _ _ _
  one_smul := fun f => by cases f; congr 1; funext x; exact M.one_smul _
  act_add := fun f g r => by cases f; cases g; congr 1
  add_act := fun f r s => by
    cases f with | mk fn hadd _ _ =>
    congr 1; funext (x : A.carrier)
    change fn (A.mul (A.add r s) x) = M.add (fn (A.mul r x)) (fn (A.mul s x))
    rw [A.right_distrib]; exact hadd (A.mul r x) (A.mul s x)
  act_mul := fun f r s => by
    cases f with | mk fn _ _ _ =>
    congr 1; funext (x : A.carrier)
    change fn (A.mul (A.mul r s) x) = fn (A.mul r (A.mul s x))
    rw [A.mul_assoc]
  act_one := fun f => by
    cases f with | mk fn _ _ _ =>
    congr 1; funext (x : A.carrier)
    change fn (A.mul A.one x) = fn x
    rw [A.one_mul]
  act_smul_left := fun c f r => by cases f; congr 1
  act_smul_right := fun c f r => by
    cases f with | mk fn _ hsmul _ =>
    congr 1; funext (x : A.carrier)
    change fn (A.mul (A.smul c r) x) = M.smul c (fn (A.mul r x))
    rw [← A.smul_mul_left]; exact hsmul c (A.mul r x)

/-- Right `A`-module `Hom_A(I, M)` with right `A`-action `(φ · r)(x) = φ(r * x)`. -/
def homFromIdeal {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) : RightMod k A where
  carrier := RightModHom (idealRightMod aug) M
  zero :=
    { toFun := fun _ => M.zero
      map_add := fun _ _ => (M.add_zero M.zero).symm
      map_smul := fun c _ => by
        have h1 := M.smul_add c M.zero M.zero; rw [M.add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2
      map_act := fun _ r => by
        have h1 := M.act_add M.zero M.zero r; rw [M.add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2 }
  add := fun f g =>
    { toFun := fun x => M.add (f.toFun x) (g.toFun x)
      map_add := fun x y => by
        rw [f.map_add, g.map_add, M.add_assoc, ← M.add_assoc (f.toFun y),
            M.add_comm (f.toFun y) (g.toFun x), M.add_assoc (g.toFun x), ← M.add_assoc]
      map_smul := fun c x => by rw [f.map_smul, g.map_smul, M.smul_add]
      map_act := fun x r => by rw [f.map_act, g.map_act, M.act_add] }
  neg := fun f =>
    { toFun := fun x => M.neg (f.toFun x)
      map_add := fun x y => by
        rw [f.map_add]
        have h : M.add (M.add (f.toFun x) (f.toFun y))
            (M.add (M.neg (f.toFun x)) (M.neg (f.toFun y))) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (f.toFun y), M.add_comm (f.toFun y),
              M.add_assoc (M.neg (f.toFun x)), M.add_neg_cancel, M.add_zero, M.add_neg_cancel]
        have h2 := congrArg (M.add (M.neg (M.add (f.toFun x) (f.toFun y)))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.add _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm
      map_smul := fun c x => by
        rw [f.map_smul]
        have h : M.add (M.smul c (f.toFun x)) (M.smul c (M.neg (f.toFun x))) = M.zero := by
          rw [← M.smul_add, M.add_neg_cancel]
          have h1 := M.smul_add c M.zero M.zero; rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h2 := congrArg (M.add (M.neg (M.smul c (f.toFun x)))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.smul _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm
      map_act := fun x r => by
        rw [f.map_act]
        have h : M.add (M.act (f.toFun x) r) (M.act (M.neg (f.toFun x)) r) = M.zero := by
          rw [← M.act_add, M.add_neg_cancel]
          have h1 := M.act_add M.zero M.zero r; rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h2 := congrArg (M.add (M.neg (M.act (f.toFun x) r))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.act _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm }
  smul := fun c f =>
    { toFun := fun x => M.smul c (f.toFun x)
      map_add := fun x y => by rw [f.map_add, M.smul_add]
      map_smul := fun d x => by
        rw [f.map_smul, ← M.mul_smul, ← M.mul_smul, _root_.mul_comm c d]
      map_act := fun x r => by rw [f.map_act, M.act_smul_left] }
  act := fun f r =>
    { toFun := fun (x : { t : A.carrier // aug.eps t = 0 }) => f.toFun ⟨A.mul r x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩
      map_add := fun (x y : { t : A.carrier // aug.eps t = 0 }) => by
        have h : (⟨A.mul r (A.add x.val y.val), by rw [aug.map_mul, aug.map_add, x.property, y.property, _root_.add_zero, MulZeroClass.mul_zero]⟩ : { t // aug.eps t = 0 }) =
            (idealRightMod aug).add ⟨A.mul r x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩
              ⟨A.mul r y.val, by rw [aug.map_mul, y.property, MulZeroClass.mul_zero]⟩ :=
          Subtype.ext (A.left_distrib r x.val y.val)
        change f.toFun ⟨A.mul r (A.add x.val y.val), _⟩ = _
        rw [h]; exact f.map_add _ _
      map_smul := fun c (x : { t : A.carrier // aug.eps t = 0 }) => by
        have h : (⟨A.mul r (A.smul c x.val), by rw [aug.map_mul, aug.map_smul, x.property, MulZeroClass.mul_zero, MulZeroClass.mul_zero]⟩ : { t // aug.eps t = 0 }) =
            (idealRightMod aug).smul c ⟨A.mul r x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩ :=
          Subtype.ext (A.smul_mul_right c r x.val).symm
        change f.toFun ⟨A.mul r (A.smul c x.val), _⟩ = _
        rw [h]; exact f.map_smul c _
      map_act := fun (x : { t : A.carrier // aug.eps t = 0 }) s => by
        have h : (⟨A.mul r (A.mul x.val s), by rw [aug.map_mul, aug.map_mul, x.property, MulZeroClass.zero_mul, MulZeroClass.mul_zero]⟩ : { t // aug.eps t = 0 }) =
            (idealRightMod aug).act ⟨A.mul r x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩ s :=
          Subtype.ext (A.mul_assoc r x.val s).symm
        change f.toFun ⟨A.mul r (A.mul x.val s), _⟩ = _
        rw [h]; exact f.map_act _ s }
  add_assoc := fun f g h => by cases f; cases g; cases h; congr 1; funext x; exact M.add_assoc _ _ _
  zero_add := fun f => by cases f; congr 1; funext x; exact M.zero_add _
  add_zero := fun f => by cases f; congr 1; funext x; exact M.add_zero _
  add_comm := fun f g => by cases f; cases g; congr 1; funext x; exact M.add_comm _ _
  add_neg_cancel := fun f => by cases f; congr 1; funext x; exact M.add_neg_cancel _
  smul_add := fun c f g => by cases f; cases g; congr 1; funext x; exact M.smul_add _ _ _
  add_smul := fun c d f => by cases f; congr 1; funext x; exact M.add_smul _ _ _
  mul_smul := fun c d f => by cases f; congr 1; funext x; exact M.mul_smul _ _ _
  one_smul := fun f => by cases f; congr 1; funext x; exact M.one_smul _
  act_add := fun f g r => by cases f; cases g; congr 1
  add_act := fun f r s => by
    cases f with | mk fn hadd _ _ =>
    congr 1; funext (x : { t : A.carrier // aug.eps t = 0 })
    have h : (⟨A.mul (A.add r s) x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩ : { t // aug.eps t = 0 }) =
        (idealRightMod aug).add ⟨A.mul r x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩
          ⟨A.mul s x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩ :=
      Subtype.ext (A.right_distrib r s x.val)
    change fn ⟨A.mul (A.add r s) x.val, _⟩ = M.add _ _
    rw [h]; exact hadd _ _
  act_mul := fun f r s => by
    cases f with | mk fn _ _ _ =>
    congr 1; funext (x : { t : A.carrier // aug.eps t = 0 })
    have h : (⟨A.mul (A.mul r s) x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩ : { t // aug.eps t = 0 }) =
        ⟨A.mul r (A.mul s x.val), by rw [aug.map_mul, aug.map_mul, x.property, MulZeroClass.mul_zero, MulZeroClass.mul_zero]⟩ :=
      Subtype.ext (A.mul_assoc r s x.val)
    exact congrArg fn h
  act_one := fun f => by
    cases f with | mk fn _ _ _ =>
    congr 1; funext (x : { t : A.carrier // aug.eps t = 0 })
    have h : (⟨A.mul A.one x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩ : { t // aug.eps t = 0 }) = x :=
      Subtype.ext (A.one_mul x.val)
    exact congrArg fn h
  act_smul_left := fun c f r => by cases f; congr 1
  act_smul_right := fun c f r => by
    cases f with | mk fn _ hsmul _ =>
    congr 1; funext (x : { t : A.carrier // aug.eps t = 0 })
    have h : (⟨A.mul (A.smul c r) x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩ : { t // aug.eps t = 0 }) =
        (idealRightMod aug).smul c ⟨A.mul r x.val, by rw [aug.map_mul, x.property, MulZeroClass.mul_zero]⟩ :=
      Subtype.ext (A.smul_mul_left c r x.val).symm
    change fn ⟨A.mul (A.smul c r) x.val, _⟩ = M.smul c _
    rw [h]; exact hsmul c _

/-- Formal expressions for the base-ring tensor product `Hom_A(S, M) ⊗_k S`. -/
inductive PreTensor (k : Type) (V : Type) : Type where
  | zero : PreTensor k V
  | pure : V → k → PreTensor k V
  | add : PreTensor k V → PreTensor k V → PreTensor k V
  | neg : PreTensor k V → PreTensor k V

/-- Congruence relation defining the genuine tensor product `Hom_A(S, M) ⊗_k S` over `k`. -/
inductive TensorRel {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    PreTensor k (homFromSimple aug M).carrier → PreTensor k (homFromSimple aug M).carrier → Prop where
  | refl (x) : TensorRel aug M x x
  | symm {x y} : TensorRel aug M x y → TensorRel aug M y x
  | trans {x y z} : TensorRel aug M x y → TensorRel aug M y z → TensorRel aug M x z
  | add_congr {x1 x2 y1 y2} : TensorRel aug M x1 x2 → TensorRel aug M y1 y2 →
      TensorRel aug M (.add x1 y1) (.add x2 y2)
  | neg_congr {x y} : TensorRel aug M x y → TensorRel aug M (.neg x) (.neg y)
  | add_assoc (x y z) : TensorRel aug M (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : TensorRel aug M (.add .zero x) x
  | add_zero (x) : TensorRel aug M (.add x .zero) x
  | add_comm (x y) : TensorRel aug M (.add x y) (.add y x)
  | add_neg_cancel (x) : TensorRel aug M (.add x (.neg x)) .zero
  | pure_add_left (v1 v2 c) :
      TensorRel aug M (.pure ((homFromSimple aug M).add v1 v2) c) (.add (.pure v1 c) (.pure v2 c))
  | pure_add_right (v c1 c2) :
      TensorRel aug M (.pure v (c1 + c2)) (.add (.pure v c1) (.pure v c2))
  | pure_smul (c v d) :
      TensorRel aug M (.pure ((homFromSimple aug M).smul c v) d) (.pure v (c * d))

/-- Recursive scalar action on `PreTensor`: acts on the `S = k` factor. -/
def preTensorSmul {k : Type} [CommRing k] {V : Type} (c : k) : PreTensor k V → PreTensor k V
  | .zero => .zero
  | .pure v d => .pure v (c * d)
  | .add x y => .add (preTensorSmul c x) (preTensorSmul c y)
  | .neg x => .neg (preTensorSmul c x)

/-- Recursive right `A`-action on `PreTensor`: acts on the `S = k` factor via `ε`. -/
def preTensorAct {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) {V : Type} (r : A.carrier) : PreTensor k V → PreTensor k V
  | .zero => .zero
  | .pure v d => .pure v (d * aug.eps r)
  | .add x y => .add (preTensorAct aug r x) (preTensorAct aug r y)
  | .neg x => .neg (preTensorAct aug r x)

/-- The genuine base-ring tensor product `Hom_A(S, M) ⊗_k S` as a right `A`-module. -/
def tensorSimpleMod {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) : RightMod k A where
  carrier := Quot (TensorRel aug M)
  zero := Quot.mk _ PreTensor.zero
  add := fun x y => Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (TensorRel aug M) (PreTensor.add a b))
      (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl a) h)) y)
    (fun _ _ h => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl b))) x
  neg := Quot.lift (fun x => Quot.mk _ (PreTensor.neg x))
    (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
  smul := fun c => Quot.lift (fun x => Quot.mk _ (preTensorSmul c x))
    (fun _ _ h => Quot.sound (by
      induction h with
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih1 ih2 => exact .trans ih1 ih2
      | add_congr _ _ ih1 ih2 => exact .add_congr ih1 ih2
      | neg_congr _ ih => exact .neg_congr ih
      | add_assoc _ _ _ => exact .add_assoc _ _ _
      | zero_add _ => exact .zero_add _
      | add_zero _ => exact .add_zero _
      | add_comm _ _ => exact .add_comm _ _
      | add_neg_cancel _ => exact .add_neg_cancel _
      | pure_add_left v1 v2 d => exact .pure_add_left v1 v2 (c * d)
      | pure_add_right v d1 d2 =>
        change TensorRel aug M (PreTensor.pure v (c * (d1 + d2))) _
        rw [_root_.mul_add]; exact .pure_add_right v (c * d1) (c * d2)
      | pure_smul c0 v d =>
        change TensorRel aug M (PreTensor.pure ((homFromSimple aug M).smul c0 v) (c * d)) (PreTensor.pure v (c * (c0 * d)))
        rw [← _root_.mul_assoc, _root_.mul_comm c c0, _root_.mul_assoc]
        exact .pure_smul c0 v (c * d)))
  act := fun q r => Quot.lift (fun x => Quot.mk _ (preTensorAct aug r x))
    (fun _ _ h => Quot.sound (by
      induction h with
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih1 ih2 => exact .trans ih1 ih2
      | add_congr _ _ ih1 ih2 => exact .add_congr ih1 ih2
      | neg_congr _ ih => exact .neg_congr ih
      | add_assoc _ _ _ => exact .add_assoc _ _ _
      | zero_add _ => exact .zero_add _
      | add_zero _ => exact .add_zero _
      | add_comm _ _ => exact .add_comm _ _
      | add_neg_cancel _ => exact .add_neg_cancel _
      | pure_add_left v1 v2 d => exact .pure_add_left v1 v2 (d * aug.eps r)
      | pure_add_right v d1 d2 =>
        change TensorRel aug M (PreTensor.pure v ((d1 + d2) * aug.eps r)) _
        rw [_root_.add_mul]; exact .pure_add_right v (d1 * aug.eps r) (d2 * aug.eps r)
      | pure_smul c0 v d =>
        change TensorRel aug M (PreTensor.pure ((homFromSimple aug M).smul c0 v) (d * aug.eps r))
          (PreTensor.pure v (c0 * d * aug.eps r))
        rw [_root_.mul_assoc]; exact .pure_smul c0 v (d * aug.eps r))) q
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c => exact Quot.sound (.add_assoc a b c)
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ a => exact Quot.sound (.zero_add a)
  add_zero := fun x => by
    induction x using Quot.ind with
    | _ a => exact Quot.sound (.add_zero a)
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact Quot.sound (.add_comm a b)
  add_neg_cancel := fun x => by
    induction x using Quot.ind with
    | _ a => exact Quot.sound (.add_neg_cancel a)
  smul_add := fun c x y => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => rfl
  add_smul := fun c d x => by
    have hadd : ∀ {a1 a2 b1 b2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) b1 = Quot.mk (TensorRel aug M) b2 →
        Quot.mk (TensorRel aug M) (PreTensor.add a1 b1) = Quot.mk (TensorRel aug M) (PreTensor.add a2 b2) := by
      intro a1 a2 b1 b2 ha hb
      let f : Quot (TensorRel aug M) → Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        fun p q => Quot.lift
          (fun u => Quot.lift (fun v => Quot.mk (TensorRel aug M) (PreTensor.add u v))
            (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl u) h)) q)
          (fun _ _ h => by
            induction q using Quot.ind with
            | _ v => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl v))) p
      change f (Quot.mk _ a1) (Quot.mk _ b1) = f (Quot.mk _ a2) (Quot.mk _ b2)
      rw [ha, hb]
    have hneg : ∀ {a1 a2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) (PreTensor.neg a1) = Quot.mk (TensorRel aug M) (PreTensor.neg a2) := by
      intro a1 a2 ha
      let g : Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        Quot.lift (fun u => Quot.mk (TensorRel aug M) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      change g (Quot.mk _ a1) = g (Quot.mk _ a2)
      rw [ha]
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => exact Quot.sound (.symm (.add_zero .zero))
      | pure v e =>
        change Quot.mk (TensorRel aug M) (PreTensor.pure v ((c + d) * e)) = _
        rw [_root_.add_mul]; exact Quot.sound (.pure_add_right v (c * e) (d * e))
      | add u w ihu ihw =>
        refine (hadd ihu ihw).trans (Quot.sound ?_)
        exact .trans (.add_assoc _ _ _)
          (.trans (.add_congr (.refl _) (.trans (.symm (.add_assoc _ _ _))
            (.trans (.add_congr (.add_comm _ _) (.refl _)) (.add_assoc _ _ _))))
            (.symm (.add_assoc _ _ _)))
      | neg u ihu =>
        refine (hneg ihu).trans (Quot.sound ?_)
        have hsum : TensorRel aug M
            (.add (.add (preTensorSmul c u) (preTensorSmul d u))
                  (.add (.neg (preTensorSmul c u)) (.neg (preTensorSmul d u)))) .zero :=
          .trans (.add_assoc _ _ _)
            (.trans (.add_congr (.refl _) (.trans (.symm (.add_assoc _ _ _))
              (.trans (.add_congr (.add_comm _ _) (.refl _))
                (.trans (.add_assoc _ _ _)
                  (.trans (.add_congr (.refl _) (.add_neg_cancel _)) (.add_zero _))))))
              (.add_neg_cancel _))
        exact .trans (.symm (.add_zero _))
          (.trans (.add_congr (.refl _) (.symm hsum))
            (.trans (.symm (.add_assoc _ _ _))
              (.trans (.add_congr (.trans (.add_comm _ _) (.add_neg_cancel _)) (.refl _))
                (.zero_add _))))
  mul_smul := fun c d x => by
    have hadd : ∀ {a1 a2 b1 b2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) b1 = Quot.mk (TensorRel aug M) b2 →
        Quot.mk (TensorRel aug M) (PreTensor.add a1 b1) = Quot.mk (TensorRel aug M) (PreTensor.add a2 b2) := by
      intro a1 a2 b1 b2 ha hb
      let f : Quot (TensorRel aug M) → Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        fun p q => Quot.lift
          (fun u => Quot.lift (fun v => Quot.mk (TensorRel aug M) (PreTensor.add u v))
            (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl u) h)) q)
          (fun _ _ h => by
            induction q using Quot.ind with
            | _ v => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl v))) p
      change f (Quot.mk _ a1) (Quot.mk _ b1) = f (Quot.mk _ a2) (Quot.mk _ b2)
      rw [ha, hb]
    have hneg : ∀ {a1 a2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) (PreTensor.neg a1) = Quot.mk (TensorRel aug M) (PreTensor.neg a2) := by
      intro a1 a2 ha
      let g : Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        Quot.lift (fun u => Quot.mk (TensorRel aug M) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      change g (Quot.mk _ a1) = g (Quot.mk _ a2)
      rw [ha]
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => rfl
      | pure v e =>
        change Quot.mk (TensorRel aug M) (PreTensor.pure v ((c * d) * e)) =
          Quot.mk (TensorRel aug M) (PreTensor.pure v (c * (d * e)))
        rw [_root_.mul_assoc]
      | add u w ihu ihw => exact hadd ihu ihw
      | neg u ihu => exact hneg ihu
  one_smul := fun x => by
    have hadd : ∀ {a1 a2 b1 b2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) b1 = Quot.mk (TensorRel aug M) b2 →
        Quot.mk (TensorRel aug M) (PreTensor.add a1 b1) = Quot.mk (TensorRel aug M) (PreTensor.add a2 b2) := by
      intro a1 a2 b1 b2 ha hb
      let f : Quot (TensorRel aug M) → Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        fun p q => Quot.lift
          (fun u => Quot.lift (fun v => Quot.mk (TensorRel aug M) (PreTensor.add u v))
            (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl u) h)) q)
          (fun _ _ h => by
            induction q using Quot.ind with
            | _ v => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl v))) p
      change f (Quot.mk _ a1) (Quot.mk _ b1) = f (Quot.mk _ a2) (Quot.mk _ b2)
      rw [ha, hb]
    have hneg : ∀ {a1 a2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) (PreTensor.neg a1) = Quot.mk (TensorRel aug M) (PreTensor.neg a2) := by
      intro a1 a2 ha
      let g : Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        Quot.lift (fun u => Quot.mk (TensorRel aug M) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      change g (Quot.mk _ a1) = g (Quot.mk _ a2)
      rw [ha]
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => rfl
      | pure v e =>
        change Quot.mk (TensorRel aug M) (PreTensor.pure v (1 * e)) =
          Quot.mk (TensorRel aug M) (PreTensor.pure v e)
        rw [_root_.one_mul]
      | add u w ihu ihw => exact hadd ihu ihw
      | neg u ihu => exact hneg ihu
  act_add := fun x y r => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => rfl
  add_act := fun x r s => by
    have hadd : ∀ {a1 a2 b1 b2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) b1 = Quot.mk (TensorRel aug M) b2 →
        Quot.mk (TensorRel aug M) (PreTensor.add a1 b1) = Quot.mk (TensorRel aug M) (PreTensor.add a2 b2) := by
      intro a1 a2 b1 b2 ha hb
      let f : Quot (TensorRel aug M) → Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        fun p q => Quot.lift
          (fun u => Quot.lift (fun v => Quot.mk (TensorRel aug M) (PreTensor.add u v))
            (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl u) h)) q)
          (fun _ _ h => by
            induction q using Quot.ind with
            | _ v => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl v))) p
      change f (Quot.mk _ a1) (Quot.mk _ b1) = f (Quot.mk _ a2) (Quot.mk _ b2)
      rw [ha, hb]
    have hneg : ∀ {a1 a2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) (PreTensor.neg a1) = Quot.mk (TensorRel aug M) (PreTensor.neg a2) := by
      intro a1 a2 ha
      let g : Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        Quot.lift (fun u => Quot.mk (TensorRel aug M) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      change g (Quot.mk _ a1) = g (Quot.mk _ a2)
      rw [ha]
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => exact Quot.sound (.symm (.add_zero .zero))
      | pure v e =>
        change Quot.mk (TensorRel aug M) (PreTensor.pure v (e * aug.eps (A.add r s))) = _
        rw [aug.map_add, _root_.mul_add]; exact Quot.sound (.pure_add_right v _ _)
      | add u w ihu ihw =>
        refine (hadd ihu ihw).trans (Quot.sound ?_)
        exact .trans (.add_assoc _ _ _)
          (.trans (.add_congr (.refl _) (.trans (.symm (.add_assoc _ _ _))
            (.trans (.add_congr (.add_comm _ _) (.refl _)) (.add_assoc _ _ _))))
            (.symm (.add_assoc _ _ _)))
      | neg u ihu =>
        refine (hneg ihu).trans (Quot.sound ?_)
        have hsum : TensorRel aug M
            (.add (.add (preTensorAct aug r u) (preTensorAct aug s u))
                  (.add (.neg (preTensorAct aug r u)) (.neg (preTensorAct aug s u)))) .zero :=
          .trans (.add_assoc _ _ _)
            (.trans (.add_congr (.refl _) (.trans (.symm (.add_assoc _ _ _))
              (.trans (.add_congr (.add_comm _ _) (.refl _))
                (.trans (.add_assoc _ _ _)
                  (.trans (.add_congr (.refl _) (.add_neg_cancel _)) (.add_zero _))))))
              (.add_neg_cancel _))
        exact .trans (.symm (.add_zero _))
          (.trans (.add_congr (.refl _) (.symm hsum))
            (.trans (.symm (.add_assoc _ _ _))
              (.trans (.add_congr (.trans (.add_comm _ _) (.add_neg_cancel _)) (.refl _))
                (.zero_add _))))
  act_mul := fun x r s => by
    have hadd : ∀ {a1 a2 b1 b2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) b1 = Quot.mk (TensorRel aug M) b2 →
        Quot.mk (TensorRel aug M) (PreTensor.add a1 b1) = Quot.mk (TensorRel aug M) (PreTensor.add a2 b2) := by
      intro a1 a2 b1 b2 ha hb
      let f : Quot (TensorRel aug M) → Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        fun p q => Quot.lift
          (fun u => Quot.lift (fun v => Quot.mk (TensorRel aug M) (PreTensor.add u v))
            (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl u) h)) q)
          (fun _ _ h => by
            induction q using Quot.ind with
            | _ v => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl v))) p
      change f (Quot.mk _ a1) (Quot.mk _ b1) = f (Quot.mk _ a2) (Quot.mk _ b2)
      rw [ha, hb]
    have hneg : ∀ {a1 a2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) (PreTensor.neg a1) = Quot.mk (TensorRel aug M) (PreTensor.neg a2) := by
      intro a1 a2 ha
      let g : Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        Quot.lift (fun u => Quot.mk (TensorRel aug M) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      change g (Quot.mk _ a1) = g (Quot.mk _ a2)
      rw [ha]
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => rfl
      | pure v e =>
        change Quot.mk (TensorRel aug M) (PreTensor.pure v (e * aug.eps (A.mul r s))) =
          Quot.mk (TensorRel aug M) (PreTensor.pure v (e * aug.eps r * aug.eps s))
        rw [aug.map_mul, _root_.mul_assoc]
      | add u w ihu ihw => exact hadd ihu ihw
      | neg u ihu => exact hneg ihu
  act_one := fun x => by
    have hadd : ∀ {a1 a2 b1 b2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) b1 = Quot.mk (TensorRel aug M) b2 →
        Quot.mk (TensorRel aug M) (PreTensor.add a1 b1) = Quot.mk (TensorRel aug M) (PreTensor.add a2 b2) := by
      intro a1 a2 b1 b2 ha hb
      let f : Quot (TensorRel aug M) → Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        fun p q => Quot.lift
          (fun u => Quot.lift (fun v => Quot.mk (TensorRel aug M) (PreTensor.add u v))
            (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl u) h)) q)
          (fun _ _ h => by
            induction q using Quot.ind with
            | _ v => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl v))) p
      change f (Quot.mk _ a1) (Quot.mk _ b1) = f (Quot.mk _ a2) (Quot.mk _ b2)
      rw [ha, hb]
    have hneg : ∀ {a1 a2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) (PreTensor.neg a1) = Quot.mk (TensorRel aug M) (PreTensor.neg a2) := by
      intro a1 a2 ha
      let g : Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        Quot.lift (fun u => Quot.mk (TensorRel aug M) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      change g (Quot.mk _ a1) = g (Quot.mk _ a2)
      rw [ha]
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => rfl
      | pure v e =>
        change Quot.mk (TensorRel aug M) (PreTensor.pure v (e * aug.eps A.one)) =
          Quot.mk (TensorRel aug M) (PreTensor.pure v e)
        rw [aug.map_one, _root_.mul_one]
      | add u w ihu ihw => exact hadd ihu ihw
      | neg u ihu => exact hneg ihu
  act_smul_left := fun c x r => by
    have hadd : ∀ {a1 a2 b1 b2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) b1 = Quot.mk (TensorRel aug M) b2 →
        Quot.mk (TensorRel aug M) (PreTensor.add a1 b1) = Quot.mk (TensorRel aug M) (PreTensor.add a2 b2) := by
      intro a1 a2 b1 b2 ha hb
      let f : Quot (TensorRel aug M) → Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        fun p q => Quot.lift
          (fun u => Quot.lift (fun v => Quot.mk (TensorRel aug M) (PreTensor.add u v))
            (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl u) h)) q)
          (fun _ _ h => by
            induction q using Quot.ind with
            | _ v => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl v))) p
      change f (Quot.mk _ a1) (Quot.mk _ b1) = f (Quot.mk _ a2) (Quot.mk _ b2)
      rw [ha, hb]
    have hneg : ∀ {a1 a2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) (PreTensor.neg a1) = Quot.mk (TensorRel aug M) (PreTensor.neg a2) := by
      intro a1 a2 ha
      let g : Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        Quot.lift (fun u => Quot.mk (TensorRel aug M) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      change g (Quot.mk _ a1) = g (Quot.mk _ a2)
      rw [ha]
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => rfl
      | pure v e =>
        change Quot.mk (TensorRel aug M) (PreTensor.pure v (c * e * aug.eps r)) =
          Quot.mk (TensorRel aug M) (PreTensor.pure v (c * (e * aug.eps r)))
        rw [_root_.mul_assoc]
      | add u w ihu ihw => exact hadd ihu ihw
      | neg u ihu => exact hneg ihu
  act_smul_right := fun c x r => by
    have hadd : ∀ {a1 a2 b1 b2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) b1 = Quot.mk (TensorRel aug M) b2 →
        Quot.mk (TensorRel aug M) (PreTensor.add a1 b1) = Quot.mk (TensorRel aug M) (PreTensor.add a2 b2) := by
      intro a1 a2 b1 b2 ha hb
      let f : Quot (TensorRel aug M) → Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        fun p q => Quot.lift
          (fun u => Quot.lift (fun v => Quot.mk (TensorRel aug M) (PreTensor.add u v))
            (fun _ _ h => Quot.sound (TensorRel.add_congr (TensorRel.refl u) h)) q)
          (fun _ _ h => by
            induction q using Quot.ind with
            | _ v => exact Quot.sound (TensorRel.add_congr h (TensorRel.refl v))) p
      change f (Quot.mk _ a1) (Quot.mk _ b1) = f (Quot.mk _ a2) (Quot.mk _ b2)
      rw [ha, hb]
    have hneg : ∀ {a1 a2 : PreTensor k (homFromSimple aug M).carrier},
        Quot.mk (TensorRel aug M) a1 = Quot.mk (TensorRel aug M) a2 →
        Quot.mk (TensorRel aug M) (PreTensor.neg a1) = Quot.mk (TensorRel aug M) (PreTensor.neg a2) := by
      intro a1 a2 ha
      let g : Quot (TensorRel aug M) → Quot (TensorRel aug M) :=
        Quot.lift (fun u => Quot.mk (TensorRel aug M) (PreTensor.neg u))
          (fun _ _ h => Quot.sound (TensorRel.neg_congr h))
      change g (Quot.mk _ a1) = g (Quot.mk _ a2)
      rw [ha]
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => rfl
      | pure v e =>
        change Quot.mk (TensorRel aug M) (PreTensor.pure v (e * aug.eps (A.smul c r))) =
          Quot.mk (TensorRel aug M) (PreTensor.pure v (c * (e * aug.eps r)))
        rw [aug.map_smul, ← _root_.mul_assoc, _root_.mul_comm e c, _root_.mul_assoc]
      | add u w ihu ihw => exact hadd ihu ihw
      | neg u ihu => exact hneg ihu

/-- Recursive evaluation of a formal tensor `φ ⊗ c ↦ φ(c)` in `M`. -/
def preTensorEval {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    PreTensor k (homFromSimple aug M).carrier → M.carrier
  | .zero => M.zero
  | .pure f c => f.toFun c
  | .add x y => M.add (preTensorEval aug M x) (preTensorEval aug M y)
  | .neg x => M.neg (preTensorEval aug M x)

/-- The Seidel-Thomas evaluation homomorphism `ev : Hom_A(S, M) ⊗_k S → M`, `φ ⊗ c ↦ φ(c)`. -/
def evalHom {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    RightModHom (tensorSimpleMod aug M) M where
  toFun := Quot.lift (preTensorEval aug M) (fun _ _ h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => exact congrArg₂ M.add ih1 ih2
    | neg_congr _ ih => exact congrArg M.neg ih
    | add_assoc _ _ _ => exact M.add_assoc _ _ _
    | zero_add _ => exact M.zero_add _
    | add_zero _ => exact M.add_zero _
    | add_comm _ _ => exact M.add_comm _ _
    | add_neg_cancel _ => exact M.add_neg_cancel _
    | pure_add_left _ _ _ => rfl
    | pure_add_right v c1 c2 => exact v.map_add c1 c2
    | pure_smul c v d => exact (v.map_smul c d).symm)
  map_add := fun x y => by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => rfl
  map_smul := fun c x => by
    induction x using Quot.ind with
    | _ a =>
    induction a with
    | zero =>
      change M.zero = M.smul c M.zero
      have h1 := M.smul_add c M.zero M.zero; rw [M.add_zero] at h1
      have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
      rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
      exact h2
    | pure v d => exact v.map_smul c d
    | add u w ihu ihw =>
      exact (congrArg₂ M.add ihu ihw).trans (M.smul_add c _ _).symm
    | neg u ihu =>
      refine (congrArg M.neg ihu).trans ?_
      have h0 : M.smul c M.zero = M.zero := by
        have h1 := M.smul_add c M.zero M.zero; rw [M.add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2.symm
      have hsum : M.add (M.smul c (preTensorEval aug M u)) (M.smul c (M.neg (preTensorEval aug M u))) = M.zero := by
        rw [← M.smul_add, M.add_neg_cancel, h0]
      have h2 := congrArg (M.add (M.neg (M.smul c (preTensorEval aug M u)))) hsum
      rw [← M.add_assoc, M.add_comm (M.neg _) (M.smul _ _), M.add_neg_cancel, M.zero_add, M.add_zero] at h2
      exact h2.symm
  map_act := fun x r => by
    induction x using Quot.ind with
    | _ a =>
    induction a with
    | zero =>
      change M.zero = M.act M.zero r
      have h1 := M.act_add M.zero M.zero r; rw [M.add_zero] at h1
      have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
      rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
      exact h2
    | pure v d => exact v.map_act d r
    | add u w ihu ihw =>
      exact (congrArg₂ M.add ihu ihw).trans (M.act_add _ _ r).symm
    | neg u ihu =>
      refine (congrArg M.neg ihu).trans ?_
      have h0 : M.act M.zero r = M.zero := by
        have h1 := M.act_add M.zero M.zero r; rw [M.add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2.symm
      have hsum : M.add (M.act (preTensorEval aug M u) r) (M.act (M.neg (preTensorEval aug M u)) r) = M.zero := by
        rw [← M.act_add, M.add_neg_cancel, h0]
      have h2 := congrArg (M.add (M.neg (M.act (preTensorEval aug M u) r))) hsum
      rw [← M.add_assoc, M.add_comm (M.neg _) (M.act _ _), M.add_neg_cancel, M.zero_add, M.add_zero] at h2
      exact h2.symm

/-- Precomposition along `ε : A → S`: `ε* : Hom_A(S, M) → Hom_A(A, M)`. -/
def epsPullHom {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    RightModHom (homFromSimple aug M) (homFromReg A M) where
  toFun := fun φ =>
    { toFun := fun (r : A.carrier) => φ.toFun (aug.eps r)
      map_add := fun (x y : A.carrier) => by
        change φ.toFun (aug.eps (A.add x y)) = M.add (φ.toFun (aug.eps x)) (φ.toFun (aug.eps y))
        rw [aug.map_add]; exact φ.map_add (aug.eps x) (aug.eps y)
      map_smul := fun c (x : A.carrier) => by
        change φ.toFun (aug.eps (A.smul c x)) = M.smul c (φ.toFun (aug.eps x))
        rw [aug.map_smul]; exact φ.map_smul c (aug.eps x)
      map_act := fun (x : A.carrier) s => by
        change φ.toFun (aug.eps (A.mul x s)) = M.act (φ.toFun (aug.eps x)) s
        rw [aug.map_mul]; exact φ.map_act (aug.eps x) s }
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun φ r => by
    change ({ toFun := fun (x : A.carrier) => φ.toFun (aug.eps r * aug.eps x), map_add := _, map_smul := _, map_act := _ } : RightModHom (regRightMod A) M) =
      { toFun := fun (x : A.carrier) => φ.toFun (aug.eps (A.mul r x)), map_add := _, map_smul := _, map_act := _ }
    congr 1; funext (x : A.carrier)
    exact congrArg φ.toFun (aug.map_mul r x).symm

/-- Restriction along `ι : I ↪ A`: `ι* : Hom_A(A, M) → Hom_A(I, M)`. -/
def iotaPullHom {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    RightModHom (homFromReg A M) (homFromIdeal aug M) where
  toFun := fun φ =>
    { toFun := fun x => φ.toFun x.val
      map_add := fun x y => φ.map_add x.val y.val
      map_smul := fun c x => φ.map_smul c x.val
      map_act := fun x r => φ.map_act x.val r }
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun _ _ => rfl

/-- Postcomposition on `Hom_A(I, -)` induced by a morphism `g : M → N`. -/
def homFromIdealMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) {M N : RightMod k A} (g : RightModHom M N) :
    RightModHom (homFromIdeal aug M) (homFromIdeal aug N) where
  toFun := fun φ =>
    { toFun := fun x => g.toFun (φ.toFun x)
      map_add := fun x y => by rw [φ.map_add, g.map_add]
      map_smul := fun c x => by rw [φ.map_smul, g.map_smul]
      map_act := fun x r => by rw [φ.map_act, g.map_act] }
  map_add := fun φ ψ => by congr 1; funext x; exact g.map_add _ _
  map_smul := fun c φ => by congr 1; funext x; exact g.map_smul c _
  map_act := fun _ _ => rfl

/-- Postcomposition on `Hom_A(S, -)` induced by a morphism `g : M → N`. -/
def homFromSimpleMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) {M N : RightMod k A} (g : RightModHom M N) :
    RightModHom (homFromSimple aug M) (homFromSimple aug N) where
  toFun := fun φ =>
    { toFun := fun x => g.toFun (φ.toFun x)
      map_add := fun x y => by rw [φ.map_add, g.map_add]
      map_smul := fun c x => by rw [φ.map_smul, g.map_smul]
      map_act := fun x r => by rw [φ.map_act, g.map_act] }
  map_add := fun φ ψ => by congr 1; funext x; exact g.map_add _ _
  map_smul := fun c φ => by congr 1; funext x; exact g.map_smul c _
  map_act := fun _ _ => rfl

/-- Postcomposition on `Hom_A(A, -)` induced by a morphism `g : M → N`. -/
def homFromRegMap {k : Type} [CommRing k] (A : KAlg k) {M N : RightMod k A} (g : RightModHom M N) :
    RightModHom (homFromReg A M) (homFromReg A N) where
  toFun := fun φ =>
    { toFun := fun x => g.toFun (φ.toFun x)
      map_add := fun x y => by rw [φ.map_add, g.map_add]
      map_smul := fun c x => by rw [φ.map_smul, g.map_smul]
      map_act := fun x r => by rw [φ.map_act, g.map_act] }
  map_add := fun φ ψ => by congr 1; funext x; exact g.map_add _ _
  map_smul := fun c φ => by congr 1; funext x; exact g.map_smul c _
  map_act := fun _ _ => rfl

/-- Functorial action on formal tensors `PreTensor` induced by `g : M → N`. -/
def preTensorMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) {M N : RightMod k A} (g : RightModHom M N) :
    PreTensor k (homFromSimple aug M).carrier → PreTensor k (homFromSimple aug N).carrier
  | .zero => .zero
  | .pure v c => .pure ((homFromSimpleMap aug g).toFun v) c
  | .add x y => .add (preTensorMap aug g x) (preTensorMap aug g y)
  | .neg x => .neg (preTensorMap aug g x)

/-- Functorial map `Hom_A(S, M) ⊗_k S → Hom_A(S, N) ⊗_k S` induced by `g : M → N`. -/
def tensorSimpleMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) {M N : RightMod k A} (g : RightModHom M N) :
    RightModHom (tensorSimpleMod aug M) (tensorSimpleMod aug N) where
  toFun := Quot.lift (fun x => Quot.mk _ (preTensorMap aug g x))
    (fun _ _ h => Quot.sound (by
      induction h with
      | refl _ => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih1 ih2 => exact .trans ih1 ih2
      | add_congr _ _ ih1 ih2 => exact .add_congr ih1 ih2
      | neg_congr _ ih => exact .neg_congr ih
      | add_assoc _ _ _ => exact .add_assoc _ _ _
      | zero_add _ => exact .zero_add _
      | add_zero _ => exact .add_zero _
      | add_comm _ _ => exact .add_comm _ _
      | add_neg_cancel _ => exact .add_neg_cancel _
      | pure_add_left v1 v2 c =>
        change TensorRel aug N (PreTensor.pure ((homFromSimpleMap aug g).toFun ((homFromSimple aug M).add v1 v2)) c) _
        rw [(homFromSimpleMap aug g).map_add]; exact .pure_add_left _ _ c
      | pure_add_right v c1 c2 => exact .pure_add_right _ c1 c2
      | pure_smul c v d =>
        change TensorRel aug N (PreTensor.pure ((homFromSimpleMap aug g).toFun ((homFromSimple aug M).smul c v)) d) _
        rw [(homFromSimpleMap aug g).map_smul]; exact .pure_smul c _ d))
  map_add := fun x y => by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => rfl
  map_smul := fun c x => by
    induction x using Quot.ind with
    | _ a =>
    induction a with
    | zero => rfl
    | pure v d => rfl
    | add u w ihu ihw => exact congrArg₂ (tensorSimpleMod aug N).add ihu ihw
    | neg u ihu => exact congrArg (tensorSimpleMod aug N).neg ihu
  map_act := fun x r => by
    induction x using Quot.ind with
    | _ a =>
    induction a with
    | zero => rfl
    | pure v d => rfl
    | add u w ihu ihw => exact congrArg₂ (tensorSimpleMod aug N).add ihu ihw
    | neg u ihu => exact congrArg (tensorSimpleMod aug N).neg ihu

/-- A `ℤ`-graded cochain complex of right `A`-modules. -/
structure CochainComplex (k : Type) [CommRing k] (A : KAlg k) where
  obj : Int → RightMod k A
  d : ∀ n : Int, RightModHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).carrier), (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A morphism of cochain complexes of right `A`-modules. -/
structure CochainMap {k : Type} [CommRing k] {A : KAlg k}
    (C D : CochainComplex k A) where
  f : ∀ n : Int, RightModHom (C.obj n) (D.obj n)
  comm : ∀ (n : Int) (x : (C.obj n).carrier),
    (f (n + 1)).toFun ((C.d n).toFun x) = (D.d n).toFun ((f n).toFun x)

/-- An isomorphism of cochain complexes of right `A`-modules. -/
structure CochainIso {k : Type} [CommRing k] {A : KAlg k}
    (C D : CochainComplex k A) where
  toMap : CochainMap C D
  invMap : CochainMap D C
  left_inv : ∀ (n : Int) (x : (C.obj n).carrier), (invMap.f n).toFun ((toMap.f n).toFun x) = x
  right_inv : ∀ (n : Int) (y : (D.obj n).carrier), (toMap.f n).toFun ((invMap.f n).toFun y) = y

/-- Direct sum `M ⊕ N` of two right `A`-modules. -/
def directSumMod {k : Type} [CommRing k] {A : KAlg k}
    (M N : RightMod k A) : RightMod k A where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add := fun p q => (M.add p.1 q.1, N.add p.2 q.2)
  neg := fun p => (M.neg p.1, N.neg p.2)
  smul := fun c p => (M.smul c p.1, N.smul c p.2)
  act := fun p r => (M.act p.1 r, N.act p.2 r)
  add_assoc := fun x y z => Prod.ext (M.add_assoc x.1 y.1 z.1) (N.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (M.zero_add x.1) (N.zero_add x.2)
  add_zero := fun x => Prod.ext (M.add_zero x.1) (N.add_zero x.2)
  add_comm := fun x y => Prod.ext (M.add_comm x.1 y.1) (N.add_comm x.2 y.2)
  add_neg_cancel := fun x => Prod.ext (M.add_neg_cancel x.1) (N.add_neg_cancel x.2)
  smul_add := fun c x y => Prod.ext (M.smul_add c x.1 y.1) (N.smul_add c x.2 y.2)
  add_smul := fun c d x => Prod.ext (M.add_smul c d x.1) (N.add_smul c d x.2)
  mul_smul := fun c d x => Prod.ext (M.mul_smul c d x.1) (N.mul_smul c d x.2)
  one_smul := fun x => Prod.ext (M.one_smul x.1) (N.one_smul x.2)
  act_add := fun x y r => Prod.ext (M.act_add x.1 y.1 r) (N.act_add x.2 y.2 r)
  add_act := fun x r s => Prod.ext (M.add_act x.1 r s) (N.add_act x.2 r s)
  act_mul := fun x r s => Prod.ext (M.act_mul x.1 r s) (N.act_mul x.2 r s)
  act_one := fun x => Prod.ext (M.act_one x.1) (N.act_one x.2)
  act_smul_left := fun c x r => Prod.ext (M.act_smul_left c x.1 r) (N.act_smul_left c x.2 r)
  act_smul_right := fun c x r => Prod.ext (M.act_smul_right c x.1 r) (N.act_smul_right c x.2 r)

/-- Shift `C[1]` of a cochain complex, with `(C[1])^n = C^{n+1}` and `d_{C[1]}^n = -d_C^{n+1}`. -/
def shiftComplex {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) : CochainComplex k A where
  obj := fun n => C.obj (n + 1)
  d := fun n =>
    { toFun := fun x => (C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun x)
      map_add := fun x y => by
        rw [(C.d (n + 1)).map_add]
        let M := C.obj (n + 1 + 1)
        let a := (C.d (n + 1)).toFun x
        let b := (C.d (n + 1)).toFun y
        have h : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc b, M.add_comm b, M.add_assoc (M.neg a),
              M.add_neg_cancel, M.add_zero, M.add_neg_cancel]
        have h2 := congrArg (M.add (M.neg (M.add a b))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.add _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm
      map_smul := fun c x => by
        rw [(C.d (n + 1)).map_smul]
        let M := C.obj (n + 1 + 1)
        let a := (C.d (n + 1)).toFun x
        have h0 : M.smul c M.zero = M.zero := by
          have h1 := M.smul_add c M.zero M.zero; rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h : M.add (M.smul c a) (M.smul c (M.neg a)) = M.zero := by
          rw [← M.smul_add, M.add_neg_cancel, h0]
        have h2 := congrArg (M.add (M.neg (M.smul c a))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.smul _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm
      map_act := fun x r => by
        rw [(C.d (n + 1)).map_act]
        let M := C.obj (n + 1 + 1)
        let a := (C.d (n + 1)).toFun x
        have h0 : M.act M.zero r = M.zero := by
          have h1 := M.act_add M.zero M.zero r; rw [M.add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h : M.add (M.act a r) (M.act (M.neg a) r) = M.zero := by
          rw [← M.act_add, M.add_neg_cancel, h0]
        have h2 := congrArg (M.add (M.neg (M.act a r))) h
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.act _ _), M.add_neg_cancel,
            M.zero_add, M.add_zero] at h2
        exact h2.symm }
  d_sq := fun n x => by
    let M := C.obj (n + 1 + 1 + 1)
    have hd0 : (C.d (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).zero) = M.zero := by
      have h1 := (C.d (n + 1 + 1)).map_add (C.obj (n + 1 + 1)).zero (C.obj (n + 1 + 1)).zero
      rw [(C.obj (n + 1 + 1)).add_zero] at h1
      have h2 := congrArg (fun z => M.add z (M.neg ((C.d (n + 1 + 1)).toFun (C.obj (n + 1 + 1)).zero))) h1
      rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
      exact h2.symm
    have hneg : (C.d (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun x)) = M.zero := by
      have h1 := (C.d (n + 1 + 1)).map_add ((C.d (n + 1)).toFun x) ((C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun x))
      rw [(C.obj (n + 1 + 1)).add_neg_cancel, hd0, C.d_sq, M.zero_add] at h1
      exact h1.symm
    change M.neg ((C.d (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun x))) = M.zero
    rw [hneg]
    have h := M.zero_add (M.neg M.zero)
    rw [M.add_neg_cancel] at h
    exact h.symm

/-- The mapping cone `Cone(f)` of a cochain map `f : C → D`, with
    `Cone(f)^n = C^{n+1} ⊕ D^n` and `d(a, b) = (-d_C(a), f(a) + d_D(b))`. -/
def mappingCone {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) : CochainComplex k A where
  obj := fun n => directSumMod (C.obj (n + 1)) (D.obj n)
  d := fun n =>
    { toFun := fun p =>
        ((shiftComplex C).d n |>.toFun p.1,
         (D.obj (n + 1)).add ((f.f (n + 1)).toFun p.1) ((D.d n).toFun p.2))
      map_add := fun p q => by
        apply Prod.ext
        · exact ((shiftComplex C).d n).map_add p.1 q.1
        · let M := D.obj (n + 1)
          change M.add ((f.f (n + 1)).toFun ((C.obj (n + 1)).add p.1 q.1)) ((D.d n).toFun ((D.obj n).add p.2 q.2)) = _
          rw [(f.f (n + 1)).map_add, (D.d n).map_add]
          exact (M.add_assoc _ _ _).trans
            ((congrArg (M.add _) ((M.add_assoc _ _ _).symm.trans
              ((congrArg (fun z => M.add z _) (M.add_comm _ _)).trans
                (M.add_assoc _ _ _)))).trans (M.add_assoc _ _ _).symm)
      map_smul := fun c p => by
        apply Prod.ext
        · exact ((shiftComplex C).d n).map_smul c p.1
        · change (D.obj (n + 1)).add ((f.f (n + 1)).toFun ((C.obj (n + 1)).smul c p.1)) ((D.d n).toFun ((D.obj n).smul c p.2)) =
            (D.obj (n + 1)).smul c ((D.obj (n + 1)).add ((f.f (n + 1)).toFun p.1) ((D.d n).toFun p.2))
          rw [(f.f (n + 1)).map_smul, (D.d n).map_smul, (D.obj (n + 1)).smul_add]
      map_act := fun p r => by
        apply Prod.ext
        · exact ((shiftComplex C).d n).map_act p.1 r
        · change (D.obj (n + 1)).add ((f.f (n + 1)).toFun ((C.obj (n + 1)).act p.1 r)) ((D.d n).toFun ((D.obj n).act p.2 r)) =
            (D.obj (n + 1)).act ((D.obj (n + 1)).add ((f.f (n + 1)).toFun p.1) ((D.d n).toFun p.2)) r
          rw [(f.f (n + 1)).map_act, (D.d n).map_act, (D.obj (n + 1)).act_add] }
  d_sq := fun n p => by
    apply Prod.ext
    · exact (shiftComplex C).d_sq n p.1
    · let M := D.obj (n + 1 + 1)
      have hfneg : (f.f (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun p.1)) =
          M.neg ((f.f (n + 1 + 1)).toFun ((C.d (n + 1)).toFun p.1)) := by
        have hf0 : (f.f (n + 1 + 1)).toFun (C.obj (n + 1 + 1)).zero = M.zero := by
          have h1 := (f.f (n + 1 + 1)).map_add (C.obj (n + 1 + 1)).zero (C.obj (n + 1 + 1)).zero
          rw [(C.obj (n + 1 + 1)).add_zero] at h1
          have h2 := congrArg (fun z => M.add z (M.neg ((f.f (n + 1 + 1)).toFun (C.obj (n + 1 + 1)).zero))) h1
          rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
          exact h2.symm
        have h1 := (f.f (n + 1 + 1)).map_add ((C.d (n + 1)).toFun p.1)
          ((C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun p.1))
        rw [(C.obj (n + 1 + 1)).add_neg_cancel, hf0] at h1
        have h2 := congrArg (M.add (M.neg ((f.f (n + 1 + 1)).toFun ((C.d (n + 1)).toFun p.1)))) h1.symm
        rw [← M.add_assoc, M.add_comm (M.neg _) _, M.add_neg_cancel, M.zero_add, M.add_zero] at h2
        exact h2
      change M.add ((f.f (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun p.1)))
          ((D.d (n + 1)).toFun ((D.obj (n + 1)).add ((f.f (n + 1)).toFun p.1) ((D.d n).toFun p.2))) = M.zero
      rw [hfneg, (D.d (n + 1)).map_add, D.d_sq, M.add_zero, f.comm, M.add_comm, M.add_neg_cancel]

/-- Canonical inclusion `in₂ : D → Cone(f)` of the mapping cone triangle. -/
def coneIn2 {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) :
    CochainMap D (mappingCone f) where
  f := fun n =>
    { toFun := fun b => ((C.obj (n + 1)).zero, b)
      map_add := fun _ _ => Prod.ext ((C.obj (n + 1)).add_zero _).symm rfl
      map_smul := fun c _ => Prod.ext (by
        let M := C.obj (n + 1)
        have h1 := M.smul_add c M.zero M.zero; rw [M.add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2) rfl
      map_act := fun _ r => Prod.ext (by
        let M := C.obj (n + 1)
        have h1 := M.act_add M.zero M.zero r; rw [M.add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg (M.act M.zero r))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2) rfl }
  comm := fun n b => by
    apply Prod.ext
    · let M := C.obj (n + 1 + 1)
      have hd0 : (C.d (n + 1)).toFun (C.obj (n + 1)).zero = M.zero := by
        have h1 := (C.d (n + 1)).map_add (C.obj (n + 1)).zero (C.obj (n + 1)).zero
        rw [(C.obj (n + 1)).add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg ((C.d (n + 1)).toFun (C.obj (n + 1)).zero))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2.symm
      change M.zero = M.neg ((C.d (n + 1)).toFun (C.obj (n + 1)).zero)
      rw [hd0]
      have h := M.zero_add (M.neg M.zero); rw [M.add_neg_cancel] at h; exact h
    · let M := D.obj (n + 1)
      have hf0 : (f.f (n + 1)).toFun (C.obj (n + 1)).zero = M.zero := by
        have h1 := (f.f (n + 1)).map_add (C.obj (n + 1)).zero (C.obj (n + 1)).zero
        rw [(C.obj (n + 1)).add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg ((f.f (n + 1)).toFun (C.obj (n + 1)).zero))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2.symm
      change (D.d n).toFun b = M.add ((f.f (n + 1)).toFun (C.obj (n + 1)).zero) ((D.d n).toFun b)
      rw [hf0, M.zero_add]

/-- Canonical projection `pr₁ : Cone(f) → C[1]` of the mapping cone triangle. -/
def conePr1 {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) :
    CochainMap (mappingCone f) (shiftComplex C) where
  f := fun _ =>
    { toFun := Prod.fst
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  comm := fun _ _ => rfl

/-- Degree-`n` cocycles `Z^n(C) = ker(d^n)` of a cochain complex `C`. -/
def Cocycle {k : Type} [CommRing k] {A : KAlg k} (C : CochainComplex k A) (n : Int) : Type :=
  { x : (C.obj n).carrier // (C.d n).toFun x = (C.obj (n + 1)).zero }

/-- Coboundary equivalence relation on `Z^n(C)`: `x ~ y` iff `x - y ∈ im(d^{n-1})`. -/
def CohomRel {k : Type} [CommRing k] {A : KAlg k} (C : CochainComplex k A) (n : Int)
    (x y : Cocycle C n) : Prop :=
  ∃ z : (C.obj (n - 1)).carrier,
    (C.obj n).add x.val ((C.obj n).neg y.val) =
      cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) ((C.d (n - 1)).toFun z)

/-- Degree-`n` cohomology `H^n(C) = Z^n(C) / B^n(C)`. -/
def Cohomology {k : Type} [CommRing k] {A : KAlg k} (C : CochainComplex k A) (n : Int) : Type :=
  Quot (CohomRel C n)

/-- Zero class in `H^n(C)`. -/
def cohomZero {k : Type} [CommRing k] {A : KAlg k} (C : CochainComplex k A) (n : Int) :
    Cohomology C n :=
  Quot.mk _ ⟨(C.obj n).zero, by
    let M := C.obj (n + 1)
    have h1 := (C.d n).map_add (C.obj n).zero (C.obj n).zero
    rw [(C.obj n).add_zero] at h1
    have h2 := congrArg (fun z => M.add z (M.neg ((C.d n).toFun (C.obj n).zero))) h1
    rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
    exact h2.symm⟩

/-- Induced map `H^n(f) : H^n(C) → H^n(D)` on cohomology. -/
def cohomologyMap {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) (n : Int) :
    Cohomology C n → Cohomology D n :=
  Quot.lift
    (fun x => Quot.mk _ ⟨(f.f n).toFun x.val, by
      rw [← f.comm, x.property]
      let M := D.obj (n + 1)
      have h1 := (f.f (n + 1)).map_add (C.obj (n + 1)).zero (C.obj (n + 1)).zero
      rw [(C.obj (n + 1)).add_zero] at h1
      have h2 := congrArg (fun z => M.add z (M.neg ((f.f (n + 1)).toFun (C.obj (n + 1)).zero))) h1
      rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
      exact h2.symm⟩)
    (fun x y ⟨z, hz⟩ => Quot.sound ⟨(f.f (n - 1)).toFun z, by
      let M := D.obj n
      have hf0 : (f.f n).toFun (C.obj n).zero = M.zero := by
        have h1 := (f.f n).map_add (C.obj n).zero (C.obj n).zero
        rw [(C.obj n).add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg ((f.f n).toFun (C.obj n).zero))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2.symm
      have hfneg : (f.f n).toFun ((C.obj n).neg y.val) = M.neg ((f.f n).toFun y.val) := by
        have h1 := (f.f n).map_add y.val ((C.obj n).neg y.val)
        rw [(C.obj n).add_neg_cancel, hf0] at h1
        have h2 := congrArg (M.add (M.neg ((f.f n).toFun y.val))) h1.symm
        rw [← M.add_assoc, M.add_comm (M.neg _) _, M.add_neg_cancel, M.zero_add, M.add_zero] at h2
        exact h2
      have hcomm : (f.f n).toFun (cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) ((C.d (n - 1)).toFun z)) =
          cast (congrArg (fun m => (D.obj m).carrier) (Int.sub_add_cancel n 1)) ((D.d (n - 1)).toFun ((f.f (n - 1)).toFun z)) := by
        have hgen : ∀ (m : Int) (heq : m = n) (w : (C.obj m).carrier),
            (f.f n).toFun (cast (congrArg (fun j => (C.obj j).carrier) heq) w) =
              cast (congrArg (fun j => (D.obj j).carrier) heq) ((f.f m).toFun w) := by
          intro m heq w; cases heq; rfl
        rw [hgen (n - 1 + 1) (Int.sub_add_cancel n 1) ((C.d (n - 1)).toFun z), f.comm]
      have h3 := congrArg (f.f n).toFun hz
      rw [(f.f n).map_add, hfneg, hcomm] at h3
      exact h3⟩)

/-- A cochain map is a quasi-isomorphism if it induces a bijection on cohomology in every degree. -/
def IsQuasiIso {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) : Prop :=
  ∀ n : Int, Function.Injective (cohomologyMap f n) ∧ Function.Surjective (cohomologyMap f n)

/-- Applying `Hom_A(S, -)` degreewise to a cochain complex `F`. -/
def homSimpleComplex {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) : CochainComplex k A where
  obj := fun n => homFromSimple aug (F.obj n)
  d := fun n => homFromSimpleMap aug (F.d n)
  d_sq := fun n φ => by simp only [homFromSimpleMap, homFromSimple, RightModHom.mk.injEq]; funext x; exact F.d_sq n (φ.toFun x)

/-- Applying `Hom_A(A, -)` degreewise to a cochain complex `F`. -/
def homRegComplex {k : Type} [CommRing k] (A : KAlg k)
    (F : CochainComplex k A) : CochainComplex k A where
  obj := fun n => homFromReg A (F.obj n)
  d := fun n => homFromRegMap A (F.d n)
  d_sq := fun n φ => by simp only [homFromRegMap, homFromReg, RightModHom.mk.injEq]; funext x; exact F.d_sq n (φ.toFun x)

/-- Applying `Hom_A(I, -)` degreewise to a cochain complex `F` (the derived tilting functor
    `RHom_A(I, F)` when `F` is a complex of injective right `A`-modules). -/
def homIdealComplex {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) : CochainComplex k A where
  obj := fun n => homFromIdeal aug (F.obj n)
  d := fun n => homFromIdealMap aug (F.d n)
  d_sq := fun n φ => by simp only [homFromIdealMap, homFromIdeal, RightModHom.mk.injEq]; funext x; exact F.d_sq n (φ.toFun x)

/-- Functoriality of `Hom_A(I, -)` on cochain maps `g : F → G`. -/
def homIdealComplexMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) {F G : CochainComplex k A} (g : CochainMap F G) :
    CochainMap (homIdealComplex aug F) (homIdealComplex aug G) where
  f := fun n => homFromIdealMap aug (g.f n)
  comm := fun n φ => by
    change ({ toFun := fun x => (g.f (n + 1)).toFun ((F.d n).toFun (φ.toFun x)), map_add := _, map_smul := _, map_act := _ } : RightModHom (idealRightMod aug) (G.obj (n + 1))) =
      { toFun := fun x => (G.d n).toFun ((g.f n).toFun (φ.toFun x)), map_add := _, map_smul := _, map_act := _ }
    congr 1; funext x; exact g.comm n (φ.toFun x)

/-- Applying `Hom_A(S, -) ⊗_k S` degreewise to a cochain complex `F`. -/
def tensorSimpleComplex {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) : CochainComplex k A where
  obj := fun n => tensorSimpleMod aug (F.obj n)
  d := fun n => tensorSimpleMap aug (F.d n)
  d_sq := fun n q => by
    induction q using Quot.ind with
    | _ a =>
    induction a with
    | zero => rfl
    | pure v c =>
      have h0 : (homFromSimpleMap aug (F.d (n + 1))).toFun ((homFromSimpleMap aug (F.d n)).toFun v) =
          (homFromSimple aug (F.obj (n + 1 + 1))).zero := by
        simp only [homFromSimpleMap, homFromSimple, RightModHom.mk.injEq]
        funext x; exact F.d_sq n (v.toFun x)
      change Quot.mk (TensorRel aug (F.obj (n + 1 + 1))) (PreTensor.pure _ c) = Quot.mk (TensorRel aug (F.obj (n + 1 + 1))) PreTensor.zero
      rw [h0]
      let T := tensorSimpleMod aug (F.obj (n + 1 + 1))
      let z : T.carrier := Quot.mk (TensorRel aug (F.obj (n + 1 + 1))) (PreTensor.pure (homFromSimple aug (F.obj (n + 1 + 1))).zero c)
      have hadd : z = T.add z z := by
        have h1 := Quot.sound (TensorRel.pure_add_left (aug := aug) (M := F.obj (n + 1 + 1))
          (homFromSimple aug (F.obj (n + 1 + 1))).zero (homFromSimple aug (F.obj (n + 1 + 1))).zero c)
        rw [(homFromSimple aug (F.obj (n + 1 + 1))).add_zero] at h1
        exact h1
      have h2 := congrArg (fun w => T.add w (T.neg z)) hadd
      rw [T.add_neg_cancel, T.add_assoc, T.add_neg_cancel, T.add_zero] at h2
      exact h2.symm
    | add u w ihu ihw =>
      let T := tensorSimpleMod aug (F.obj (n + 1 + 1))
      exact (congrArg₂ T.add ihu ihw).trans (T.add_zero T.zero)
    | neg u ihu =>
      let T := tensorSimpleMod aug (F.obj (n + 1 + 1))
      refine (congrArg T.neg ihu).trans ?_
      have h := T.zero_add (T.neg T.zero); rw [T.add_neg_cancel] at h; exact h.symm

/-- The Seidel-Thomas evaluation cochain map `ev_F : Hom_A(S, F) ⊗_k S → F`. -/
def evalComplexMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainMap (tensorSimpleComplex aug F) F where
  f := fun n => evalHom aug (F.obj n)
  comm := fun n q => by
    induction q using Quot.ind with
    | _ a =>
    induction a with
    | zero =>
      let M := F.obj (n + 1)
      have h1 := (F.d n).map_add (F.obj n).zero (F.obj n).zero
      rw [(F.obj n).add_zero] at h1
      have h2 := congrArg (fun z => M.add z (M.neg ((F.d n).toFun (F.obj n).zero))) h1
      rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
      exact h2
    | pure v c => rfl
    | add u w ihu ihw =>
      exact (congrArg₂ (F.obj (n + 1)).add ihu ihw).trans ((F.d n).map_add _ _).symm
    | neg u ihu =>
      let M := F.obj (n + 1)
      refine (congrArg M.neg ihu).trans ?_
      have hd0 : (F.d n).toFun (F.obj n).zero = M.zero := by
        have h1 := (F.d n).map_add (F.obj n).zero (F.obj n).zero
        rw [(F.obj n).add_zero] at h1
        have h2 := congrArg (fun z => M.add z (M.neg ((F.d n).toFun (F.obj n).zero))) h1
        rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
        exact h2.symm
      have h1 := (F.d n).map_add (preTensorEval aug (F.obj n) u) ((F.obj n).neg (preTensorEval aug (F.obj n) u))
      rw [(F.obj n).add_neg_cancel, hd0] at h1
      have h2 := congrArg (M.add (M.neg ((F.d n).toFun (preTensorEval aug (F.obj n) u)))) h1.symm
      rw [← M.add_assoc, M.add_comm (M.neg _) _, M.add_neg_cancel, M.zero_add, M.add_zero] at h2
      exact h2.symm

/-- The precomposition cochain map `ε* : Hom_A(S, F) → Hom_A(A, F)`. -/
def epsPullComplexMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainMap (homSimpleComplex aug F) (homRegComplex A F) where
  f := fun n => epsPullHom aug (F.obj n)
  comm := fun _ _ => rfl

/-- The restriction cochain map `ι* : Hom_A(A, F) → Hom_A(I, F)`. -/
def iotaPullComplexMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainMap (homRegComplex A F) (homIdealComplex aug F) where
  f := fun n => iotaPullHom aug (F.obj n)
  comm := fun _ _ => rfl

/-- The Seidel-Thomas spherical twist functor `Φ_S(F) = Cone(ev_F : Hom_A(S, F) ⊗_k S → F)`. -/
def sphericalTwist {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) : CochainComplex k A :=
  mappingCone (evalComplexMap aug F)

/-- Functoriality of the spherical twist `Φ_S(g) : Φ_S(F) → Φ_S(G)` for any cochain map `g : F → G`. -/
def sphericalTwistMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) {F G : CochainComplex k A} (g : CochainMap F G) :
    CochainMap (sphericalTwist aug F) (sphericalTwist aug G) where
  f := fun n =>
    { toFun := fun p => ((tensorSimpleMap aug (g.f (n + 1))).toFun p.1, (g.f n).toFun p.2)
      map_add := fun p q => Prod.ext
        ((tensorSimpleMap aug (g.f (n + 1))).map_add p.1 q.1) ((g.f n).map_add p.2 q.2)
      map_smul := fun c p => Prod.ext
        ((tensorSimpleMap aug (g.f (n + 1))).map_smul c p.1) ((g.f n).map_smul c p.2)
      map_act := fun p r => Prod.ext
        ((tensorSimpleMap aug (g.f (n + 1))).map_act p.1 r) ((g.f n).map_act p.2 r) }
  comm := fun n p => by
    apply Prod.ext
    · have hcomm : ∀ q, (tensorSimpleMap aug (g.f (n + 1 + 1))).toFun ((tensorSimpleMap aug (F.d (n + 1))).toFun q) =
          (tensorSimpleMap aug (G.d (n + 1))).toFun ((tensorSimpleMap aug (g.f (n + 1))).toFun q) :=
        fun q => by
          induction q using Quot.ind with
          | _ a =>
          induction a with
          | zero => rfl
          | pure v c =>
            have hv : (homFromSimpleMap aug (g.f (n + 1 + 1))).toFun ((homFromSimpleMap aug (F.d (n + 1))).toFun v) =
                (homFromSimpleMap aug (G.d (n + 1))).toFun ((homFromSimpleMap aug (g.f (n + 1))).toFun v) := by
              change ({ toFun := fun x => (g.f (n + 1 + 1)).toFun ((F.d (n + 1)).toFun (v.toFun x)), map_add := _, map_smul := _, map_act := _ } : RightModHom (augSimpleMod aug) (G.obj (n + 1 + 1))) =
                { toFun := fun x => (G.d (n + 1)).toFun ((g.f (n + 1)).toFun (v.toFun x)), map_add := _, map_smul := _, map_act := _ }
              congr 1; funext x; exact g.comm (n + 1) (v.toFun x)
            exact congrArg (fun w => Quot.mk (TensorRel aug (G.obj (n + 1 + 1))) (PreTensor.pure w c)) hv
          | add u w ihu ihw => exact congrArg₂ (tensorSimpleMod aug (G.obj (n + 1 + 1))).add ihu ihw
          | neg u ihu => exact congrArg (tensorSimpleMod aug (G.obj (n + 1 + 1))).neg ihu
      let T := tensorSimpleMod aug (G.obj (n + 1 + 1))
      have hneg : ∀ q, (tensorSimpleMap aug (g.f (n + 1 + 1))).toFun ((tensorSimpleMod aug (F.obj (n + 1 + 1))).neg q) =
          T.neg ((tensorSimpleMap aug (g.f (n + 1 + 1))).toFun q) :=
        fun q => by induction q using Quot.ind with | _ _ => rfl
      exact (hneg ((tensorSimpleMap aug (F.d (n + 1))).toFun p.1)).trans (congrArg T.neg (hcomm p.1))
    · have hev : ∀ q, (g.f (n + 1)).toFun ((evalHom aug (F.obj (n + 1))).toFun q) =
          (evalHom aug (G.obj (n + 1))).toFun ((tensorSimpleMap aug (g.f (n + 1))).toFun q) :=
        fun q => by
          induction q using Quot.ind with
          | _ a =>
          induction a with
          | zero =>
            let M := G.obj (n + 1)
            have h1 := (g.f (n + 1)).map_add (F.obj (n + 1)).zero (F.obj (n + 1)).zero
            rw [(F.obj (n + 1)).add_zero] at h1
            have h2 := congrArg (fun z => M.add z (M.neg ((g.f (n + 1)).toFun (F.obj (n + 1)).zero))) h1
            rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
            exact h2.symm
          | pure v c => rfl
          | add u w ihu ihw =>
            exact ((g.f (n + 1)).map_add _ _).trans (congrArg₂ (G.obj (n + 1)).add ihu ihw)
          | neg u ihu =>
            let M := G.obj (n + 1)
            have hg0 : (g.f (n + 1)).toFun (F.obj (n + 1)).zero = M.zero := by
              have h1 := (g.f (n + 1)).map_add (F.obj (n + 1)).zero (F.obj (n + 1)).zero
              rw [(F.obj (n + 1)).add_zero] at h1
              have h2 := congrArg (fun z => M.add z (M.neg ((g.f (n + 1)).toFun (F.obj (n + 1)).zero))) h1
              rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at h2
              exact h2.symm
            have h1 := (g.f (n + 1)).map_add (preTensorEval aug (F.obj (n + 1)) u)
              ((F.obj (n + 1)).neg (preTensorEval aug (F.obj (n + 1)) u))
            rw [(F.obj (n + 1)).add_neg_cancel, hg0] at h1
            have h2 := congrArg (M.add (M.neg ((g.f (n + 1)).toFun (preTensorEval aug (F.obj (n + 1)) u)))) h1.symm
            rw [← M.add_assoc, M.add_comm (M.neg _) _, M.add_neg_cancel, M.zero_add, M.add_zero] at h2
            exact h2.trans (congrArg M.neg ihu)
      exact ((g.f (n + 1)).map_add _ _).trans (congrArg₂ (G.obj (n + 1)).add (hev p.1) (g.comm n p.2))

/-- A finite undirected graph `G` (represented by `V` vertices and `E` edges with endpoints `src, tgt`),
    whose double quiver `Q̄_G` has opposing arrows `a_e : src e → tgt e` and `a_e* : tgt e → src e`. -/
structure FinGraph where
  V : Nat
  E : Nat
  src : Fin E → Fin V
  tgt : Fin E → Fin V

/-- Arrows of the double quiver `Q̄_G`: `(e, false)` is `a_e : src e → tgt e`,
    `(e, true)` is `a_e* : tgt e → src e`. -/
def DoubleArrow (G : FinGraph) : Type := Fin G.E × Bool

/-- Source vertex of an arrow in the double quiver `Q̄_G`. -/
def arrowSrc {G : FinGraph} (a : DoubleArrow G) : Fin G.V :=
  if a.2 then G.tgt a.1 else G.src a.1

/-- Target vertex of an arrow in the double quiver `Q̄_G`. -/
def arrowTgt {G : FinGraph} (a : DoubleArrow G) : Fin G.V :=
  if a.2 then G.src a.1 else G.tgt a.1

/-- Directed paths in the double quiver `Q̄_G`. -/
inductive QuiverPath (G : FinGraph) : Type where
  | nil (v : Fin G.V) : QuiverPath G
  | cons (a : DoubleArrow G) (p : QuiverPath G) : QuiverPath G

/-- Source vertex of a path in `Q̄_G`. -/
def pathSrc {G : FinGraph} : QuiverPath G → Fin G.V
  | .nil v => v
  | .cons a _ => arrowSrc a

/-- Target vertex of a path in `Q̄_G`. -/
def pathTgt {G : FinGraph} : QuiverPath G → Fin G.V
  | .nil v => v
  | .cons _ p => pathTgt p

/-- Predicate stating that every consecutive arrow pair in a path has matching endpoints. -/
def pathValid {G : FinGraph} : QuiverPath G → Prop
  | .nil _ => True
  | .cons a p => arrowTgt a = pathSrc p ∧ pathValid p

/-- Concatenation of two paths in `Q̄_G`. -/
def pathConcat {G : FinGraph} : QuiverPath G → QuiverPath G → QuiverPath G
  | .nil _, q => q
  | .cons a p, q => .cons a (pathConcat p q)

/-- Formal `k`-algebra expressions generated by paths in the double quiver `Q̄_G`. -/
inductive PrePathExpr (k : Type) (G : FinGraph) : Type where
  | zero : PrePathExpr k G
  | one : PrePathExpr k G
  | basis (p : QuiverPath G) : PrePathExpr k G
  | add : PrePathExpr k G → PrePathExpr k G → PrePathExpr k G
  | neg : PrePathExpr k G → PrePathExpr k G
  | mul : PrePathExpr k G → PrePathExpr k G → PrePathExpr k G
  | smul : k → PrePathExpr k G → PrePathExpr k G

/-- Finite sum of `PrePathExpr` over `Fin n`. -/
def finSumExpr {k : Type} {G : FinGraph} : ∀ (n : Nat), (Fin n → PrePathExpr k G) → PrePathExpr k G
  | 0, _ => .zero
  | n + 1, f => .add (finSumExpr n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- The preprojective relation element at vertex `v` in `kQ̄_G`:
    `∑_{tgt(e)=v} a_e* · a_e - ∑_{src(e)=v} a_e · a_e*`. -/
def preprojRelExpr (k : Type) (G : FinGraph) (v : Fin G.V) : PrePathExpr k G :=
  finSumExpr G.E (fun e =>
    .add
      (if G.tgt e = v then .basis (.cons (e, false) (.cons (e, true) (.nil (G.tgt e)))) else .zero)
      (.neg (if G.src e = v then .basis (.cons (e, true) (.cons (e, false) (.nil (G.src e)))) else .zero)))

/-- Congruence relation defining the preprojective algebra `Π_G = kQ̄_G / ⟨preprojective relations⟩`. -/
inductive PreprojRel (k : Type) [CommRing k] (G : FinGraph) :
    PrePathExpr k G → PrePathExpr k G → Prop where
  | refl (x) : PreprojRel k G x x
  | symm {x y} : PreprojRel k G x y → PreprojRel k G y x
  | trans {x y z} : PreprojRel k G x y → PreprojRel k G y z → PreprojRel k G x z
  | add_congr {x1 x2 y1 y2} : PreprojRel k G x1 x2 → PreprojRel k G y1 y2 →
      PreprojRel k G (.add x1 y1) (.add x2 y2)
  | neg_congr {x y} : PreprojRel k G x y → PreprojRel k G (.neg x) (.neg y)
  | mul_congr {x1 x2 y1 y2} : PreprojRel k G x1 x2 → PreprojRel k G y1 y2 →
      PreprojRel k G (.mul x1 y1) (.mul x2 y2)
  | smul_congr (c) {x y} : PreprojRel k G x y → PreprojRel k G (.smul c x) (.smul c y)
  | add_assoc (x y z) : PreprojRel k G (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : PreprojRel k G (.add .zero x) x
  | add_zero (x) : PreprojRel k G (.add x .zero) x
  | add_comm (x y) : PreprojRel k G (.add x y) (.add y x)
  | add_neg_cancel (x) : PreprojRel k G (.add x (.neg x)) .zero
  | mul_assoc (x y z) : PreprojRel k G (.mul (.mul x y) z) (.mul x (.mul y z))
  | one_mul (x) : PreprojRel k G (.mul .one x) x
  | mul_one (x) : PreprojRel k G (.mul x .one) x
  | zero_mul (x) : PreprojRel k G (.mul .zero x) .zero
  | mul_zero (x) : PreprojRel k G (.mul x .zero) .zero
  | left_distrib (x y z) : PreprojRel k G (.mul x (.add y z)) (.add (.mul x y) (.mul x z))
  | right_distrib (x y z) : PreprojRel k G (.mul (.add x y) z) (.add (.mul x z) (.mul y z))
  | smul_add (c x y) : PreprojRel k G (.smul c (.add x y)) (.add (.smul c x) (.smul c y))
  | add_smul (c d x) : PreprojRel k G (.smul (c + d) x) (.add (.smul c x) (.smul d x))
  | mul_smul (c d x) : PreprojRel k G (.smul (c * d) x) (.smul c (.smul d x))
  | one_smul (x) : PreprojRel k G (.smul 1 x) x
  | smul_mul_left (c x y) : PreprojRel k G (.smul c (.mul x y)) (.mul (.smul c x) y)
  | smul_mul_right (c x y) : PreprojRel k G (.smul c (.mul x y)) (.mul x (.smul c y))
  | invalid_path (p : QuiverPath G) : ¬pathValid p → PreprojRel k G (.basis p) .zero
  | mul_path_match (p q : QuiverPath G) : pathValid p → pathValid q → pathTgt p = pathSrc q →
      PreprojRel k G (.mul (.basis p) (.basis q)) (.basis (pathConcat p q))
  | mul_path_mismatch (p q : QuiverPath G) : pathTgt p ≠ pathSrc q →
      PreprojRel k G (.mul (.basis p) (.basis q)) .zero
  | one_eq_sum : PreprojRel k G .one (finSumExpr G.V (fun v => .basis (.nil v)))
  | preproj_rel (v : Fin G.V) : PreprojRel k G (preprojRelExpr k G v) .zero

/-- The preprojective algebra `Π_G` of a finite graph `G` as a unital associative `k`-algebra. -/
def preprojAlg (k : Type) [CommRing k] (G : FinGraph) : KAlg k where
  carrier := Quot (PreprojRel k G)
  zero := Quot.mk _ PrePathExpr.zero
  one := Quot.mk _ PrePathExpr.one
  add := fun x y => Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (PreprojRel k G) (PrePathExpr.add a b))
      (fun _ _ h => Quot.sound (PreprojRel.add_congr (PreprojRel.refl a) h)) y)
    (fun _ _ h => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (PreprojRel.add_congr h (PreprojRel.refl b))) x
  neg := Quot.lift (fun x => Quot.mk _ (PrePathExpr.neg x))
    (fun _ _ h => Quot.sound (PreprojRel.neg_congr h))
  mul := fun x y => Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (PreprojRel k G) (PrePathExpr.mul a b))
      (fun _ _ h => Quot.sound (PreprojRel.mul_congr (PreprojRel.refl a) h)) y)
    (fun _ _ h => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (PreprojRel.mul_congr h (PreprojRel.refl b))) x
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (.add_assoc a b c)
  zero_add := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (.zero_add a)
  add_zero := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (.add_zero a)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (.add_comm a b)
  add_neg_cancel := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (.add_neg_cancel a)
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (.mul_assoc a b c)
  one_mul := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (.one_mul a)
  mul_one := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (.mul_one a)
  zero_mul := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (.zero_mul a)
  mul_zero := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (.mul_zero a)
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (.left_distrib a b c)
  right_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (.right_distrib a b c)
  smul := fun c => Quot.lift (fun x => Quot.mk _ (PrePathExpr.smul c x))
    (fun _ _ h => Quot.sound (PreprojRel.smul_congr c h))
  smul_add := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (.smul_add c a b)
  add_smul := fun c d x => by induction x using Quot.ind with | _ a => exact Quot.sound (.add_smul c d a)
  mul_smul := fun c d x => by induction x using Quot.ind with | _ a => exact Quot.sound (.mul_smul c d a)
  one_smul := fun x => by induction x using Quot.ind with | _ a => exact Quot.sound (.one_smul a)
  smul_mul_left := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (.smul_mul_left c a b)
  smul_mul_right := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (.smul_mul_right c a b)

/-- Canonical image of a path `p` in the preprojective algebra `Π_G`. -/
def preprojPath (k : Type) [CommRing k] (G : FinGraph) (p : QuiverPath G) : (preprojAlg k G).carrier :=
  Quot.mk _ (.basis p)

/--
Main Theorem (MathOverflow 388798):
Equivalence between Seidel-Thomas spherical twist functors and derived tilting functors
for augmented associative algebras and preprojective algebras `Π_G`.

1. **General Bimodule & Cone Identification**: For any commutative ring `k`, any `k`-algebra
   `A`, any augmentation `ε : A → k` (with ideal `I = ker ε` and simple bimodule `S = A/I`),
   and any cochain complex `F` of right `A`-modules, there exist canonical cochain isomorphisms
   `ψ_F : Hom_A(S, F) ⊗_k S ≃ Hom_A(S, F)` and `α_F : Hom_A(A, F) ≃ F` identifying the
   Seidel-Thomas base-ring evaluation map `ev_F` strictly with `ε*`, and inducing a canonical
   cochain isomorphism `Φ_S(F) ≃ Cone(ε*)`.
2. **Derived Equivalence & Triangle Identification**: For every cochain complex `F` of
   injective right `A`-modules, there exists a canonical quasi-isomorphism
   `θ_F : Φ_S(F) → Hom_A(I, F)` satisfying `θ_F ∘ in₂ = ι* ∘ α_F⁻¹` (strictly identifying
   the spherical twist triangle with the tilting triangle).
3. **Naturality**: For every cochain map `g : F → G` between complexes of injective right
   `A`-modules, `θ_G ∘ Φ_S(g) = Hom_A(I, g) ∘ θ_F` strictly in every degree.
4. **Cohomology Exactness**: For every complex `F` of injective right `A`-modules and every
   degree `n : Int`, the spherical twist triangle is exact in cohomology at `H^n(F)` and
   `H^n(Φ_S(F))`.
5. **Preprojective Algebra Instantiation**: For every finite graph `G` and every vertex
   `i : Fin G.V`, the preprojective algebra `Π_G` admits a canonical `k`-algebra augmentation
   `ε_i : Π_G → k` sending `e_i ↦ 1` and every other path (`e_j` for `j ≠ i` and every path
   of length `≥ 1`) to `0`, so Parts 1-4 apply directly to `(Π_G, I_i, S_i)`.
-/
theorem main : ∀ (k : Type) [CommRing k],
    (∀ (A : KAlg k) (aug : Augmentation k A),
      ∃ (ψ : ∀ F : CochainComplex k A, CochainIso (tensorSimpleComplex aug F) (homSimpleComplex aug F))
        (α : ∀ F : CochainComplex k A, CochainIso (homRegComplex A F) F)
        (γ : ∀ F : CochainComplex k A, CochainIso (sphericalTwist aug F) (mappingCone (epsPullComplexMap aug F)))
        (θ : ∀ F : CochainComplex k A, CochainMap (sphericalTwist aug F) (homIdealComplex aug F)),
        -- Part 1: Strict identification α_F ∘ ε* ∘ ψ_F = ev_F and cone isomorphism γ_F
        (∀ (F : CochainComplex k A) (n : Int) (q : (tensorSimpleMod aug (F.obj n)).carrier),
          ((α F).toMap.f n).toFun
            (((epsPullComplexMap aug F).f n).toFun (((ψ F).toMap.f n).toFun q)) =
          ((evalComplexMap aug F).f n).toFun q) ∧
        (∀ (F : CochainComplex k A) (n : Int) (b : (F.obj n).carrier),
          ((γ F).toMap.f n).toFun (((coneIn2 (evalComplexMap aug F)).f n).toFun b) =
          ((coneIn2 (epsPullComplexMap aug F)).f n).toFun (((α F).invMap.f n).toFun b)) ∧
        -- Part 2: Quasi-isomorphism θ_F : Φ_S(F) → Hom_A(I, F) and triangle compatibility
        (∀ (F : CochainComplex k A),
          (∀ n : Int, IsInjectiveMod (F.obj n)) →
          IsQuasiIso (θ F) ∧
          ∀ (n : Int) (b : (F.obj n).carrier),
            ((θ F).f n).toFun (((coneIn2 (evalComplexMap aug F)).f n).toFun b) =
            ((iotaPullComplexMap aug F).f n).toFun (((α F).invMap.f n).toFun b)) ∧
        -- Part 3: Strict naturality of θ_F in F
        (∀ (F G : CochainComplex k A) (g : CochainMap F G) (n : Int)
          (p : ((sphericalTwist aug F).obj n).carrier),
          ((θ G).f n).toFun (((sphericalTwistMap aug g).f n).toFun p) =
          ((homIdealComplexMap aug g).f n).toFun (((θ F).f n).toFun p)) ∧
        -- Part 4: Exactness of the spherical twist triangle in cohomology
        (∀ (F : CochainComplex k A) (n : Int),
          (∀ x : Cohomology F n,
            cohomologyMap (coneIn2 (evalComplexMap aug F)) n x = cohomZero (sphericalTwist aug F) n ↔
            ∃ y : Cohomology (tensorSimpleComplex aug F) n,
              cohomologyMap (evalComplexMap aug F) n y = x) ∧
          (∀ z : Cohomology (sphericalTwist aug F) n,
            cohomologyMap (conePr1 (evalComplexMap aug F)) n z =
              cohomZero (shiftComplex (tensorSimpleComplex aug F)) n ↔
            ∃ x : Cohomology F n,
              cohomologyMap (coneIn2 (evalComplexMap aug F)) n x = z))) ∧
    -- Part 5: Preprojective algebra Π_G carries the canonical vertex augmentation ε_i
    (∀ (G : FinGraph) (i : Fin G.V),
      ∃ aug : Augmentation k (preprojAlg k G),
        aug.eps (preprojPath k G (.nil i)) = 1 ∧
        (∀ j : Fin G.V, j ≠ i → aug.eps (preprojPath k G (.nil j)) = 0) ∧
        (∀ (a : DoubleArrow G) (p : QuiverPath G), aug.eps (preprojPath k G (.cons a p)) = 0)) := by
  sorry

end OMA.S_mo_388798
