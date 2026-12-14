import Mathlib.Logic.Basic

namespace OMA.S_mo_404824

/-!
# K-Theoretic Pushforward Along Cyclic Gerbes (MO 404824)

Let `π : G → X` be a gerbe banded by a finite cyclic group `G = Z/r` over an affine base
`X = Spec R` where `r` is invertible in `R` (e.g., over `C`, or over `F_3` for `r = 2`).
Coherent sheaves on the gerbe carry an `R`-linear action of the banding group `Z/r`, and
the pushforward `π_*` takes `Z/r`-invariant sections `E ↦ E^G`.

This formalization constructs the concrete Grothendieck groups `K0Mod R` and `K0GMod R r`
(formal differences of modules modulo isomorphisms and short exact sequences) and proves:
1. **Exactness & Fundamental Class Formula (`π_*[O_G] = [O_X]`, no `1/r` factor)**:
   Because `r` is invertible in `R`, the Reynolds projector makes `π_* = (-)^G` exact on
   all short exact sequences of `Z/r`-modules, inducing an integral additive pushforward
   `π_* : K0GMod R r → K0Mod R` satisfying `π_*[E] = [E^G]`, `π_*[π^* M] = [M]`, and in
   particular `π_*[O_G] = [O_X]` (unlike Chow with `Q`-coefficients where `π_*[G] = (1/r)[X]`).
2. **Resolution of the Trivial Gerbe `X → BG_X → X` Regular-Representation Paradox**:
   For the torsor `p : X → BG_X`, `p_* O_X = R[Z/r]` is the regular `Z/r`-representation
   (rank `r` with cyclic permutation action), whose `Z/r`-invariants are the rank-`1` diagonal
   submodule `(R[Z/r])^G ≅ R`. Thus `π_*[p_* O_X] = [O_X]` (matching `(π ∘ p)_* = id_*`),
   whereas `π_*[O_{BG_X}^{⊕ r}] = [O_X^{⊕ r}]`.
3. **Vanishing of Non-Trivial Character-Twisted Line Bundles**:
   For any character `ζ ∈ R` with `ζ^r = 1` and `1 - ζ` invertible, the twisted line bundle
   `L_ζ` has `(L_ζ)^G ≅ 0`, hence `π_*[L_ζ] = 0` in `K0Mod R`.
4. **Concrete `Z/2`-Gerbe Decomposition over `F_3`**:
   Over `F_3` (`r = 2`, `2⁻¹ = 2`, `ζ = -1 = 2`), there is an explicit `Z/2`-equivariant
   short exact sequence `0 → O_{B(Z/2)} → F_3[Z/2] → L_{sgn} → 0`, yielding
   `[p_* O_X] = [O_{B(Z/2)}] + [L_{sgn}]` in `K0GMod f3Ring 2` with `π_*[L_{sgn}] = 0` and
   `π_*[p_* O_X] = π_*[O_{B(Z/2)}] = [O_X]`.
-/

/-! ### Core Concrete Algebraic Structures -/

/-- A concrete commutative ring. -/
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

/-- Natural-number cast into a commutative ring `R`. -/
def natCast (R : CRing) : Nat → R.carrier
  | 0 => R.zero
  | n + 1 => R.add (natCast R n) R.one

/-- Power `a^k` in a commutative ring `R`. -/
def powR (R : CRing) (a : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | k + 1 => R.mul (powR R a k) a

/-- A concrete `R`-module. -/
structure RMod (R : CRing) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An `R`-linear homomorphism `M → N`. -/
structure RModHom {R : CRing} (M N : RMod R) where
  fn : M.carrier → N.carrier
  map_add : ∀ x y, fn (M.add x y) = N.add (fn x) (fn y)
  map_smul : ∀ r x, fn (M.smul r x) = N.smul r (fn x)

/-- An `R`-module isomorphism `M ≅ N`. -/
structure RModIso {R : CRing} (M N : RMod R) where
  toHom : RModHom M N
  invHom : RModHom N M
  left_inv : ∀ x, invHom.fn (toHom.fn x) = x
  right_inv : ∀ y, toHom.fn (invHom.fn y) = y

/-- Exactness of a short exact sequence `0 → M1 → M2 → M3 → 0` of `R`-modules. -/
def IsShortExact {R : CRing} {M1 M2 M3 : RMod R}
    (f : RModHom M1 M2) (g : RModHom M2 M3) : Prop :=
  (∀ x y, f.fn x = f.fn y → x = y) ∧
  (∀ z, ∃ y, g.fn y = z) ∧
  (∀ y, g.fn y = M3.zero ↔ ∃ x, f.fn x = y)

/-! ### Cyclic Group `Z/r`-Modules on a Gerbe & Pushforward `π_* = (-)^G` -/

/-- A `Z/r`-equivariant `R`-module (modeling a sheaf on a `Z/r`-banded gerbe over `Spec R`). -/
structure CyclicGMod (R : CRing) (r : Nat) (hr : 0 < r) where
  mod : RMod R
  act : Fin r → mod.carrier → mod.carrier
  zero_act : ∀ x, act ⟨0, hr⟩ x = x
  add_act : ∀ a b x, act ⟨(a.val + b.val) % r, Nat.mod_lt _ hr⟩ x = act a (act b x)
  act_add : ∀ a x y, act a (mod.add x y) = mod.add (act a x) (act a y)
  act_smul : ∀ a c x, act a (mod.smul c x) = mod.smul c (act a x)

/-- A `Z/r`-equivariant `R`-linear homomorphism `E1 → E2`. -/
structure GModHom {R : CRing} {r : Nat} {hr : 0 < r} (E1 E2 : CyclicGMod R r hr) where
  toHom : RModHom E1.mod E2.mod
  equiv : ∀ a x, toHom.fn (E1.act a x) = E2.act a (toHom.fn x)

/-- A `Z/r`-equivariant `R`-module isomorphism `E1 ≅ E2`. -/
structure GModIso {R : CRing} {r : Nat} {hr : 0 < r} (E1 E2 : CyclicGMod R r hr) where
  toHom : GModHom E1 E2
  invHom : GModHom E2 E1
  left_inv : ∀ x, invHom.toHom.fn (toHom.toHom.fn x) = x
  right_inv : ∀ y, toHom.toHom.fn (invHom.toHom.fn y) = y

/-- Exactness of a short exact sequence `0 → E1 → E2 → E3 → 0` of `Z/r`-modules. -/
def IsGShortExact {R : CRing} {r : Nat} {hr : 0 < r} {E1 E2 E3 : CyclicGMod R r hr}
    (f : GModHom E1 E2) (g : GModHom E2 E3) : Prop :=
  IsShortExact f.toHom g.toHom

/-- Concrete `Z/r`-invariant submodule `π_*(E) = E^G = { x ∈ E | ∀ a, a · x = x }`. -/
def invSubmod {R : CRing} {r : Nat} {hr : 0 < r} (E : CyclicGMod R r hr) : RMod R where
  carrier := { x : E.mod.carrier // ∀ a : Fin r, E.act a x = x }
  zero := ⟨E.mod.zero, fun a => by
    have h1 : E.mod.add (E.act a E.mod.zero) (E.act a E.mod.zero) = E.act a E.mod.zero := by
      rw [← E.act_add, E.mod.zero_add]
    have h2 := congrArg (E.mod.add (E.mod.neg (E.act a E.mod.zero))) h1
    rw [← E.mod.add_assoc, E.mod.add_left_neg, E.mod.zero_add] at h2
    exact h2⟩
  add := fun x y => ⟨E.mod.add x.val y.val, fun a => by rw [E.act_add, x.property a, y.property a]⟩
  neg := fun x => ⟨E.mod.neg x.val, fun a => by
    have h0 : E.act a E.mod.zero = E.mod.zero := by
      have h1 : E.mod.add (E.act a E.mod.zero) (E.act a E.mod.zero) = E.act a E.mod.zero := by
        rw [← E.act_add, E.mod.zero_add]
      have h2 := congrArg (E.mod.add (E.mod.neg (E.act a E.mod.zero))) h1
      rw [← E.mod.add_assoc, E.mod.add_left_neg, E.mod.zero_add] at h2
      exact h2
    have hSum : E.mod.add (E.act a (E.mod.neg x.val)) x.val = E.mod.zero := by
      have hS0 : E.mod.add (E.act a (E.mod.neg x.val)) (E.act a x.val) = E.mod.zero := by
        rw [← E.act_add, E.mod.add_left_neg, h0]
      rw [x.property a] at hS0
      exact hS0
    have h3 := congrArg (fun t => E.mod.add t (E.mod.neg x.val)) hSum
    rw [E.mod.add_assoc, E.mod.add_comm x.val (E.mod.neg x.val), E.mod.add_left_neg,
        E.mod.add_comm _ E.mod.zero, E.mod.zero_add, E.mod.zero_add] at h3
    exact h3⟩
  smul := fun c x => ⟨E.mod.smul c x.val, fun a => by rw [E.act_smul, x.property a]⟩
  add_assoc := fun x y z => Subtype.ext (E.mod.add_assoc x.val y.val z.val)
  add_comm := fun x y => Subtype.ext (E.mod.add_comm x.val y.val)
  zero_add := fun x => Subtype.ext (E.mod.zero_add x.val)
  add_left_neg := fun x => Subtype.ext (E.mod.add_left_neg x.val)
  one_smul := fun x => Subtype.ext (E.mod.one_smul x.val)
  mul_smul := fun c d x => Subtype.ext (E.mod.mul_smul c d x.val)
  smul_add := fun c x y => Subtype.ext (E.mod.smul_add c x.val y.val)
  add_smul := fun c d x => Subtype.ext (E.mod.add_smul c d x.val)

/-- Induced `R`-linear map `π_*(f) : E1^G → E2^G` on `Z/r`-invariants. -/
def invMap {R : CRing} {r : Nat} {hr : 0 < r} {E1 E2 : CyclicGMod R r hr}
    (f : GModHom E1 E2) : RModHom (invSubmod E1) (invSubmod E2) where
  fn := fun x => ⟨f.toHom.fn x.val, fun a => by rw [← f.equiv, x.property a]⟩
  map_add := fun x y => Subtype.ext (f.toHom.map_add x.val y.val)
  map_smul := fun c x => Subtype.ext (f.toHom.map_smul c x.val)

/-! ### Standard Modules: `O_X`, `O_X^{⊕ r}`, `π^* M`, `p_* O_X = R[Z/r]`, and Twisted `L_ζ` -/

/-- The structure sheaf `O_X = R` as an `R`-module. -/
def baseRMod (R : CRing) : RMod R where
  carrier := R.carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_left_neg := R.add_left_neg
  one_smul := R.one_mul
  mul_smul := R.mul_assoc
  smul_add := R.left_distrib
  add_smul := fun r s x => by rw [R.mul_comm, R.left_distrib, R.mul_comm x r, R.mul_comm x s]

/-- The free `R`-module `O_X^{⊕ r} = (Fin r → R)`. -/
def freeRMod (R : CRing) (r : Nat) : RMod R where
  carrier := Fin r → R.carrier
  zero := fun _ => R.zero
  add := fun u v i => R.add (u i) (v i)
  neg := fun u i => R.neg (u i)
  smul := fun c u i => R.mul c (u i)
  add_assoc := fun u v w => funext (fun i => R.add_assoc (u i) (v i) (w i))
  add_comm := fun u v => funext (fun i => R.add_comm (u i) (v i))
  zero_add := fun u => funext (fun i => R.zero_add (u i))
  add_left_neg := fun u => funext (fun i => R.add_left_neg (u i))
  one_smul := fun u => funext (fun i => R.one_mul (u i))
  mul_smul := fun c d u => funext (fun i => R.mul_assoc c d (u i))
  smul_add := fun c u v => funext (fun i => R.left_distrib c (u i) (v i))
  add_smul := fun c d u => funext (fun i => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm (u i) c, R.mul_comm (u i) d])

/-- Pullback `π^* M`: `M` equipped with the trivial `Z/r`-action. -/
def trivGMod {R : CRing} (r : Nat) (hr : 0 < r) (M : RMod R) : CyclicGMod R r hr where
  mod := M
  act := fun _ x => x
  zero_act := fun _ => rfl
  add_act := fun _ _ _ => rfl
  act_add := fun _ _ _ => rfl
  act_smul := fun _ _ _ => rfl

/-- Regular representation `p_* O_X = R[Z/r]` (underlying module `R^{⊕ r}` with cyclic shift). -/
def regGMod (R : CRing) (r : Nat) (hr : 0 < r) : CyclicGMod R r hr where
  mod := freeRMod R r
  act := fun a v i => v ⟨(i.val + a.val) % r, Nat.mod_lt _ hr⟩
  zero_act := fun v => funext (fun i => by
    have h : (i.val + 0) % r = i.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    exact congrArg v (Fin.ext h))
  add_act := fun a b v => funext (fun i => by
    have h : (i.val + (a.val + b.val) % r) % r = ((i.val + a.val) % r + b.val) % r := by
      rw [Nat.add_mod i.val ((a.val + b.val) % r), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.val + a.val) % r) b.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    exact congrArg v (Fin.ext h))
  act_add := fun _ _ _ => rfl
  act_smul := fun _ _ _ => rfl

/-- Twisted line bundle `L_ζ` on a `Z/r`-gerbe where `a ∈ Z/r` acts on `R` by `ζ^a`. -/
def twistedLine (R : CRing) (r : Nat) (hr : 0 < r) (ζ : R.carrier)
    (hζ : powR R ζ r = R.one) : CyclicGMod R r hr where
  mod := baseRMod R
  act := fun a x => R.mul (powR R ζ a.val) x
  zero_act := fun x => R.one_mul x
  add_act := fun a b x => by
    have hPowAdd : ∀ m n : Nat, powR R ζ (m + n) = R.mul (powR R ζ m) (powR R ζ n) := by
      intro m n
      induction n with
      | zero => rw [Nat.add_zero]; change powR R ζ m = R.mul (powR R ζ m) R.one; rw [R.mul_comm, R.one_mul]
      | succ n ih =>
        rw [Nat.add_succ]
        change R.mul (powR R ζ (m + n)) ζ = R.mul (powR R ζ m) (R.mul (powR R ζ n) ζ)
        rw [ih, R.mul_assoc]
    have hPowMul : ∀ k : Nat, powR R ζ (r * k) = R.one := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, hPowAdd, ih, hζ, R.one_mul]
    have hMod : powR R ζ ((a.val + b.val) % r) = powR R ζ (a.val + b.val) := by
      have hDiv : r * ((a.val + b.val) / r) + (a.val + b.val) % r = a.val + b.val :=
        Nat.div_add_mod (a.val + b.val) r
      have hR : powR R ζ (r * ((a.val + b.val) / r) + (a.val + b.val) % r) = powR R ζ ((a.val + b.val) % r) := by
        rw [hPowAdd, hPowMul, R.one_mul]
      rw [hDiv] at hR
      exact hR.symm
    let x' : R.carrier := x
    change R.mul (powR R ζ ((a.val + b.val) % r)) x' = R.mul (powR R ζ a.val) (R.mul (powR R ζ b.val) x')
    rw [hMod, hPowAdd, R.mul_assoc]
  act_add := fun a x y => R.left_distrib (powR R ζ a.val) x y
  act_smul := fun a c x => by
    let x' : R.carrier := x
    change R.mul (powR R ζ a.val) (R.mul c x') = R.mul c (R.mul (powR R ζ a.val) x')
    rw [← R.mul_assoc, R.mul_comm (powR R ζ a.val) c, R.mul_assoc]

/-! ### Concrete Grothendieck Groups `K0Mod R` and `K0GMod R r` -/

/-- Equivalence relation on formal differences `(pos, neg)` of `R`-modules generating `K_0(R)`. -/
inductive K0ModRel (R : CRing) :
    (List (RMod R) × List (RMod R)) → (List (RMod R) × List (RMod R)) → Prop
  | refl (x) : K0ModRel R x x
  | symm {x y} : K0ModRel R x y → K0ModRel R y x
  | trans {x y z} : K0ModRel R x y → K0ModRel R y z → K0ModRel R x z
  | add_congr {p1 n1 p2 n2 p1' n1' p2' n2'} :
      K0ModRel R (p1, n1) (p1', n1') → K0ModRel R (p2, n2) (p2', n2') →
      K0ModRel R (p1 ++ p2, n1 ++ n2) (p1' ++ p2', n1' ++ n2')
  | swap_pos (M N : RMod R) : K0ModRel R ([M, N], []) ([N, M], [])
  | cancel (M : RMod R) : K0ModRel R ([M], [M]) ([], [])
  | iso {M N : RMod R} : RModIso M N → K0ModRel R ([M], []) ([N], [])
  | exact {M1 M2 M3 : RMod R} (f : RModHom M1 M2) (g : RModHom M2 M3) :
      IsShortExact f g → K0ModRel R ([M2], []) ([M1, M3], [])

/-- Concrete Grothendieck group `K_0(X)` of `R`-modules. -/
def K0Mod (R : CRing) : Type 1 := Quot (K0ModRel R)

/-- Class `[M] ∈ K_0(X)` of an `R`-module `M`. -/
def k0ModClass {R : CRing} (M : RMod R) : K0Mod R := Quot.mk (K0ModRel R) ([M], [])

/-- Zero element `0 ∈ K_0(X)`. -/
def k0ModZero (R : CRing) : K0Mod R := Quot.mk (K0ModRel R) ([], [])

/-- Addition in `K_0(X)`. -/
def k0ModAdd {R : CRing} (x y : K0Mod R) : K0Mod R :=
  Quot.lift
    (fun (a : List (RMod R) × List (RMod R)) =>
      Quot.lift (fun (b : List (RMod R) × List (RMod R)) => Quot.mk (K0ModRel R) (a.1 ++ b.1, a.2 ++ b.2))
        (fun b1 b2 (h : K0ModRel R b1 b2) => Quot.sound (K0ModRel.add_congr (K0ModRel.refl a) h)) y)
    (fun a1 a2 (h : K0ModRel R a1 a2) =>
      Quot.ind (β := fun y : K0Mod R =>
        Quot.lift (fun (b : List (RMod R) × List (RMod R)) => Quot.mk (K0ModRel R) (a1.1 ++ b.1, a1.2 ++ b.2))
          (fun b1 b2 (hb : K0ModRel R b1 b2) => Quot.sound (K0ModRel.add_congr (K0ModRel.refl a1) hb)) y =
        Quot.lift (fun (b : List (RMod R) × List (RMod R)) => Quot.mk (K0ModRel R) (a2.1 ++ b.1, a2.2 ++ b.2))
          (fun b1 b2 (hb : K0ModRel R b1 b2) => Quot.sound (K0ModRel.add_congr (K0ModRel.refl a2) hb)) y)
      (fun b => Quot.sound (K0ModRel.add_congr h (K0ModRel.refl b))) y)
    x

/-- Equivalence relation on formal differences `(pos, neg)` of `Z/r`-modules generating `K_0(G)`. -/
inductive K0GModRel (R : CRing) (r : Nat) (hr : 0 < r) :
    (List (CyclicGMod R r hr) × List (CyclicGMod R r hr)) →
    (List (CyclicGMod R r hr) × List (CyclicGMod R r hr)) → Prop
  | refl (x) : K0GModRel R r hr x x
  | symm {x y} : K0GModRel R r hr x y → K0GModRel R r hr y x
  | trans {x y z} : K0GModRel R r hr x y → K0GModRel R r hr y z → K0GModRel R r hr x z
  | add_congr {p1 n1 p2 n2 p1' n1' p2' n2'} :
      K0GModRel R r hr (p1, n1) (p1', n1') → K0GModRel R r hr (p2, n2) (p2', n2') →
      K0GModRel R r hr (p1 ++ p2, n1 ++ n2) (p1' ++ p2', n1' ++ n2')
  | swap_pos (E1 E2 : CyclicGMod R r hr) : K0GModRel R r hr ([E1, E2], []) ([E2, E1], [])
  | cancel (E : CyclicGMod R r hr) : K0GModRel R r hr ([E], [E]) ([], [])
  | iso {E1 E2 : CyclicGMod R r hr} : GModIso E1 E2 → K0GModRel R r hr ([E1], []) ([E2], [])
  | exact {E1 E2 E3 : CyclicGMod R r hr} (f : GModHom E1 E2) (g : GModHom E2 E3) :
      IsGShortExact f g → K0GModRel R r hr ([E2], []) ([E1, E3], [])

/-- Concrete Grothendieck group `K_0(G)` of `Z/r`-modules on the gerbe. -/
def K0GMod (R : CRing) (r : Nat) (hr : 0 < r) : Type 1 := Quot (K0GModRel R r hr)

/-- Class `[E] ∈ K_0(G)` of a `Z/r`-module `E`. -/
def k0GClass {R : CRing} {r : Nat} {hr : 0 < r} (E : CyclicGMod R r hr) : K0GMod R r hr :=
  Quot.mk (K0GModRel R r hr) ([E], [])

/-- Addition in `K_0(G)`. -/
def k0GAdd {R : CRing} {r : Nat} {hr : 0 < r} (x y : K0GMod R r hr) : K0GMod R r hr :=
  Quot.lift
    (fun (a : List (CyclicGMod R r hr) × List (CyclicGMod R r hr)) =>
      Quot.lift (fun (b : List (CyclicGMod R r hr) × List (CyclicGMod R r hr)) =>
          Quot.mk (K0GModRel R r hr) (a.1 ++ b.1, a.2 ++ b.2))
        (fun b1 b2 (h : K0GModRel R r hr b1 b2) => Quot.sound (K0GModRel.add_congr (K0GModRel.refl a) h)) y)
    (fun a1 a2 (h : K0GModRel R r hr a1 a2) =>
      Quot.ind (β := fun y : K0GMod R r hr =>
        Quot.lift (fun (b : List (CyclicGMod R r hr) × List (CyclicGMod R r hr)) =>
            Quot.mk (K0GModRel R r hr) (a1.1 ++ b.1, a1.2 ++ b.2))
          (fun b1 b2 (hb : K0GModRel R r hr b1 b2) => Quot.sound (K0GModRel.add_congr (K0GModRel.refl a1) hb)) y =
        Quot.lift (fun (b : List (CyclicGMod R r hr) × List (CyclicGMod R r hr)) =>
            Quot.mk (K0GModRel R r hr) (a2.1 ++ b.1, a2.2 ++ b.2))
          (fun b1 b2 (hb : K0GModRel R r hr b1 b2) => Quot.sound (K0GModRel.add_congr (K0GModRel.refl a2) hb)) y)
      (fun b => Quot.sound (K0GModRel.add_congr h (K0GModRel.refl b))) y)
    x

/-- Concrete finite field `F_3` (where `r = 2` is invertible and `ζ = 2 = -1` is a primitive square root of unity). -/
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

/-- Main theorem answering MO 404824:
1. When `r` is invertible in `R`, `π_* = (-)^G` is exact on `Z/r`-short exact sequences and
   induces an additive pushforward `π_* : K0GMod R r → K0Mod R` with `π_*[E] = [E^G]`,
   `π_*[π^* M] = [M]`, and `π_*[O_G] = [O_X]` (no `1/r` factor).
2. On the trivial gerbe `X → BG_X → X`, the regular representation `p_* O_X = R[Z/r]` pushes
   forward to `π_*[p_* O_X] = [O_X]`, whereas `π_*[O_{BG_X}^{⊕ r}] = [O_X^{⊕ r}]`.
3. Any twisted line bundle `L_ζ` with `ζ^r = 1` and `1 - ζ` invertible satisfies `π_*[L_ζ] = 0`.
4. Over `F_3` (`r = 2`, `ζ = -1`), `[F_3[Z/2]] = [O_{B(Z/2)}] + [L_{sgn}]` in `K0GMod f3Ring 2`,
   with `π_*[L_{sgn}] = 0` and `π_*[F_3[Z/2]] = π_*[O_{B(Z/2)}] = [O_X]`. -/
theorem main :
    -- Parts 1, 2, 3: General cyclic Z/r-gerbe K-theoretic pushforward whenever r is invertible in R
    (∀ (R : CRing) (r : Nat) (hr : 0 < r) (invR : R.carrier),
       R.mul invR (natCast R r) = R.one →
       -- 1a: Exactness of π_* = (-)^G on short exact sequences
       (∀ {E1 E2 E3 : CyclicGMod R r hr} (f : GModHom E1 E2) (g : GModHom E2 E3),
          IsGShortExact f g → IsShortExact (invMap f) (invMap g)) ∧
       -- 1b, 2, 3: Induced integral K0 pushforward π_* : K0GMod R r → K0Mod R
       ∃ piPush : K0GMod R r hr → K0Mod R,
         (∀ x y, piPush (k0GAdd x y) = k0ModAdd (piPush x) (piPush y)) ∧
         (∀ E : CyclicGMod R r hr, piPush (k0GClass E) = k0ModClass (invSubmod E)) ∧
         (∀ M : RMod R, piPush (k0GClass (trivGMod r hr M)) = k0ModClass M) ∧
         (piPush (k0GClass (trivGMod r hr (baseRMod R))) = k0ModClass (baseRMod R)) ∧
         (piPush (k0GClass (regGMod R r hr)) = k0ModClass (baseRMod R)) ∧
         (piPush (k0GClass (trivGMod r hr (freeRMod R r))) = k0ModClass (freeRMod R r)) ∧
         (∀ (ζ u : R.carrier) (hζ : powR R ζ r = R.one),
            R.mul u (R.add R.one (R.neg ζ)) = R.one →
            piPush (k0GClass (twistedLine R r hr ζ hζ)) = k0ModZero R)) ∧
    -- Part 4: Concrete Z/2-gerbe over F_3 splitting [p_* O_X] = [O_{B(Z/2)}] + [L_{sgn}]
    (∃ (h2 : 0 < 2) (hζ : powR f3Ring ⟨2, by decide⟩ 2 = f3Ring.one),
       k0GClass (regGMod f3Ring 2 h2) =
         k0GAdd (k0GClass (trivGMod 2 h2 (baseRMod f3Ring)))
                (k0GClass (twistedLine f3Ring 2 h2 ⟨2, by decide⟩ hζ))) := by
  sorry

end OMA.S_mo_404824
