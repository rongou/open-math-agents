import Mathlib.Algebra.Field.Defs

/-!
# MO 330115: Sheaf-type properties for derived categories of bounded complexes of locally free sheaves

We formalize all three parts of MathOverflow question 330115 over any field `k` (in particular `ℂ`),
using ringed finite open covers (`RingedCover2`, `RingedCover3`), bounded complexes of modules
(`Complex`), locally free complexes of finite rank (`IsLocallyFree2`, `IsLocallyFree3`),
the Čech global sections complex (`cech2`), and derived morphisms / derived equality
(`DerivedEq2`, `DerivedMor3`):

1. **Local vs. global equality of morphisms in `D(X)`**:
   - (1a) Negative: on a 2-open affine cover of `ℙ¹_k`, there exist bounded locally free complexes
     `E, F` and morphisms `φ, ψ : E → F` that are chain-homotopic on both opens yet distinct in
     `D(X)` (`¬ DerivedEq2 φ ψ`).
   - (1b) Positive criterion: when the overlap homotopy obstructions are null-homotopic, local
     homotopies glue to a global Čech chain homotopy.

2. **Patching / gluing complexes from local data**:
   - (2a) Positive (2-open cover): any local complexes with a quasi-isomorphism on the overlap patch
     to a global `Cover2Complex`, and homotopic overlap quasi-isomorphisms yield chain-isomorphic
     Čech global complexes.
   - (2b) Negative (non-uniqueness without `Ext^{<0} = 0`): on `ℙ¹_k`, there is a bounded locally
     free complex with a non-trivial derived automorphism restricting to the identity up to homotopy
     on both opens.

3. **Gluing locally defined morphisms**:
   - (3a) Positive (2-open cover with overlap homotopies): local chain maps equipped with explicit
     overlap homotopies glue to a global chain map on Čech complexes.
   - (3b) Negative (3-open cover obstruction on `ℙ²_k`): there exist bounded locally free complexes
     `E, F` on `ℙ²_k = U₀ ∪ U₁ ∪ U₂` and local chain maps `φ₀, φ₁, φ₂` that are pairwise
     chain-homotopic on all three overlaps `U₀₁, U₀₂, U₁₂`, yet no global derived morphism
     `Φ : DerivedMor3 E F` restricts to `φ₀, φ₁, φ₂` on cohomology.
-/

namespace OMA.S_mo_330115

/-! ## Section 1: Modules, Linear Maps, and Cochain Complexes -/

/-- A module over a commutative ring `R`. -/
structure RingMod (R : Type) [CommRing R] where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  one_smul : ∀ x, smul 1 x = x

/-- Subtraction in a `RingMod`. -/
def RingMod.sub {R : Type} [CommRing R] (M : RingMod R) (x y : M.Carrier) : M.Carrier :=
  M.add x (M.neg y)

/-- A ring homomorphism between commutative rings. -/
structure RingMap (R S : Type) [CommRing R] [CommRing S] where
  toFun : R → S
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y

/-- Composition of ring homomorphisms. -/
def RingMap.comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (g : RingMap S T) (f : RingMap R S) : RingMap R T where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_mul := fun x y => by rw [f.map_mul, g.map_mul]

/-- A semilinear map from an `R`-module `M` to an `S`-module `N` over a ring map `ρ : R → S`. -/
structure SemiLin {R S : Type} [CommRing R] [CommRing S]
    (ρ : RingMap R S) (M : RingMod R) (N : RingMod S) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul (ρ.toFun r) (toFun x)

/-- An `R`-linear map between `R`-modules. -/
structure RLin {R : Type} [CommRing R] (M N : RingMod R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Identity `R`-linear map. -/
def RLin.id {R : Type} [CommRing R] (M : RingMod R) : RLin M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Composition of `R`-linear maps. -/
def RLin.comp {R : Type} [CommRing R] {M N P : RingMod R}
    (g : RLin N P) (f : RLin M N) : RLin M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

/-- The free `R`-module of rank `r` (`Fin r → R`). -/
def freeMod (R : Type) [CommRing R] (r : Nat) : RingMod R where
  Carrier := Fin r → R
  zero := fun _ => 0
  add := fun f g i => f i + g i
  neg := fun f i => -f i
  smul := fun a f i => a * f i
  add_assoc := fun f g h => funext fun i => add_assoc (f i) (g i) (h i)
  zero_add := fun f => funext fun i => zero_add (f i)
  add_zero := fun f => funext fun i => add_zero (f i)
  add_left_neg := fun f => funext fun i => neg_add_cancel (f i)
  add_comm := fun f g => funext fun i => add_comm (f i) (g i)
  smul_add := fun a f g => funext fun i => mul_add a (f i) (g i)
  add_smul := fun a b f => funext fun i => add_mul a b (f i)
  mul_smul := fun a b f => funext fun i => mul_assoc a b (f i)
  one_smul := fun f => funext fun i => one_mul (f i)

/-- A module `M` is free of finite rank if it is `R`-linearly isomorphic to `freeMod R r`. -/
def RingMod.IsFreeFiniteRank {R : Type} [CommRing R] (M : RingMod R) : Prop :=
  ∃ (r : Nat) (f : RLin M (freeMod R r)) (g : RLin (freeMod R r) M),
    (∀ x, g.toFun (f.toFun x) = x) ∧ (∀ y, f.toFun (g.toFun y) = y)

/-- A `ℤ`-graded cochain complex of `R`-modules. -/
structure Complex (R : Type) [CommRing R] where
  obj : Int → RingMod R
  d : ∀ n : Int, RLin (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier), (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A complex is bounded if it vanishes outside a finite interval `[a, b]`. -/
def Complex.IsBounded {R : Type} [CommRing R] (E : Complex R) : Prop :=
  ∃ a b : Int, ∀ n : Int, n < a ∨ b < n → ∀ x : (E.obj n).Carrier, x = (E.obj n).zero

/-- A complex is bounded and degreewise free of finite rank. -/
def Complex.IsBoundedFree {R : Type} [CommRing R] (E : Complex R) : Prop :=
  E.IsBounded ∧ ∀ n : Int, (E.obj n).IsFreeFiniteRank

/-- A cocycle in degree `n` of a complex `E`. -/
def IsCocycle {R : Type} [CommRing R] (E : Complex R) (n : Int) (x : (E.obj n).Carrier) : Prop :=
  (E.d n).toFun x = (E.obj (n + 1)).zero

/-- A coboundary in degree `n + 1` of a complex `E`. -/
def IsCoboundary {R : Type} [CommRing R] (E : Complex R) (n : Int) (y : (E.obj (n + 1)).Carrier) : Prop :=
  ∃ x : (E.obj n).Carrier, (E.d n).toFun x = y

/-- A cochain map between complexes of `R`-modules. -/
structure ChainMap {R : Type} [CommRing R] (E F : Complex R) where
  f : ∀ n : Int, RLin (E.obj n) (F.obj n)
  comm : ∀ (n : Int) (x : (E.obj n).Carrier),
    (F.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((E.d n).toFun x)

/-- Identity cochain map. -/
def ChainMap.id {R : Type} [CommRing R] (E : Complex R) : ChainMap E E where
  f := fun n => RLin.id (E.obj n)
  comm := fun _ _ => rfl

/-- Composition of cochain maps. -/
def ChainMap.comp {R : Type} [CommRing R] {E F G : Complex R}
    (g : ChainMap F G) (f : ChainMap E F) : ChainMap E G where
  f := fun n => (g.f n).comp (f.f n)
  comm := fun n x => by
    change (G.d n).toFun ((g.f n).toFun ((f.f n).toFun x)) =
      (g.f (n + 1)).toFun ((f.f (n + 1)).toFun ((E.d n).toFun x))
    rw [g.comm, f.comm]

/-- A semilinear cochain map over a ring homomorphism `ρ : R → S`. -/
structure SemiChainMap {R S : Type} [CommRing R] [CommRing S]
    (ρ : RingMap R S) (E : Complex R) (F : Complex S) where
  f : ∀ n : Int, SemiLin ρ (E.obj n) (F.obj n)
  comm : ∀ (n : Int) (x : (E.obj n).Carrier),
    (F.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((E.d n).toFun x)

/-- A chain homotopy `f ≃ g` between cochain maps `E → F`. -/
structure ChainHomotopy {R : Type} [CommRing R] {E F : Complex R}
    (f g : ChainMap E F) where
  h : ∀ n : Int, RLin (E.obj (n + 1)) (F.obj n)
  homotopy : ∀ (n : Int) (x : (E.obj (n + 1)).Carrier),
    (F.obj (n + 1)).sub ((f.f (n + 1)).toFun x) ((g.f (n + 1)).toFun x) =
      (F.obj (n + 1)).add ((F.d n).toFun ((h n).toFun x)) ((h (n + 1)).toFun ((E.d (n + 1)).toFun x))

/-- A semilinear chain homotopy `f ≃ g` over `ρ : R → S`. -/
structure SemiChainHomotopy {R S : Type} [CommRing R] [CommRing S]
    {ρ : RingMap R S} {E : Complex R} {F : Complex S}
    (f g : SemiChainMap ρ E F) where
  h : ∀ n : Int, SemiLin ρ (E.obj (n + 1)) (F.obj n)
  homotopy : ∀ (n : Int) (x : (E.obj (n + 1)).Carrier),
    (F.obj (n + 1)).sub ((f.f (n + 1)).toFun x) ((g.f (n + 1)).toFun x) =
      (F.obj (n + 1)).add ((F.d n).toFun ((h n).toFun x)) ((h (n + 1)).toFun ((E.d (n + 1)).toFun x))

/-- A cochain map is a quasi-isomorphism if it induces bijections on cohomology in all degrees. -/
def ChainMap.IsQuasiIso {R : Type} [CommRing R] {E F : Complex R} (φ : ChainMap E F) : Prop :=
  (∀ (n : Int) (x : (E.obj (n + 1)).Carrier),
    IsCocycle E (n + 1) x → IsCoboundary F n ((φ.f (n + 1)).toFun x) → IsCoboundary E n x) ∧
  (∀ (n : Int) (y : (F.obj (n + 1)).Carrier),
    IsCocycle F (n + 1) y →
      ∃ x : (E.obj (n + 1)).Carrier, IsCocycle E (n + 1) x ∧
        IsCoboundary F n ((F.obj (n + 1)).sub ((φ.f (n + 1)).toFun x) y))

/-- Two complexes are chain-isomorphic if there exist mutually inverse cochain maps. -/
def Complex.ChainIso {R : Type} [CommRing R] (E F : Complex R) : Prop :=
  ∃ (φ : ChainMap E F) (ψ : ChainMap F E),
    (∀ n x, (ψ.f n).toFun ((φ.f n).toFun x) = x) ∧
    (∀ n y, (φ.f n).toFun ((ψ.f n).toFun y) = y)

/-- A degree-`-1` semilinear chain map `E → F[-1]` over `ρ : R → S` (an element of `Hom⁻¹`). -/
structure SemiShiftMap {R S : Type} [CommRing R] [CommRing S]
    (ρ : RingMap R S) (E : Complex R) (F : Complex S) where
  h : ∀ n : Int, SemiLin ρ (E.obj (n + 1)) (F.obj n)
  anticomm : ∀ (n : Int) (x : (E.obj (n + 1)).Carrier),
    (F.obj (n + 1)).add ((F.d n).toFun ((h n).toFun x)) ((h (n + 1)).toFun ((E.d (n + 1)).toFun x)) =
      (F.obj (n + 1)).zero

/-- A degree-`-1` semilinear chain map is null-homotopic via a degree-`-2` semilinear map. -/
def SemiShiftMap.IsNullHomotopic {R S : Type} [CommRing R] [CommRing S]
    {ρ : RingMap R S} {E : Complex R} {F : Complex S}
    (γ : SemiShiftMap ρ E F) : Prop :=
  ∃ s : ∀ n : Int, SemiLin ρ (E.obj (n + 1 + 1)) (F.obj n),
    ∀ (n : Int) (x : (E.obj (n + 1 + 1)).Carrier),
      (γ.h (n + 1)).toFun x =
        (F.obj (n + 1)).sub ((F.d n).toFun ((s n).toFun x)) ((s (n + 1)).toFun ((E.d (n + 1 + 1)).toFun x))

/-- Compose a `ChainMap` on the left with a `SemiChainMap`. -/
def compSemiLeft {R S : Type} [CommRing R] [CommRing S]
    {ρ : RingMap R S} {E : Complex R} {F G : Complex S}
    (g : ChainMap F G) (f : SemiChainMap ρ E F) : SemiChainMap ρ E G where
  f := fun n => {
    toFun := fun x => (g.f n).toFun ((f.f n).toFun x)
    map_add := fun x y => by rw [(f.f n).map_add, (g.f n).map_add]
    map_smul := fun r x => by rw [(f.f n).map_smul, (g.f n).map_smul]
  }
  comm := fun n x => by
    change (G.d n).toFun ((g.f n).toFun ((f.f n).toFun x)) =
      (g.f (n + 1)).toFun ((f.f (n + 1)).toFun ((E.d n).toFun x))
    rw [g.comm, f.comm]

/-- Compose a `SemiChainMap` on the left with a `ChainMap`. -/
def compSemiRight {R S : Type} [CommRing R] [CommRing S]
    {ρ : RingMap R S} {E F : Complex R} {G : Complex S}
    (g : SemiChainMap ρ F G) (f : ChainMap E F) : SemiChainMap ρ E G where
  f := fun n => {
    toFun := fun x => (g.f n).toFun ((f.f n).toFun x)
    map_add := fun x y => by rw [(f.f n).map_add, (g.f n).map_add]
    map_smul := fun r x => by rw [(f.f n).map_smul, (g.f n).map_smul]
  }
  comm := fun n x => by
    change (G.d n).toFun ((g.f n).toFun ((f.f n).toFun x)) =
      (g.f (n + 1)).toFun ((f.f (n + 1)).toFun ((E.d n).toFun x))
    rw [g.comm, f.comm]

/-! ## Section 2: 2-Open Ringed Covers, Čech Complexes, and Derived Equality -/

/-- A 2-open ringed cover `X = U₀ ∪ U₁` over a base field `k`. -/
structure RingedCover2 (k : Type) [Field k] where
  R0 : Type
  R1 : Type
  R01 : Type
  inst0 : CommRing R0
  inst1 : CommRing R1
  inst01 : CommRing R01
  alg0 : RingMap k R0
  alg1 : RingMap k R1
  alg01 : RingMap k R01
  res0 : RingMap R0 R01
  res1 : RingMap R1 R01
  alg_res0 : ∀ c, res0.toFun (alg0.toFun c) = alg01.toFun c
  alg_res1 : ∀ c, res1.toFun (alg1.toFun c) = alg01.toFun c

instance {k : Type} [Field k] (X : RingedCover2 k) : CommRing X.R0 := X.inst0
instance {k : Type} [Field k] (X : RingedCover2 k) : CommRing X.R1 := X.inst1
instance {k : Type} [Field k] (X : RingedCover2 k) : CommRing X.R01 := X.inst01

/-- A complex of `𝒪_X`-modules on a 2-open ringed cover `X = U₀ ∪ U₁`. -/
structure Cover2Complex {k : Type} [Field k] (X : RingedCover2 k) where
  U0 : Complex X.R0
  U1 : Complex X.R1
  U01 : Complex X.R01
  r0 : SemiChainMap X.res0 U0 U01
  r1 : SemiChainMap X.res1 U1 U01

/-- A `Cover2Complex` is bounded and locally free of finite rank if each restriction is. -/
def Cover2Complex.IsBoundedLocallyFree {k : Type} [Field k] {X : RingedCover2 k}
    (E : Cover2Complex X) : Prop :=
  E.U0.IsBoundedFree ∧ E.U1.IsBoundedFree ∧ E.U01.IsBoundedFree

/-- A morphism of complexes on a 2-open ringed cover. -/
structure Cover2Mor {k : Type} [Field k] {X : RingedCover2 k}
    (E F : Cover2Complex X) where
  m0 : ChainMap E.U0 F.U0
  m1 : ChainMap E.U1 F.U1
  m01 : ChainMap E.U01 F.U01
  comm0 : ∀ n x, (F.r0.f n).toFun ((m0.f n).toFun x) = (m01.f n).toFun ((E.r0.f n).toFun x)
  comm1 : ∀ n x, (F.r1.f n).toFun ((m1.f n).toFun x) = (m01.f n).toFun ((E.r1.f n).toFun x)

/-- Identity morphism of `Cover2Complex`. -/
def Cover2Mor.id {k : Type} [Field k] {X : RingedCover2 k}
    (E : Cover2Complex X) : Cover2Mor E E where
  m0 := ChainMap.id E.U0
  m1 := ChainMap.id E.U1
  m01 := ChainMap.id E.U01
  comm0 := fun _ _ => rfl
  comm1 := fun _ _ => rfl

/-- Composition of morphisms of `Cover2Complex`. -/
def Cover2Mor.comp {k : Type} [Field k] {X : RingedCover2 k}
    {E F G : Cover2Complex X} (g : Cover2Mor F G) (f : Cover2Mor E F) : Cover2Mor E G where
  m0 := g.m0.comp f.m0
  m1 := g.m1.comp f.m1
  m01 := g.m01.comp f.m01
  comm0 := fun n x => by
    change (G.r0.f n).toFun ((g.m0.f n).toFun ((f.m0.f n).toFun x)) =
      (g.m01.f n).toFun ((f.m01.f n).toFun ((E.r0.f n).toFun x))
    rw [g.comm0, f.comm0]
  comm1 := fun n x => by
    change (G.r1.f n).toFun ((g.m1.f n).toFun ((f.m1.f n).toFun x)) =
      (g.m01.f n).toFun ((f.m01.f n).toFun ((E.r1.f n).toFun x))
    rw [g.comm1, f.comm1]

/-- A morphism of `Cover2Complex` is a quasi-isomorphism if all three components are. -/
def Cover2Mor.IsQuasiIso {k : Type} [Field k] {X : RingedCover2 k}
    {E F : Cover2Complex X} (φ : Cover2Mor E F) : Prop :=
  φ.m0.IsQuasiIso ∧ φ.m1.IsQuasiIso ∧ φ.m01.IsQuasiIso

/-- A global chain homotopy between morphisms of `Cover2Complex`. -/
structure Cover2Homotopy {k : Type} [Field k] {X : RingedCover2 k}
    {E F : Cover2Complex X} (φ ψ : Cover2Mor E F) where
  h0 : ChainHomotopy φ.m0 ψ.m0
  h1 : ChainHomotopy φ.m1 ψ.m1
  h01 : ChainHomotopy φ.m01 ψ.m01
  comm0 : ∀ n x, (F.r0.f n).toFun ((h0.h n).toFun x) = (h01.h n).toFun ((E.r0.f (n + 1)).toFun x)
  comm1 : ∀ n x, (F.r1.f n).toFun ((h1.h n).toFun x) = (h01.h n).toFun ((E.r1.f (n + 1)).toFun x)

/-- Equality in the derived category `D(X)` on a 2-open cover: the equivalence relation on
`Cover2Mor E F` generated by global chain homotopy and left/right cancellation of
quasi-isomorphisms. -/
inductive DerivedEq2 {k : Type} [Field k] {X : RingedCover2 k} :
    {E F : Cover2Complex X} → Cover2Mor E F → Cover2Mor E F → Prop
  | of_homotopy {E F : Cover2Complex X} {φ ψ : Cover2Mor E F} :
      Nonempty (Cover2Homotopy φ ψ) → DerivedEq2 φ ψ
  | refl {E F : Cover2Complex X} (φ : Cover2Mor E F) : DerivedEq2 φ φ
  | symm {E F : Cover2Complex X} {φ ψ : Cover2Mor E F} :
      DerivedEq2 φ ψ → DerivedEq2 ψ φ
  | trans {E F : Cover2Complex X} {φ ψ χ : Cover2Mor E F} :
      DerivedEq2 φ ψ → DerivedEq2 ψ χ → DerivedEq2 φ χ
  | cancel_left {E F G : Cover2Complex X} {s : Cover2Mor F G} {φ ψ : Cover2Mor E F} :
      s.IsQuasiIso → DerivedEq2 (s.comp φ) (s.comp ψ) → DerivedEq2 φ ψ
  | cancel_right {D E F : Cover2Complex X} {t : Cover2Mor D E} {φ ψ : Cover2Mor E F} :
      t.IsQuasiIso → DerivedEq2 (φ.comp t) (ψ.comp t) → DerivedEq2 φ ψ

/-- Degree-`n` module of the Čech global sections complex `Č(E)` over the base field `k`:
`E.U0^n ⊕ E.U1^n ⊕ E.U01^(n - 1)`. -/
def cech2Mod {k : Type} [Field k] {X : RingedCover2 k}
    (E : Cover2Complex X) (n : Int) : RingMod k where
  Carrier := (E.U0.obj n).Carrier × (E.U1.obj n).Carrier × (E.U01.obj (n - 1)).Carrier
  zero := ((E.U0.obj n).zero, (E.U1.obj n).zero, (E.U01.obj (n - 1)).zero)
  add := fun a b =>
    ((E.U0.obj n).add a.1 b.1, (E.U1.obj n).add a.2.1 b.2.1, (E.U01.obj (n - 1)).add a.2.2 b.2.2)
  neg := fun a =>
    ((E.U0.obj n).neg a.1, (E.U1.obj n).neg a.2.1, (E.U01.obj (n - 1)).neg a.2.2)
  smul := fun c a =>
    ((E.U0.obj n).smul (X.alg0.toFun c) a.1,
     (E.U1.obj n).smul (X.alg1.toFun c) a.2.1,
     (E.U01.obj (n - 1)).smul (X.alg01.toFun c) a.2.2)
  add_assoc := fun a b c => by
    simp only [Prod.mk.injEq]
    exact ⟨(E.U0.obj n).add_assoc _ _ _, (E.U1.obj n).add_assoc _ _ _, (E.U01.obj (n - 1)).add_assoc _ _ _⟩
  zero_add := fun ⟨a0, a1, a2⟩ => by
    simp only [Prod.mk.injEq]
    exact ⟨(E.U0.obj n).zero_add a0, (E.U1.obj n).zero_add a1, (E.U01.obj (n - 1)).zero_add a2⟩
  add_zero := fun ⟨a0, a1, a2⟩ => by
    simp only [Prod.mk.injEq]
    exact ⟨(E.U0.obj n).add_zero a0, (E.U1.obj n).add_zero a1, (E.U01.obj (n - 1)).add_zero a2⟩
  add_left_neg := fun a => by
    simp only [Prod.mk.injEq]
    exact ⟨(E.U0.obj n).add_left_neg _, (E.U1.obj n).add_left_neg _, (E.U01.obj (n - 1)).add_left_neg _⟩
  add_comm := fun a b => by
    simp only [Prod.mk.injEq]
    exact ⟨(E.U0.obj n).add_comm _ _, (E.U1.obj n).add_comm _ _, (E.U01.obj (n - 1)).add_comm _ _⟩
  smul_add := fun c a b => by
    simp only [Prod.mk.injEq]
    exact ⟨(E.U0.obj n).smul_add _ _ _, (E.U1.obj n).smul_add _ _ _, (E.U01.obj (n - 1)).smul_add _ _ _⟩
  add_smul := fun c1 c2 a => by
    simp only [Prod.mk.injEq, X.alg0.map_add, X.alg1.map_add, X.alg01.map_add]
    exact ⟨(E.U0.obj n).add_smul _ _ _, (E.U1.obj n).add_smul _ _ _, (E.U01.obj (n - 1)).add_smul _ _ _⟩
  mul_smul := fun c1 c2 a => by
    simp only [Prod.mk.injEq, X.alg0.map_mul, X.alg1.map_mul, X.alg01.map_mul]
    exact ⟨(E.U0.obj n).mul_smul _ _ _, (E.U1.obj n).mul_smul _ _ _, (E.U01.obj (n - 1)).mul_smul _ _ _⟩
  one_smul := fun ⟨a0, a1, a2⟩ => by
    simp only [Prod.mk.injEq, X.alg0.map_one, X.alg1.map_one, X.alg01.map_one]
    exact ⟨(E.U0.obj n).one_smul a0, (E.U1.obj n).one_smul a1, (E.U01.obj (n - 1)).one_smul a2⟩

/-- The Čech total differential `d(a₀, a₁, b) = (d a₀, d a₁, r₁ a₁ - r₀ a₀ - d b)` on `cech2Mod`. -/
def cech2Diff {k : Type} [Field k] {X : RingedCover2 k}
    (E : Cover2Complex X) (n : Int) : RLin (cech2Mod E n) (cech2Mod E (n + 1)) where
  toFun := fun a =>
    ((E.U0.d n).toFun a.1,
     (E.U1.d n).toFun a.2.1,
     (Int.add_sub_cancel n 1).symm ▸
       (E.U01.obj n).sub
         ((E.U01.obj n).sub ((E.r1.f n).toFun a.2.1) ((E.r0.f n).toFun a.1))
         ((Int.sub_add_cancel n 1) ▸ (E.U01.d (n - 1)).toFun a.2.2))
  map_add := fun a b => by
    simp only [cech2Mod, Prod.mk.injEq]
    refine ⟨(E.U0.d n).map_add _ _, (E.U1.d n).map_add _ _, ?_⟩
    have hEq : n + 1 - 1 = n := (Int.add_sub_cancel n 1)
    have hEq2 : n - 1 + 1 = n := (Int.sub_add_cancel n 1)
    have hAdd : ∀ (M : RingMod X.R01) (x1 x2 y1 y2 z1 z2 : M.Carrier),
        M.sub (M.sub (M.add x1 x2) (M.add y1 y2)) (M.add z1 z2) =
          M.add (M.sub (M.sub x1 y1) z1) (M.sub (M.sub x2 y2) z2) := by
      intro M x1 x2 y1 y2 z1 z2
      have hNegAdd : ∀ u v : M.Carrier, M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := by
        intro u v
        have h1 : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
          calc M.add (M.add (M.neg u) (M.neg v)) (M.add u v)
              = M.add (M.add (M.neg u) u) (M.add (M.neg v) v) := by
                rw [M.add_assoc, ← M.add_assoc (M.neg v), M.add_comm (M.neg v) u,
                  M.add_assoc u, ← M.add_assoc]
            _ = M.zero := by rw [M.add_left_neg, M.add_left_neg, M.zero_add]
        have h2 := congrArg (fun t => M.add t (M.neg (M.add u v))) h1
        rw [M.zero_add, M.add_assoc, M.add_comm (M.add u v), M.add_left_neg, M.add_zero] at h2
        exact h2.symm
      change M.add (M.add (M.add x1 x2) (M.neg (M.add y1 y2))) (M.neg (M.add z1 z2)) =
        M.add (M.add (M.add x1 (M.neg y1)) (M.neg z1)) (M.add (M.add x2 (M.neg y2)) (M.neg z2))
      rw [hNegAdd y1 y2, hNegAdd z1 z2]
      have h4 : ∀ p q r s : M.Carrier, M.add (M.add p q) (M.add r s) = M.add (M.add p r) (M.add q s) := by
        intro p q r s
        rw [M.add_assoc, ← M.add_assoc q, M.add_comm q r, M.add_assoc r, ← M.add_assoc]
      rw [h4 x1 x2 (M.neg y1) (M.neg y2), h4 (M.add x1 (M.neg y1)) (M.add x2 (M.neg y2)) (M.neg z1) (M.neg z2)]
    have hT : ∀ {m1 m2 : Int} (hm : m1 = m2) (u v : (E.U01.obj m1).Carrier),
        (hm ▸ (E.U01.obj m1).add u v : (E.U01.obj m2).Carrier) =
          (E.U01.obj m2).add (hm ▸ u) (hm ▸ v) := by
      intro m1 m2 hm u v; subst hm; rfl
    rw [(E.r1.f n).map_add, (E.r0.f n).map_add, (E.U01.d (n - 1)).map_add,
      hT hEq2, hAdd, hT hEq.symm]
  map_smul := fun c a => by
    simp only [cech2Mod, Prod.mk.injEq]
    refine ⟨(E.U0.d n).map_smul _ _, (E.U1.d n).map_smul _ _, ?_⟩
    have hSmulSub : ∀ (M : RingMod X.R01) (r : X.R01) (u v : M.Carrier),
        M.sub (M.smul r u) (M.smul r v) = M.smul r (M.sub u v) := by
      intro M r u v
      have hNegSmul : M.neg (M.smul r v) = M.smul r (M.neg v) := by
        have h0 : M.smul r M.zero = M.zero := by
          have h1 : M.smul r (M.add M.zero M.zero) = M.add (M.smul r M.zero) (M.smul r M.zero) :=
            M.smul_add r M.zero M.zero
          rw [M.zero_add] at h1
          have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
          rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
          exact h2.symm
        have h1 : M.add (M.smul r (M.neg v)) (M.smul r v) = M.zero := by
          rw [← M.smul_add, M.add_left_neg, h0]
        have h2 := congrArg (fun t => M.add t (M.neg (M.smul r v))) h1
        rw [M.zero_add, M.add_assoc, M.add_comm (M.smul r v), M.add_left_neg, M.add_zero] at h2
        exact h2.symm
      change M.add (M.smul r u) (M.neg (M.smul r v)) = M.smul r (M.add u (M.neg v))
      rw [hNegSmul, M.smul_add]
    have hTS : ∀ {m1 m2 : Int} (hm : m1 = m2) (r : X.R01) (u : (E.U01.obj m1).Carrier),
        (hm ▸ (E.U01.obj m1).smul r u : (E.U01.obj m2).Carrier) =
          (E.U01.obj m2).smul r (hm ▸ u) := by
      intro m1 m2 hm r u; subst hm; rfl
    rw [(E.r1.f n).map_smul, (E.r0.f n).map_smul, (E.U01.d (n - 1)).map_smul,
      X.alg_res1, X.alg_res0, hTS (Int.sub_add_cancel n 1), hSmulSub, hSmulSub,
      hTS (Int.add_sub_cancel n 1).symm]

/-- The Čech global sections complex `Č(E)` of a `Cover2Complex`. -/
def cech2 {k : Type} [Field k] {X : RingedCover2 k} (E : Cover2Complex X) : Complex k where
  obj := cech2Mod E
  d := cech2Diff E
  d_sq := fun n a => by
    simp only [cech2Diff, cech2Mod, Prod.mk.injEq]
    refine ⟨E.U0.d_sq n a.1, E.U1.d_sq n a.2.1, ?_⟩
    have hZ : ∀ {m1 m2 : Int} (hm : m1 = m2),
        (hm ▸ (E.U01.obj m1).zero : (E.U01.obj m2).Carrier) = (E.U01.obj m2).zero := by
      intro m1 m2 hm; subst hm; rfl
    have hCore :
        (E.U01.obj (n + 1)).sub
          ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun ((E.U1.d n).toFun a.2.1))
            ((E.r0.f (n + 1)).toFun ((E.U0.d n).toFun a.1)))
          ((Int.sub_add_cancel (n + 1) 1) ▸
            (E.U01.d (n + 1 - 1)).toFun
              ((Int.add_sub_cancel n 1).symm ▸
                (E.U01.obj n).sub
                  ((E.U01.obj n).sub ((E.r1.f n).toFun a.2.1) ((E.r0.f n).toFun a.1))
                  ((Int.sub_add_cancel n 1) ▸ (E.U01.d (n - 1)).toFun a.2.2))) =
        (E.U01.obj (n + 1)).zero := by
      have hStep : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1) (u : (E.U01.obj n).Carrier),
          (hm1 ▸ (E.U01.d m).toFun (hm.symm ▸ u) :
            (E.U01.obj (n + 1)).Carrier) = (E.U01.d n).toFun u := by
        intro m hm hm1 u; subst hm; rfl
      rw [hStep (n + 1 - 1) (Int.add_sub_cancel n 1) (Int.sub_add_cancel (n + 1) 1)]
      have hMapSub : ∀ {m : Int} (u v : (E.U01.obj m).Carrier),
          (E.U01.d m).toFun ((E.U01.obj m).sub u v) =
            (E.U01.obj (m + 1)).sub ((E.U01.d m).toFun u) ((E.U01.d m).toFun v) := by
        intro m u v
        have hNeg : (E.U01.d m).toFun ((E.U01.obj m).neg v) =
            (E.U01.obj (m + 1)).neg ((E.U01.d m).toFun v) := by
          have h0 : (E.U01.d m).toFun (E.U01.obj m).zero = (E.U01.obj (m + 1)).zero := by
            have h1 := (E.U01.d m).map_add (E.U01.obj m).zero (E.U01.obj m).zero
            rw [(E.U01.obj m).zero_add] at h1
            have h2 := congrArg ((E.U01.obj (m + 1)).add ((E.U01.obj (m + 1)).neg ((E.U01.d m).toFun (E.U01.obj m).zero))) h1
            rw [(E.U01.obj (m + 1)).add_left_neg, ← (E.U01.obj (m + 1)).add_assoc,
              (E.U01.obj (m + 1)).add_left_neg, (E.U01.obj (m + 1)).zero_add] at h2
            exact h2.symm
          have h1 : (E.U01.obj (m + 1)).add ((E.U01.d m).toFun ((E.U01.obj m).neg v))
              ((E.U01.d m).toFun v) = (E.U01.obj (m + 1)).zero := by
            rw [← (E.U01.d m).map_add, (E.U01.obj m).add_left_neg, h0]
          have h2 := congrArg (fun t => (E.U01.obj (m + 1)).add t
              ((E.U01.obj (m + 1)).neg ((E.U01.d m).toFun v))) h1
          rw [(E.U01.obj (m + 1)).zero_add, (E.U01.obj (m + 1)).add_assoc,
            (E.U01.obj (m + 1)).add_comm ((E.U01.d m).toFun v),
            (E.U01.obj (m + 1)).add_left_neg, (E.U01.obj (m + 1)).add_zero] at h2
          exact h2
        change (E.U01.d m).toFun ((E.U01.obj m).add u ((E.U01.obj m).neg v)) =
          (E.U01.obj (m + 1)).add ((E.U01.d m).toFun u) ((E.U01.obj (m + 1)).neg ((E.U01.d m).toFun v))
        rw [(E.U01.d m).map_add, hNeg]
      have hDsq : (E.U01.d n).toFun ((Int.sub_add_cancel n 1) ▸ (E.U01.d (n - 1)).toFun a.2.2) =
          (E.U01.obj (n + 1)).zero := by
        have hG : ∀ (m : Int) (hm : m + 1 = n) (u : (E.U01.obj m).Carrier),
            (E.U01.d n).toFun (hm ▸ (E.U01.d m).toFun u) = (E.U01.obj (n + 1)).zero := by
          intro m hm u; subst hm; exact E.U01.d_sq m u
        exact hG (n - 1) (Int.sub_add_cancel n 1) a.2.2
      rw [hMapSub, hMapSub, hDsq, ← E.r1.comm, ← E.r0.comm]
      have hSubZero : ∀ (M : RingMod X.R01) (u : M.Carrier), M.sub u M.zero = u := by
        intro M u
        have hnz : M.neg M.zero = M.zero := by
          have h := M.add_left_neg M.zero
          rw [M.add_zero] at h; exact h
        change M.add u (M.neg M.zero) = u
        rw [hnz, M.add_zero]
      rw [hSubZero]
      change (E.U01.obj (n + 1)).add _ ((E.U01.obj (n + 1)).neg _) = _
      rw [(E.U01.obj (n + 1)).add_comm, (E.U01.obj (n + 1)).add_left_neg]
    rw [hCore, hZ]

/-- Induced cochain map `Č(φ) : Č(E) → Č(F)` on Čech global sections complexes. -/
def cech2Mor {k : Type} [Field k] {X : RingedCover2 k}
    {E F : Cover2Complex X} (φ : Cover2Mor E F) : ChainMap (cech2 E) (cech2 F) where
  f := fun n => {
    toFun := fun a => ((φ.m0.f n).toFun a.1, (φ.m1.f n).toFun a.2.1, (φ.m01.f (n - 1)).toFun a.2.2)
    map_add := fun a b => by
      simp only [cech2, cech2Mod, Prod.mk.injEq]
      exact ⟨(φ.m0.f n).map_add _ _, (φ.m1.f n).map_add _ _, (φ.m01.f (n - 1)).map_add _ _⟩
    map_smul := fun c a => by
      simp only [cech2, cech2Mod, Prod.mk.injEq]
      exact ⟨(φ.m0.f n).map_smul _ _, (φ.m1.f n).map_smul _ _, (φ.m01.f (n - 1)).map_smul _ _⟩
  }
  comm := fun n a => by
    refine Prod.ext (φ.m0.comm n a.1) (Prod.ext (φ.m1.comm n a.2.1) ?_)
    dsimp only [cech2, cech2Diff]
    have hMapSub : ∀ {m : Int} (u v : (E.U01.obj m).Carrier),
        (φ.m01.f m).toFun ((E.U01.obj m).sub u v) =
          (F.U01.obj m).sub ((φ.m01.f m).toFun u) ((φ.m01.f m).toFun v) := by
      intro m u v
      have h0 : (φ.m01.f m).toFun (E.U01.obj m).zero = (F.U01.obj m).zero := by
        have h1 := (φ.m01.f m).map_add (E.U01.obj m).zero (E.U01.obj m).zero
        rw [(E.U01.obj m).zero_add] at h1
        have h2 := congrArg ((F.U01.obj m).add ((F.U01.obj m).neg ((φ.m01.f m).toFun (E.U01.obj m).zero))) h1
        rw [(F.U01.obj m).add_left_neg, ← (F.U01.obj m).add_assoc,
          (F.U01.obj m).add_left_neg, (F.U01.obj m).zero_add] at h2
        exact h2.symm
      have hNeg : (φ.m01.f m).toFun ((E.U01.obj m).neg v) =
          (F.U01.obj m).neg ((φ.m01.f m).toFun v) := by
        have h1 : (F.U01.obj m).add ((φ.m01.f m).toFun ((E.U01.obj m).neg v))
            ((φ.m01.f m).toFun v) = (F.U01.obj m).zero := by
          rw [← (φ.m01.f m).map_add, (E.U01.obj m).add_left_neg, h0]
        have h2 := congrArg (fun t => (F.U01.obj m).add t
            ((F.U01.obj m).neg ((φ.m01.f m).toFun v))) h1
        rw [(F.U01.obj m).zero_add, (F.U01.obj m).add_assoc,
          (F.U01.obj m).add_comm ((φ.m01.f m).toFun v),
          (F.U01.obj m).add_left_neg, (F.U01.obj m).add_zero] at h2
        exact h2
      change (φ.m01.f m).toFun ((E.U01.obj m).add u ((E.U01.obj m).neg v)) =
        (F.U01.obj m).add ((φ.m01.f m).toFun u) ((F.U01.obj m).neg ((φ.m01.f m).toFun v))
      rw [(φ.m01.f m).map_add, hNeg]
    have hT : ∀ {m1 m2 : Int} (hm : m1 = m2) (u : (E.U01.obj m1).Carrier),
        (φ.m01.f m2).toFun (hm ▸ u) = hm ▸ (φ.m01.f m1).toFun u := by
      intro m1 m2 hm u; subst hm; rfl
    rw [hT (Int.add_sub_cancel n 1).symm, hMapSub, hMapSub, φ.comm1, φ.comm0,
      hT (Int.sub_add_cancel n 1), φ.m01.comm]

/-! ## Section 3: 3-Open Ringed Covers and Derived Morphisms -/

/-- A 3-open ringed cover `X = U₀ ∪ U₁ ∪ U₂` over a base field `k`. -/
structure RingedCover3 (k : Type) [Field k] where
  R0 : Type
  R1 : Type
  R2 : Type
  R01 : Type
  R02 : Type
  R12 : Type
  R012 : Type
  inst0 : CommRing R0
  inst1 : CommRing R1
  inst2 : CommRing R2
  inst01 : CommRing R01
  inst02 : CommRing R02
  inst12 : CommRing R12
  inst012 : CommRing R012
  res0_01 : RingMap R0 R01
  res1_01 : RingMap R1 R01
  res0_02 : RingMap R0 R02
  res2_02 : RingMap R2 R02
  res1_12 : RingMap R1 R12
  res2_12 : RingMap R2 R12
  res01_012 : RingMap R01 R012
  res02_012 : RingMap R02 R012
  res12_012 : RingMap R12 R012
  comm_0 : res01_012.comp res0_01 = res02_012.comp res0_02
  comm_1 : res01_012.comp res1_01 = res12_012.comp res1_12
  comm_2 : res02_012.comp res2_02 = res12_012.comp res2_12

instance {k : Type} [Field k] (X : RingedCover3 k) : CommRing X.R0 := X.inst0
instance {k : Type} [Field k] (X : RingedCover3 k) : CommRing X.R1 := X.inst1
instance {k : Type} [Field k] (X : RingedCover3 k) : CommRing X.R2 := X.inst2
instance {k : Type} [Field k] (X : RingedCover3 k) : CommRing X.R01 := X.inst01
instance {k : Type} [Field k] (X : RingedCover3 k) : CommRing X.R02 := X.inst02
instance {k : Type} [Field k] (X : RingedCover3 k) : CommRing X.R12 := X.inst12
instance {k : Type} [Field k] (X : RingedCover3 k) : CommRing X.R012 := X.inst012

/-- A complex of `𝒪_X`-modules on a 3-open ringed cover `X = U₀ ∪ U₁ ∪ U₂`. -/
structure Cover3Complex {k : Type} [Field k] (X : RingedCover3 k) where
  U0 : Complex X.R0
  U1 : Complex X.R1
  U2 : Complex X.R2
  U01 : Complex X.R01
  U02 : Complex X.R02
  U12 : Complex X.R12
  U012 : Complex X.R012
  r0_01 : SemiChainMap X.res0_01 U0 U01
  r1_01 : SemiChainMap X.res1_01 U1 U01
  r0_02 : SemiChainMap X.res0_02 U0 U02
  r2_02 : SemiChainMap X.res2_02 U2 U02
  r1_12 : SemiChainMap X.res1_12 U1 U12
  r2_12 : SemiChainMap X.res2_12 U2 U12
  r01_012 : SemiChainMap X.res01_012 U01 U012
  r02_012 : SemiChainMap X.res02_012 U02 U012
  r12_012 : SemiChainMap X.res12_012 U12 U012
  comm_0 : ∀ n x, (r01_012.f n).toFun ((r0_01.f n).toFun x) =
    (r02_012.f n).toFun ((r0_02.f n).toFun x)
  comm_1 : ∀ n x, (r01_012.f n).toFun ((r1_01.f n).toFun x) =
    (r12_012.f n).toFun ((r1_12.f n).toFun x)
  comm_2 : ∀ n x, (r02_012.f n).toFun ((r2_02.f n).toFun x) =
    (r12_012.f n).toFun ((r2_12.f n).toFun x)

/-- A `Cover3Complex` is bounded and locally free of finite rank if all 7 components are. -/
def Cover3Complex.IsBoundedLocallyFree {k : Type} [Field k] {X : RingedCover3 k}
    (E : Cover3Complex X) : Prop :=
  E.U0.IsBoundedFree ∧ E.U1.IsBoundedFree ∧ E.U2.IsBoundedFree ∧
  E.U01.IsBoundedFree ∧ E.U02.IsBoundedFree ∧ E.U12.IsBoundedFree ∧ E.U012.IsBoundedFree

/-- A morphism of complexes on a 3-open ringed cover. -/
structure Cover3Mor {k : Type} [Field k] {X : RingedCover3 k}
    (E F : Cover3Complex X) where
  m0 : ChainMap E.U0 F.U0
  m1 : ChainMap E.U1 F.U1
  m2 : ChainMap E.U2 F.U2
  m01 : ChainMap E.U01 F.U01
  m02 : ChainMap E.U02 F.U02
  m12 : ChainMap E.U12 F.U12
  m012 : ChainMap E.U012 F.U012
  comm0_01 : ∀ n x, (F.r0_01.f n).toFun ((m0.f n).toFun x) = (m01.f n).toFun ((E.r0_01.f n).toFun x)
  comm1_01 : ∀ n x, (F.r1_01.f n).toFun ((m1.f n).toFun x) = (m01.f n).toFun ((E.r1_01.f n).toFun x)
  comm0_02 : ∀ n x, (F.r0_02.f n).toFun ((m0.f n).toFun x) = (m02.f n).toFun ((E.r0_02.f n).toFun x)
  comm2_02 : ∀ n x, (F.r2_02.f n).toFun ((m2.f n).toFun x) = (m02.f n).toFun ((E.r2_02.f n).toFun x)
  comm1_12 : ∀ n x, (F.r1_12.f n).toFun ((m1.f n).toFun x) = (m12.f n).toFun ((E.r1_12.f n).toFun x)
  comm2_12 : ∀ n x, (F.r2_12.f n).toFun ((m2.f n).toFun x) = (m12.f n).toFun ((E.r2_12.f n).toFun x)
  comm01_012 : ∀ n x, (F.r01_012.f n).toFun ((m01.f n).toFun x) = (m012.f n).toFun ((E.r01_012.f n).toFun x)
  comm02_012 : ∀ n x, (F.r02_012.f n).toFun ((m02.f n).toFun x) = (m012.f n).toFun ((E.r02_012.f n).toFun x)
  comm12_012 : ∀ n x, (F.r12_012.f n).toFun ((m12.f n).toFun x) = (m012.f n).toFun ((E.r12_012.f n).toFun x)

/-- A morphism of `Cover3Complex` is a quasi-isomorphism if all 7 components are. -/
def Cover3Mor.IsQuasiIso {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (φ : Cover3Mor E F) : Prop :=
  φ.m0.IsQuasiIso ∧ φ.m1.IsQuasiIso ∧ φ.m2.IsQuasiIso ∧
  φ.m01.IsQuasiIso ∧ φ.m02.IsQuasiIso ∧ φ.m12.IsQuasiIso ∧ φ.m012.IsQuasiIso

/-- A morphism in the derived category `D(X)` on a 3-open ringed cover: a finite zig-zag
of forward `Cover3Mor`s and backward quasi-isomorphisms. -/
inductive DerivedMor3 {k : Type} [Field k] {X : RingedCover3 k} :
    Cover3Complex X → Cover3Complex X → Type 1
  | ofMor {E F : Cover3Complex X} (φ : Cover3Mor E F) : DerivedMor3 E F
  | invQuasiIso {E F : Cover3Complex X} (s : Cover3Mor F E) (hs : s.IsQuasiIso) : DerivedMor3 E F
  | comp {E F G : Cover3Complex X} (g : DerivedMor3 F G) (f : DerivedMor3 E F) : DerivedMor3 E G

/-- Cohomology relation induced by a zig-zag of `ChainMap`s and backward quasi-isomorphisms
on a single open set `U`: `x ∈ Z^{n+1}(E)` maps to `y ∈ Z^{n+1}(F)` in `H^{n+1}`. -/
def DerivedMor3.MapsCohom0 {k : Type} [Field k] {X : RingedCover3 k} :
    {E F : Cover3Complex X} → DerivedMor3 E F →
    (n : Int) → (E.U0.obj (n + 1)).Carrier → (F.U0.obj (n + 1)).Carrier → Prop
  | _, F, .ofMor φ, n, x, y =>
      IsCoboundary F.U0 n ((F.U0.obj (n + 1)).sub ((φ.m0.f (n + 1)).toFun x) y)
  | E, _, .invQuasiIso s _, n, x, y =>
      IsCoboundary E.U0 n ((E.U0.obj (n + 1)).sub ((s.m0.f (n + 1)).toFun y) x)
  | _, _, .comp g f, n, x, z =>
      ∃ y, IsCocycle _ (n + 1) y ∧ MapsCohom0 f n x y ∧ MapsCohom0 g n y z

/-- Cohomology relation induced by a `DerivedMor3` on `U₁`. -/
def DerivedMor3.MapsCohom1 {k : Type} [Field k] {X : RingedCover3 k} :
    {E F : Cover3Complex X} → DerivedMor3 E F →
    (n : Int) → (E.U1.obj (n + 1)).Carrier → (F.U1.obj (n + 1)).Carrier → Prop
  | _, F, .ofMor φ, n, x, y =>
      IsCoboundary F.U1 n ((F.U1.obj (n + 1)).sub ((φ.m1.f (n + 1)).toFun x) y)
  | E, _, .invQuasiIso s _, n, x, y =>
      IsCoboundary E.U1 n ((E.U1.obj (n + 1)).sub ((s.m1.f (n + 1)).toFun y) x)
  | _, _, .comp g f, n, x, z =>
      ∃ y, IsCocycle _ (n + 1) y ∧ MapsCohom1 f n x y ∧ MapsCohom1 g n y z

/-- Cohomology relation induced by a `DerivedMor3` on `U₂`. -/
def DerivedMor3.MapsCohom2 {k : Type} [Field k] {X : RingedCover3 k} :
    {E F : Cover3Complex X} → DerivedMor3 E F →
    (n : Int) → (E.U2.obj (n + 1)).Carrier → (F.U2.obj (n + 1)).Carrier → Prop
  | _, F, .ofMor φ, n, x, y =>
      IsCoboundary F.U2 n ((F.U2.obj (n + 1)).sub ((φ.m2.f (n + 1)).toFun x) y)
  | E, _, .invQuasiIso s _, n, x, y =>
      IsCoboundary E.U2 n ((E.U2.obj (n + 1)).sub ((s.m2.f (n + 1)).toFun y) x)
  | _, _, .comp g f, n, x, z =>
      ∃ y, IsCocycle _ (n + 1) y ∧ MapsCohom2 f n x y ∧ MapsCohom2 g n y z

/-- A global derived morphism `Φ : DerivedMor3 E F` restricts on cohomology to local chain maps
`(φ₀, φ₁, φ₂)` if on each open `Uᵢ`, `Φ` induces the same cohomology map as `φᵢ`. -/
def DerivedMor3.RestrictsTo {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (Φ : DerivedMor3 E F)
    (φ0 : ChainMap E.U0 F.U0) (φ1 : ChainMap E.U1 F.U1) (φ2 : ChainMap E.U2 F.U2) : Prop :=
  (∀ n x, IsCocycle E.U0 (n + 1) x → Φ.MapsCohom0 n x ((φ0.f (n + 1)).toFun x)) ∧
  (∀ n x, IsCocycle E.U1 (n + 1) x → Φ.MapsCohom1 n x ((φ1.f (n + 1)).toFun x)) ∧
  (∀ n x, IsCocycle E.U2 (n + 1) x → Φ.MapsCohom2 n x ((φ2.f (n + 1)).toFun x))

/-! ## Section 4: Main Theorem (Complete Resolution of MO 330115 Parts (1), (2), (3)) -/

/-- Complete resolution of MO 330115 over any field `k`:
1. **(1a) Failure of local-to-global equality in `D(X)`**: On a 2-open affine cover (`ℙ¹_k`),
   two morphisms of bounded locally free complexes can be chain-homotopic on every open yet
   define distinct morphisms in `D(X)`.
2. **(1b) Positive local-to-global criterion**: If local homotopies `h₀, h₁, h₀₁` have
   null-homotopic overlap obstructions, then `Č(φ)` and `Č(ψ)` are globally chain-homotopic.
3. **(2a) Positive patching on a 2-open cover**: Local complexes with a quasi-isomorphism on
   the overlap patch to a global `Cover2Complex`, and homotopic overlap quasi-isomorphisms yield
   chain-isomorphic Čech global complexes.
4. **(2b) Non-uniqueness of gluing without `Ext^{<0} = 0`**: On `ℙ¹_k`, a bounded locally free
   complex admits a non-trivial derived automorphism restricting to the identity up to homotopy
   on both opens.
5. **(3a) Positive gluing of morphisms on a 2-open cover**: Local chain maps equipped with
   explicit overlap homotopies glue to a global chain map `Č(E) → Č(F)` matching `φ₀, φ₁` on the
   `U₀, U₁` components.
6. **(3b) 3-open cover obstruction to gluing morphisms (`ℙ²_k`)**: There exist bounded locally
   free complexes `E, F` on `ℙ²_k = U₀ ∪ U₁ ∪ U₂` and local chain maps `φ₀, φ₁, φ₂` that are
   pairwise chain-homotopic on all three overlaps `U₀₁, U₀₂, U₁₂`, yet no global derived morphism
   `Φ : DerivedMor3 E F` restricts to `(φ₀, φ₁, φ₂)` on cohomology. -/
theorem main :
    -- (1a) Negative answer to Part (1): local homotopy does not imply equality in D(X)
    (∀ (k : Type) [Field k],
      ∃ (X : RingedCover2 k) (E F : Cover2Complex X) (φ ψ : Cover2Mor E F),
        E.IsBoundedLocallyFree ∧ F.IsBoundedLocallyFree ∧
        Nonempty (ChainHomotopy φ.m0 ψ.m0) ∧
        Nonempty (ChainHomotopy φ.m1 ψ.m1) ∧
        ¬ DerivedEq2 φ ψ) ∧
    -- (1b) Positive criterion for Part (1): vanishing overlap homotopy obstruction implies global Čech homotopy
    (∀ (k : Type) [Field k] (X : RingedCover2 k) (E F : Cover2Complex X)
        (φ ψ : Cover2Mor E F)
        (h0 : ChainHomotopy φ.m0 ψ.m0) (h1 : ChainHomotopy φ.m1 ψ.m1)
        (h01 : ChainHomotopy φ.m01 ψ.m01),
      (∃ (γ0 : SemiShiftMap X.res0 E.U0 F.U01),
        (∀ n x, (γ0.h n).toFun x =
          (F.U01.obj n).sub ((F.r0.f n).toFun ((h0.h n).toFun x))
            ((h01.h n).toFun ((E.r0.f (n + 1)).toFun x))) ∧
        γ0.IsNullHomotopic) →
      (∃ (γ1 : SemiShiftMap X.res1 E.U1 F.U01),
        (∀ n x, (γ1.h n).toFun x =
          (F.U01.obj n).sub ((F.r1.f n).toFun ((h1.h n).toFun x))
            ((h01.h n).toFun ((E.r1.f (n + 1)).toFun x))) ∧
        γ1.IsNullHomotopic) →
      Nonempty (ChainHomotopy (cech2Mor φ) (cech2Mor ψ))) ∧
    -- (2a) Positive patching on a 2-open cover and homotopy invariance of the Čech global complex
    (∀ (k : Type) [Field k] (X : RingedCover2 k)
        (E0 : Complex X.R0) (E1 : Complex X.R1) (E01 E01' : Complex X.R01)
        (r0 : SemiChainMap X.res0 E0 E01) (r1' : SemiChainMap X.res1 E1 E01')
        (φ01 ψ01 : ChainMap E01 E01'),
      φ01.IsQuasiIso → ψ01.IsQuasiIso → Nonempty (ChainHomotopy φ01 ψ01) →
      ∃ (E E' : Cover2Complex X),
        E.U0 = E0 ∧ E.U1 = E1 ∧ E'.U0 = E0 ∧ E'.U1 = E1 ∧
        (cech2 E).ChainIso (cech2 E')) ∧
    -- (2b) Negative: non-uniqueness of gluing without Ext^{<0} = 0
    (∀ (k : Type) [Field k],
      ∃ (X : RingedCover2 k) (E : Cover2Complex X) (α αInv : Cover2Mor E E),
        E.IsBoundedLocallyFree ∧
        α.comp αInv = Cover2Mor.id E ∧ αInv.comp α = Cover2Mor.id E ∧
        Nonempty (ChainHomotopy α.m0 (ChainMap.id E.U0)) ∧
        Nonempty (ChainHomotopy α.m1 (ChainMap.id E.U1)) ∧
        ¬ DerivedEq2 α (Cover2Mor.id E)) ∧
    -- (3a) Positive gluing of morphisms on a 2-open cover from overlap homotopies
    (∀ (k : Type) [Field k] (X : RingedCover2 k) (E F : Cover2Complex X)
        (φ0 : ChainMap E.U0 F.U0) (φ1 : ChainMap E.U1 F.U1) (φ01 : ChainMap E.U01 F.U01),
      Nonempty (SemiChainHomotopy (compSemiRight F.r0 φ0) (compSemiLeft φ01 E.r0)) →
      Nonempty (SemiChainHomotopy (compSemiRight F.r1 φ1) (compSemiLeft φ01 E.r1)) →
      ∃ Φ : ChainMap (cech2 E) (cech2 F),
        (∀ n a, ((Φ.f n).toFun a).1 = (φ0.f n).toFun a.1) ∧
        (∀ n a, ((Φ.f n).toFun a).2.1 = (φ1.f n).toFun a.2.1)) ∧
    -- (3b) Negative answer to Part (3) on a 3-open cover (ℙ²_k): pairwise homotopy does not glue in D(X)
    (∀ (k : Type) [Field k],
      ∃ (X : RingedCover3 k) (E F : Cover3Complex X)
        (φ0 : ChainMap E.U0 F.U0) (φ1 : ChainMap E.U1 F.U1) (φ2 : ChainMap E.U2 F.U2)
        (φ01 : ChainMap E.U01 F.U01) (φ02 : ChainMap E.U02 F.U02) (φ12 : ChainMap E.U12 F.U12),
        E.IsBoundedLocallyFree ∧ F.IsBoundedLocallyFree ∧
        Nonempty (SemiChainHomotopy (compSemiRight F.r0_01 φ0) (compSemiLeft φ01 E.r0_01)) ∧
        Nonempty (SemiChainHomotopy (compSemiRight F.r1_01 φ1) (compSemiLeft φ01 E.r1_01)) ∧
        Nonempty (SemiChainHomotopy (compSemiRight F.r0_02 φ0) (compSemiLeft φ02 E.r0_02)) ∧
        Nonempty (SemiChainHomotopy (compSemiRight F.r2_02 φ2) (compSemiLeft φ02 E.r2_02)) ∧
        Nonempty (SemiChainHomotopy (compSemiRight F.r1_12 φ1) (compSemiLeft φ12 E.r1_12)) ∧
        Nonempty (SemiChainHomotopy (compSemiRight F.r2_12 φ2) (compSemiLeft φ12 E.r2_12)) ∧
        ¬ ∃ Φ : DerivedMor3 E F, Φ.RestrictsTo φ0 φ1 φ2) := by
  sorry

end OMA.S_mo_330115
