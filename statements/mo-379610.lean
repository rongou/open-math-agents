import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 379610 — Yoneda product on Ext and the de Rham DGA

Reference: https://mathoverflow.net/questions/379610

Let `M` be a closed manifold and consider the constant sheaf `ℝ_M`. The Yoneda product on
`Ext*(ℝ_M, ℝ_M) = H*(M; ℝ)` coincides with the usual cup product of cohomology, and more
generally the differential graded algebra `RHom(ℝ_M, ℝ_M)` is quasi-isomorphic as a DGA to
the algebra of differential forms `Ω*(M)`.

We formalize this in full generality for presheaves of unital differential graded algebras
(such as the de Rham sheaf `Ω*_M` on `Open(M)^op`, or equivariant cochain algebras on `BG`)
over an arbitrary commutative ring `K` on an arbitrary small category `C`:

1. **Part 1 (Canonical DGA morphism and retraction)**: For any presheaf of unital DGAs `A`
   on `C`, the global-section algebra `Γ(A)` maps to the presheaf endomorphism DGA
   `End*(A) = Hom*_{PSh(C)}(A, A)` via left multiplication `Φ(α)_n(ω) = α ∧ ω`. This `Φ` is
   a strict DGA morphism (commuting with differentials, preserving unit, and turning the
   wedge/cup product into Yoneda composition), and evaluation at `1 ∈ Γ^0(A)` is a cochain
   retraction `ev_1 : End*(A) → Γ(A)` satisfying `ev_1 ∘ Φ = id` strictly.

2. **Part 2 (Strict DGA quasi-isomorphism for `A`-dg-module resolutions)**: For any left
   `A`-dg-module `I` and left `A`-linear cochain map `q : A → I` (such as a functorial
   Godement or acyclic `Ω*_M`-module resolution), left multiplication `Φ_I : Γ(A) → End*(I)`
   is a strict DGA morphism with `ev_{q(1)} ∘ Φ_I = Γ(q)`. Whenever `Γ(q)` and `ev_{q(1)}`
   are quasi-isomorphisms, `Φ_I` is a strict DGA quasi-isomorphism inducing a graded
   `K`-algebra isomorphism `H*(Γ(A)) ≅ H*(End*(I))` sending cup product to Yoneda product.

3. **Part 3 (General injective-resolution zig-zag)**: Without assuming any `A`-module
   structure on `I`, for any cochain map `q : A → I` such that `Γ(q) : Γ(A) → Γ(I)`,
   `q* : End*(I) → Hom*(A, I)`, and `ev_1 : Hom*(A, I) → Γ(I)` are quasi-isomorphisms
   (the defining property of an injective resolution `I` of the constant sheaf), every
   cocycle `α ∈ Z^p(Γ(A))` has a cohomology-unique Yoneda representative `g ∈ Z^p(End*(I))`
   characterized by `g ∘ q ~ q ∘ Φ(α)` in `Hom*(A, I)`, every `g ∈ Z^p(End*(I))` arises
   this way, and Yoneda composition agrees with the cup/wedge product: if
   `g ∘ q ~ q ∘ Φ(α)` and `h ∘ q ~ q ∘ Φ(β)`, then `(g ∘ h) ∘ q ~ q ∘ Φ(α ∧ β)`.

4. **Part 4 (Coupled positive and negative non-degenerate witnesses)**:
   - *Positive witness*: Over `K = F2` and `C = BC_2` (equivariant sheaves for `C_2`),
     the explicit periodic injective DGA resolution `I* = (F2^{C_2})*` of the constant
     sheaf `F2` satisfies the quasi-isomorphism hypothesis on `ev_1`, so `Φ` is a strict
     DGA quasi-isomorphism, and the degree-1 cocycle `x = 1_1 ∈ Z^1(Γ(I))` has both
     non-coboundary cup square `x ∧ x` and non-coboundary Yoneda square `Φ(x) ∘ Φ(x)`.
   - *Negative witness*: Over `K = F2` on the point category `1` (global cochains without
     sheaf locality), the exterior DGA `Λ*(x) = F2[x]/(x^2)` (modeling global de Rham
     cochains of `S^1` with `d = 0`) has `ev_1 : End*(Λ*(x)) → Λ*(x)` failing to be a
     quasi-isomorphism (an explicit degree-0 cocycle in `ker(ev_1)` is not a coboundary),
     demonstrating why naive global-section `End*` fails without sheaf-level acyclicity.
-/

namespace OMA.S_mo_379610

/-! ## 1. Commutative rings, `K`-modules, and small categories -/

/-- A commutative unital ring. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def CRing.sub {K : CRing} (a b : K.Carrier) : K.Carrier := K.add a (K.neg b)

/-- A left module over a commutative ring `K`. -/
structure KMod (K : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul K.one x = x
  mul_smul : ∀ c d x, smul (K.mul c d) x = smul c (smul d x)
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (K.add c d) x = add (smul c x) (smul d x)

def KMod.sub {K : CRing} (M : KMod K) (x y : M.Carrier) : M.Carrier :=
  M.add x (M.neg y)

/-- Sign scaling `(-1)^n · x` in a `K`-module. -/
def signSmul {K : CRing} (M : KMod K) (n : Nat) (x : M.Carrier) : M.Carrier :=
  if n % 2 = 0 then x else M.neg x

/-- A `K`-linear map between `K`-modules. -/
structure KHom {K : CRing} (M N : KMod K) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (M.smul c x) = N.smul c (toFun x)

def idKHom {K : CRing} (M : KMod K) : KHom M M where
  toFun := id
  map_add _ _ := rfl
  map_smul _ _ := rfl

def compKHom {K : CRing} {L M N : KMod K} (g : KHom M N) (f : KHom L M) : KHom L N where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul c x := by rw [f.map_smul, g.map_smul]

/-- A small category `C` (e.g., `Open(M)^op` for a manifold `M`, or `BG` for a group `G`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ U : Obj, Hom U U
  comp : ∀ {U V W : Obj}, Hom V W → Hom U V → Hom U W
  id_comp : ∀ {U V : Obj} (f : Hom U V), comp (id V) f = f
  comp_id : ∀ {U V : Obj} (f : Hom U V), comp f (id U) = f
  comp_assoc : ∀ {U V W X : Obj} (h : Hom W X) (g : Hom V W) (f : Hom U V),
    comp h (comp g f) = comp (comp h g) f

/-! ## 2. Presheaves of `K`-modules, cochain complexes, and global sections -/

/-- A presheaf (covariant functor from `C`, e.g. `C = Open(M)^op`) of `K`-modules. -/
structure PSh (K : CRing) (C : SmallCat) where
  sec : C.Obj → KMod K
  res : ∀ {U V : C.Obj}, C.Hom U V → KHom (sec U) (sec V)
  res_id : ∀ (U : C.Obj) (x : (sec U).Carrier), (res (C.id U)).toFun x = x
  res_comp : ∀ {U V W : C.Obj} (g : C.Hom V W) (f : C.Hom U V) (x : (sec U).Carrier),
    (res (C.comp g f)).toFun x = (res g).toFun ((res f).toFun x)

/-- A natural transformation of presheaves of `K`-modules. -/
structure PShHom {K : CRing} {C : SmallCat} (F G : PSh K C) where
  app : ∀ U : C.Obj, KHom (F.sec U) (G.sec U)
  naturality : ∀ {U V : C.Obj} (f : C.Hom U V) (x : (F.sec U).Carrier),
    (G.res f).toFun ((app U).toFun x) = (app V).toFun ((F.res f).toFun x)

def idPShHom {K : CRing} {C : SmallCat} (F : PSh K C) : PShHom F F where
  app U := idKHom (F.sec U)
  naturality _ _ := rfl

def compPShHom {K : CRing} {C : SmallCat} {F G H : PSh K C}
    (g : PShHom G H) (f : PShHom F G) : PShHom F H where
  app U := compKHom (g.app U) (f.app U)
  naturality u x := by
    change (H.res u).toFun ((g.app _).toFun ((f.app _).toFun x)) =
      (g.app _).toFun ((f.app _).toFun ((F.res u).toFun x))
    rw [g.naturality u, f.naturality u]

/-- A non-negatively graded cochain complex of presheaves of `K`-modules. -/
structure PShComplex (K : CRing) (C : SmallCat) where
  obj : Nat → PSh K C
  d : ∀ n : Nat, PShHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Nat) (U : C.Obj) (x : ((obj n).sec U).Carrier),
    ((d (n + 1)).app U).toFun (((d n).app U).toFun x) = ((obj (n + 2)).sec U).zero

/-- Degree cast along `m1 = m2` for a cochain complex of presheaves. -/
def pshCast {K : CRing} {C : SmallCat} (F : PShComplex K C) {m1 m2 : Nat} (h : m1 = m2)
    (U : C.Obj) (x : ((F.obj m1).sec U).Carrier) : ((F.obj m2).sec U).Carrier :=
  cast (congrArg (fun m => ((F.obj m).sec U).Carrier) h) x

/-- Degree cast as a presheaf morphism. -/
def pshCastHom {K : CRing} {C : SmallCat} (F : PShComplex K C) {m1 m2 : Nat} (h : m1 = m2) :
    PShHom (F.obj m1) (F.obj m2) := by
  subst h
  exact idPShHom (F.obj m1)

/-- A global section of a presheaf `F` is a compatible family `{s_U ∈ F(U)}_{U ∈ C}`
(equivalently, a morphism `K_C → F` from the constant presheaf). -/
structure GlobalSec {K : CRing} {C : SmallCat} (F : PSh K C) where
  val : ∀ U : C.Obj, (F.sec U).Carrier
  compat : ∀ {U V : C.Obj} (f : C.Hom U V), (F.res f).toFun (val U) = val V

/-- Zero global section. -/
def zeroGlobalSec {K : CRing} {C : SmallCat} (F : PSh K C) : GlobalSec F where
  val U := (F.sec U).zero
  compat {U V} f := by
    have h0 : (F.res f).toFun ((F.sec U).zero) = (F.sec V).zero := by
      have h1 := (F.res f).map_add (F.sec U).zero (F.sec U).zero
      rw [(F.sec U).zero_add] at h1
      have h2 := congrArg ((F.sec V).add ((F.sec V).neg ((F.res f).toFun (F.sec U).zero))) h1
      rw [(F.sec V).add_left_neg, ← (F.sec V).add_assoc, (F.sec V).add_left_neg, (F.sec V).zero_add] at h2
      exact h2.symm
    exact h0

/-- Subtraction of global sections. -/
def subGlobalSec {K : CRing} {C : SmallCat} {F : PSh K C}
    (s t : GlobalSec F) : GlobalSec F where
  val U := (F.sec U).sub (s.val U) (t.val U)
  compat {U V} f := by
    have hneg : ∀ y : (F.sec U).Carrier,
        (F.res f).toFun ((F.sec U).neg y) = (F.sec V).neg ((F.res f).toFun y) := fun y => by
      have h1 : (F.sec V).add ((F.res f).toFun ((F.sec U).neg y)) ((F.res f).toFun y) = (F.sec V).zero := by
        rw [← (F.res f).map_add, (F.sec U).add_left_neg]
        exact (zeroGlobalSec F).compat f
      have h2 := congrArg (fun z => (F.sec V).add z ((F.sec V).neg ((F.res f).toFun y))) h1
      rw [(F.sec V).add_assoc, (F.sec V).add_comm ((F.res f).toFun y), (F.sec V).add_left_neg,
          (F.sec V).add_comm _ (F.sec V).zero, (F.sec V).zero_add, (F.sec V).zero_add] at h2
      exact h2
    dsimp only [KMod.sub]
    rw [(F.res f).map_add, hneg, s.compat f, t.compat f]

/-- Differential on global sections `d : Γ^p(F) → Γ^{p+1}(F)`. -/
def globalDiff {K : CRing} {C : SmallCat} (F : PShComplex K C) (p : Nat)
    (s : GlobalSec (F.obj p)) : GlobalSec (F.obj (p + 1)) where
  val U := ((F.d p).app U).toFun (s.val U)
  compat f := by
    rw [(F.d p).naturality f, s.compat f]

/-- A global section `s ∈ Γ^p(F)` is a cocycle if `d s = 0`. -/
def IsGlobalCocycle {K : CRing} {C : SmallCat} (F : PShComplex K C) {p : Nat}
    (s : GlobalSec (F.obj p)) : Prop :=
  ∀ U : C.Obj, (globalDiff F p s).val U = ((F.obj (p + 1)).sec U).zero

/-- A global section `s ∈ Γ^p(F)` is a coboundary if `p = 0` and `s = 0`, or
`p = m + 1` and `s = d u` for some `u ∈ Γ^m(F)`. -/
def IsGlobalCoboundary {K : CRing} {C : SmallCat} (F : PShComplex K C) :
    {p : Nat} → GlobalSec (F.obj p) → Prop
  | 0, s => ∀ U : C.Obj, s.val U = ((F.obj 0).sec U).zero
  | m + 1, s => ∃ u : GlobalSec (F.obj m), ∀ U : C.Obj, s.val U = (globalDiff F m u).val U

/-- Two global sections `s, t ∈ Γ^p(F)` are cohomologous if `s - t` is a coboundary. -/
def GlobalCohom {K : CRing} {C : SmallCat} (F : PShComplex K C) {p : Nat}
    (s t : GlobalSec (F.obj p)) : Prop :=
  IsGlobalCoboundary F (subGlobalSec s t)

/-- A cochain map between complexes of presheaves of `K`-modules. -/
structure PShChainMap {K : CRing} {C : SmallCat} (F G : PShComplex K C) where
  map : ∀ n : Nat, PShHom (F.obj n) (G.obj n)
  comm : ∀ (n : Nat) (U : C.Obj) (x : ((F.obj n).sec U).Carrier),
    ((G.d n).app U).toFun (((map n).app U).toFun x) =
      ((map (n + 1)).app U).toFun (((F.d n).app U).toFun x)

/-- Pushforward of a global section along a cochain map `q : F → G`. -/
def globalMap {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (q : PShChainMap F G) (p : Nat) (s : GlobalSec (F.obj p)) : GlobalSec (G.obj p) where
  val U := ((q.map p).app U).toFun (s.val U)
  compat f := by
    rw [(q.map p).naturality f, s.compat f]

/-- `Γ(q) : Γ(F) → Γ(G)` is a quasi-isomorphism on cohomology in all degrees `p ≥ 0`. -/
def IsGlobalQis {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (q : PShChainMap F G) : Prop :=
  (∀ (p : Nat) (s : GlobalSec (F.obj p)),
    IsGlobalCocycle F s → IsGlobalCoboundary G (globalMap q p s) → IsGlobalCoboundary F s) ∧
  (∀ (p : Nat) (t : GlobalSec (G.obj p)),
    IsGlobalCocycle G t → ∃ s : GlobalSec (F.obj p), IsGlobalCocycle F s ∧ GlobalCohom G (globalMap q p s) t)

/-! ## 3. Presheaves of unital DGAs and left `A`-dg-modules -/

/-- A presheaf of unital differential graded `K`-algebras on `C` (modeling the de Rham
sheaf `Ω*_M` on `Open(M)^op`). -/
structure PShDGA (K : CRing) (C : SmallCat) where
  cpx : PShComplex K C
  unit : GlobalSec (cpx.obj 0)
  d_unit : ∀ U : C.Obj, ((cpx.d 0).app U).toFun (unit.val U) = ((cpx.obj 1).sec U).zero
  mul : ∀ (p q : Nat) (U : C.Obj),
    ((cpx.obj p).sec U).Carrier → ((cpx.obj q).sec U).Carrier → ((cpx.obj (p + q)).sec U).Carrier
  mul_add_left : ∀ (p q : Nat) (U : C.Obj) (a1 a2 : ((cpx.obj p).sec U).Carrier) (b : ((cpx.obj q).sec U).Carrier),
    mul p q U (((cpx.obj p).sec U).add a1 a2) b =
      ((cpx.obj (p + q)).sec U).add (mul p q U a1 b) (mul p q U a2 b)
  mul_add_right : ∀ (p q : Nat) (U : C.Obj) (a : ((cpx.obj p).sec U).Carrier) (b1 b2 : ((cpx.obj q).sec U).Carrier),
    mul p q U a (((cpx.obj q).sec U).add b1 b2) =
      ((cpx.obj (p + q)).sec U).add (mul p q U a b1) (mul p q U a b2)
  mul_smul_left : ∀ (p q : Nat) (U : C.Obj) (c : K.Carrier) (a : ((cpx.obj p).sec U).Carrier) (b : ((cpx.obj q).sec U).Carrier),
    mul p q U (((cpx.obj p).sec U).smul c a) b = ((cpx.obj (p + q)).sec U).smul c (mul p q U a b)
  mul_smul_right : ∀ (p q : Nat) (U : C.Obj) (c : K.Carrier) (a : ((cpx.obj p).sec U).Carrier) (b : ((cpx.obj q).sec U).Carrier),
    mul p q U a (((cpx.obj q).sec U).smul c b) = ((cpx.obj (p + q)).sec U).smul c (mul p q U a b)
  mul_res : ∀ (p q : Nat) {U V : C.Obj} (f : C.Hom U V)
    (a : ((cpx.obj p).sec U).Carrier) (b : ((cpx.obj q).sec U).Carrier),
    ((cpx.obj (p + q)).res f).toFun (mul p q U a b) =
      mul p q V (((cpx.obj p).res f).toFun a) (((cpx.obj q).res f).toFun b)
  mul_assoc : ∀ (p q r : Nat) (U : C.Obj)
    (a : ((cpx.obj p).sec U).Carrier) (b : ((cpx.obj q).sec U).Carrier) (c : ((cpx.obj r).sec U).Carrier),
    pshCast cpx (by omega : p + q + r = p + (q + r)) U (mul (p + q) r U (mul p q U a b) c) =
      mul p (q + r) U a (mul q r U b c)
  one_mul : ∀ (q : Nat) (U : C.Obj) (b : ((cpx.obj q).sec U).Carrier),
    pshCast cpx (by omega : 0 + q = q) U (mul 0 q U (unit.val U) b) = b
  mul_one : ∀ (p : Nat) (U : C.Obj) (a : ((cpx.obj p).sec U).Carrier),
    mul p 0 U a (unit.val U) = a
  leibniz : ∀ (p q : Nat) (U : C.Obj)
    (a : ((cpx.obj p).sec U).Carrier) (b : ((cpx.obj q).sec U).Carrier),
    ((cpx.d (p + q)).app U).toFun (mul p q U a b) =
      ((cpx.obj (p + q + 1)).sec U).add
        (pshCast cpx (by omega : p + 1 + q = p + q + 1) U (mul (p + 1) q U (((cpx.d p).app U).toFun a) b))
        (signSmul ((cpx.obj (p + q + 1)).sec U) p (mul p (q + 1) U a (((cpx.d q).app U).toFun b)))

/-- Cup/wedge product on global sections `Γ^p(A) × Γ^q(A) → Γ^{p+q}(A)`. -/
def dgaCup {K : CRing} {C : SmallCat} (A : PShDGA K C) {p q : Nat}
    (a : GlobalSec (A.cpx.obj p)) (b : GlobalSec (A.cpx.obj q)) :
    GlobalSec (A.cpx.obj (p + q)) where
  val U := A.mul p q U (a.val U) (b.val U)
  compat f := by
    rw [A.mul_res p q f, a.compat f, b.compat f]

/-- A left dg-module `I` over a presheaf of unital DGAs `A`. -/
structure PShDGMod {K : CRing} {C : SmallCat} (A : PShDGA K C) where
  cpx : PShComplex K C
  act : ∀ (p n : Nat) (U : C.Obj),
    ((A.cpx.obj p).sec U).Carrier → ((cpx.obj n).sec U).Carrier → ((cpx.obj (n + p)).sec U).Carrier
  act_add_left : ∀ (p n : Nat) (U : C.Obj) (a1 a2 : ((A.cpx.obj p).sec U).Carrier) (x : ((cpx.obj n).sec U).Carrier),
    act p n U (((A.cpx.obj p).sec U).add a1 a2) x =
      ((cpx.obj (n + p)).sec U).add (act p n U a1 x) (act p n U a2 x)
  act_add_right : ∀ (p n : Nat) (U : C.Obj) (a : ((A.cpx.obj p).sec U).Carrier) (x1 x2 : ((cpx.obj n).sec U).Carrier),
    act p n U a (((cpx.obj n).sec U).add x1 x2) =
      ((cpx.obj (n + p)).sec U).add (act p n U a x1) (act p n U a x2)
  act_smul_left : ∀ (p n : Nat) (U : C.Obj) (c : K.Carrier) (a : ((A.cpx.obj p).sec U).Carrier) (x : ((cpx.obj n).sec U).Carrier),
    act p n U (((A.cpx.obj p).sec U).smul c a) x = ((cpx.obj (n + p)).sec U).smul c (act p n U a x)
  act_smul_right : ∀ (p n : Nat) (U : C.Obj) (c : K.Carrier) (a : ((A.cpx.obj p).sec U).Carrier) (x : ((cpx.obj n).sec U).Carrier),
    act p n U a (((cpx.obj n).sec U).smul c x) = ((cpx.obj (n + p)).sec U).smul c (act p n U a x)
  act_res : ∀ (p n : Nat) {U V : C.Obj} (f : C.Hom U V)
    (a : ((A.cpx.obj p).sec U).Carrier) (x : ((cpx.obj n).sec U).Carrier),
    ((cpx.obj (n + p)).res f).toFun (act p n U a x) =
      act p n V (((A.cpx.obj p).res f).toFun a) (((cpx.obj n).res f).toFun x)
  act_assoc : ∀ (p q n : Nat) (U : C.Obj)
    (a : ((A.cpx.obj p).sec U).Carrier) (b : ((A.cpx.obj q).sec U).Carrier) (x : ((cpx.obj n).sec U).Carrier),
    act (p + q) n U (A.mul p q U a b) x =
      pshCast cpx (by omega : n + q + p = n + (p + q)) U (act p (n + q) U a (act q n U b x))
  one_act : ∀ (n : Nat) (U : C.Obj) (x : ((cpx.obj n).sec U).Carrier),
    act 0 n U (A.unit.val U) x = x
  act_leibniz : ∀ (p n : Nat) (U : C.Obj)
    (a : ((A.cpx.obj p).sec U).Carrier) (x : ((cpx.obj n).sec U).Carrier),
    ((cpx.d (n + p)).app U).toFun (act p n U a x) =
      ((cpx.obj (n + p + 1)).sec U).add
        (act (p + 1) n U (((A.cpx.d p).app U).toFun a) x)
        (signSmul ((cpx.obj (n + p + 1)).sec U) p
          (pshCast cpx (by omega : n + 1 + p = n + p + 1) U (act p (n + 1) U a (((cpx.d n).app U).toFun x))))

/-- A left `A`-linear cochain map `q : A → I` from `A` into a left `A`-dg-module `I`. -/
structure PShDGModMap {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShDGMod A) where
  chain : PShChainMap A.cpx I.cpx
  map_act : ∀ (p n : Nat) (U : C.Obj)
    (a : ((A.cpx.obj p).sec U).Carrier) (b : ((A.cpx.obj n).sec U).Carrier),
    ((chain.map (n + p)).app U).toFun (pshCast A.cpx (by omega : p + n = n + p) U (A.mul p n U a b)) =
      I.act p n U a (((chain.map n).app U).toFun b)

/-! ## 4. Presheaf Hom complex `Hom*(F, G)`, Yoneda composition, and evaluation -/

/-- A degree-`p` cochain in `Hom*(F, G)` (`p ≥ 0`): a family of presheaf morphisms
`f_n : F^n → G^{n+p}`. -/
structure HomCochain {K : CRing} {C : SmallCat} (F G : PShComplex K C) (p : Nat) where
  comp : ∀ n : Nat, PShHom (F.obj n) (G.obj (n + p))

/-- A degree-`(-1)` cochain (cochain homotopy) in `Hom^{-1}(F, G)`: a family of presheaf
morphisms `h_n : F^{n+1} → G^n`. -/
structure HomNeg1 {K : CRing} {C : SmallCat} (F G : PShComplex K C) where
  comp : ∀ n : Nat, PShHom (F.obj (n + 1)) (G.obj n)

/-- Pointwise equality of cochains in `Hom^p(F, G)`. -/
def HomEq {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) : Prop :=
  ∀ (n : Nat) (U : C.Obj) (x : ((F.obj n).sec U).Carrier),
    ((f.comp n).app U).toFun x = ((g.comp n).app U).toFun x

/-- Identity degree-0 endomorphism `id_F ∈ End^0(F)`. -/
def idHomCochain {K : CRing} {C : SmallCat} (F : PShComplex K C) : HomCochain F F 0 where
  comp n := idPShHom (F.obj n)

/-- Subtraction of degree-`p` cochains in `Hom^p(F, G)`. -/
def subHomCochain {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) : HomCochain F G p where
  comp n :=
    { app := fun U =>
        { toFun := fun x =>
            ((G.obj (n + p)).sec U).sub (((f.comp n).app U).toFun x) (((g.comp n).app U).toFun x)
          map_add := fun x y => by
            let M := (G.obj (n + p)).sec U
            have hneg_add : ∀ a b : M.Carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
              have h1 : M.add (M.add (M.neg a) (M.neg b)) (M.add a b) = M.zero := by
                rw [M.add_assoc, ← M.add_assoc (M.neg b) a b, M.add_comm (M.neg b) a,
                    M.add_assoc a (M.neg b) b, M.add_left_neg, M.add_comm a M.zero, M.zero_add, M.add_left_neg]
              have h2 := congrArg (fun z => M.add z (M.neg (M.add a b))) h1
              rw [M.add_assoc, M.add_comm (M.add a b), M.add_left_neg,
                  M.add_comm _ M.zero, M.zero_add, M.zero_add] at h2
              exact h2.symm
            dsimp only [KMod.sub]
            rw [((f.comp n).app U).map_add, ((g.comp n).app U).map_add, hneg_add]
            change M.add (M.add _ _) (M.add _ _) = M.add (M.add _ _) (M.add _ _)
            rw [M.add_assoc, ← M.add_assoc (((f.comp n).app U).toFun y),
                M.add_comm (((f.comp n).app U).toFun y), M.add_assoc (M.neg (((g.comp n).app U).toFun x)),
                ← M.add_assoc]
          map_smul := fun c x => by
            let M := (G.obj (n + p)).sec U
            have hsmul_neg : ∀ (d : K.Carrier) (a : M.Carrier), M.smul d (M.neg a) = M.neg (M.smul d a) := fun d a => by
              have h0 : M.smul d M.zero = M.zero := by
                have h1 := M.smul_add d M.zero M.zero
                rw [M.zero_add] at h1
                have h2 := congrArg (M.add (M.neg (M.smul d M.zero))) h1
                rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
                exact h2.symm
              have h1 : M.add (M.smul d (M.neg a)) (M.smul d a) = M.zero := by
                rw [← M.smul_add, M.add_left_neg, h0]
              have h2 := congrArg (fun z => M.add z (M.neg (M.smul d a))) h1
              rw [M.add_assoc, M.add_comm (M.smul d a), M.add_left_neg,
                  M.add_comm _ M.zero, M.zero_add, M.zero_add] at h2
              exact h2
            dsimp only [KMod.sub]
            rw [((f.comp n).app U).map_smul, ((g.comp n).app U).map_smul, M.smul_add, hsmul_neg] }
      naturality := fun {U V} u x => by
        let MV := (G.obj (n + p)).sec V
        let MU := (G.obj (n + p)).sec U
        have hneg : ∀ y : MU.Carrier,
            ((G.obj (n + p)).res u).toFun (MU.neg y) = MV.neg (((G.obj (n + p)).res u).toFun y) := fun y => by
          have h1 : MV.add (((G.obj (n + p)).res u).toFun (MU.neg y)) (((G.obj (n + p)).res u).toFun y) = MV.zero := by
            rw [← ((G.obj (n + p)).res u).map_add, MU.add_left_neg]
            exact (zeroGlobalSec (G.obj (n + p))).compat u
          have h2 := congrArg (fun z => MV.add z (MV.neg (((G.obj (n + p)).res u).toFun y))) h1
          rw [MV.add_assoc, MV.add_comm (((G.obj (n + p)).res u).toFun y), MV.add_left_neg,
              MV.add_comm _ MV.zero, MV.zero_add, MV.zero_add] at h2
          exact h2
        dsimp only [KMod.sub]
        rw [((G.obj (n + p)).res u).map_add, hneg, (f.comp n).naturality u, (g.comp n).naturality u] }

/-- Differential `D : Hom^p(F, G) → Hom^{p+1}(F, G)` given by
`(Df)_n = d_G ∘ f_n - (-1)^p f_{n+1} ∘ d_F`. -/
def homDiff {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f : HomCochain F G p) : HomCochain F G (p + 1) where
  comp n :=
    { app := fun U =>
        { toFun := fun x =>
            ((G.obj (n + (p + 1))).sec U).sub
              (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x))
              (signSmul ((G.obj (n + (p + 1))).sec U) p
                (pshCast G (by omega : n + 1 + p = n + (p + 1)) U
                  (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x))))
          map_add := fun x y => by
            let M := (G.obj (n + (p + 1))).sec U
            let φ : KHom ((F.obj n).sec U) M :=
              compKHom ((G.d (n + p)).app U) ((f.comp n).app U)
            let ψ : KHom ((F.obj n).sec U) M :=
              compKHom ((pshCastHom G (by omega : n + 1 + p = n + (p + 1))).app U)
                (compKHom ((f.comp (n + 1)).app U) ((F.d n).app U))
            have hneg_add : ∀ a b : M.Carrier, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
              have h1 : M.add (M.add (M.neg a) (M.neg b)) (M.add a b) = M.zero := by
                rw [M.add_assoc, ← M.add_assoc (M.neg b) a b, M.add_comm (M.neg b) a,
                    M.add_assoc a (M.neg b) b, M.add_left_neg, M.add_comm a M.zero, M.zero_add, M.add_left_neg]
              have h2 := congrArg (fun z => M.add z (M.neg (M.add a b))) h1
              rw [M.add_assoc, M.add_comm (M.add a b), M.add_left_neg,
                  M.add_comm _ M.zero, M.zero_add, M.zero_add] at h2
              exact h2.symm
            have hsign_add : ∀ a b : M.Carrier,
                signSmul M p (M.add a b) = M.add (signSmul M p a) (signSmul M p b) := fun a b => by
              dsimp only [signSmul]
              split
              · rfl
              · exact hneg_add a b
            have hcast : ∀ z, pshCast G (by omega : n + 1 + p = n + (p + 1)) U z =
                ((pshCastHom G (by omega : n + 1 + p = n + (p + 1))).app U).toFun z := by
              intro z
              have haux : ∀ (m1 m2 : Nat) (hm : m1 = m2) (w : ((G.obj m1).sec U).Carrier),
                  pshCast G hm U w = ((pshCastHom G hm).app U).toFun w := by
                intro m1 m2 hm; subst hm; intro w; rfl
              exact haux (n + 1 + p) (n + (p + 1)) (by omega) z
            change M.sub (φ.toFun (((F.obj n).sec U).add x y))
                (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun (((F.obj n).sec U).add x y))))) =
              M.add (M.sub (φ.toFun x) (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))
                (M.sub (φ.toFun y) (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun y)))))
            simp only [hcast]
            change M.sub (φ.toFun (((F.obj n).sec U).add x y)) (signSmul M p (ψ.toFun (((F.obj n).sec U).add x y))) =
              M.add (M.sub (φ.toFun x) (signSmul M p (ψ.toFun x))) (M.sub (φ.toFun y) (signSmul M p (ψ.toFun y)))
            rw [φ.map_add, ψ.map_add, hsign_add]
            dsimp only [KMod.sub]
            rw [hneg_add, M.add_assoc, ← M.add_assoc (φ.toFun y),
                M.add_comm (φ.toFun y), M.add_assoc (M.neg (signSmul M p (ψ.toFun x))), ← M.add_assoc]
          map_smul := fun c x => by
            let M := (G.obj (n + (p + 1))).sec U
            let φ : KHom ((F.obj n).sec U) M :=
              compKHom ((G.d (n + p)).app U) ((f.comp n).app U)
            let ψ : KHom ((F.obj n).sec U) M :=
              compKHom ((pshCastHom G (by omega : n + 1 + p = n + (p + 1))).app U)
                (compKHom ((f.comp (n + 1)).app U) ((F.d n).app U))
            have hsmul_neg : ∀ (d : K.Carrier) (a : M.Carrier), M.smul d (M.neg a) = M.neg (M.smul d a) := fun d a => by
              have h0 : M.smul d M.zero = M.zero := by
                have h1 := M.smul_add d M.zero M.zero
                rw [M.zero_add] at h1
                have h2 := congrArg (M.add (M.neg (M.smul d M.zero))) h1
                rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
                exact h2.symm
              have h1 : M.add (M.smul d (M.neg a)) (M.smul d a) = M.zero := by
                rw [← M.smul_add, M.add_left_neg, h0]
              have h2 := congrArg (fun z => M.add z (M.neg (M.smul d a))) h1
              rw [M.add_assoc, M.add_comm (M.smul d a), M.add_left_neg,
                  M.add_comm _ M.zero, M.zero_add, M.zero_add] at h2
              exact h2
            have hsign_smul : ∀ (d : K.Carrier) (a : M.Carrier),
                signSmul M p (M.smul d a) = M.smul d (signSmul M p a) := fun d a => by
              dsimp only [signSmul]
              split
              · rfl
              · exact (hsmul_neg d a).symm
            have hcast : ∀ z, pshCast G (by omega : n + 1 + p = n + (p + 1)) U z =
                ((pshCastHom G (by omega : n + 1 + p = n + (p + 1))).app U).toFun z := by
              intro z
              have haux : ∀ (m1 m2 : Nat) (hm : m1 = m2) (w : ((G.obj m1).sec U).Carrier),
                  pshCast G hm U w = ((pshCastHom G hm).app U).toFun w := by
                intro m1 m2 hm; subst hm; intro w; rfl
              exact haux (n + 1 + p) (n + (p + 1)) (by omega) z
            change M.sub (φ.toFun (((F.obj n).sec U).smul c x))
                (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun (((F.obj n).sec U).smul c x))))) =
              M.smul c (M.sub (φ.toFun x) (signSmul M p (pshCast G (by omega) U (((f.comp (n + 1)).app U).toFun (((F.d n).app U).toFun x)))))
            simp only [hcast]
            change M.sub (φ.toFun (((F.obj n).sec U).smul c x)) (signSmul M p (ψ.toFun (((F.obj n).sec U).smul c x))) =
              M.smul c (M.sub (φ.toFun x) (signSmul M p (ψ.toFun x)))
            rw [φ.map_smul, ψ.map_smul, hsign_smul]
            dsimp only [KMod.sub]
            rw [M.smul_add, hsmul_neg] }
      naturality := fun {U V} u x => by
        let MU := (G.obj (n + (p + 1))).sec U
        let MV := (G.obj (n + (p + 1))).sec V
        have hneg : ∀ y : MU.Carrier,
            ((G.obj (n + (p + 1))).res u).toFun (MU.neg y) = MV.neg (((G.obj (n + (p + 1))).res u).toFun y) := fun y => by
          have h1 : MV.add (((G.obj (n + (p + 1))).res u).toFun (MU.neg y)) (((G.obj (n + (p + 1))).res u).toFun y) = MV.zero := by
            rw [← ((G.obj (n + (p + 1))).res u).map_add, MU.add_left_neg]
            exact (zeroGlobalSec (G.obj (n + (p + 1)))).compat u
          have h2 := congrArg (fun z => MV.add z (MV.neg (((G.obj (n + (p + 1))).res u).toFun y))) h1
          rw [MV.add_assoc, MV.add_comm (((G.obj (n + (p + 1))).res u).toFun y), MV.add_left_neg,
              MV.add_comm _ MV.zero, MV.zero_add, MV.zero_add] at h2
          exact h2
        have hsign : ∀ y : MU.Carrier,
            ((G.obj (n + (p + 1))).res u).toFun (signSmul MU p y) =
              signSmul MV p (((G.obj (n + (p + 1))).res u).toFun y) := fun y => by
          dsimp only [signSmul]
          split
          · rfl
          · exact hneg y
        have hcast_nat : ∀ (m1 m2 : Nat) (hm : m1 = m2) (y : ((G.obj m1).sec U).Carrier),
            ((G.obj m2).res u).toFun (pshCast G hm U y) = pshCast G hm V (((G.obj m1).res u).toFun y) := by
          intro m1 m2 hm; subst hm; intro y; rfl
        have hgd : ((G.obj (n + (p + 1))).res u).toFun (((G.d (n + p)).app U).toFun (((f.comp n).app U).toFun x)) =
            ((G.d (n + p)).app V).toFun (((G.obj (n + p)).res u).toFun (((f.comp n).app U).toFun x)) :=
          (G.d (n + p)).naturality u (((f.comp n).app U).toFun x)
        dsimp only [KMod.sub]
        rw [((G.obj (n + (p + 1))).res u).map_add, hneg, hsign,
            hgd, (f.comp n).naturality u,
            hcast_nat (n + 1 + p) (n + (p + 1)) (by omega),
            (f.comp (n + 1)).naturality u, (F.d n).naturality u] }

/-- Differential `dNeg1 : Hom^{-1}(F, G) → Hom^0(F, G)` given by
`(dNeg1 h)_0 = h_0 ∘ d_F` and `(dNeg1 h)_{n+1} = d_G ∘ h_n + h_{n+1} ∘ d_F`. -/
def homDiffNeg1 {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (h : HomNeg1 F G) : HomCochain F G 0 where
  comp
    | 0 => compPShHom (h.comp 0) (F.d 0)
    | n + 1 =>
      { app := fun U =>
          { toFun := fun x =>
              ((G.obj (n + 1)).sec U).add
                (((G.d n).app U).toFun (((h.comp n).app U).toFun x))
                (((h.comp (n + 1)).app U).toFun (((F.d (n + 1)).app U).toFun x))
            map_add := fun x y => by
              let M := (G.obj (n + 1)).sec U
              rw [((h.comp n).app U).map_add, ((G.d n).app U).map_add,
                  ((F.d (n + 1)).app U).map_add, ((h.comp (n + 1)).app U).map_add]
              change M.add (M.add _ _) (M.add _ _) = M.add (M.add _ _) (M.add _ _)
              rw [M.add_assoc, ← M.add_assoc (((G.d n).app U).toFun (((h.comp n).app U).toFun y)),
                  M.add_comm (((G.d n).app U).toFun (((h.comp n).app U).toFun y)),
                  M.add_assoc (((h.comp (n + 1)).app U).toFun (((F.d (n + 1)).app U).toFun x)),
                  ← M.add_assoc]
            map_smul := fun c x => by
              rw [((h.comp n).app U).map_smul, ((G.d n).app U).map_smul,
                  ((F.d (n + 1)).app U).map_smul, ((h.comp (n + 1)).app U).map_smul,
                  ((G.obj (n + 1)).sec U).smul_add] }
        naturality := fun u x => by
          rw [((G.obj (n + 1)).res u).map_add, (G.d n).naturality u, (h.comp n).naturality u,
              (h.comp (n + 1)).naturality u, (F.d (n + 1)).naturality u] }

/-- A cochain `f ∈ Hom^p(F, G)` is a cocycle if `D f = 0`. -/
def IsHomCocycle {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f : HomCochain F G p) : Prop :=
  ∀ (n : Nat) (U : C.Obj) (x : ((F.obj n).sec U).Carrier),
    (((homDiff f).comp n).app U).toFun x = ((G.obj (n + (p + 1))).sec U).zero

/-- A cochain `f ∈ Hom^p(F, G)` is a coboundary (null-homotopic) if `p = 0` and
`f = dNeg1 h` for some `h ∈ Hom^{-1}(F, G)`, or `p = m + 1` and `f = D h` for some
`h ∈ Hom^m(F, G)`. -/
def IsHomCoboundary {K : CRing} {C : SmallCat} {F G : PShComplex K C} :
    {p : Nat} → HomCochain F G p → Prop
  | 0, f => ∃ h : HomNeg1 F G, HomEq f (homDiffNeg1 h)
  | m + 1, f => ∃ h : HomCochain F G m, HomEq f (homDiff h)

/-- Two cochains `f, g ∈ Hom^p(F, G)` are cohomologous (chain-homotopic) if `f - g` is a
coboundary. -/
def HomCohom {K : CRing} {C : SmallCat} {F G : PShComplex K C} {p : Nat}
    (f g : HomCochain F G p) : Prop :=
  IsHomCoboundary (subHomCochain f g)

/-- Yoneda composition `Hom^p(G, H) × Hom^q(F, G) → Hom^{p+q}(F, H)`. -/
def homComp {K : CRing} {C : SmallCat} {F G H : PShComplex K C} {p q : Nat}
    (f : HomCochain G H p) (g : HomCochain F G q) : HomCochain F H (p + q) where
  comp n :=
    compPShHom (pshCastHom H (by omega : n + q + p = n + (p + q)))
      (compPShHom (f.comp (n + q)) (g.comp n))

/-- Post-composition `q_* : Hom^p(F, G) → Hom^p(F, H)` along a cochain map `q : G → H`. -/
def postComp {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap G H) {p : Nat} (f : HomCochain F G p) : HomCochain F H p where
  comp n := compPShHom (q.map (n + p)) (f.comp n)

/-- Pre-composition `q^* : Hom^p(G, H) → Hom^p(F, H)` along a cochain map `q : F → G`. -/
def preComp {K : CRing} {C : SmallCat} {F G H : PShComplex K C}
    (q : PShChainMap F G) {p : Nat} (g : HomCochain G H p) : HomCochain F H p where
  comp n := compPShHom (g.comp n) (q.map n)

/-- Canonical left-multiplication DGA map `Φ : Γ^p(A) → End^p(A)`,
`Φ(α)_n(ω) = α ∧ ω`. -/
def leftMulMap {K : CRing} {C : SmallCat} (A : PShDGA K C) {p : Nat}
    (a : GlobalSec (A.cpx.obj p)) : HomCochain A.cpx A.cpx p where
  comp n :=
    { app := fun U =>
        { toFun := fun x => pshCast A.cpx (by omega : p + n = n + p) U (A.mul p n U (a.val U) x)
          map_add := fun x y => by
            have hcast_add : ∀ (m1 m2 : Nat) (hm : m1 = m2) (u v : ((A.cpx.obj m1).sec U).Carrier),
                pshCast A.cpx hm U (((A.cpx.obj m1).sec U).add u v) =
                  ((A.cpx.obj m2).sec U).add (pshCast A.cpx hm U u) (pshCast A.cpx hm U v) := by
              intro m1 m2 hm; subst hm; intro u v; rfl
            rw [A.mul_add_right, hcast_add]
          map_smul := fun c x => by
            have hcast_smul : ∀ (m1 m2 : Nat) (hm : m1 = m2) (u : ((A.cpx.obj m1).sec U).Carrier),
                pshCast A.cpx hm U (((A.cpx.obj m1).sec U).smul c u) =
                  ((A.cpx.obj m2).sec U).smul c (pshCast A.cpx hm U u) := by
              intro m1 m2 hm; subst hm; intro u; rfl
            rw [A.mul_smul_right, hcast_smul] }
      naturality := fun {U V} f x => by
        have hcast_nat : ∀ (m1 m2 : Nat) (hm : m1 = m2) (y : ((A.cpx.obj m1).sec U).Carrier),
            ((A.cpx.obj m2).res f).toFun (pshCast A.cpx hm U y) =
              pshCast A.cpx hm V (((A.cpx.obj m1).res f).toFun y) := by
          intro m1 m2 hm; subst hm; intro y; rfl
        rw [hcast_nat (p + n) (n + p) (by omega), A.mul_res, a.compat f] }

/-- Canonical left-multiplication DGA map `Φ_I : Γ^p(A) → End^p(I)` for a left
`A`-dg-module `I`, `Φ_I(α)_n(x) = α · x`. -/
def leftMulModMap {K : CRing} {C : SmallCat} {A : PShDGA K C} (I : PShDGMod A) {p : Nat}
    (a : GlobalSec (A.cpx.obj p)) : HomCochain I.cpx I.cpx p where
  comp n :=
    { app := fun U =>
        { toFun := fun x => I.act p n U (a.val U) x
          map_add := fun x y => I.act_add_right p n U (a.val U) x y
          map_smul := fun c x => I.act_smul_right p n U c (a.val U) x }
      naturality := fun f x => by
        rw [I.act_res, a.compat f] }

/-- Evaluation at the unit `1 ∈ Γ^0(A)`: `ev_1 : Hom^p(A, I) → Γ^p(I)`. -/
def evalAtOne {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C) {p : Nat}
    (f : HomCochain A.cpx I p) : GlobalSec (I.obj p) where
  val U := pshCast I (by omega : 0 + p = p) U (((f.comp 0).app U).toFun (A.unit.val U))
  compat {U V} u := by
    have hcast_nat : ∀ (m1 m2 : Nat) (hm : m1 = m2) (y : ((I.obj m1).sec U).Carrier),
        ((I.obj m2).res u).toFun (pshCast I hm U y) = pshCast I hm V (((I.obj m1).res u).toFun y) := by
      intro m1 m2 hm; subst hm; intro y; rfl
    rw [hcast_nat (0 + p) p (by omega), (f.comp 0).naturality u, A.unit.compat u]

/-- Evaluation at `q(1) ∈ Γ^0(I)`: `ev_{q(1)} : End^p(I) → Γ^p(I)`. -/
def evalAtQOne {K : CRing} {C : SmallCat} {A : PShDGA K C} {I : PShComplex K C}
    (q : PShChainMap A.cpx I) {p : Nat} (g : HomCochain I I p) : GlobalSec (I.obj p) :=
  evalAtOne A I (preComp q g)

/-- Quasi-isomorphism predicate for `ev_1 : Hom*(A, I) → Γ(I)`. -/
def IsEvalQis {K : CRing} {C : SmallCat} (A : PShDGA K C) (I : PShComplex K C) : Prop :=
  (∀ (p : Nat) (f : HomCochain A.cpx I p),
    IsHomCocycle f → IsGlobalCoboundary I (evalAtOne A I f) → IsHomCoboundary f) ∧
  (∀ (p : Nat) (t : GlobalSec (I.obj p)),
    IsGlobalCocycle I t → ∃ f : HomCochain A.cpx I p, IsHomCocycle f ∧ GlobalCohom I (evalAtOne A I f) t)

/-- Quasi-isomorphism predicate for `ev_{q(1)} : End*(I) → Γ(I)`. -/
def IsEvalQOneQis {K : CRing} {C : SmallCat} {A : PShDGA K C} {I : PShComplex K C}
    (q : PShChainMap A.cpx I) : Prop :=
  (∀ (p : Nat) (g : HomCochain I I p),
    IsHomCocycle g → IsGlobalCoboundary I (evalAtQOne q g) → IsHomCoboundary g) ∧
  (∀ (p : Nat) (t : GlobalSec (I.obj p)),
    IsGlobalCocycle I t → ∃ g : HomCochain I I p, IsHomCocycle g ∧ GlobalCohom I (evalAtQOne q g) t)

/-- Quasi-isomorphism predicate for `q^* : End*(I) → Hom*(A, I)`. -/
def IsPreCompQis {K : CRing} {C : SmallCat} {F G : PShComplex K C}
    (q : PShChainMap F G) : Prop :=
  (∀ (p : Nat) (g : HomCochain G G p),
    IsHomCocycle g → IsHomCoboundary (preComp q g) → IsHomCoboundary g) ∧
  (∀ (p : Nat) (f : HomCochain F G p),
    IsHomCocycle f → ∃ g : HomCochain G G p, IsHomCocycle g ∧ HomCohom (preComp q g) f)

/-! ## 5. Main theorem -/

/-- Main theorem for MO-379610:
1. `Φ = leftMulMap A : Γ(A) → End*(A)` is a strict DGA morphism retracted by `ev_1`.
2. For any left `A`-dg-module resolution `q : A → I` with `Γ(q)` and `ev_{q(1)}`
   quasi-isomorphisms, `Φ_I = leftMulModMap I : Γ(A) → End*(I)` is a strict DGA
   quasi-isomorphism identifying the cup/wedge product with the Yoneda composition product.
3. For any cochain resolution `q : A → I` (no `A`-module structure assumed on `I`) with
   `Γ(q)`, `q^*`, and `ev_1` quasi-isomorphisms, the canonical cohomology bijection
   `H*(Γ(A)) ≅ H*(End*(I))` characterized by `g ∘ q ~ q ∘ Φ(α)` is a graded `K`-algebra
   isomorphism sending cup/wedge product to Yoneda composition.
4. Coupled positive witness (`I* = (F2^{C_2})*` on `BC_2`, where `Φ` is a strict DGA
   quasi-isomorphism and a degree-1 cocycle has non-coboundary cup and Yoneda square) and
   negative witness (`Λ*(x)` on the point category, where global `ev_1` fails to be a
   quasi-isomorphism). -/
theorem main :
    -- Part 1: Strict DGA morphism `Φ : Γ(A) → End*(A)` and cochain retraction `ev_1`
    (∀ (K : CRing) (C : SmallCat) (A : PShDGA K C),
      (HomEq (leftMulMap A A.unit) (idHomCochain A.cpx)) ∧
      (∀ (p q : Nat) (a : GlobalSec (A.cpx.obj p)) (b : GlobalSec (A.cpx.obj q)),
        HomEq (leftMulMap A (dgaCup A a b)) (homComp (leftMulMap A a) (leftMulMap A b))) ∧
      (∀ (p : Nat) (a : GlobalSec (A.cpx.obj p)),
        HomEq (homDiff (leftMulMap A a)) (leftMulMap A (globalDiff A.cpx p a))) ∧
      (∀ (p : Nat) (f : HomCochain A.cpx A.cpx p) (U : C.Obj),
        (evalAtOne A A.cpx (homDiff f)).val U = (globalDiff A.cpx p (evalAtOne A A.cpx f)).val U) ∧
      (∀ (p : Nat) (a : GlobalSec (A.cpx.obj p)) (U : C.Obj),
        (evalAtOne A A.cpx (leftMulMap A a)).val U = a.val U)) ∧
    -- Part 2: Strict DGA quasi-isomorphism `Φ_I : Γ(A) → End*(I)` for `A`-dg-module resolutions
    (∀ (K : CRing) (C : SmallCat) (A : PShDGA K C) (I : PShDGMod A) (q : PShDGModMap A I),
      (HomEq (leftMulModMap I A.unit) (idHomCochain I.cpx)) ∧
      (∀ (p q' : Nat) (a : GlobalSec (A.cpx.obj p)) (b : GlobalSec (A.cpx.obj q')),
        HomEq (leftMulModMap I (dgaCup A a b)) (homComp (leftMulModMap I a) (leftMulModMap I b))) ∧
      (∀ (p : Nat) (a : GlobalSec (A.cpx.obj p)),
        HomEq (homDiff (leftMulModMap I a)) (leftMulModMap I (globalDiff A.cpx p a))) ∧
      (∀ (p : Nat) (a : GlobalSec (A.cpx.obj p)) (U : C.Obj),
        (evalAtQOne q.chain (leftMulModMap I a)).val U = (globalMap q.chain p a).val U) ∧
      (IsGlobalQis q.chain → IsEvalQOneQis q.chain →
        (∀ (p : Nat) (a : GlobalSec (A.cpx.obj p)),
          IsGlobalCocycle A.cpx a → IsHomCocycle (leftMulModMap I a)) ∧
        (∀ (p : Nat) (a a' : GlobalSec (A.cpx.obj p)),
          GlobalCohom A.cpx a a' → HomCohom (leftMulModMap I a) (leftMulModMap I a')) ∧
        (∀ (p : Nat) (a : GlobalSec (A.cpx.obj p)),
          IsGlobalCocycle A.cpx a → IsHomCoboundary (leftMulModMap I a) → IsGlobalCoboundary A.cpx a) ∧
        (∀ (p : Nat) (g : HomCochain I.cpx I.cpx p),
          IsHomCocycle g → ∃ a : GlobalSec (A.cpx.obj p),
            IsGlobalCocycle A.cpx a ∧ HomCohom (leftMulModMap I a) g))) ∧
    -- Part 3: General injective-resolution zig-zag (Yoneda product = cup product)
    (∀ (K : CRing) (C : SmallCat) (A : PShDGA K C) (I : PShComplex K C) (q : PShChainMap A.cpx I),
      IsGlobalQis q → IsPreCompQis q → IsEvalQis A I →
      (∀ (p : Nat) (a : GlobalSec (A.cpx.obj p)),
        IsGlobalCocycle A.cpx a →
        ∃ g : HomCochain I I p, IsHomCocycle g ∧ HomCohom (preComp q g) (postComp q (leftMulMap A a))) ∧
      (∀ (p : Nat) (a : GlobalSec (A.cpx.obj p)) (g g' : HomCochain I I p),
        IsHomCocycle g → IsHomCocycle g' →
        HomCohom (preComp q g) (postComp q (leftMulMap A a)) →
        HomCohom (preComp q g') (postComp q (leftMulMap A a)) →
        HomCohom g g') ∧
      (∀ (p : Nat) (g : HomCochain I I p),
        IsHomCocycle g →
        ∃ a : GlobalSec (A.cpx.obj p), IsGlobalCocycle A.cpx a ∧
          HomCohom (preComp q g) (postComp q (leftMulMap A a))) ∧
      (∀ (p r : Nat) (a : GlobalSec (A.cpx.obj p)) (b : GlobalSec (A.cpx.obj r))
        (g : HomCochain I I p) (h : HomCochain I I r),
        IsGlobalCocycle A.cpx a → IsGlobalCocycle A.cpx b →
        IsHomCocycle g → IsHomCocycle h →
        HomCohom (preComp q g) (postComp q (leftMulMap A a)) →
        HomCohom (preComp q h) (postComp q (leftMulMap A b)) →
        IsHomCocycle (homComp g h) ∧
        HomCohom (preComp q (homComp g h)) (postComp q (leftMulMap A (dgaCup A a b))))) ∧
    -- Part 4: Coupled positive and negative non-degenerate witnesses
    ((∃ (K : CRing) (C : SmallCat) (A : PShDGA K C) (x : GlobalSec (A.cpx.obj 1)),
        IsEvalQis A A.cpx ∧
        IsGlobalCocycle A.cpx x ∧
        ¬ IsGlobalCoboundary A.cpx (dgaCup A x x) ∧
        ¬ IsHomCoboundary (homComp (leftMulMap A x) (leftMulMap A x))) ∧
     (∃ (K : CRing) (C : SmallCat) (A : PShDGA K C) (f : HomCochain A.cpx A.cpx 0),
        IsHomCocycle f ∧
        IsGlobalCoboundary A.cpx (evalAtOne A A.cpx f) ∧
        ¬ IsHomCoboundary f ∧
        ¬ IsEvalQis A A.cpx)) := by
  sorry

end OMA.S_mo_379610
