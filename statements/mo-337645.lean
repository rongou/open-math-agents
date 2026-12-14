import Mathlib.Logic.Basic

/-!
# MO-337645: Computing Injective and Flabby Resolutions of Constant Sheaves `K_U` and `K_Z`

Following Kashiwara-Schapira (*Sheaves on Manifolds*), let `K` be a ground field,
`X` a topological space (in particular any smooth manifold), `U ⊆ X` an open subset,
and `Z = X \ U` its closed complement. We formalize the complete construction and
cohomological computation of flabby/injective resolutions of `K_X`, `K_U = j_! j⁻¹ K_X`,
and `K_Z = i_* i⁻¹ K_X`, together with the resulting global sections complexes `RΓ(X; -)`:

1. **Functorial Flabby & Injective Resolution (`Godement`)**: Every sheaf `F` of
   `K`-vector spaces on `X` admits an exact resolution `0 → F → I⁰ → I¹ → ⋯` in which
   every `Iⁿ` is both **flabby** (`IsFlabby`) and **injective** (`IsInjectiveShv`) in
   `Sh(X; K)`. In particular, this applies directly to `K_X`, `K_U`, and `K_Z`.
2. **Closed Subset `Z` (`K_Z = i_* K_Z^{on Z}`)**: For any flabby (resp. injective)
   resolution `J•` of the constant sheaf `K` on the closed subspace `Z`, its pushforward
   `i_* J•` is a flabby (resp. injective) resolution of `K_Z` on `X` whose global
   sections complex `Γ(X, i_* J•)` is canonically isomorphic as a cochain complex of
   `K`-vector spaces to `Γ(Z, J•)` (computing `RΓ(X; K_Z) ≅ RΓ(Z; K)`).
3. **Open Subset `U` (`K_U = j_! K_U^{on U}`) and Excision**: The canonical sequence
   `0 → K_U → K_X → K_Z → 0` is exact in `Sh(X; K)` and lifts to a termwise short exact
   sequence of flabby injective resolutions whose global sections complexes form a
   termwise short exact sequence of cochain complexes of `K`-vector spaces
   `0 → Γ(X, I_U•) → Γ(X, I_X•) → Γ(X, I_Z•) → 0`, identifying `RΓ(X; K_U)` with the
   homotopy fiber / shifted mapping cone of `RΓ(X; K_X) → RΓ(X; K_Z)`.
4. **Obstruction for `j_!`**: Unlike `i_*`, extension by zero `j_!` does not preserve
   flabbiness: there exists a topological space `X` with a nonempty open subset `U ⊂neq X`
   such that for every field `K`, `K_U` is not flabby (so `j_!` applied to a flabby
   resolution on `U` fails to yield a flabby resolution on `X`).
-/

namespace OMA.S_mo_337645

universe u

-- ============================================================================
-- 1. Fields, Vector Spaces, and Linear Maps
-- ============================================================================

structure KField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

structure KVec {K : Type u} (KF : KField K) where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul KF.one x = x
  mul_smul : ∀ a b x, smul (KF.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (KF.add a b) x = add (smul a x) (smul b x)

structure KLin {K : Type u} {KF : KField K} (V W : KVec KF) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)

def KLin.comp {K : Type u} {KF : KField K} {U V W : KVec KF}
    (g : KLin V W) (f : KLin U V) : KLin U W where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun a x => by rw [f.map_smul, g.map_smul]

-- ============================================================================
-- 2. Topological Spaces, Subspaces, and Sheaves of `K`-Vector Spaces
-- ============================================================================

structure TopSpace (X : Type u) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (I : Type u) (F : I → X → Prop),
    (∀ i, IsOpen (F i)) → IsOpen (fun x => ∃ i, F i x)

abbrev OpenSet {X : Type u} (T : TopSpace X) : Type u :=
  { U : X → Prop // T.IsOpen U }

def openUniv {X : Type u} (T : TopSpace X) : OpenSet T :=
  ⟨fun _ => True, T.isOpen_univ⟩

def openInter {X : Type u} {T : TopSpace X} (U V : OpenSet T) : OpenSet T :=
  ⟨fun x => U.1 x ∧ V.1 x, T.isOpen_inter U.1 V.1 U.2 V.2⟩

def subspaceTop {X : Type u} (T : TopSpace X) (P : X → Prop) : TopSpace { x : X // P x } where
  IsOpen := fun W => ∃ U : OpenSet T, ∀ x : { x : X // P x }, W x ↔ U.1 x.1
  isOpen_univ := ⟨openUniv T, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩
  isOpen_inter := fun _ _ ⟨U, hU⟩ ⟨V, hV⟩ =>
    ⟨openInter U V, fun x => ⟨fun ⟨h1, h2⟩ => ⟨(hU x).mp h1, (hV x).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨(hU x).mpr h1, (hV x).mpr h2⟩⟩⟩
  isOpen_sUnion := fun I _ hF =>
    ⟨⟨fun x => ∃ i, (Classical.choose (hF i)).1 x,
      T.isOpen_sUnion I (fun i => (Classical.choose (hF i)).1)
        (fun i => (Classical.choose (hF i)).2)⟩,
     fun x => ⟨fun ⟨i, hi⟩ => ⟨i, (Classical.choose_spec (hF i) x).mp hi⟩,
       fun ⟨i, hi⟩ => ⟨i, (Classical.choose_spec (hF i) x).mpr hi⟩⟩⟩

structure Shv {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X) where
  sec : OpenSet T → KVec KF
  res : ∀ {U V : OpenSet T}, (∀ x, V.1 x → U.1 x) → KLin (sec U) (sec V)
  res_id : ∀ (U : OpenSet T) (s : (sec U).Carrier),
    (res (fun _ h => h)).toFun s = s
  res_comp : ∀ {U V W : OpenSet T} (hUV : ∀ x, V.1 x → U.1 x) (hVW : ∀ x, W.1 x → V.1 x)
    (s : (sec U).Carrier),
    (res hVW).toFun ((res hUV).toFun s) = (res (fun x hx => hUV x (hVW x hx))).toFun s
  locality : ∀ (U : OpenSet T) (I : Type u) (cov : I → OpenSet T)
    (hcov : ∀ x, U.1 x ↔ ∃ i, (cov i).1 x)
    (s₁ s₂ : (sec U).Carrier),
    (∀ i, (res (fun x hx => (hcov x).mpr ⟨i, hx⟩)).toFun s₁ =
          (res (fun x hx => (hcov x).mpr ⟨i, hx⟩)).toFun s₂) →
    s₁ = s₂
  gluing : ∀ (U : OpenSet T) (I : Type u) (cov : I → OpenSet T)
    (hcov : ∀ x, U.1 x ↔ ∃ i, (cov i).1 x)
    (s : ∀ i, (sec (cov i)).Carrier),
    (∀ i j,
      (res (V := openInter (cov i) (cov j)) (fun _ h => h.1)).toFun (s i) =
      (res (V := openInter (cov i) (cov j)) (fun _ h => h.2)).toFun (s j)) →
    ∃ g : (sec U).Carrier, ∀ i,
      (res (fun x hx => (hcov x).mpr ⟨i, hx⟩)).toFun g = s i

structure ShvHom {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F G : Shv KF T) where
  app : ∀ U : OpenSet T, KLin (F.sec U) (G.sec U)
  naturality : ∀ {U V : OpenSet T} (h : ∀ x, V.1 x → U.1 x) (s : (F.sec U).Carrier),
    (app V).toFun ((F.res h).toFun s) = (G.res h).toFun ((app U).toFun s)

def ShvHom.comp {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G H : Shv KF T} (ψ : ShvHom G H) (φ : ShvHom F G) : ShvHom F H where
  app := fun U => KLin.comp (ψ.app U) (φ.app U)
  naturality := fun h s => by
    dsimp only [KLin.comp]
    rw [φ.naturality h s, ψ.naturality h ((φ.app _).toFun s)]

-- ============================================================================
-- 3. Stalks, Exactness, Flabbiness, Injectivity, and Pushforward `i_*`
-- ============================================================================

structure GermRaw {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) where
  openSet : OpenSet T
  mem : openSet.1 x
  val : (F.sec openSet).Carrier

def GermRel {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) (g₁ g₂ : GermRaw F x) : Prop :=
  ∃ (W : OpenSet T) (_hx : W.1 x)
    (h₁ : ∀ y, W.1 y → g₁.openSet.1 y)
    (h₂ : ∀ y, W.1 y → g₂.openSet.1 y),
    (F.res h₁).toFun g₁.val = (F.res h₂).toFun g₂.val

def Stalk {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) : Type u :=
  Quot (GermRel F x)

def stalkZero {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) (x : X) : Stalk F x :=
  Quot.mk _ ⟨openUniv T, trivial, (F.sec (openUniv T)).zero⟩

def stalkMap {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) (x : X) : Stalk F x → Stalk G x :=
  Quot.lift
    (fun g => Quot.mk _ ⟨g.openSet, g.mem, (φ.app g.openSet).toFun g.val⟩)
    (fun g₁ g₂ ⟨W, hx, h₁, h₂, heq⟩ =>
      Quot.sound ⟨W, hx, h₁, h₂, by
        rw [← φ.naturality h₁ g₁.val, ← φ.naturality h₂ g₂.val, heq]⟩)

def IsMonoShv {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) : Prop :=
  ∀ x : X, ∀ a₁ a₂ : Stalk F x, stalkMap φ x a₁ = stalkMap φ x a₂ → a₁ = a₂

def IsEpiShv {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G : Shv KF T} (φ : ShvHom F G) : Prop :=
  ∀ x : X, ∀ b : Stalk G x, ∃ a : Stalk F x, stalkMap φ x a = b

def IsExactAt {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F G H : Shv KF T} (φ : ShvHom F G) (ψ : ShvHom G H) : Prop :=
  ∀ x : X,
    (∀ a : Stalk F x, stalkMap ψ x (stalkMap φ x a) = stalkZero H x) ∧
    (∀ b : Stalk G x, stalkMap ψ x b = stalkZero H x → ∃ a : Stalk F x, stalkMap φ x a = b)

def IsFlabby {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) : Prop :=
  ∀ (U : OpenSet T) (s : (F.sec U).Carrier),
    ∃ g : (F.sec (openUniv T)).Carrier, (F.res (fun _ _ => trivial)).toFun g = s

def IsInjectiveShv {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (I : Shv KF T) : Prop :=
  ∀ (A B : Shv KF T) (ι : ShvHom A B), IsMonoShv ι →
    ∀ (f : ShvHom A I), ∃ g : ShvHom B I, ShvHom.comp g ι = f

structure ShvResolution {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (F : Shv KF T) where
  obj : Nat → Shv KF T
  aug : ShvHom F (obj 0)
  d : ∀ n, ShvHom (obj n) (obj (n + 1))
  mono_aug : IsMonoShv aug
  exact_zero : IsExactAt aug (d 0)
  exact_succ : ∀ n, IsExactAt (d n) (d (n + 1))

def IsFlabbyInjectiveRes {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    {F : Shv KF T} (R : ShvResolution F) : Prop :=
  ∀ n, IsFlabby (R.obj n) ∧ IsInjectiveShv (R.obj n)

def preimageOpen {X : Type u} {T : TopSpace X} (P : X → Prop) (V : OpenSet T) :
    OpenSet (subspaceTop T P) :=
  ⟨fun z => V.1 z.1, ⟨V, fun _ => Iff.rfl⟩⟩

/-- Direct image `i_* F` along the inclusion `{ x : X // P x } ↪ X`. -/
def pushforwardShv {K : Type u} {KF : KField K} {X : Type u} {T : TopSpace X}
    (P : X → Prop) (F : Shv KF (subspaceTop T P)) : Shv KF T where
  sec := fun V => F.sec (preimageOpen P V)
  res := fun h => F.res (fun z hz => h z.1 hz)
  res_id := fun V s => F.res_id (preimageOpen P V) s
  res_comp := fun hUV hVW s => F.res_comp (fun z hz => hUV z.1 hz) (fun z hz => hVW z.1 hz) s
  locality := fun V I cov hcov s₁ s₂ h =>
    F.locality (preimageOpen P V) I (fun i => preimageOpen P (cov i))
      (fun z => hcov z.1) s₁ s₂ h
  gluing := fun V I cov hcov s h =>
    F.gluing (preimageOpen P V) I (fun i => preimageOpen P (cov i))
      (fun z => hcov z.1) s h

-- ============================================================================
-- 4. Constant Sheaves `K_X`, `K_U = j_! j⁻¹ K_X`, and `K_Z = i_* i⁻¹ K_X`
-- ============================================================================

def IsLocConst {K : Type u} {X : Type u} (T : TopSpace X) (V : OpenSet T)
    (s : { x : X // V.1 x } → K) : Prop :=
  ∀ x : { x : X // V.1 x },
    ∃ (W : OpenSet T) (_hx : W.1 x.1) (hWV : ∀ y, W.1 y → V.1 y),
      ∀ (y : X) (hy : W.1 y), s ⟨y, hWV y hy⟩ = s x

def ConstSec {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X) (V : OpenSet T) :
    KVec KF where
  Carrier := { s : { x : X // V.1 x } → K // IsLocConst T V s }
  zero := ⟨fun _ => KF.zero, fun x => ⟨V, x.2, fun _ h => h, fun _ _ => rfl⟩⟩
  add := fun s t => ⟨fun x => KF.add (s.1 x) (t.1 x), fun x => by
    rcases s.2 x with ⟨W₁, hx₁, h₁, hs⟩
    rcases t.2 x with ⟨W₂, hx₂, h₂, ht⟩
    exact ⟨openInter W₁ W₂, ⟨hx₁, hx₂⟩, fun y hy => h₁ y hy.1,
      fun y hy => by dsimp only; rw [hs y hy.1, ht y hy.2]⟩⟩
  neg := fun s => ⟨fun x => KF.neg (s.1 x), fun x => by
    rcases s.2 x with ⟨W, hx, hW, hs⟩
    exact ⟨W, hx, hW, fun y hy => congrArg KF.neg (hs y hy)⟩⟩
  smul := fun c s => ⟨fun x => KF.mul c (s.1 x), fun x => by
    rcases s.2 x with ⟨W, hx, hW, hs⟩
    exact ⟨W, hx, hW, fun y hy => congrArg (KF.mul c) (hs y hy)⟩⟩
  add_assoc := fun a b c => Subtype.ext (funext fun x => KF.add_assoc _ _ _)
  zero_add := fun a => Subtype.ext (funext fun x => KF.zero_add _)
  add_comm := fun a b => Subtype.ext (funext fun x => KF.add_comm _ _)
  add_left_neg := fun a => Subtype.ext (funext fun x => KF.add_left_neg _)
  one_smul := fun a => Subtype.ext (funext fun x => KF.one_mul _)
  mul_smul := fun c d a => Subtype.ext (funext fun x => KF.mul_assoc _ _ _)
  smul_add := fun c a b => Subtype.ext (funext fun x => KF.left_distrib _ _ _)
  add_smul := fun c d a => Subtype.ext (funext fun x => by
    dsimp only; rw [KF.mul_comm (KF.add c d), KF.left_distrib, KF.mul_comm _ c, KF.mul_comm _ d])

def ConstShv {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X) : Shv KF T where
  sec := ConstSec KF T
  res := fun h => {
    toFun := fun s => ⟨fun x => s.1 ⟨x.1, h x.1 x.2⟩, fun x => by
      rcases s.2 ⟨x.1, h x.1 x.2⟩ with ⟨W, hx, hW, hs⟩
      exact ⟨openInter W _, ⟨hx, x.2⟩, fun _ hy => hy.2, fun y hy => hs y hy.1⟩⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ => rfl
  locality := fun U I cov hcov s₁ s₂ h => Subtype.ext (funext fun x => by
    rcases (hcov x.1).mp x.2 with ⟨i, hi⟩
    exact congrFun (congrArg Subtype.val (h i)) ⟨x.1, hi⟩)
  gluing := fun U I cov hcov s h =>
    ⟨⟨fun x =>
        let i := Classical.choose ((hcov x.1).mp x.2)
        (s i).1 ⟨x.1, Classical.choose_spec ((hcov x.1).mp x.2)⟩,
      fun x => by
        let i := Classical.choose ((hcov x.1).mp x.2)
        have hi : (cov i).1 x.1 := Classical.choose_spec ((hcov x.1).mp x.2)
        rcases (s i).2 ⟨x.1, hi⟩ with ⟨W, hxW, hWi, hsW⟩
        refine ⟨W, hxW, fun y hy => (hcov y).mpr ⟨i, hWi y hy⟩, fun y hy => ?_⟩
        let j := Classical.choose ((hcov y).mp ((hcov y).mpr ⟨i, hWi y hy⟩))
        have hj : (cov j).1 y := Classical.choose_spec ((hcov y).mp ((hcov y).mpr ⟨i, hWi y hy⟩))
        have hij := congrFun (congrArg Subtype.val (h j i)) ⟨y, hj, hWi y hy⟩
        exact Eq.trans hij (hsW y hy)⟩,
     fun i => Subtype.ext (funext fun x => by
       let j := Classical.choose ((hcov x.1).mp ((hcov x.1).mpr ⟨i, x.2⟩))
       have hj : (cov j).1 x.1 := Classical.choose_spec ((hcov x.1).mp ((hcov x.1).mpr ⟨i, x.2⟩))
       exact congrFun (congrArg Subtype.val (h j i)) ⟨x.1, hj, x.2⟩)⟩

/-- Extension by zero `K_U = j_! j⁻¹ K_X` of the constant sheaf from an open `U ⊆ X`. -/
def ConstOpenShv {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X)
    (U : OpenSet T) : Shv KF T where
  sec := fun V => {
    Carrier := { s : (ConstSec KF T V).Carrier // ∀ x : { x : X // V.1 x }, ¬ U.1 x.1 → s.1 x = KF.zero }
    zero := ⟨(ConstSec KF T V).zero, fun _ _ => rfl⟩
    add := fun s t => ⟨(ConstSec KF T V).add s.1 t.1, fun x hx => by
      change KF.add (s.1.1 x) (t.1.1 x) = KF.zero
      rw [s.2 x hx, t.2 x hx, KF.zero_add]⟩
    neg := fun s => ⟨(ConstSec KF T V).neg s.1, fun x hx => by
      change KF.neg (s.1.1 x) = KF.zero
      rw [s.2 x hx]
      have h0 : KF.add (KF.neg KF.zero) KF.zero = KF.zero := KF.add_left_neg KF.zero
      rw [KF.add_comm, KF.zero_add] at h0
      exact h0⟩
    smul := fun c s => ⟨(ConstSec KF T V).smul c s.1, fun x hx => by
      change KF.mul c (s.1.1 x) = KF.zero
      rw [s.2 x hx]
      have h1 : KF.add (KF.mul c KF.zero) (KF.mul c KF.zero) = KF.mul c KF.zero := by
        rw [← KF.left_distrib, KF.zero_add]
      have h2 := congrArg (KF.add (KF.neg (KF.mul c KF.zero))) h1
      rw [← KF.add_assoc, KF.add_left_neg, KF.zero_add] at h2
      exact h2⟩
    add_assoc := fun a b c => Subtype.ext ((ConstSec KF T V).add_assoc a.1 b.1 c.1)
    zero_add := fun a => Subtype.ext ((ConstSec KF T V).zero_add a.1)
    add_comm := fun a b => Subtype.ext ((ConstSec KF T V).add_comm a.1 b.1)
    add_left_neg := fun a => Subtype.ext ((ConstSec KF T V).add_left_neg a.1)
    one_smul := fun a => Subtype.ext ((ConstSec KF T V).one_smul a.1)
    mul_smul := fun c d a => Subtype.ext ((ConstSec KF T V).mul_smul c d a.1)
    smul_add := fun c a b => Subtype.ext ((ConstSec KF T V).smul_add c a.1 b.1)
    add_smul := fun c d a => Subtype.ext ((ConstSec KF T V).add_smul c d a.1)
  }
  res := fun h => {
    toFun := fun s => ⟨((ConstShv KF T).res h).toFun s.1, fun x hx => s.2 ⟨x.1, h x.1 x.2⟩ hx⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  res_id := fun _ _ => rfl
  res_comp := fun _ _ _ => rfl
  locality := fun V I cov hcov s₁ s₂ h => Subtype.ext ((ConstShv KF T).locality V I cov hcov s₁.1 s₂.1
    (fun i => congrArg Subtype.val (h i)))
  gluing := fun V I cov hcov s h =>
    let hg := (ConstShv KF T).gluing V I cov hcov (fun i => (s i).1) (fun i j => congrArg Subtype.val (h i j))
    ⟨⟨Classical.choose hg, fun x hx => by
      rcases (hcov x.1).mp x.2 with ⟨i, hi⟩
      have hri := congrFun (congrArg Subtype.val (Classical.choose_spec hg i)) ⟨x.1, hi⟩
      exact Eq.trans hri ((s i).2 ⟨x.1, hi⟩ hx)⟩,
     fun i => Subtype.ext (Classical.choose_spec hg i)⟩

/-- Constant sheaf `K_Z = i_* (K^{on Z})` supported on the closed complement `Z = X \ U`. -/
def ConstClosedShv {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X)
    (U : OpenSet T) : Shv KF T :=
  pushforwardShv (fun x => ¬ U.1 x) (ConstShv KF (subspaceTop T (fun x => ¬ U.1 x)))

/-- Canonical inclusion `K_U ↪ K_X`. -/
def openToConstHom {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X)
    (U : OpenSet T) : ShvHom (ConstOpenShv KF T U) (ConstShv KF T) where
  app := fun _ => {
    toFun := fun s => s.1
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  naturality := fun _ _ => rfl

/-- Canonical restriction `K_X ↠ K_Z`. -/
def constToClosedHom {K : Type u} (KF : KField K) {X : Type u} (T : TopSpace X)
    (U : OpenSet T) : ShvHom (ConstShv KF T) (ConstClosedShv KF T U) where
  app := fun V => {
    toFun := fun s => ⟨fun z => s.1 ⟨z.1.1, z.2⟩, fun z => by
      rcases s.2 ⟨z.1.1, z.2⟩ with ⟨W, hxW, hWV, hsW⟩
      exact ⟨preimageOpen (fun x => ¬ U.1 x) W, hxW, fun y hy => hWV y.1 hy,
        fun y hy => hsW y.1 hy⟩⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  naturality := fun _ _ => rfl

-- ============================================================================
-- 5. Main Theorem (MO-337645)
-- ============================================================================

theorem main :
    -- Part 1: Every sheaf `F` of `K`-vector spaces on any topological space `X`
    -- (in particular `K_X`, `K_U`, and `K_Z`) admits an exact resolution `I•`
    -- whose terms are simultaneously flabby and injective in `Sh(X; K)`.
    (∀ (K : Type u) (KF : KField K) (X : Type u) (T : TopSpace X) (F : Shv KF T),
      ∃ R : ShvResolution F, IsFlabbyInjectiveRes R) ∧
    -- Part 2: Closed subset `Z = X \ U` (`K_Z = i_* K_Z^{on Z}`): pushing forward
    -- any flabby injective resolution `J•` of `K` on the closed subspace `Z` gives
    -- a flabby injective resolution `i_* J•` of `K_Z` on `X`, with identical global
    -- sections complex `Γ(X, i_* J•) = Γ(Z, J•)` computing `RΓ(X; K_Z) = RΓ(Z; K)`.
    (∀ (K : Type u) (KF : KField K) (X : Type u) (T : TopSpace X) (U : OpenSet T)
      (J : ShvResolution (ConstShv KF (subspaceTop T (fun x => ¬ U.1 x)))),
      IsFlabbyInjectiveRes J →
      let P : X → Prop := fun x => ¬ U.1 x
      ∃ R : ShvResolution (ConstClosedShv KF T U),
        IsFlabbyInjectiveRes R ∧
        (∀ n, R.obj n = pushforwardShv P (J.obj n)) ∧
        (∃ (φ : ∀ n, KLin ((R.obj n).sec (openUniv T)) ((J.obj n).sec (openUniv (subspaceTop T P))))
          (ψ : ∀ n, KLin ((J.obj n).sec (openUniv (subspaceTop T P))) ((R.obj n).sec (openUniv T))),
          (∀ n s, (ψ n).toFun ((φ n).toFun s) = s) ∧
          (∀ n t, (φ n).toFun ((ψ n).toFun t) = t) ∧
          (∀ n s, (φ (n + 1)).toFun (((R.d n).app (openUniv T)).toFun s) =
            ((J.d n).app (openUniv (subspaceTop T P))).toFun ((φ n).toFun s)))) ∧
    -- Part 3: Open subset `U` (`K_U = j_! K_U^{on U}`) and Excision:
    -- `0 → K_U → K_X → K_Z → 0` is exact in `Sh(X; K)` and lifts to flabby injective
    -- resolutions `I_U•`, `I_X•`, `I_Z•` whose global sections complexes form a
    -- termwise short exact sequence of cochain complexes of `K`-vector spaces
    -- `0 → Γ(X, I_U•) → Γ(X, I_X•) → Γ(X, I_Z•) → 0`.
    (∀ (K : Type u) (KF : KField K) (X : Type u) (T : TopSpace X) (U : OpenSet T),
      IsMonoShv (openToConstHom KF T U) ∧
      IsExactAt (openToConstHom KF T U) (constToClosedHom KF T U) ∧
      IsEpiShv (constToClosedHom KF T U) ∧
      ∃ (RU : ShvResolution (ConstOpenShv KF T U))
        (RX : ShvResolution (ConstShv KF T))
        (RZ : ShvResolution (ConstClosedShv KF T U))
        (α : ∀ n, ShvHom (RU.obj n) (RX.obj n))
        (β : ∀ n, ShvHom (RX.obj n) (RZ.obj n)),
        IsFlabbyInjectiveRes RU ∧ IsFlabbyInjectiveRes RX ∧ IsFlabbyInjectiveRes RZ ∧
        ShvHom.comp (α 0) RU.aug = ShvHom.comp RX.aug (openToConstHom KF T U) ∧
        ShvHom.comp (β 0) RX.aug = ShvHom.comp RZ.aug (constToClosedHom KF T U) ∧
        (∀ n, ShvHom.comp (α (n + 1)) (RU.d n) = ShvHom.comp (RX.d n) (α n)) ∧
        (∀ n, ShvHom.comp (β (n + 1)) (RX.d n) = ShvHom.comp (RZ.d n) (β n)) ∧
        (∀ n,
          let aG := (α n).app (openUniv T)
          let bG := (β n).app (openUniv T)
          (∀ s₁ s₂, aG.toFun s₁ = aG.toFun s₂ → s₁ = s₂) ∧
          (∀ s, bG.toFun (aG.toFun s) = ((RZ.obj n).sec (openUniv T)).zero) ∧
          (∀ t, bG.toFun t = ((RZ.obj n).sec (openUniv T)).zero → ∃ s, aG.toFun s = t) ∧
          (∀ r, ∃ t, bG.toFun t = r))) ∧
    -- Part 4: Obstruction for `j_!`: unlike `i_*`, extension by zero `j_!` does not
    -- preserve flabbiness (witnessed on a space `X` with nonempty open `U ⊂neq X`
    -- for every ground field `K`).
    (∃ (X : Type u) (T : TopSpace X) (U : OpenSet T),
      (∃ x, U.1 x) ∧ (∃ y, ¬ U.1 y) ∧
      ∀ (K : Type u) (KF : KField K), ¬ IsFlabby (ConstOpenShv KF T U)) := by
  sorry

end OMA.S_mo_337645
