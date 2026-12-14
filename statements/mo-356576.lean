import Mathlib.Logic.Basic

/-!
# MathOverflow 356576: Sectionwise fiber sequences are local homotopy fiber sequences

Formalization of MathOverflow 356576:
Let `C` be a Grothendieck site and `sPre(C)` the category of simplicial presheaves on `C`
equipped with Jardine's local model structure. If `E -> B` is a sectionwise Kan fibration
and `F -> E -> B` is a sectionwise homotopy fiber sequence, then `F -> E -> B` is always
a homotopy fiber sequence in Jardine's local model structure, i.e., the induced map from `F`
to the local homotopy fiber of `E -> B` is a local weak equivalence.

We work directly on an arbitrary Grothendieck site (without assuming enough points) via
local surjectivity/injectivity (sheafification isomorphism) on `pi_0` and homotopy group
bundles `pi_n` (`n >= 1`):
1. Every sectionwise weak equivalence is a local weak equivalence, and local weak
   equivalences are closed under composition.
2. Local Five Lemma for 5-term exact sequences of group bundles on any Grothendieck site.
3. Main Theorem: for any sectionwise Kan fibration sequence `F' -> E -> B`, any sectionwise
   weak equivalence `F -> F'`, and any local fibrant replacement `F~ -> E~ -> B~` with
   local weak equivalences `E -> E~` and `B -> B~`, both `F' -> F~` and `F -> F~` are
   local weak equivalences.
4. Non-vacuity and strict separation witness on a concrete 3-object open-cover site:
   there exists a morphism of Kan fibration sequences whose total and base maps are local
   weak equivalences (and hence whose fiber map is a local weak equivalence), while the
   total map is not a sectionwise weak equivalence.
-/

namespace OMA.S_mo_356576

/-- A Grothendieck site: a category together with a Grothendieck topology of covering sieves. -/
structure Site where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ U, Hom U U
  comp : ∀ {U V W}, Hom V W → Hom U V → Hom U W
  id_comp : ∀ {U V} (f : Hom U V), comp (id V) f = f
  comp_id : ∀ {U V} (f : Hom U V), comp f (id U) = f
  comp_assoc : ∀ {U V W Z} (h : Hom W Z) (g : Hom V W) (f : Hom U V),
    comp (comp h g) f = comp h (comp g f)
  Cov : ∀ U, (∀ V, Hom V U → Prop) → Prop
  cov_max : ∀ U, Cov U (fun _ _ => True)
  cov_pullback : ∀ {U V} (f : Hom V U) (S : ∀ W, Hom W U → Prop),
    Cov U S → Cov V (fun W g => S W (comp f g))
  cov_trans : ∀ {U} (S R : ∀ W, Hom W U → Prop),
    Cov U S →
    (∀ V (f : Hom V U), S V f → Cov V (fun W g => R W (comp f g))) →
    Cov U R

/-- A presheaf of sets on a site `C`. -/
structure PSh (C : Site) where
  val : C.Obj → Type
  res : ∀ {U V}, C.Hom V U → val U → val V
  res_id : ∀ U (x : val U), res (C.id U) x = x
  res_comp : ∀ {U V W} (f : C.Hom V U) (g : C.Hom W V) (x : val U),
    res (C.comp f g) x = res g (res f x)

/-- A morphism of presheaves on `C`. -/
structure PShHom {C : Site} (P Q : PSh C) where
  app : ∀ U, P.val U → Q.val U
  nat : ∀ {U V} (f : C.Hom V U) (x : P.val U), app V (P.res f x) = Q.res f (app U x)

/-- Identity morphism of presheaves. -/
def PShHom.id {C : Site} (P : PSh C) : PShHom P P where
  app _ x := x
  nat _ _ := rfl

/-- Composition of presheaf morphisms. -/
def PShHom.comp {C : Site} {P Q R : PSh C} (g : PShHom Q R) (f : PShHom P Q) : PShHom P R where
  app U x := g.app U (f.app U x)
  nat u x := by rw [f.nat, g.nat]

/-- Local surjectivity of a presheaf morphism (epimorphism after sheafification). -/
def LocSurj {C : Site} {P Q : PSh C} (α : PShHom P Q) : Prop :=
  ∀ U (y : Q.val U), C.Cov U (fun V f => ∃ x : P.val V, α.app V x = Q.res f y)

/-- Local injectivity of a presheaf morphism (monomorphism after sheafification). -/
def LocInj {C : Site} {P Q : PSh C} (α : PShHom P Q) : Prop :=
  ∀ U (x₁ x₂ : P.val U), α.app U x₁ = α.app U x₂ →
    C.Cov U (fun _ f => P.res f x₁ = P.res f x₂)

/-- Local bijectivity (isomorphism after sheafification). -/
def LocBij {C : Site} {P Q : PSh C} (α : PShHom P Q) : Prop :=
  LocSurj α ∧ LocInj α

/-- Sectionwise bijectivity of a presheaf morphism. -/
def SecBij {C : Site} {P Q : PSh C} (α : PShHom P Q) : Prop :=
  (∀ U (y : Q.val U), ∃ x : P.val U, α.app U x = y) ∧
  (∀ U (x₁ x₂ : P.val U), α.app U x₁ = α.app U x₂ → x₁ = x₂)

/-- A bundle of groups over a base presheaf `P`, avoiding dependent transport in `res`. -/
structure GrpBundle (C : Site) (P : PSh C) where
  toPSh : PSh C
  base : PShHom toPSh P
  one : ∀ U, P.val U → toPSh.val U
  mul : ∀ U, toPSh.val U → toPSh.val U → toPSh.val U
  inv : ∀ U, toPSh.val U → toPSh.val U
  base_one : ∀ U (x : P.val U), base.app U (one U x) = x
  base_mul : ∀ U (a b : toPSh.val U), base.app U a = base.app U b →
    base.app U (mul U a b) = base.app U a
  base_inv : ∀ U (a : toPSh.val U), base.app U (inv U a) = base.app U a
  mul_assoc : ∀ U (a b c : toPSh.val U),
    base.app U a = base.app U b → base.app U b = base.app U c →
    mul U (mul U a b) c = mul U a (mul U b c)
  one_mul : ∀ U (a : toPSh.val U), mul U (one U (base.app U a)) a = a
  mul_one : ∀ U (a : toPSh.val U), mul U a (one U (base.app U a)) = a
  mul_left_inv : ∀ U (a : toPSh.val U), mul U (inv U a) a = one U (base.app U a)
  mul_right_inv : ∀ U (a : toPSh.val U), mul U a (inv U a) = one U (base.app U a)
  res_one : ∀ {U V} (f : C.Hom V U) (x : P.val U),
    toPSh.res f (one U x) = one V (P.res f x)
  res_mul : ∀ {U V} (f : C.Hom V U) (a b : toPSh.val U),
    base.app U a = base.app U b →
    toPSh.res f (mul U a b) = mul V (toPSh.res f a) (toPSh.res f b)
  res_inv : ∀ {U V} (f : C.Hom V U) (a : toPSh.val U),
    toPSh.res f (inv U a) = inv V (toPSh.res f a)

/-- A morphism of group bundles covering a morphism `φ : P -> Q` of base presheaves. -/
structure GrpBundleHom {C : Site} {P Q : PSh C}
    (G : GrpBundle C P) (H : GrpBundle C Q) (φ : PShHom P Q) where
  toPShHom : PShHom G.toPSh H.toPSh
  comm_base : ∀ U (a : G.toPSh.val U), H.base.app U (toPShHom.app U a) = φ.app U (G.base.app U a)
  map_one : ∀ U (x : P.val U), toPShHom.app U (G.one U x) = H.one U (φ.app U x)
  map_mul : ∀ U (a b : G.toPSh.val U), G.base.app U a = G.base.app U b →
    toPShHom.app U (G.mul U a b) = H.mul U (toPShHom.app U a) (toPShHom.app U b)
  map_inv : ∀ U (a : G.toPSh.val U),
    toPShHom.app U (G.inv U a) = H.inv U (toPShHom.app U a)

/-- Composition of group bundle morphisms. -/
def GrpBundleHom.comp {C : Site} {P Q R : PSh C}
    {G : GrpBundle C P} {H : GrpBundle C Q} {K : GrpBundle C R}
    {φ : PShHom P Q} {ψ : PShHom Q R}
    (β : GrpBundleHom H K ψ) (α : GrpBundleHom G H φ) :
    GrpBundleHom G K (PShHom.comp ψ φ) where
  toPShHom := PShHom.comp β.toPShHom α.toPShHom
  comm_base U a := by
    change K.base.app U (β.toPShHom.app U (α.toPShHom.app U a)) = ψ.app U (φ.app U (G.base.app U a))
    rw [β.comm_base, α.comm_base]
  map_one U x := by
    change β.toPShHom.app U (α.toPShHom.app U (G.one U x)) = K.one U (ψ.app U (φ.app U x))
    rw [α.map_one, β.map_one]
  map_mul U a b hab := by
    change β.toPShHom.app U (α.toPShHom.app U (G.mul U a b)) =
      K.mul U (β.toPShHom.app U (α.toPShHom.app U a)) (β.toPShHom.app U (α.toPShHom.app U b))
    rw [α.map_mul U a b hab]
    apply β.map_mul
    rw [α.comm_base, α.comm_base, hab]
  map_inv U a := by
    change β.toPShHom.app U (α.toPShHom.app U (G.inv U a)) =
      K.inv U (β.toPShHom.app U (α.toPShHom.app U a))
    rw [α.map_inv, β.map_inv]

/-- Fiberwise local surjectivity of a group bundle morphism. -/
def FibLocSurj {C : Site} {P Q : PSh C} {G : GrpBundle C P} {H : GrpBundle C Q}
    {φ : PShHom P Q} (α : GrpBundleHom G H φ) : Prop :=
  ∀ U (x : P.val U) (b : H.toPSh.val U), H.base.app U b = φ.app U x →
    C.Cov U (fun V f => ∃ a : G.toPSh.val V,
      G.base.app V a = P.res f x ∧ α.toPShHom.app V a = H.toPSh.res f b)

/-- Fiberwise local injectivity of a group bundle morphism. -/
def FibLocInj {C : Site} {P Q : PSh C} {G : GrpBundle C P} {H : GrpBundle C Q}
    {φ : PShHom P Q} (α : GrpBundleHom G H φ) : Prop :=
  ∀ U (a₁ a₂ : G.toPSh.val U),
    G.base.app U a₁ = G.base.app U a₂ →
    α.toPShHom.app U a₁ = α.toPShHom.app U a₂ →
    C.Cov U (fun _ f => G.toPSh.res f a₁ = G.toPSh.res f a₂)

/-- Fiberwise local bijectivity of a group bundle morphism. -/
def FibLocBij {C : Site} {P Q : PSh C} {G : GrpBundle C P} {H : GrpBundle C Q}
    {φ : PShHom P Q} (α : GrpBundleHom G H φ) : Prop :=
  FibLocSurj α ∧ FibLocInj α

/-- Fiberwise sectionwise bijectivity of a group bundle morphism. -/
def FibSecBij {C : Site} {P Q : PSh C} {G : GrpBundle C P} {H : GrpBundle C Q}
    {φ : PShHom P Q} (α : GrpBundleHom G H φ) : Prop :=
  (∀ U (x : P.val U) (b : H.toPSh.val U), H.base.app U b = φ.app U x →
    ∃ a : G.toPSh.val U, G.base.app U a = x ∧ α.toPShHom.app U a = b) ∧
  (∀ U (a₁ a₂ : G.toPSh.val U),
    G.base.app U a₁ = G.base.app U a₂ →
    α.toPShHom.app U a₁ = α.toPShHom.app U a₂ → a₁ = a₂)

/-- Sectionwise exactness of two group bundle morphisms over the same base presheaf `P`. -/
def ExactAt {C : Site} {P : PSh C} {A B D : GrpBundle C P}
    (α : GrpBundleHom A B (PShHom.id P)) (β : GrpBundleHom B D (PShHom.id P)) : Prop :=
  ∀ U (b : B.toPSh.val U),
    β.toPShHom.app U b = D.one U (B.base.app U b) ↔
      ∃ a : A.toPSh.val U, A.base.app U a = B.base.app U b ∧ α.toPShHom.app U a = b

/-- Homotopy presheaf data of a pointed simplicial presheaf on `C`:
    `pi0` is the presheaf of connected components with global basepoint `pt0`,
    and `pi k` represents `pi_{k+1}` as a group bundle over `pi0`. -/
structure HomotopyData (C : Site) where
  pi0 : PSh C
  pt0 : ∀ U, pi0.val U
  res_pt0 : ∀ {U V} (f : C.Hom V U), pi0.res f (pt0 U) = pt0 V
  pi : Nat → GrpBundle C pi0

/-- A morphism of pointed homotopy presheaf data. -/
structure HomotopyHom {C : Site} (X Y : HomotopyData C) where
  f0 : PShHom X.pi0 Y.pi0
  map_pt0 : ∀ U, f0.app U (X.pt0 U) = Y.pt0 U
  fn : ∀ k, GrpBundleHom (X.pi k) (Y.pi k) f0

/-- Composition of morphisms of pointed homotopy presheaf data. -/
def HomotopyHom.comp {C : Site} {X Y Z : HomotopyData C}
    (g : HomotopyHom Y Z) (f : HomotopyHom X Y) : HomotopyHom X Z where
  f0 := PShHom.comp g.f0 f.f0
  map_pt0 U := by
    change g.f0.app U (f.f0.app U (X.pt0 U)) = Z.pt0 U
    rw [f.map_pt0, g.map_pt0]
  fn k := GrpBundleHom.comp (g.fn k) (f.fn k)

/-- Sectionwise weak equivalence of simplicial presheaves. -/
def SecWeakEquiv {C : Site} {X Y : HomotopyData C} (f : HomotopyHom X Y) : Prop :=
  SecBij f.f0 ∧ ∀ k, FibSecBij (f.fn k)

/-- Local weak equivalence in Jardine's local model structure on `sPre(C)`. -/
def LocWeakEquiv {C : Site} {X Y : HomotopyData C} (f : HomotopyHom X Y) : Prop :=
  LocBij f.f0 ∧ ∀ k, FibLocBij (f.fn k)

/-- A sectionwise Kan fibration sequence `F -> E -> B`:
    encodes the sectionwise long exact sequence of homotopy groups `pi_n` (`n >= 1`)
    together with the exact `pi_1(B, *)`-action tail on `pi_0(F) -> pi_0(E) -> pi_0(B)`. -/
structure KanFibSeq {C : Site} (F E B : HomotopyData C) where
  i : HomotopyHom F E
  p : HomotopyHom E B
  p_comp_i_f0 : ∀ U (x : F.pi0.val U), p.f0.app U (i.f0.app U x) = B.pt0 U
  /-- Connecting map `pi_{k+2}(B, *) -> pi_{k+1}(F, x)` for each basepoint `x in pi0(F)(U)`. -/
  conn : ∀ k U, F.pi0.val U → ∀ (b : (B.pi (k + 1)).toPSh.val U),
    (B.pi (k + 1)).base.app U b = B.pt0 U → (F.pi k).toPSh.val U
  conn_base : ∀ k U x b hb, (F.pi k).base.app U (conn k U x b hb) = x
  conn_nat : ∀ k {U V} (f : C.Hom V U) (x : F.pi0.val U) (b : (B.pi (k + 1)).toPSh.val U)
    (hb : (B.pi (k + 1)).base.app U b = B.pt0 U),
    (F.pi k).toPSh.res f (conn k U x b hb) =
      conn k V (F.pi0.res f x) ((B.pi (k + 1)).toPSh.res f b)
        (by rw [(B.pi (k + 1)).base.nat, hb, B.res_pt0])
  conn_one : ∀ k U (x : F.pi0.val U),
    conn k U x ((B.pi (k + 1)).one U (B.pt0 U)) ((B.pi (k + 1)).base_one U (B.pt0 U)) =
      (F.pi k).one U x
  conn_mul : ∀ k U (x : F.pi0.val U) (b₁ b₂ : (B.pi (k + 1)).toPSh.val U)
    (hb₁ : (B.pi (k + 1)).base.app U b₁ = B.pt0 U)
    (hb₂ : (B.pi (k + 1)).base.app U b₂ = B.pt0 U),
    conn k U x ((B.pi (k + 1)).mul U b₁ b₂)
      (by rw [(B.pi (k + 1)).base_mul U b₁ b₂ (hb₁.trans hb₂.symm), hb₁]) =
      (F.pi k).mul U (conn k U x b₁ hb₁) (conn k U x b₂ hb₂)
  conn_inv : ∀ k U (x : F.pi0.val U) (b : (B.pi (k + 1)).toPSh.val U)
    (hb : (B.pi (k + 1)).base.app U b = B.pt0 U),
    conn k U x ((B.pi (k + 1)).inv U b)
      (by rw [(B.pi (k + 1)).base_inv, hb]) =
      (F.pi k).inv U (conn k U x b hb)
  /-- Exactness at `pi_{k+1}(F, x)`: `im(conn) = ker(i_*)`. -/
  exact_F : ∀ k U (a : (F.pi k).toPSh.val U),
    (i.fn k).toPShHom.app U a = (E.pi k).one U (i.f0.app U ((F.pi k).base.app U a)) ↔
      ∃ (b : (B.pi (k + 1)).toPSh.val U) (hb : (B.pi (k + 1)).base.app U b = B.pt0 U),
        conn k U ((F.pi k).base.app U a) b hb = a
  /-- Exactness at `pi_{k+1}(E, i(x))`: `im(i_*) = ker(p_*)`. -/
  exact_E : ∀ k U (x : F.pi0.val U) (e : (E.pi k).toPSh.val U),
    (E.pi k).base.app U e = i.f0.app U x →
    ((p.fn k).toPShHom.app U e = (B.pi k).one U (B.pt0 U) ↔
      ∃ a : (F.pi k).toPSh.val U,
        (F.pi k).base.app U a = x ∧ (i.fn k).toPShHom.app U a = e)
  /-- Exactness at `pi_{k+2}(B, *)`: `im(p_*) = ker(conn)`. -/
  exact_B : ∀ k U (x : F.pi0.val U) (b : (B.pi (k + 1)).toPSh.val U)
    (hb : (B.pi (k + 1)).base.app U b = B.pt0 U),
    conn k U x b hb = (F.pi k).one U x ↔
      ∃ e : (E.pi (k + 1)).toPSh.val U,
        (E.pi (k + 1)).base.app U e = i.f0.app U x ∧ (p.fn (k + 1)).toPShHom.app U e = b
  /-- Action of `pi_1(B, *)` on `pi_0(F)`. -/
  act : ∀ U (γ : (B.pi 0).toPSh.val U),
    (B.pi 0).base.app U γ = B.pt0 U → F.pi0.val U → F.pi0.val U
  act_nat : ∀ {U V} (f : C.Hom V U) (γ : (B.pi 0).toPSh.val U)
    (hγ : (B.pi 0).base.app U γ = B.pt0 U) (x : F.pi0.val U),
    F.pi0.res f (act U γ hγ x) =
      act V ((B.pi 0).toPSh.res f γ)
        (by rw [(B.pi 0).base.nat, hγ, B.res_pt0]) (F.pi0.res f x)
  /-- `im(i_0) = ker(p_0)` on `pi_0`. -/
  im_eq_ker : ∀ U (e : E.pi0.val U),
    p.f0.app U e = B.pt0 U ↔ ∃ x : F.pi0.val U, i.f0.app U x = e
  /-- Two elements of `pi_0(F)` map to the same element of `pi_0(E)` iff they lie in the same
      `pi_1(B, *)`-orbit. -/
  same_im_iff_orbit : ∀ U (x₁ x₂ : F.pi0.val U),
    i.f0.app U x₁ = i.f0.app U x₂ ↔
      ∃ (γ : (B.pi 0).toPSh.val U) (hγ : (B.pi 0).base.app U γ = B.pt0 U),
        act U γ hγ x₁ = x₂
  /-- The stabilizer of `x in pi_0(F)` in `pi_1(B, *)` equals `im(pi_1(E, i(x)) -> pi_1(B, *))`. -/
  stab_eq_im : ∀ U (x : F.pi0.val U) (γ : (B.pi 0).toPSh.val U)
    (hγ : (B.pi 0).base.app U γ = B.pt0 U),
    act U γ hγ x = x ↔
      ∃ e : (E.pi 0).toPSh.val U,
        (E.pi 0).base.app U e = i.f0.app U x ∧ (p.fn 0).toPShHom.app U e = γ

/-- A morphism between two sectionwise Kan fibration sequences. -/
structure KanFibSeqMap {C : Site} {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    (S₁ : KanFibSeq F₁ E₁ B₁) (S₂ : KanFibSeq F₂ E₂ B₂) where
  f : HomotopyHom F₁ F₂
  g : HomotopyHom E₁ E₂
  h : HomotopyHom B₁ B₂
  comm_i_f0 : ∀ U x, g.f0.app U (S₁.i.f0.app U x) = S₂.i.f0.app U (f.f0.app U x)
  comm_p_f0 : ∀ U e, h.f0.app U (S₁.p.f0.app U e) = S₂.p.f0.app U (g.f0.app U e)
  comm_i_fn : ∀ k U a,
    (g.fn k).toPShHom.app U ((S₁.i.fn k).toPShHom.app U a) =
      (S₂.i.fn k).toPShHom.app U ((f.fn k).toPShHom.app U a)
  comm_p_fn : ∀ k U e,
    (h.fn k).toPShHom.app U ((S₁.p.fn k).toPShHom.app U e) =
      (S₂.p.fn k).toPShHom.app U ((g.fn k).toPShHom.app U e)
  comm_conn : ∀ k U x b hb,
    (f.fn k).toPShHom.app U (S₁.conn k U x b hb) =
      S₂.conn k U (f.f0.app U x) ((h.fn (k + 1)).toPShHom.app U b)
        (by rw [(h.fn (k + 1)).comm_base, hb, h.map_pt0])
  comm_act : ∀ U γ hγ x,
    f.f0.app U (S₁.act U γ hγ x) =
      S₂.act U ((h.fn 0).toPShHom.app U γ)
        (by rw [(h.fn 0).comm_base, hγ, h.map_pt0]) (f.f0.app U x)

/-- Concrete 3-object open-cover site: two disjoint opens `0`, `1` covering their union `2`. -/
def pairSite : Site where
  Obj := Fin 3
  Hom V U := PLift (V = U ∨ U = ⟨2, by omega⟩)
  id U := ⟨Or.inl rfl⟩
  comp {U V W} f g := ⟨by
    rcases f.down with rfl | rfl
    · exact g.down
    · exact Or.inr rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  Cov U S :=
    if hU : U = ⟨2, by omega⟩ then
      S ⟨0, by omega⟩ ⟨Or.inr hU⟩ ∧ S ⟨1, by omega⟩ ⟨Or.inr hU⟩
    else
      S U ⟨Or.inl rfl⟩
  cov_max U := by
    by_cases hU : U = ⟨2, by omega⟩
    · simp [hU]
    · simp
  cov_pullback {U V} f S hS := by
    by_cases hV : V = ⟨2, by omega⟩
    · subst hV
      rcases f.down with rfl | rfl
      · simpa using hS
      · simpa using hS
    · simp only [hV, ↓reduceDIte]
      by_cases hU : U = ⟨2, by omega⟩
      · subst hU
        simp only [↓reduceDIte] at hS
        have hV01 : V = ⟨0, by omega⟩ ∨ V = ⟨1, by omega⟩ := by
          rcases V with ⟨val, hlt⟩
          have hne : val ≠ 2 := by intro hv; apply hV; exact Fin.ext hv
          have : val = 0 ∨ val = 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hV01 with rfl | rfl
        · exact hS.1
        · exact hS.2
      · simp only [hU, ↓reduceDIte] at hS
        rcases f.down with rfl | h2
        · exact hS
        · exact False.elim (hU h2)
  cov_trans {U} S R hS hSR := by
    by_cases hU : U = ⟨2, by omega⟩
    · subst hU
      simp only [↓reduceDIte] at hS ⊢
      constructor
      · have h0 := hSR ⟨0, by omega⟩ ⟨Or.inr rfl⟩ hS.1
        simpa using h0
      · have h1 := hSR ⟨1, by omega⟩ ⟨Or.inr rfl⟩ hS.2
        simpa using h1
    · simp only [hU, ↓reduceDIte] at hS ⊢
      have h0 := hSR U ⟨Or.inl rfl⟩ hS
      simp only [hU, ↓reduceDIte] at h0
      exact h0

/--
Main theorem for MathOverflow 356576:
1. Every sectionwise weak equivalence is a local weak equivalence, and local weak
   equivalences are closed under composition.
2. Local Five Lemma for exact sequences of group bundles on any Grothendieck site.
3. Every sectionwise homotopy fiber sequence `F -> E -> B` with `E -> B` a sectionwise
   Kan fibration is a homotopy fiber sequence in Jardine's local model structure: for any
   local fibrant replacement `F~ -> E~ -> B~` with local weak equivalences `E -> E~` and
   `B -> B~`, both `F' -> F~` and `F -> F~` are local weak equivalences.
4. On the concrete open-cover site `pairSite`, there exist Kan fibration sequences and a
   morphism between them whose total and base maps are local weak equivalences (so its
   fiber map is a local weak equivalence), while its total map is not a sectionwise weak
   equivalence.
-/
theorem main :
    -- Part 1: Sectionwise weak equivalences are local weak equivalences; composition closure.
    (∀ {C : Site} {X Y : HomotopyData C} (f : HomotopyHom X Y),
      SecWeakEquiv f → LocWeakEquiv f) ∧
    (∀ {C : Site} {X Y Z : HomotopyData C} (g : HomotopyHom Y Z) (f : HomotopyHom X Y),
      LocWeakEquiv g → LocWeakEquiv f → LocWeakEquiv (HomotopyHom.comp g f)) ∧
    -- Part 2: Local Five Lemma on an arbitrary Grothendieck site.
    (∀ {C : Site} {P Q : PSh C} {φ : PShHom P Q}
      {A₁ A₂ A₃ A₄ A₅ : GrpBundle C P} {B₁ B₂ B₃ B₄ B₅ : GrpBundle C Q}
      (f₁ : GrpBundleHom A₁ A₂ (PShHom.id P)) (f₂ : GrpBundleHom A₂ A₃ (PShHom.id P))
      (f₃ : GrpBundleHom A₃ A₄ (PShHom.id P)) (f₄ : GrpBundleHom A₄ A₅ (PShHom.id P))
      (g₁ : GrpBundleHom B₁ B₂ (PShHom.id Q)) (g₂ : GrpBundleHom B₂ B₃ (PShHom.id Q))
      (g₃ : GrpBundleHom B₃ B₄ (PShHom.id Q)) (g₄ : GrpBundleHom B₄ B₅ (PShHom.id Q))
      (α₁ : GrpBundleHom A₁ B₁ φ) (α₂ : GrpBundleHom A₂ B₂ φ)
      (α₃ : GrpBundleHom A₃ B₃ φ) (α₄ : GrpBundleHom A₄ B₄ φ)
      (α₅ : GrpBundleHom A₅ B₅ φ),
      ExactAt f₁ f₂ → ExactAt f₂ f₃ → ExactAt f₃ f₄ →
      ExactAt g₁ g₂ → ExactAt g₂ g₃ → ExactAt g₃ g₄ →
      (∀ U a, α₂.toPShHom.app U (f₁.toPShHom.app U a) = g₁.toPShHom.app U (α₁.toPShHom.app U a)) →
      (∀ U a, α₃.toPShHom.app U (f₂.toPShHom.app U a) = g₂.toPShHom.app U (α₂.toPShHom.app U a)) →
      (∀ U a, α₄.toPShHom.app U (f₃.toPShHom.app U a) = g₃.toPShHom.app U (α₃.toPShHom.app U a)) →
      (∀ U a, α₅.toPShHom.app U (f₄.toPShHom.app U a) = g₄.toPShHom.app U (α₄.toPShHom.app U a)) →
      FibLocBij α₁ → FibLocBij α₂ → FibLocBij α₄ → FibLocBij α₅ →
      FibLocBij α₃) ∧
    -- Part 3: Sectionwise Kan fibration sequence => local homotopy fiber sequence.
    (∀ {C : Site} {F F' E B Ftilde Etilde Btilde : HomotopyData C}
      (S₁ : KanFibSeq F' E B) (S₂ : KanFibSeq Ftilde Etilde Btilde)
      (e : HomotopyHom F F') (M : KanFibSeqMap S₁ S₂),
      SecWeakEquiv e →
      LocWeakEquiv M.g →
      LocWeakEquiv M.h →
      LocWeakEquiv M.f ∧ LocWeakEquiv (HomotopyHom.comp M.f e)) ∧
    -- Part 4: Concrete non-vacuity and strict separation witness on `pairSite`.
    (∃ (F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData pairSite)
       (S₁ : KanFibSeq F₁ E₁ B₁) (S₂ : KanFibSeq F₂ E₂ B₂)
       (M : KanFibSeqMap S₁ S₂),
       LocWeakEquiv M.g ∧ LocWeakEquiv M.h ∧ LocWeakEquiv M.f ∧ ¬SecWeakEquiv M.g) := by
  sorry

end OMA.S_mo_356576
