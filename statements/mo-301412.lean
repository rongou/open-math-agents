import Mathlib.Logic.Basic

/-!
# MathOverflow 301412: Representability of torsors and exact sequence of group schemes

Let $(\mathcal{C}, J)$ be a site with a terminal object $e$, and let
$$1 \to F \xrightarrow{\iota} G \xrightarrow{\pi} H \to 1$$
be a short exact sequence of sheaves of groups on $(\mathcal{C}, J)$. Assume that:
1. Every $H$-torsor over $e$ is representable.
2. Whenever $T \in \mathcal{C}$ represents an $H$-torsor over $e$, every $F$-torsor over $T$
   is representable.

Then every $G$-torsor over $e$ is representable.

The proof constructs the quotient sheaf $Q = P / F$ explicitly as the sheaf of local $F$-orbits
of $P$, equips $Q$ with an $H$-torsor structure over $e$, represents $Q$ by an object $T \in \mathcal{C}$
via (1), exhibits $P \to Q \cong y(T)$ as an $F$-torsor over $T$, and represents $P$ via (2).
-/

namespace OMA.S_mo_301412

universe u

/-- A small category with a terminal object `term`. -/
structure SiteCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ U : Obj, Hom U U
  comp : ∀ {U V W : Obj}, Hom V W → Hom U V → Hom U W
  id_comp : ∀ {U V : Obj} (f : Hom U V), comp (id V) f = f
  comp_id : ∀ {U V : Obj} (f : Hom U V), comp f (id U) = f
  comp_assoc : ∀ {U V W Z : Obj} (h : Hom W Z) (g : Hom V W) (f : Hom U V),
    comp (comp h g) f = comp h (comp g f)
  term : Obj
  toTerm : ∀ U : Obj, Hom U term
  toTerm_uniq : ∀ {U : Obj} (f g : Hom U term), f = g

/-- A sieve on an object `U` of `C`. -/
structure Sieve (C : SiteCat.{u}) (U : C.Obj) where
  mem : ∀ {V : C.Obj}, C.Hom V U → Prop
  down : ∀ {V W : C.Obj} {f : C.Hom V U} (u : C.Hom W V), mem f → mem (C.comp f u)

/-- The maximal sieve on `U`. -/
def topSieve (C : SiteCat.{u}) (U : C.Obj) : Sieve C U where
  mem _ := True
  down _ _ := trivial

/-- Pullback of a sieve `S` on `U` along a morphism `g : W → U`. -/
def pullbackSieve (C : SiteCat.{u}) {U W : C.Obj} (S : Sieve C U) (g : C.Hom W U) : Sieve C W where
  mem f := S.mem (C.comp g f)
  down u hf := C.comp_assoc g _ u ▸ S.down u hf

/-- A Grothendieck topology on `C` (Mac Lane-Moerdijk, Ch. III, §2). -/
structure GrothendieckTopology (C : SiteCat.{u}) where
  cov : ∀ U : C.Obj, Sieve C U → Prop
  cov_top : ∀ U : C.Obj, cov U (topSieve C U)
  cov_pullback : ∀ {U W : C.Obj} {S : Sieve C U} (g : C.Hom W U),
    cov U S → cov W (pullbackSieve C S g)
  cov_trans : ∀ {U : C.Obj} {S R : Sieve C U},
    cov U S → (∀ {V : C.Obj} (f : C.Hom V U), S.mem f → cov V (pullbackSieve C R f)) → cov U R

/-- A sheaf of sets (in `Type (u + 1)`) on the site `(C, J)`. -/
structure Sheaf {C : SiteCat.{u}} (J : GrothendieckTopology C) where
  sec : C.Obj → Type (u + 1)
  res : ∀ {U V : C.Obj}, C.Hom V U → sec U → sec V
  res_id : ∀ {U : C.Obj} (x : sec U), res (C.id U) x = x
  res_comp : ∀ {U V W : C.Obj} (g : C.Hom W V) (f : C.Hom V U) (x : sec U),
    res (C.comp f g) x = res g (res f x)
  glue :
    ∀ {U : C.Obj} (S : Sieve C U), J.cov U S →
      ∀ (x : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f → sec V),
        (∀ {V W : C.Obj} (f : C.Hom V U) (hf : S.mem f) (u : C.Hom W V),
          res u (x f hf) = x (C.comp f u) (S.down u hf)) →
        ∃ s : sec U,
          (∀ {V : C.Obj} (f : C.Hom V U) (hf : S.mem f), res f s = x f hf) ∧
          (∀ s' : sec U,
            (∀ {V : C.Obj} (f : C.Hom V U) (hf : S.mem f), res f s' = x f hf) → s' = s)

/-- A morphism of sheaves on `(C, J)`. -/
structure SheafHom {C : SiteCat.{u}} {J : GrothendieckTopology C} (X Y : Sheaf J) where
  map : ∀ {U : C.Obj}, X.sec U → Y.sec U
  nat : ∀ {U V : C.Obj} (f : C.Hom V U) (x : X.sec U), map (X.res f x) = Y.res f (map x)

/-- The terminal sheaf `e` on `(C, J)`. -/
def terminalSheaf {C : SiteCat.{u}} (J : GrothendieckTopology C) : Sheaf J where
  sec _ := PUnit
  res _ _ := PUnit.unit
  res_id _ := rfl
  res_comp _ _ _ := rfl
  glue _ _ _ _ := ⟨PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A sheaf `X` is represented by an object `T : C.Obj` (an isomorphism `X ≅ Hom_C(-, T)`). -/
structure Represents {C : SiteCat.{u}} {J : GrothendieckTopology C} (X : Sheaf J) (T : C.Obj) where
  toHom : ∀ {U : C.Obj}, X.sec U → C.Hom U T
  fromHom : ∀ {U : C.Obj}, C.Hom U T → X.sec U
  left_inv : ∀ {U : C.Obj} (x : X.sec U), fromHom (toHom x) = x
  right_inv : ∀ {U : C.Obj} (f : C.Hom U T), toHom (fromHom f) = f
  nat_to : ∀ {U V : C.Obj} (f : C.Hom V U) (x : X.sec U),
    toHom (X.res f x) = C.comp (toHom x) f

/-- Representability of a sheaf `X` on `(C, J)`. -/
def IsRepresentable {C : SiteCat.{u}} {J : GrothendieckTopology C} (X : Sheaf J) : Prop :=
  ∃ T : C.Obj, Nonempty (Represents X T)

/-- A sheaf of groups on `(C, J)`. -/
structure GroupSheaf {C : SiteCat.{u}} (J : GrothendieckTopology C) where
  toSheaf : Sheaf J
  one : ∀ U : C.Obj, toSheaf.sec U
  mul : ∀ {U : C.Obj}, toSheaf.sec U → toSheaf.sec U → toSheaf.sec U
  inv : ∀ {U : C.Obj}, toSheaf.sec U → toSheaf.sec U
  mul_assoc : ∀ {U : C.Obj} (a b c : toSheaf.sec U), mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ {U : C.Obj} (a : toSheaf.sec U), mul (one U) a = a
  mul_one : ∀ {U : C.Obj} (a : toSheaf.sec U), mul a (one U) = a
  inv_mul : ∀ {U : C.Obj} (a : toSheaf.sec U), mul (inv a) a = one U
  mul_inv : ∀ {U : C.Obj} (a : toSheaf.sec U), mul a (inv a) = one U
  res_one : ∀ {U V : C.Obj} (f : C.Hom V U), toSheaf.res f (one U) = one V
  res_mul : ∀ {U V : C.Obj} (f : C.Hom V U) (a b : toSheaf.sec U),
    toSheaf.res f (mul a b) = mul (toSheaf.res f a) (toSheaf.res f b)
  res_inv : ∀ {U V : C.Obj} (f : C.Hom V U) (a : toSheaf.sec U),
    toSheaf.res f (inv a) = inv (toSheaf.res f a)

/-- A homomorphism of sheaves of groups on `(C, J)`. -/
structure GroupSheafHom {C : SiteCat.{u}} {J : GrothendieckTopology C}
    (G H : GroupSheaf J) where
  map : ∀ {U : C.Obj}, G.toSheaf.sec U → H.toSheaf.sec U
  nat : ∀ {U V : C.Obj} (f : C.Hom V U) (a : G.toSheaf.sec U),
    map (G.toSheaf.res f a) = H.toSheaf.res f (map a)
  map_one : ∀ U : C.Obj, map (G.one U) = H.one U
  map_mul : ∀ {U : C.Obj} (a b : G.toSheaf.sec U), map (G.mul a b) = H.mul (map a) (map b)
  map_inv : ∀ {U : C.Obj} (a : G.toSheaf.sec U), map (G.inv a) = H.inv (map a)

/-- A short exact sequence `1 → F → G → H → 1` of sheaves of groups on `(C, J)`:
`ι` is injective, `ker π = im ι`, and `π` is locally surjective in the topology `J`. -/
structure ShortExactGroupSheaves {C : SiteCat.{u}} {J : GrothendieckTopology C}
    (F G H : GroupSheaf J) where
  ι : GroupSheafHom F G
  π : GroupSheafHom G H
  ι_inj : ∀ {U : C.Obj} (a b : F.toSheaf.sec U), ι.map a = ι.map b → a = b
  exact : ∀ {U : C.Obj} (g : G.toSheaf.sec U),
    π.map g = H.one U ↔ ∃ a : F.toSheaf.sec U, ι.map a = g
  π_epi :
    ∀ {U : C.Obj} (h : H.toSheaf.sec U),
      J.cov U
        { mem := fun {V} f => ∃ g : G.toSheaf.sec V, π.map g = H.toSheaf.res f h
          down := fun {_ _} {f} u ⟨g, hg⟩ =>
            ⟨G.toSheaf.res u g,
              (π.nat u g).trans ((congrArg (H.toSheaf.res u) hg).trans
                (H.toSheaf.res_comp u f h).symm)⟩ }

/-- A right `G`-torsor over a base sheaf `X` on `(C, J)`. -/
structure TorsorOver {C : SiteCat.{u}} {J : GrothendieckTopology C}
    (G : GroupSheaf J) (X : Sheaf J) where
  total : Sheaf J
  proj : SheafHom total X
  act : ∀ {U : C.Obj}, total.sec U → G.toSheaf.sec U → total.sec U
  act_one : ∀ {U : C.Obj} (x : total.sec U), act x (G.one U) = x
  act_mul : ∀ {U : C.Obj} (x : total.sec U) (g₁ g₂ : G.toSheaf.sec U),
    act (act x g₁) g₂ = act x (G.mul g₁ g₂)
  act_res : ∀ {U V : C.Obj} (f : C.Hom V U) (x : total.sec U) (g : G.toSheaf.sec U),
    total.res f (act x g) = act (total.res f x) (G.toSheaf.res f g)
  proj_act : ∀ {U : C.Obj} (x : total.sec U) (g : G.toSheaf.sec U),
    proj.map (act x g) = proj.map x
  simply_trans :
    ∀ {U : C.Obj} (x y : total.sec U), proj.map x = proj.map y →
      ∃ g : G.toSheaf.sec U, act x g = y ∧ ∀ g' : G.toSheaf.sec U, act x g' = y → g' = g
  locally_split :
    ∀ {U : C.Obj} (z : X.sec U),
      J.cov U
        { mem := fun {V} f => ∃ x : total.sec V, proj.map x = X.res f z
          down := fun {_ _} {f} u ⟨x, hx⟩ =>
            ⟨total.res u x,
              (proj.nat u x).trans ((congrArg (X.res u) hx).trans
                (X.res_comp u f z).symm)⟩ }

/-- **Main Theorem (MO 301412).**
Let `(C, J)` be a site with terminal object `e` and let `1 → F → G → H → 1` be a short exact
sequence of sheaves of groups on `(C, J)`. If:
1. every `H`-torsor over `e` is representable, and
2. for every `H`-torsor `Q` over `e` represented by an object `T : C.Obj`, every `F`-torsor
   over `Q` (equivalently over `T`) is representable,
then every `G`-torsor over `e` is representable. -/
theorem main :
    ∀ (C : SiteCat.{u}) (J : GrothendieckTopology C)
      (F G H : GroupSheaf J),
      ShortExactGroupSheaves F G H →
      (∀ Q : TorsorOver H (terminalSheaf J), IsRepresentable Q.total) →
      (∀ (Q : TorsorOver H (terminalSheaf J)) (T : C.Obj),
        Represents Q.total T →
        ∀ P : TorsorOver F Q.total, IsRepresentable P.total) →
      ∀ P : TorsorOver G (terminalSheaf J), IsRepresentable P.total := by
  sorry

end OMA.S_mo_301412
