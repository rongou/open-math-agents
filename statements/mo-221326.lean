import Mathlib.Logic.Basic

/-!
# Stackification of BG and M // G (MathOverflow 221326)

This file formalizes the Čech stackification of the action groupoid simplicial presheaf
$X_n(N) = y(M)(N) \times G^n$ (for a discrete group $G$) and
$Z_n(N) = y(M \times G^n)(N)$ (for an internal group object / Lie group $G$)
over a subcanonical Grothendieck site $(\mathcal{C}, J)$ with pullbacks and terminal object:

1. **Objectwise Kan fibrancy**: The action groupoid nerve $N(\mathcal{F} // \mathcal{G})$
   is objectwise a Kan complex in all dimensions, with $n$-simplices in canonical bijection
   with $\mathcal{F}(N) \times \mathcal{G}(N)^n$ (and with $y(M \times G^n)(N)$ for an
   internal group object $G$ acting on $M$).
2. **Failure of Čech descent**: There exists a subcanonical site $(\mathcal{C}, J)$
   (the finite $S^1$-cover site) and a group sheaf $\mathcal{G}$ (locally constant $\mathbb{Z}/2$)
   acting on the terminal sheaf $\mathbf{1}$ such that both the constant-presheaf action
   groupoid $X$ and the sheaf action groupoid $Z$ fail Čech descent (are not stacks).
3. **The stack $\mathbf{Bun}_{\mathcal{G}}^{\mathcal{F}}$**: Principal $\mathcal{G}$-bundles
   (sheaf $\mathcal{G}$-torsors $P \to y(N)$) equipped with a $\mathcal{G}$-equivariant
   sheaf morphism $\mu : P \to \mathcal{F}$ form a stack satisfying Čech descent for every
   covering family, and its nerve is objectwise a Kan complex.
4. **Stackification universal property**: The canonical morphism
   $\eta : \mathcal{F} // \mathcal{G} \to \mathbf{Bun}_{\mathcal{G}}^{\mathcal{F}}$
   (sending $f \in \mathcal{F}(N)$ to the trivial bundle $\mathcal{G} \times y(N)$ with
   equivariant map $(g, h) \mapsto g \cdot f|_h$) is objectwise fully faithful, locally
   essentially surjective, and satisfies the 2-categorical universal property of
   stackification: for every stack $\mathcal{S}$ on $\mathcal{C}$, precomposition with $\eta$
   induces an equivalence between stack morphisms $\mathbf{Bun}_{\mathcal{G}}^{\mathcal{F}} \to \mathcal{S}$
   and presheaf-of-groupoids morphisms $\mathcal{F} // \mathcal{G} \to \mathcal{S}$.
5. **Point case ($M = \mathbf{1}$) and discrete vs. internal comparison**:
   When $\mathcal{F} = \mathbf{1}$, $\mathbf{Bun}_{\mathcal{G}}^{\mathbf{1}}$ is objectwise
   equivalent to the classifying stack $\mathbf{B}\mathcal{G} = \mathbf{Bun}_{\mathcal{G}}$
   of principal $\mathcal{G}$-bundles; and when an internal group object $G$ is discrete
   ($y(G)(N) \cong G$), the internal action nerve $Z$ is isomorphic to the discrete nerve $X$.
-/

namespace OMA.S_mo_221326

universe u v w

/-! ## 1. Grothendieck Sites with Pullbacks and Terminal Object -/

/-- A category with chosen pullbacks and a terminal object. -/
structure CatWithPB where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  pbObj : ∀ {X Y Z}, Hom X Z → Hom Y Z → Obj
  pbFst : ∀ {X Y Z} (f : Hom X Z) (g : Hom Y Z), Hom (pbObj f g) X
  pbSnd : ∀ {X Y Z} (f : Hom X Z) (g : Hom Y Z), Hom (pbObj f g) Y
  pb_comm : ∀ {X Y Z} (f : Hom X Z) (g : Hom Y Z),
    comp f (pbFst f g) = comp g (pbSnd f g)
  pbLift : ∀ {W X Y Z} {f : Hom X Z} {g : Hom Y Z}
    (a : Hom W X) (b : Hom W Y), comp f a = comp g b → Hom W (pbObj f g)
  pbLift_fst : ∀ {W X Y Z} {f : Hom X Z} {g : Hom Y Z}
    (a : Hom W X) (b : Hom W Y) (h : comp f a = comp g b),
    comp (pbFst f g) (pbLift a b h) = a
  pbLift_snd : ∀ {W X Y Z} {f : Hom X Z} {g : Hom Y Z}
    (a : Hom W X) (b : Hom W Y) (h : comp f a = comp g b),
    comp (pbSnd f g) (pbLift a b h) = b
  pbLift_uniq : ∀ {W X Y Z} {f : Hom X Z} {g : Hom Y Z}
    (u v : Hom W (pbObj f g)),
    comp (pbFst f g) u = comp (pbFst f g) v →
    comp (pbSnd f g) u = comp (pbSnd f g) v → u = v
  term : Obj
  toTerm : ∀ X, Hom X term
  toTerm_uniq : ∀ {X} (f g : Hom X term), f = g

/-- Binary product via pullback over the terminal object. -/
def CatWithPB.prodObj (C : CatWithPB) (X Y : C.Obj) : C.Obj :=
  C.pbObj (C.toTerm X) (C.toTerm Y)

/-- Pairing into a binary product. -/
def CatWithPB.prodPair (C : CatWithPB) {W X Y : C.Obj}
    (a : C.Hom W X) (b : C.Hom W Y) : C.Hom W (C.prodObj X Y) :=
  C.pbLift a b (C.toTerm_uniq _ _)

/-- Iterated product `M × G × ... × G` (`n` copies of `G`). -/
def CatWithPB.iterProd (C : CatWithPB) (M G : C.Obj) : Nat → C.Obj
  | 0 => M
  | n + 1 => C.prodObj (C.iterProd M G n) G

/-- A family of morphisms with common codomain `N`. -/
structure CoverFamily (C : CatWithPB) (N : C.Obj) where
  Idx : Type
  dom : Idx → C.Obj
  mor : ∀ i, C.Hom (dom i) N

/-- The singleton identity covering family on `N`. -/
def idCoverFamily (C : CatWithPB) (N : C.Obj) : CoverFamily C N where
  Idx := Unit
  dom _ := N
  mor _ := C.id N

/-- Pullback of a covering family along a morphism `f : M → N`. -/
def pullbackCoverFamily {C : CatWithPB} {M N : C.Obj}
    (f : C.Hom M N) (𝒰 : CoverFamily C N) : CoverFamily C M where
  Idx := 𝒰.Idx
  dom i := C.pbObj f (𝒰.mor i)
  mor i := C.pbFst f (𝒰.mor i)

/-- Composition of a covering family with covering families on each member. -/
def compCoverFamily {C : CatWithPB} {N : C.Obj}
    (𝒰 : CoverFamily C N) (𝒱 : ∀ i : 𝒰.Idx, CoverFamily C (𝒰.dom i)) :
    CoverFamily C N where
  Idx := Sigma (fun i => (𝒱 i).Idx)
  dom p := (𝒱 p.1).dom p.2
  mor p := C.comp (𝒰.mor p.1) ((𝒱 p.1).mor p.2)

/-- A Grothendieck site (category with pullbacks, terminal object, and pretopology). -/
structure Site extends CatWithPB where
  IsCover : ∀ {N : Obj}, CoverFamily toCatWithPB N → Prop
  isCover_id : ∀ N, IsCover (idCoverFamily toCatWithPB N)
  isCover_pullback : ∀ {M N} (f : Hom M N) (𝒰 : CoverFamily toCatWithPB N),
    IsCover 𝒰 → IsCover (pullbackCoverFamily f 𝒰)
  isCover_comp : ∀ {N} (𝒰 : CoverFamily toCatWithPB N)
    (𝒱 : ∀ i, CoverFamily toCatWithPB (𝒰.dom i)),
    IsCover 𝒰 → (∀ i, IsCover (𝒱 i)) → IsCover (compCoverFamily 𝒰 𝒱)

/-! ## 2. Presheaves, Sheaves, Group Objects, and Actions -/

/-- A presheaf of sets on a site `C`. -/
structure Presheaf (C : Site) where
  sec : C.Obj → Type
  res : ∀ {U V}, C.Hom V U → sec U → sec V
  res_id : ∀ {U} (x : sec U), res (C.id U) x = x
  res_comp : ∀ {U V W} (f : C.Hom W V) (g : C.Hom V U) (x : sec U),
    res (C.comp g f) x = res f (res g x)

/-- Sheaf gluing condition for a presheaf with respect to all covering families. -/
def IsSheaf {C : Site} (F : Presheaf C) : Prop :=
  ∀ {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N), C.IsCover 𝒰 →
    ∀ (s : ∀ i : 𝒰.Idx, F.sec (𝒰.dom i)),
      (∀ i j, F.res (C.pbFst (𝒰.mor i) (𝒰.mor j)) (s i) =
              F.res (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (s j)) →
      ∃ x : F.sec N, (∀ i, F.res (𝒰.mor i) x = s i) ∧
        (∀ y : F.sec N, (∀ i, F.res (𝒰.mor i) y = s i) → y = x)

/-- A sheaf of sets on a site `C`. -/
structure Sheaf (C : Site) extends Presheaf C where
  isSheaf : IsSheaf toPresheaf

/-- The Yoneda representable presheaf `y(M)(N) = Hom(N, M)`. -/
def yoneda (C : Site) (M : C.Obj) : Presheaf C where
  sec N := C.Hom N M
  res f h := C.comp h f
  res_id h := C.comp_id h
  res_comp f g h := (C.comp_assoc h g f).symm

/-- A site is subcanonical if every representable presheaf is a sheaf. -/
def IsSubcanonical (C : Site) : Prop :=
  ∀ M : C.Obj, IsSheaf (yoneda C M)

/-- The terminal sheaf `1` on a site `C`. -/
def termSheaf (C : Site) : Sheaf C where
  sec _ := Unit
  res _ _ := ()
  res_id _ := rfl
  res_comp _ _ _ := rfl
  isSheaf _ _ _ _ := ⟨(), fun _ => rfl, fun _ _ => rfl⟩

/-- A morphism of presheaves. -/
structure PresheafHom {C : Site} (F G : Presheaf C) where
  app : ∀ {U}, F.sec U → G.sec U
  natural : ∀ {U V} (f : C.Hom V U) (x : F.sec U),
    app (F.res f x) = G.res f (app x)

/-- A presheaf of groups on `C`. -/
structure GroupPresheaf (C : Site) extends Presheaf C where
  one : ∀ U, sec U
  mul : ∀ {U}, sec U → sec U → sec U
  inv : ∀ {U}, sec U → sec U
  mul_assoc : ∀ {U} (a b c : sec U), mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ {U} (a : sec U), mul (one U) a = a
  mul_one : ∀ {U} (a : sec U), mul a (one U) = a
  inv_mul : ∀ {U} (a : sec U), mul (inv a) a = one U
  mul_inv : ∀ {U} (a : sec U), mul a (inv a) = one U
  res_one : ∀ {U V} (f : C.Hom V U), res f (one U) = one V
  res_mul : ∀ {U V} (f : C.Hom V U) (a b : sec U),
    res f (mul a b) = mul (res f a) (res f b)
  res_inv : ∀ {U V} (f : C.Hom V U) (a : sec U),
    res f (inv a) = inv (res f a)

/-- A sheaf of groups on `C`. -/
structure GroupSheaf (C : Site) extends GroupPresheaf C where
  isSheaf : IsSheaf toPresheaf

/-- A left action of a group presheaf `G` on a presheaf `F`. -/
structure PresheafAction {C : Site} (G : GroupPresheaf C) (F : Presheaf C) where
  act : ∀ {U}, G.sec U → F.sec U → F.sec U
  one_act : ∀ {U} (x : F.sec U), act (G.one U) x = x
  mul_act : ∀ {U} (g h : G.sec U) (x : F.sec U), act (G.mul g h) x = act g (act h x)
  res_act : ∀ {U V} (f : C.Hom V U) (g : G.sec U) (x : F.sec U),
    F.res f (act g x) = act (G.res f g) (F.res f x)

/-- Trivial action of any group presheaf on the terminal sheaf. -/
def termAction {C : Site} (G : GroupPresheaf C) :
    PresheafAction G (termSheaf C).toPresheaf where
  act _ _ := ()
  one_act _ := rfl
  mul_act _ _ _ := rfl
  res_act _ _ _ := rfl

/-- An ordinary abstract group (for discrete group actions). -/
structure AbstractGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- The constant group presheaf associated to an abstract discrete group `G`. -/
def constGroupPresheaf (C : Site) (G : AbstractGroup) : GroupPresheaf C where
  sec _ := G.Carrier
  res _ g := g
  res_id _ := rfl
  res_comp _ _ _ := rfl
  one _ := G.one
  mul := G.mul
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul := G.inv_mul
  mul_inv := G.mul_inv
  res_one _ := rfl
  res_mul _ _ _ := rfl
  res_inv _ _ := rfl

/-- An internal group object in `C` (modeling a Lie group in `Man`). -/
structure InternalGroup (C : Site) where
  obj : C.Obj
  e : C.Hom C.term obj
  m : C.Hom (C.prodObj obj obj) obj
  i : C.Hom obj obj
  mul_assoc : ∀ {N} (a b c : C.Hom N obj),
    C.comp m (C.prodPair (C.comp m (C.prodPair a b)) c) =
    C.comp m (C.prodPair a (C.comp m (C.prodPair b c)))
  one_mul : ∀ {N} (a : C.Hom N obj),
    C.comp m (C.prodPair (C.comp e (C.toTerm N)) a) = a
  mul_one : ∀ {N} (a : C.Hom N obj),
    C.comp m (C.prodPair a (C.comp e (C.toTerm N))) = a
  inv_mul : ∀ {N} (a : C.Hom N obj),
    C.comp m (C.prodPair (C.comp i a) a) = C.comp e (C.toTerm N)
  mul_inv : ∀ {N} (a : C.Hom N obj),
    C.comp m (C.prodPair a (C.comp i a)) = C.comp e (C.toTerm N)

/-- The representable group presheaf `y(G)` of an internal group object `G`. -/
def yonedaGroup {C : Site} (G : InternalGroup C) : GroupPresheaf C where
  toPresheaf := yoneda C G.obj
  one N := C.comp G.e (C.toTerm N)
  mul a b := C.comp G.m (C.prodPair a b)
  inv a := C.comp G.i a
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul := G.inv_mul
  mul_inv := G.mul_inv
  res_one {U V} f := by
    show C.comp (C.comp G.e (C.toTerm U)) f = C.comp G.e (C.toTerm V)
    rw [C.comp_assoc, C.toTerm_uniq (C.comp (C.toTerm U) f) (C.toTerm V)]
  res_mul {U V} f a b := by
    dsimp only [yoneda] at a b ⊢
    rw [C.comp_assoc]
    congr 1
    dsimp only [CatWithPB.prodObj, CatWithPB.prodPair]
    apply C.pbLift_uniq
    · rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
  res_inv {U V} f a := by
    dsimp only [yoneda] at a ⊢
    exact C.comp_assoc G.i a f

/-- An internal action of an internal group object `G` on an object `M` of `C`. -/
structure InternalAction {C : Site} (G : InternalGroup C) (M : C.Obj) where
  actMor : C.Hom (C.prodObj G.obj M) M
  one_act : ∀ {N} (x : C.Hom N M),
    C.comp actMor (C.prodPair (C.comp G.e (C.toTerm N)) x) = x
  mul_act : ∀ {N} (g h : C.Hom N G.obj) (x : C.Hom N M),
    C.comp actMor (C.prodPair (C.comp G.m (C.prodPair g h)) x) =
    C.comp actMor (C.prodPair g (C.comp actMor (C.prodPair h x)))

/-- The induced presheaf action of `y(G)` on `y(M)`. -/
def yonedaAction {C : Site} {G : InternalGroup C} {M : C.Obj}
    (α : InternalAction G M) : PresheafAction (yonedaGroup G) (yoneda C M) where
  act g x := C.comp α.actMor (C.prodPair g x)
  one_act := α.one_act
  mul_act := α.mul_act
  res_act {U V} f g x := by
    dsimp only [yoneda, yonedaGroup] at g x ⊢
    rw [C.comp_assoc]
    congr 1
    dsimp only [CatWithPB.prodObj, CatWithPB.prodPair]
    apply C.pbLift_uniq
    · rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
    · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]

/-! ## 3. Groupoids, Simplicial Sets, Nerves, and Kan Complexes -/

/-- A universe-polymorphic groupoid. -/
structure Groupoid.{r} where
  Obj : Type r
  Hom : Obj → Obj → Type r
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id y

/-- A functor between groupoids. -/
structure GrpdFunctor (Γ : Groupoid.{u}) (Δ : Groupoid.{v}) where
  mapObj : Γ.Obj → Δ.Obj
  mapHom : ∀ {x y}, Γ.Hom x y → Δ.Hom (mapObj x) (mapObj y)
  map_id : ∀ x, mapHom (Γ.id x) = Δ.id (mapObj x)
  map_comp : ∀ {x y z} (g : Γ.Hom y z) (f : Γ.Hom x y),
    mapHom (Γ.comp g f) = Δ.comp (mapHom g) (mapHom f)

/-- A functor of groupoids is an equivalence if it is fully faithful and essentially surjective. -/
def IsGrpdEquiv {Γ : Groupoid.{u}} {Δ : Groupoid.{v}} (F : GrpdFunctor Γ Δ) : Prop :=
  (∀ x y (g : Δ.Hom (F.mapObj x) (F.mapObj y)),
    ∃ f : Γ.Hom x y, F.mapHom f = g ∧ ∀ f' : Γ.Hom x y, F.mapHom f' = g → f' = f) ∧
  (∀ y : Δ.Obj, ∃ x : Γ.Obj, Nonempty (Δ.Hom (F.mapObj x) y))

/-- A simplicial set with face and degeneracy maps satisfying the simplicial identities. -/
structure SSet.{r} where
  obj : Nat → Type r
  face : ∀ {n}, Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ {n}, Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ {n} (i : Fin (n + 2)) (j : Fin (n + 3)) (x : obj (n + 2))
    (h : i.val < j.val),
    face i (face j x) = face ⟨j.val - 1, by omega⟩ (face ⟨i.val, by omega⟩ x)
  degen_degen : ∀ {n} (i : Fin (n + 1)) (j : Fin (n + 1)) (x : obj n)
    (_h : i.val ≤ j.val),
    degen ⟨i.val, by omega⟩ (degen j x) =
    degen ⟨j.val + 1, by omega⟩ (degen i x)
  face_degen_lt : ∀ {n} (i : Fin (n + 3)) (j : Fin (n + 2)) (x : obj (n + 1))
    (h : i.val < j.val),
    face i (degen j x) = degen ⟨j.val - 1, by omega⟩ (face ⟨i.val, by omega⟩ x)
  face_degen_eq : ∀ {n} (i : Fin (n + 1)) (x : obj n),
    face ⟨i.val, by omega⟩ (degen i x) = x
  face_degen_succ : ∀ {n} (i : Fin (n + 1)) (x : obj n),
    face ⟨i.val + 1, by omega⟩ (degen i x) = x
  face_degen_gt : ∀ {n} (i : Fin (n + 3)) (j : Fin (n + 2)) (x : obj (n + 1))
    (h : j.val + 1 < i.val),
    face i (degen j x) = degen ⟨j.val, by omega⟩ (face ⟨i.val - 1, by omega⟩ x)

/-- An `(n+1, k)`-horn in a simplicial set `K`. -/
structure Horn (K : SSet.{u}) (n : Nat) (k : Fin (n + 2)) where
  faces : (j : Fin (n + 2)) → j ≠ k → K.obj n
  compat : ∀ (i j : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k) (hlt : i.val < j.val),
    match n with
    | 0 => True
    | m + 1 =>
      K.face ⟨i.val, by omega⟩ (faces j hj) =
      K.face ⟨j.val - 1, by omega⟩ (faces i hi)

/-- A simplicial set is a Kan complex if every horn admits a filler. -/
def IsKanComplex (K : SSet.{u}) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 2)) (h : Horn K n k),
    ∃ x : K.obj (n + 1), ∀ (j : Fin (n + 2)) (hj : j ≠ k), K.face j x = h.faces j hj

/-- An isomorphism of simplicial sets. -/
structure SSetIso (K : SSet.{u}) (L : SSet.{v}) where
  toFun : ∀ n, K.obj n → L.obj n
  invFun : ∀ n, L.obj n → K.obj n
  left_inv : ∀ n x, invFun n (toFun n x) = x
  right_inv : ∀ n y, toFun n (invFun n y) = y
  map_face : ∀ {n} (i : Fin (n + 2)) (x : K.obj (n + 1)),
    toFun n (K.face i x) = L.face i (toFun (n + 1) x)
  map_degen : ∀ {n} (i : Fin (n + 1)) (x : K.obj n),
    toFun (n + 1) (K.degen i x) = L.degen i (toFun n x)

/-- An `n`-simplex of the nerve of a groupoid `Γ`: a composable chain of `n` morphisms. -/
structure NerveSimplex (Γ : Groupoid.{u}) (n : Nat) where
  verts : Fin (n + 1) → Γ.Obj
  edges : ∀ i : Fin n, Γ.Hom (verts ⟨i.val, by omega⟩) (verts ⟨i.val + 1, by omega⟩)

/-- Face map of the nerve of a groupoid `Γ`. -/
def nerveFace {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 2))
    (σ : NerveSimplex Γ (n + 1)) : NerveSimplex Γ n where
  verts j := if j.val < k.val then σ.verts ⟨j.val, by omega⟩
             else σ.verts ⟨j.val + 1, by omega⟩
  edges j := by
    by_cases h1 : j.val < k.val
    · by_cases h2 : j.val + 1 < k.val
      · simp only [h1, h2, ↓reduceIte]
        exact σ.edges ⟨j.val, by omega⟩
      · simp only [h1, h2, ↓reduceIte]
        exact Γ.comp (σ.edges ⟨j.val + 1, by omega⟩) (σ.edges ⟨j.val, by omega⟩)
    · have h2 : ¬(j.val + 1 < k.val) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact σ.edges ⟨j.val + 1, by omega⟩

/-- Degeneracy map of the nerve of a groupoid `Γ`. -/
def nerveDegen {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 1))
    (σ : NerveSimplex Γ n) : NerveSimplex Γ (n + 1) where
  verts j := if h : j.val ≤ k.val then σ.verts ⟨j.val, by omega⟩
             else σ.verts ⟨j.val - 1, by omega⟩
  edges j := by
    by_cases h1 : j.val ≤ k.val
    · by_cases h2 : j.val + 1 ≤ k.val
      · simp only [h1, h2, ↓reduceDIte]
        exact σ.edges ⟨j.val, by omega⟩
      · simp only [h1, h2, ↓reduceDIte]
        have hf : (⟨j.val, by omega⟩ : Fin (n + 1)) = ⟨j.val + 1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        exact hf ▸ Γ.id (σ.verts ⟨j.val, by omega⟩)
    · have h2 : ¬(j.val + 1 ≤ k.val) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hf : (⟨(j.val - 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨j.val + 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact hf ▸ σ.edges ⟨j.val - 1, by omega⟩

/-- An explicit bijection between two types. -/
structure Bijection (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- The action groupoid `F(U) // G(U)` for a presheaf action at an object `U`. -/
def actionGroupoid {C : Site} (G : GroupPresheaf C) (F : Presheaf C)
    (A : PresheafAction G F) (U : C.Obj) : Groupoid.{0} where
  Obj := F.sec U
  Hom x y := { g : G.sec U // A.act g x = y }
  id x := ⟨G.one U, A.one_act x⟩
  comp g₁ g₂ := ⟨G.mul g₁.1 g₂.1, by rw [A.mul_act, g₂.2, g₁.2]⟩
  inv g := by cases g with | mk a ha => exact ⟨G.inv a, by rw [← ha, ← A.mul_act, G.inv_mul, A.one_act]⟩
  id_comp g := Subtype.ext (G.one_mul g.1)
  comp_id g := Subtype.ext (G.mul_one g.1)
  comp_assoc h g f := Subtype.ext (G.mul_assoc h.1 g.1 f.1)
  inv_comp g := Subtype.ext (G.inv_mul g.1)
  comp_inv g := Subtype.ext (G.mul_inv g.1)

/-! ## 4. Presheaves of Groupoids, Čech Descent, and Stacks -/

/-- A pseudofunctor (presheaf of groupoids) `C^op → Grpd`. -/
structure PshGrpd.{r} (C : Site) where
  grpd : C.Obj → Groupoid.{r}
  resObj : ∀ {U V}, C.Hom V U → (grpd U).Obj → (grpd V).Obj
  resHom : ∀ {U V} (f : C.Hom V U) {x y},
    (grpd U).Hom x y → (grpd V).Hom (resObj f x) (resObj f y)
  resHom_id : ∀ {U V} (f : C.Hom V U) (x : (grpd U).Obj),
    resHom f ((grpd U).id x) = (grpd V).id (resObj f x)
  resHom_comp : ∀ {U V} (f : C.Hom V U) {x y z}
    (φ : (grpd U).Hom y z) (ψ : (grpd U).Hom x y),
    resHom f ((grpd U).comp φ ψ) = (grpd V).comp (resHom f φ) (resHom f ψ)
  resId : ∀ {U} (x : (grpd U).Obj), (grpd U).Hom (resObj (C.id U) x) x
  resId_nat : ∀ {U} {x y} (φ : (grpd U).Hom x y),
    (grpd U).comp φ (resId x) = (grpd U).comp (resId y) (resHom (C.id U) φ)
  resComp : ∀ {U V W} (f : C.Hom W V) (g : C.Hom V U) (x : (grpd U).Obj),
    (grpd W).Hom (resObj (C.comp g f) x) (resObj f (resObj g x))
  resComp_nat : ∀ {U V W} (f : C.Hom W V) (g : C.Hom V U) {x y} (φ : (grpd U).Hom x y),
    (grpd W).comp (resHom f (resHom g φ)) (resComp f g x) =
    (grpd W).comp (resComp f g y) (resHom (C.comp g f) φ)
  resComp_assoc : ∀ {T U V W} (h : C.Hom T W) (f : C.Hom W V) (g : C.Hom V U)
    (x : (grpd U).Obj),
    (grpd T).comp (resHom h (resComp f g x)) (resComp h (C.comp g f) x) =
    (grpd T).comp (resComp h f (resObj g x))
      ((grpd T).comp (resComp (C.comp f h) g x)
        (cast (by rw [C.comp_assoc]) ((grpd T).id (resObj (C.comp (C.comp g f) h) x))))

/-- Pull a morphism between restricted objects along `f`, conjugating by `resComp`. -/
def PshGrpd.pullHom {C : Site} (H : PshGrpd.{u} C) {U₁ U₂ V W : C.Obj}
    (f : C.Hom W V) (g₁ : C.Hom V U₁) (g₂ : C.Hom V U₂)
    {x₁ : (H.grpd U₁).Obj} {x₂ : (H.grpd U₂).Obj}
    (φ : (H.grpd V).Hom (H.resObj g₂ x₂) (H.resObj g₁ x₁)) :
    (H.grpd W).Hom (H.resObj (C.comp g₂ f) x₂) (H.resObj (C.comp g₁ f) x₁) :=
  (H.grpd W).comp ((H.grpd W).inv (H.resComp f g₁ x₁))
    ((H.grpd W).comp (H.resHom f φ) (H.resComp f g₂ x₂))

/-- Transport along equality of morphisms in `C`. -/
def PshGrpd.eqRes {C : Site} (H : PshGrpd.{u} C) {U V : C.Obj}
    {f g : C.Hom V U} (h : f = g) (x : (H.grpd U).Obj) :
    (H.grpd V).Hom (H.resObj f x) (H.resObj g x) :=
  h ▸ (H.grpd V).id (H.resObj f x)

/-- Triple overlap `U_i ×_N U_j ×_N U_k` for a covering family `𝒰`. -/
abbrev tripleOverlap {C : Site} {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N)
    (i j k : 𝒰.Idx) : C.Obj :=
  C.pbObj (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))

/-- Projection `q12 : U_{ijk} → U_{ij}`. -/
abbrev tripleQ12 {C : Site} {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N)
    (i j k : 𝒰.Idx) : C.Hom (tripleOverlap 𝒰 i j k) (C.pbObj (𝒰.mor i) (𝒰.mor j)) :=
  C.pbFst (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))

/-- Projection `q23 : U_{ijk} → U_{jk}`. -/
abbrev tripleQ23 {C : Site} {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N)
    (i j k : 𝒰.Idx) : C.Hom (tripleOverlap 𝒰 i j k) (C.pbObj (𝒰.mor j) (𝒰.mor k)) :=
  C.pbSnd (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))

/-- Projection `q13 : U_{ijk} → U_{ik}`. -/
abbrev tripleQ13 {C : Site} {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N)
    (i j k : 𝒰.Idx) : C.Hom (tripleOverlap 𝒰 i j k) (C.pbObj (𝒰.mor i) (𝒰.mor k)) :=
  C.pbLift
    (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k))
    (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k))
    (by
      rw [← C.comp_assoc, C.pb_comm, C.comp_assoc, C.pb_comm,
          ← C.comp_assoc, C.pb_comm, C.comp_assoc])

/-- Čech descent data for a presheaf of groupoids `H` along a covering family `𝒰`. -/
structure DescentDatum {C : Site} (H : PshGrpd.{u} C) {N : C.Obj}
    (𝒰 : CoverFamily C.toCatWithPB N) where
  obj : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Obj
  trans : ∀ i j : 𝒰.Idx,
    (H.grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).Hom
      (H.resObj (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (obj j))
      (H.resObj (C.pbFst (𝒰.mor i) (𝒰.mor j)) (obj i))
  cocycle : ∀ i j k : 𝒰.Idx,
    (H.grpd (tripleOverlap 𝒰 i j k)).comp
      (H.pullHom (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j))
        (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (trans i j))
      ((H.grpd (tripleOverlap 𝒰 i j k)).comp
        (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm
          (obj j))
        (H.pullHom (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k))
          (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (trans j k))) =
    (H.grpd (tripleOverlap 𝒰 i j k)).comp
      (H.eqRes (C.pbLift_fst _ _ _) (obj i))
      ((H.grpd (tripleOverlap 𝒰 i j k)).comp
        (H.pullHom (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k))
          (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (trans i k))
        (H.eqRes (C.pbLift_snd _ _ _).symm (obj k)))

/-- A morphism of Čech descent data. -/
structure DescentHom {C : Site} {H : PshGrpd.{u} C} {N : C.Obj}
    {𝒰 : CoverFamily C.toCatWithPB N} (d₁ d₂ : DescentDatum H 𝒰) where
  comp : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Hom (d₁.obj i) (d₂.obj i)
  compat : ∀ i j : 𝒰.Idx,
    (H.grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).comp
      (d₂.trans i j) (H.resHom (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (comp j)) =
    (H.grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).comp
      (H.resHom (C.pbFst (𝒰.mor i) (𝒰.mor j)) (comp i)) (d₁.trans i j)

/-- The groupoid of Čech descent data `Desc(H, 𝒰)`. -/
def descentGroupoid {C : Site} (H : PshGrpd.{u} C) {N : C.Obj}
    (𝒰 : CoverFamily C.toCatWithPB N) : Groupoid.{u} where
  Obj := DescentDatum H 𝒰
  Hom d₁ d₂ := DescentHom d₁ d₂
  id d := ⟨fun i => (H.grpd _).id (d.obj i), fun i j => by
    rw [H.resHom_id, H.resHom_id, (H.grpd _).comp_id, (H.grpd _).id_comp]⟩
  comp f g := ⟨fun i => (H.grpd _).comp (f.comp i) (g.comp i), fun i j => by
    rw [H.resHom_comp, H.resHom_comp, ← (H.grpd _).comp_assoc, f.compat,
        (H.grpd _).comp_assoc, g.compat, ← (H.grpd _).comp_assoc]⟩
  inv {d₁ d₂} f := ⟨fun i => (H.grpd _).inv (f.comp i), fun i j => by
    have hinv : ∀ {U V} (m : C.Hom V U) {x y} (φ : (H.grpd U).Hom x y),
        H.resHom m ((H.grpd U).inv φ) = (H.grpd V).inv (H.resHom m φ) := by
      intro U V m x y φ
      have h1 : (H.grpd V).comp (H.resHom m ((H.grpd U).inv φ)) (H.resHom m φ) =
          (H.grpd V).id (H.resObj m x) := by
        rw [← H.resHom_comp, (H.grpd U).inv_comp, H.resHom_id]
      calc H.resHom m ((H.grpd U).inv φ)
          = (H.grpd V).comp (H.resHom m ((H.grpd U).inv φ))
              ((H.grpd V).comp (H.resHom m φ) ((H.grpd V).inv (H.resHom m φ))) := by
            rw [(H.grpd V).comp_inv, (H.grpd V).comp_id]
        _ = (H.grpd V).comp ((H.grpd V).comp (H.resHom m ((H.grpd U).inv φ)) (H.resHom m φ))
              ((H.grpd V).inv (H.resHom m φ)) := by rw [← (H.grpd V).comp_assoc]
        _ = (H.grpd V).inv (H.resHom m φ) := by rw [h1, (H.grpd V).id_comp]
    rw [hinv, hinv]
    let Γ := H.grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))
    let a := H.resHom (C.pbFst (𝒰.mor i) (𝒰.mor j)) (f.comp i)
    let b := H.resHom (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (f.comp j)
    have hc : Γ.comp (d₂.trans i j) b = Γ.comp a (d₁.trans i j) := f.compat i j
    calc Γ.comp (d₁.trans i j) (Γ.inv b)
        = Γ.comp (Γ.comp (Γ.inv a) a) (Γ.comp (d₁.trans i j) (Γ.inv b)) := by
          rw [Γ.inv_comp, Γ.id_comp]
      _ = Γ.comp (Γ.inv a) (Γ.comp (Γ.comp a (d₁.trans i j)) (Γ.inv b)) := by
          rw [Γ.comp_assoc, Γ.comp_assoc]
      _ = Γ.comp (Γ.inv a) (Γ.comp (Γ.comp (d₂.trans i j) b) (Γ.inv b)) := by
          rw [← hc]
      _ = Γ.comp (Γ.inv a) (d₂.trans i j) := by
          rw [Γ.comp_assoc, Γ.comp_inv, Γ.comp_id]⟩
  id_comp f := by cases f; congr; funext i; exact (H.grpd _).id_comp _
  comp_id f := by cases f; congr; funext i; exact (H.grpd _).comp_id _
  comp_assoc h g f := by cases h; cases g; cases f; congr; funext i; exact (H.grpd _).comp_assoc _ _ _
  inv_comp f := by cases f; congr; funext i; exact (H.grpd _).inv_comp _
  comp_inv f := by cases f; congr; funext i; exact (H.grpd _).comp_inv _

/-- Object part of the canonical restriction functor `H(N) → Desc(H, 𝒰)`. -/
def descentRestrictionObj {C : Site} (H : PshGrpd.{u} C) {N : C.Obj}
    (𝒰 : CoverFamily C.toCatWithPB N) (x : (H.grpd N).Obj) : DescentDatum H 𝒰 where
  obj := fun i => H.resObj (𝒰.mor i) x
  trans := fun i j =>
    (H.grpd _).comp (H.resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) x)
      ((H.grpd _).comp (H.eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm x)
        ((H.grpd _).inv (H.resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) x)))
  cocycle := fun i j k => by
        let Γ := H.grpd (tripleOverlap 𝒰 i j k)
        have hpull : ∀ {i' j' : 𝒰.Idx} {V : C.Obj} (q : C.Hom (tripleOverlap 𝒰 i j k) V)
            (a : C.Hom V (𝒰.dom i')) (b : C.Hom V (𝒰.dom j'))
            (eq : C.comp (𝒰.mor i') a = C.comp (𝒰.mor j') b),
            H.pullHom q a b
              ((H.grpd V).comp (H.resComp a (𝒰.mor i') x)
                ((H.grpd V).comp (H.eqRes eq.symm x)
                  ((H.grpd V).inv (H.resComp b (𝒰.mor j') x)))) =
            Γ.comp (H.resComp (C.comp a q) (𝒰.mor i') x)
              (Γ.comp (H.eqRes (show C.comp (𝒰.mor j') (C.comp b q) = C.comp (𝒰.mor i') (C.comp a q)
                  by rw [← C.comp_assoc, ← eq, C.comp_assoc]) x)
                (Γ.inv (H.resComp (C.comp b q) (𝒰.mor j') x))) := by
          intro i' j' V q a b eq
          unfold PshGrpd.pullHom
          rw [H.resHom_comp, H.resHom_comp]
          have heq_hom_gen : ∀ {f₁ f₂ : C.Hom V N} (e : f₁ = f₂),
              H.resHom q (H.eqRes e x) =
              Γ.comp (H.resComp q f₂ x)
                (Γ.comp (H.eqRes (congrArg (fun f => C.comp f q) e) x)
                  (Γ.inv (H.resComp q f₁ x))) := by
            intro f₁ f₂ e; cases e
            dsimp only [PshGrpd.eqRes]
            rw [H.resHom_id, Γ.id_comp, Γ.comp_inv]
          have hinv_hom : H.resHom q ((H.grpd V).inv (H.resComp b (𝒰.mor j') x)) =
              Γ.inv (H.resHom q (H.resComp b (𝒰.mor j') x)) := by
            have h1 : Γ.comp (H.resHom q ((H.grpd V).inv (H.resComp b (𝒰.mor j') x)))
                (H.resHom q (H.resComp b (𝒰.mor j') x)) = Γ.id _ := by
              rw [← H.resHom_comp, (H.grpd V).inv_comp, H.resHom_id]
            calc H.resHom q ((H.grpd V).inv (H.resComp b (𝒰.mor j') x))
                = Γ.comp (H.resHom q ((H.grpd V).inv (H.resComp b (𝒰.mor j') x)))
                    (Γ.comp (H.resHom q (H.resComp b (𝒰.mor j') x))
                      (Γ.inv (H.resHom q (H.resComp b (𝒰.mor j') x)))) := by
                  rw [Γ.comp_inv, Γ.comp_id]
              _ = Γ.inv (H.resHom q (H.resComp b (𝒰.mor j') x)) := by
                  rw [← Γ.comp_assoc, h1, Γ.id_comp]
          have hcast_gen : ∀ {f₁ f₂ : C.Hom (tripleOverlap 𝒰 i j k) N} (e : f₁ = f₂),
              cast (by rw [e]) (Γ.id (H.resObj f₁ x)) = H.eqRes e x := by
            intro f₁ f₂ e; cases e; rfl
          have heq_inv_gen : ∀ {f₁ f₂ : C.Hom (tripleOverlap 𝒰 i j k) N} (e : f₁ = f₂),
              Γ.comp (H.eqRes e.symm x) (H.eqRes e x) = Γ.id _ := by
            intro f₁ f₂ e; cases e; exact Γ.id_comp _
          have hassoc : ∀ {A B} (p : C.Hom (tripleOverlap 𝒰 i j k) A)
              (r : C.Hom A B) (s : C.Hom B N),
              Γ.comp (Γ.inv (H.resComp p r (H.resObj s x)))
                (Γ.comp (H.resHom p (H.resComp r s x)) (H.resComp p (C.comp s r) x)) =
              Γ.comp (H.resComp (C.comp r p) s x)
                (H.eqRes (C.comp_assoc s r p) x) := by
            intro A B p r s
            have ha := H.resComp_assoc p r s x
            rw [hcast_gen (C.comp_assoc s r p)] at ha
            rw [ha, ← Γ.comp_assoc, Γ.inv_comp, Γ.id_comp]
          have hassoc_inv : ∀ {A B} (p : C.Hom (tripleOverlap 𝒰 i j k) A)
              (r : C.Hom A B) (s : C.Hom B N),
              Γ.comp (Γ.inv (H.resComp p (C.comp s r) x))
                (Γ.comp (Γ.inv (H.resHom p (H.resComp r s x))) (H.resComp p r (H.resObj s x))) =
              Γ.comp (H.eqRes (C.comp_assoc s r p).symm x)
                (Γ.inv (H.resComp (C.comp r p) s x)) := by
            intro A B p r s
            have h1 := hassoc p r s
            have h2 : Γ.comp (Γ.comp (Γ.inv (H.resComp p r (H.resObj s x)))
                (Γ.comp (H.resHom p (H.resComp r s x)) (H.resComp p (C.comp s r) x)))
                (Γ.comp (Γ.inv (H.resComp p (C.comp s r) x))
                  (Γ.comp (Γ.inv (H.resHom p (H.resComp r s x))) (H.resComp p r (H.resObj s x)))) =
                Γ.id _ := by
              rw [Γ.comp_assoc, Γ.comp_assoc, ← Γ.comp_assoc (H.resComp p (C.comp s r) x),
                  Γ.comp_inv, Γ.id_comp, ← Γ.comp_assoc (H.resHom p (H.resComp r s x)),
                  Γ.comp_inv, Γ.id_comp, Γ.inv_comp]
            rw [h1] at h2
            let X := Γ.comp (Γ.inv (H.resComp p (C.comp s r) x))
              (Γ.comp (Γ.inv (H.resHom p (H.resComp r s x))) (H.resComp p r (H.resObj s x)))
            have h2' : Γ.comp (Γ.comp (H.resComp (C.comp r p) s x) (H.eqRes (C.comp_assoc s r p) x)) X =
                Γ.id _ := h2
            calc X
                = Γ.comp (H.eqRes (C.comp_assoc s r p).symm x)
                    (Γ.comp (H.eqRes (C.comp_assoc s r p) x) X) := by
                  rw [← Γ.comp_assoc, heq_inv_gen, Γ.id_comp]
              _ = Γ.comp (H.eqRes (C.comp_assoc s r p).symm x)
                    (Γ.comp (Γ.inv (H.resComp (C.comp r p) s x))
                      (Γ.comp (H.resComp (C.comp r p) s x)
                        (Γ.comp (H.eqRes (C.comp_assoc s r p) x) X))) := by
                  rw [← Γ.comp_assoc (Γ.inv (H.resComp (C.comp r p) s x)), Γ.inv_comp, Γ.id_comp]
              _ = Γ.comp (H.eqRes (C.comp_assoc s r p).symm x)
                    (Γ.comp (Γ.inv (H.resComp (C.comp r p) s x))
                      (Γ.comp (Γ.comp (H.resComp (C.comp r p) s x)
                        (H.eqRes (C.comp_assoc s r p) x)) X)) := by
                  rw [Γ.comp_assoc (H.resComp (C.comp r p) s x)]
              _ = Γ.comp (H.eqRes (C.comp_assoc s r p).symm x)
                    (Γ.inv (H.resComp (C.comp r p) s x)) := by
                  rw [h2', Γ.comp_id]
          rw [heq_hom_gen eq.symm, hinv_hom]
          have hL := hassoc q a (𝒰.mor i')
          have hR := hassoc_inv q b (𝒰.mor j')
          have htr : ∀ {f₁ f₂ f₃ f₄ : C.Hom (tripleOverlap 𝒰 i j k) N}
              (e1 : f₂ = f₁) (e2 : f₃ = f₂) (e3 : f₄ = f₃),
              Γ.comp (H.eqRes e1 x) (Γ.comp (H.eqRes e2 x) (H.eqRes e3 x)) =
              H.eqRes (e3.trans (e2.trans e1)) x := by
            intro f₁ f₂ f₃ f₄ e1 e2 e3; cases e1; cases e2; cases e3
            dsimp only [PshGrpd.eqRes]; rw [Γ.id_comp, Γ.id_comp]
          calc Γ.comp (Γ.inv (H.resComp q a (H.resObj (𝒰.mor i') x)))
                (Γ.comp (Γ.comp (H.resHom q (H.resComp a (𝒰.mor i') x))
                  (Γ.comp (Γ.comp (H.resComp q (C.comp (𝒰.mor i') a) x)
                    (Γ.comp (H.eqRes (congrArg (fun f => C.comp f q) eq.symm) x)
                      (Γ.inv (H.resComp q (C.comp (𝒰.mor j') b) x))))
                    (Γ.inv (H.resHom q (H.resComp b (𝒰.mor j') x)))))
                  (H.resComp q b (H.resObj (𝒰.mor j') x)))
              = Γ.comp (Γ.comp (Γ.inv (H.resComp q a (H.resObj (𝒰.mor i') x)))
                  (Γ.comp (H.resHom q (H.resComp a (𝒰.mor i') x))
                    (H.resComp q (C.comp (𝒰.mor i') a) x)))
                  (Γ.comp (H.eqRes (congrArg (fun f => C.comp f q) eq.symm) x)
                    (Γ.comp (Γ.inv (H.resComp q (C.comp (𝒰.mor j') b) x))
                      (Γ.comp (Γ.inv (H.resHom q (H.resComp b (𝒰.mor j') x)))
                        (H.resComp q b (H.resObj (𝒰.mor j') x))))) := by
                simp only [Γ.comp_assoc]
            _ = Γ.comp (Γ.comp (H.resComp (C.comp a q) (𝒰.mor i') x)
                  (H.eqRes (C.comp_assoc (𝒰.mor i') a q) x))
                  (Γ.comp (H.eqRes (congrArg (fun f => C.comp f q) eq.symm) x)
                    (Γ.comp (H.eqRes (C.comp_assoc (𝒰.mor j') b q).symm x)
                      (Γ.inv (H.resComp (C.comp b q) (𝒰.mor j') x)))) := by
                rw [hL, hR]
            _ = Γ.comp (H.resComp (C.comp a q) (𝒰.mor i') x)
                  (Γ.comp (Γ.comp (H.eqRes (C.comp_assoc (𝒰.mor i') a q) x)
                    (Γ.comp (H.eqRes (congrArg (fun f => C.comp f q) eq.symm) x)
                      (H.eqRes (C.comp_assoc (𝒰.mor j') b q).symm x)))
                    (Γ.inv (H.resComp (C.comp b q) (𝒰.mor j') x))) := by
                simp only [Γ.comp_assoc]
            _ = Γ.comp (H.resComp (C.comp a q) (𝒰.mor i') x)
                  (Γ.comp (H.eqRes (show C.comp (𝒰.mor j') (C.comp b q) = C.comp (𝒰.mor i') (C.comp a q)
                      by rw [← C.comp_assoc, ← eq, C.comp_assoc]) x)
                    (Γ.inv (H.resComp (C.comp b q) (𝒰.mor j') x))) := by
                rw [htr]
        have h12 := hpull (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j))
          (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pb_comm _ _)
        have h23 := hpull (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k))
          (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (C.pb_comm _ _)
        have h13 := hpull (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k))
          (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (C.pb_comm _ _)
        rw [h12, h23, h13]
        have hrc_eq : ∀ {U} {f g : C.Hom (tripleOverlap 𝒰 i j k) U} (h : f = g)
            (u : C.Hom U N),
            Γ.comp (H.eqRes h (H.resObj u x)) (H.resComp f u x) =
            Γ.comp (H.resComp g u x) (H.eqRes (congrArg (C.comp u) h) x) := by
          intro U f g h u; cases h; dsimp only [PshGrpd.eqRes]; rw [Γ.id_comp, Γ.comp_id]
        have hrc_inv_eq : ∀ {U} {f g : C.Hom (tripleOverlap 𝒰 i j k) U} (h : f = g)
            (u : C.Hom U N),
            Γ.comp (Γ.inv (H.resComp g u x)) (H.eqRes h (H.resObj u x)) =
            Γ.comp (H.eqRes (congrArg (C.comp u) h) x) (Γ.inv (H.resComp f u x)) := by
          intro U f g h u; cases h; dsimp only [PshGrpd.eqRes]; rw [Γ.id_comp, Γ.comp_id]
        have hmid : Γ.comp (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (𝒰.mor j) x))
            (Γ.comp (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm
              (H.resObj (𝒰.mor j) x))
              (H.resComp (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (𝒰.mor j) x)) =
            H.eqRes (congrArg (C.comp (𝒰.mor j))
              (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm) x := by
          rw [hrc_eq, ← Γ.comp_assoc, Γ.inv_comp, Γ.id_comp]
        have hcomp_eq : ∀ {f₁ f₂ f₃ : C.Hom (tripleOverlap 𝒰 i j k) N}
            (e1 : f₂ = f₁) (e2 : f₃ = f₂),
            Γ.comp (H.eqRes e1 x) (H.eqRes e2 x) = H.eqRes (e2.trans e1) x := by
          intro f₁ f₂ f₃ e1 e2; cases e1; cases e2; dsimp only [PshGrpd.eqRes]; exact Γ.id_comp _
        have he23 : C.comp (𝒰.mor k) (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) =
            C.comp (𝒰.mor j) (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) := by
          rw [← C.comp_assoc, ← C.pb_comm, C.comp_assoc]
        have hLside :
            Γ.comp (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (𝒰.mor j) x))
              (Γ.comp (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm
                (H.resObj (𝒰.mor j) x))
                (Γ.comp (H.resComp (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (𝒰.mor j) x)
                  (Γ.comp (H.eqRes he23 x)
                    (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (𝒰.mor k) x))))) =
            Γ.comp (H.eqRes (congrArg (C.comp (𝒰.mor j))
              (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm) x)
              (Γ.comp (H.eqRes he23 x)
                (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (𝒰.mor k) x))) := by
          rw [← Γ.comp_assoc (H.eqRes _ (H.resObj (𝒰.mor j) x)),
              ← Γ.comp_assoc (Γ.inv (H.resComp _ (𝒰.mor j) x)), hmid]
        have htot : C.comp (𝒰.mor k) (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) =
            C.comp (𝒰.mor i) (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) := by
          rw [he23, ← C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)), ← C.comp_assoc, ← C.pb_comm, C.comp_assoc]
        have hLHS :
            Γ.comp (Γ.comp (H.resComp (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (𝒰.mor i) x)
              (Γ.comp (H.eqRes (show C.comp (𝒰.mor j) (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) =
                  C.comp (𝒰.mor i) (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) by
                  rw [← C.comp_assoc, ← C.pb_comm, C.comp_assoc]) x)
                (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (𝒰.mor j) x))))
              (Γ.comp (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm
                (H.resObj (𝒰.mor j) x))
                (Γ.comp (H.resComp (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (𝒰.mor j) x)
                  (Γ.comp (H.eqRes he23 x)
                    (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (𝒰.mor k) x))))) =
            Γ.comp (H.resComp (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (𝒰.mor i) x)
              (Γ.comp (H.eqRes htot x)
                (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (𝒰.mor k) x))) := by
          rw [Γ.comp_assoc, Γ.comp_assoc, hLside]
          congr 1
          rw [← Γ.comp_assoc, ← Γ.comp_assoc]
          congr 1
          rw [hcomp_eq, hcomp_eq]
        have hRHS :
            Γ.comp (H.eqRes (C.pbLift_fst _ _ _) (H.resObj (𝒰.mor i) x))
              (Γ.comp
                (Γ.comp (H.resComp (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (𝒰.mor i) x)
                  (Γ.comp (H.eqRes (show C.comp (𝒰.mor k) (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) =
                      C.comp (𝒰.mor i) (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) by
                      rw [← C.comp_assoc, ← C.pb_comm, C.comp_assoc]) x)
                    (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (𝒰.mor k) x))))
                (H.eqRes (C.pbLift_snd _ _ _).symm (H.resObj (𝒰.mor k) x))) =
            Γ.comp (H.resComp (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (𝒰.mor i) x)
              (Γ.comp (H.eqRes htot x)
                (Γ.inv (H.resComp (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (𝒰.mor k) x))) := by
          rw [← Γ.comp_assoc, ← Γ.comp_assoc, hrc_eq,
              Γ.comp_assoc, Γ.comp_assoc, Γ.comp_assoc]
          congr 1
          rw [hrc_inv_eq, ← Γ.comp_assoc, ← Γ.comp_assoc]
          congr 1
          rw [hcomp_eq, hcomp_eq]
        exact hLHS.trans hRHS.symm

/-- Canonical restriction functor `H(N) → Desc(H, 𝒰)`. -/
def descentRestriction {C : Site} (H : PshGrpd.{u} C) {N : C.Obj}
    (𝒰 : CoverFamily C.toCatWithPB N) :
    GrpdFunctor (H.grpd N) (descentGroupoid H 𝒰) where
  mapObj := descentRestrictionObj H 𝒰
  mapHom φ :=
    { comp := fun i => H.resHom (𝒰.mor i) φ
      compat := fun i j => by
        let Γ := H.grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))
        have hnat_eq : ∀ {f g : C.Hom (C.pbObj (𝒰.mor i) (𝒰.mor j)) N} (e : f = g),
            Γ.comp (H.eqRes e _) (H.resHom f φ) = Γ.comp (H.resHom g φ) (H.eqRes e _) := by
          intro f g e; cases e; dsimp only [PshGrpd.eqRes]; rw [Γ.id_comp, Γ.comp_id]
        have hinv_nat : Γ.comp (Γ.inv (H.resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) _))
            (H.resHom (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (H.resHom (𝒰.mor j) φ)) =
            Γ.comp (H.resHom (C.comp (𝒰.mor j) (C.pbSnd (𝒰.mor i) (𝒰.mor j))) φ)
              (Γ.inv (H.resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) _)) := by
          have hn := H.resComp_nat (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) φ
          calc Γ.comp (Γ.inv (H.resComp _ _ _)) (H.resHom _ (H.resHom _ φ))
              = Γ.comp (Γ.inv (H.resComp _ _ _))
                  (Γ.comp (Γ.comp (H.resHom _ (H.resHom _ φ)) (H.resComp _ _ _))
                    (Γ.inv (H.resComp _ _ _))) := by
                rw [Γ.comp_assoc, Γ.comp_inv, Γ.comp_id]
            _ = Γ.comp (H.resHom _ φ) (Γ.inv (H.resComp _ _ _)) := by
                rw [hn, ← Γ.comp_assoc, ← Γ.comp_assoc, Γ.inv_comp, Γ.id_comp]
        dsimp only [descentRestrictionObj]
        rw [Γ.comp_assoc, Γ.comp_assoc, hinv_nat,
            ← Γ.comp_assoc (H.eqRes _ _), hnat_eq,
            Γ.comp_assoc (H.resHom _ φ), ← Γ.comp_assoc (H.resComp _ _ _),
            ← H.resComp_nat, Γ.comp_assoc] }
  map_id x := by
    congr; funext i; exact H.resHom_id _ x
  map_comp φ ψ := by
    congr; funext i; exact H.resHom_comp _ φ ψ

/-- A presheaf of groupoids `H` is a **stack** if it satisfies Čech descent for every cover. -/
def IsStack {C : Site} (H : PshGrpd.{u} C) : Prop :=
  ∀ {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N), C.IsCover 𝒰 →
    IsGrpdEquiv (descentRestriction H 𝒰)

/-- A 1-morphism (pseudonatural transformation) between presheaves of groupoids. -/
structure PshGrpdHom {C : Site} (H : PshGrpd.{u} C) (K : PshGrpd.{v} C) where
  mapObj : ∀ {U}, (H.grpd U).Obj → (K.grpd U).Obj
  mapHom : ∀ {U} {x y}, (H.grpd U).Hom x y → (K.grpd U).Hom (mapObj x) (mapObj y)
  mapHom_id : ∀ {U} (x : (H.grpd U).Obj), mapHom ((H.grpd U).id x) = (K.grpd U).id (mapObj x)
  mapHom_comp : ∀ {U} {x y z} (φ : (H.grpd U).Hom y z) (ψ : (H.grpd U).Hom x y),
    mapHom ((H.grpd U).comp φ ψ) = (K.grpd U).comp (mapHom φ) (mapHom ψ)
  mapRes : ∀ {U V} (f : C.Hom V U) (x : (H.grpd U).Obj),
    (K.grpd V).Hom (K.resObj f (mapObj x)) (mapObj (H.resObj f x))
  mapRes_nat : ∀ {U V} (f : C.Hom V U) {x y} (φ : (H.grpd U).Hom x y),
    (K.grpd V).comp (mapHom (H.resHom f φ)) (mapRes f x) =
    (K.grpd V).comp (mapRes f y) (K.resHom f (mapHom φ))
  mapRes_comp : ∀ {U V W} (f : C.Hom W V) (g : C.Hom V U) (x : (H.grpd U).Obj),
    (K.grpd W).comp (mapHom (H.resComp f g x)) (mapRes (C.comp g f) x) =
    (K.grpd W).comp (mapRes f (H.resObj g x))
      ((K.grpd W).comp (K.resHom f (mapRes g x)) (K.resComp f g (mapObj x)))

/-- Composition of 1-morphisms of presheaves of groupoids. -/
def PshGrpdHom.comp {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {L : PshGrpd.{w} C}
    (Ψ : PshGrpdHom K L) (Φ : PshGrpdHom H K) : PshGrpdHom H L where
  mapObj x := Ψ.mapObj (Φ.mapObj x)
  mapHom φ := Ψ.mapHom (Φ.mapHom φ)
  mapHom_id x := by rw [Φ.mapHom_id, Ψ.mapHom_id]
  mapHom_comp φ ψ := by rw [Φ.mapHom_comp, Ψ.mapHom_comp]
  mapRes f x := (L.grpd _).comp (Ψ.mapHom (Φ.mapRes f x)) (Ψ.mapRes f (Φ.mapObj x))
  mapRes_nat := fun {_ _} f {_ _} φ => by
    rw [← (L.grpd _).comp_assoc, ← Ψ.mapHom_comp, Φ.mapRes_nat, Ψ.mapHom_comp,
        (L.grpd _).comp_assoc, Ψ.mapRes_nat, ← (L.grpd _).comp_assoc]
  mapRes_comp := fun {_ _ _} f g x => by
    rw [← (L.grpd _).comp_assoc, ← Ψ.mapHom_comp, Φ.mapRes_comp, Ψ.mapHom_comp,
        Ψ.mapHom_comp, (L.grpd _).comp_assoc, (L.grpd _).comp_assoc,
        Ψ.mapRes_comp, L.resHom_comp, (L.grpd _).comp_assoc,
        ← (L.grpd _).comp_assoc (Ψ.mapHom (K.resHom f (Φ.mapRes g x))),
        Ψ.mapRes_nat, (L.grpd _).comp_assoc, (L.grpd _).comp_assoc]

/-- A 2-isomorphism (modification) between two 1-morphisms `Φ, Ψ : H → K`. -/
structure PshGrpdIso {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (Φ Ψ : PshGrpdHom H K) where
  comp : ∀ {U} (x : (H.grpd U).Obj), (K.grpd U).Hom (Φ.mapObj x) (Ψ.mapObj x)
  natural : ∀ {U} {x y} (φ : (H.grpd U).Hom x y),
    (K.grpd U).comp (Ψ.mapHom φ) (comp x) = (K.grpd U).comp (comp y) (Φ.mapHom φ)
  compat_res : ∀ {U V} (f : C.Hom V U) (x : (H.grpd U).Obj),
    (K.grpd V).comp (Ψ.mapRes f x) (K.resHom f (comp x)) =
    (K.grpd V).comp (comp (H.resObj f x)) (Φ.mapRes f x)

/-- Whiskering a 2-isomorphism on the right by a 1-morphism `η : H → K`. -/
def PshGrpdIso.whiskerRight {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {L : PshGrpd.{w} C} {Ψ₁ Ψ₂ : PshGrpdHom K L}
    (β : PshGrpdIso Ψ₁ Ψ₂) (η : PshGrpdHom H K) :
    PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η) where
  comp x := β.comp (η.mapObj x)
  natural φ := β.natural (η.mapHom φ)
  compat_res f x := by
    change (L.grpd _).comp ((L.grpd _).comp (Ψ₂.mapHom (η.mapRes f x)) (Ψ₂.mapRes f (η.mapObj x)))
        (L.resHom f (β.comp (η.mapObj x))) =
      (L.grpd _).comp (β.comp (η.mapObj (H.resObj f x)))
        ((L.grpd _).comp (Ψ₁.mapHom (η.mapRes f x)) (Ψ₁.mapRes f (η.mapObj x)))
    rw [(L.grpd _).comp_assoc, β.compat_res, ← (L.grpd _).comp_assoc,
        β.natural, (L.grpd _).comp_assoc]

/-- The strict presheaf of groupoids `F // G` associated to a presheaf action. -/
def actionPshGrpd {C : Site} (G : GroupPresheaf C) (F : Presheaf C)
    (A : PresheafAction G F) : PshGrpd.{0} C where
  grpd U := actionGroupoid G F A U
  resObj f x := F.res f x
  resHom := fun {_ _} f {x _} g => ⟨G.res f g.1, (A.res_act f g.1 x).symm.trans (congrArg (F.res f) g.2)⟩
  resHom_id := fun {_ _} f _ => Subtype.ext (G.res_one f)
  resHom_comp := fun {_ _} f {_ _ _} φ ψ => Subtype.ext (G.res_mul f φ.1 ψ.1)
  resId := fun {_} x => ⟨G.one _, by dsimp only [actionGroupoid] at x ⊢; rw [A.one_act, F.res_id]⟩
  resId_nat := fun {U _ _} φ => Subtype.ext (by
    change G.mul φ.1 (G.one U) = G.mul (G.one U) (G.res (C.id U) φ.1)
    rw [G.mul_one, G.one_mul, G.res_id])
  resComp := fun {_ _ _} f g x => ⟨G.one _, by dsimp only [actionGroupoid] at x ⊢; rw [A.one_act, F.res_comp]⟩
  resComp_nat := fun {_ _ _} f g {_ _} φ => Subtype.ext (by
    change G.mul (G.res f (G.res g φ.1)) (G.one _) = G.mul (G.one _) (G.res (C.comp g f) φ.1)
    rw [G.mul_one, G.one_mul, G.res_comp])
  resComp_assoc := fun {T _ _ _} h f g x => Subtype.ext (by
    have hcast : ∀ {p q : C.Hom T _} (e : p = q),
        (cast (show (actionGroupoid G F A T).Hom (F.res p x) (F.res p x) =
            (actionGroupoid G F A T).Hom (F.res p x) (F.res q x) by rw [e])
          ((actionGroupoid G F A T).id (F.res p x))).1 = G.one T := by
      intro p q e; cases e; rfl
    change G.mul (G.res h (G.one _)) (G.one T) =
      G.mul (G.one T) (G.mul (G.one T)
        (cast (show (actionGroupoid G F A T).Hom (F.res (C.comp (C.comp g f) h) x)
            (F.res (C.comp (C.comp g f) h) x) =
            (actionGroupoid G F A T).Hom (F.res (C.comp (C.comp g f) h) x)
            (F.res (C.comp g (C.comp f h)) x) by rw [C.comp_assoc])
          ((actionGroupoid G F A T).id (F.res (C.comp (C.comp g f) h) x))).1)
    rw [hcast (C.comp_assoc g f h), G.res_one, G.one_mul, G.one_mul])

/-! ## 5. Principal G-Bundles and the Stack `Bun_G^F` -/

/-- A principal `G`-bundle (`G`-torsor) over `N`: a sheaf `P` with fiberwise projection
`π : P → y(N)`, a free transitive fiberwise `G`-action, and local sections over a cover. -/
structure PrincipalBundle {C : Site} (G : GroupSheaf C) (N : C.Obj) where
  total : Sheaf C
  proj : PresheafHom total.toPresheaf (yoneda C N)
  action : PresheafAction G.toGroupPresheaf total.toPresheaf
  proj_act : ∀ {V} (g : G.sec V) (p : total.sec V),
    proj.app (action.act g p) = proj.app p
  free_trans : ∀ {V} (p q : total.sec V),
    proj.app p = proj.app q →
    ∃ g : G.sec V, action.act g p = q ∧ ∀ g' : G.sec V, action.act g' p = q → g' = g
  locally_nonempty : ∃ (𝒰 : CoverFamily C.toCatWithPB N), C.IsCover 𝒰 ∧
    ∀ i : 𝒰.Idx, ∃ s : total.sec (𝒰.dom i), proj.app s = 𝒰.mor i

/-- A `G`-equivariant morphism of principal `G`-bundles over `N`. -/
structure BundleIso {C : Site} {G : GroupSheaf C} {N : C.Obj}
    (P Q : PrincipalBundle G N) where
  toHom : PresheafHom P.total.toPresheaf Q.total.toPresheaf
  proj_compat : ∀ {V} (p : P.total.sec V), Q.proj.app (toHom.app p) = P.proj.app p
  equivar : ∀ {V} (g : G.sec V) (p : P.total.sec V),
    toHom.app (P.action.act g p) = Q.action.act g (toHom.app p)

/-- A principal `G`-bundle over `N` equipped with a `G`-equivariant map `μ : P → F`. -/
structure EquivBundle {C : Site} (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf) (N : C.Obj) where
  bundle : PrincipalBundle G N
  mapF : PresheafHom bundle.total.toPresheaf F.toPresheaf
  mapF_equivar : ∀ {V} (g : G.sec V) (p : bundle.total.sec V),
    mapF.app (bundle.action.act g p) = A.act g (mapF.app p)

/-- A morphism of equivariant principal `G`-bundles over `N`. -/
structure EquivBundleIso {C : Site} {G : GroupSheaf C} {F : Sheaf C}
    {A : PresheafAction G.toGroupPresheaf F.toPresheaf} {N : C.Obj}
    (P Q : EquivBundle G F A N) extends BundleIso P.bundle Q.bundle where
  mapF_compat : ∀ {V} (p : P.bundle.total.sec V), Q.mapF.app (toHom.app p) = P.mapF.app p

/-- A `PshGrpd` `Bun` is a stackification of `H` via `η : H → Bun` if `Bun` is a stack,
`η` is objectwise fully faithful and locally essentially surjective, and `η` satisfies the
2-categorical universal property of stackification for all stacks `S`. -/
def IsStackification {C : Site} (H : PshGrpd.{u} C) (Bun : PshGrpd.{v} C)
    (η : PshGrpdHom H Bun) : Prop :=
  IsStack Bun ∧
  (∀ (U : C.Obj) (x y : (H.grpd U).Obj)
     (φ : (Bun.grpd U).Hom (η.mapObj x) (η.mapObj y)),
     ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧
       ∀ ψ' : (H.grpd U).Hom x y, η.mapHom ψ' = φ → ψ' = ψ) ∧
  (∀ (N : C.Obj) (P : (Bun.grpd N).Obj),
     ∃ (𝒰 : CoverFamily C.toCatWithPB N), C.IsCover 𝒰 ∧
       ∀ i : 𝒰.Idx, ∃ x : (H.grpd (𝒰.dom i)).Obj,
         Nonempty ((Bun.grpd (𝒰.dom i)).Hom (η.mapObj x) (Bun.resObj (𝒰.mor i) P))) ∧
  (∀ (S : PshGrpd.{w} C), IsStack S →
     (∀ (Φ : PshGrpdHom H S),
        ∃ (Ψ : PshGrpdHom Bun S), Nonempty (PshGrpdIso (Ψ.comp η) Φ)) ∧
     (∀ (Ψ₁ Ψ₂ : PshGrpdHom Bun S) (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η)),
        ∃ β : PshGrpdIso Ψ₁ Ψ₂, β.whiskerRight η = α ∧
          ∀ β' : PshGrpdIso Ψ₁ Ψ₂, β'.whiskerRight η = α → β' = β))

/-! ## 6. Main Theorem Statement -/

/--
**Stackification of $BG$ and $M // G$ (MathOverflow 221326)**:
1. **Objectwise Kan fibrancy and explicit $n$-simplices**: Every groupoid nerve `N(Γ)` is a
   Kan complex, and for any presheaf action `A` of `G` on `F`, the `n`-simplices of the nerve
   of `F(N) // G(N)` are in canonical bijection with `F.sec N × (Fin n → G.sec N)` (and for an
   internal group object `G` acting on `M`, with `C.Hom N (C.iterProd M G.obj n)`).
2. **Failure of Čech descent**: There exist a subcanonical site `C`, an abstract group `G₀`,
   and a group sheaf `G` acting on the terminal sheaf `1` such that neither the constant action
   presheaf `1 // G₀` nor the sheaf action presheaf `1 // G` is a stack.
3. **Stackification by principal bundles with equivariant map**: For every subcanonical site `C`,
   group sheaf `G`, sheaf `F`, and action `A`, there exists a presheaf of groupoids `Bun` whose
   objects over `N` are `EquivBundle G F A N` and morphisms are `EquivBundleIso`, together with
   a canonical comparison morphism `η : actionPshGrpd → Bun` exhibiting `Bun` as the Čech
   stackification of `actionPshGrpd`.
4. **Point case (`M = 1`)**: When `F = termSheaf C`, `Bun(N)` is equivalent as a groupoid to
   the groupoid `BG(N)` of plain principal `G`-bundles (`PrincipalBundle G N` and `BundleIso`).
5. **Discrete vs. Lie/internal group comparison**: If an internal group object `G` is discrete
   (i.e. `y(G)(N) ≃ G₀` naturally via a group isomorphism) acting on `M`, then the internal
   action nerve `Z(N)` is isomorphic as a simplicial set to the discrete action nerve `X(N)`.
-/
theorem main :
    (∀ (Γ : Groupoid.{u}),
      ∃ (K : SSet.{u}) (hobj : ∀ n, K.obj n = NerveSimplex Γ n),
        (∀ {n} (i : Fin (n + 2)) (x : K.obj (n + 1)),
          K.face i x = cast (hobj n).symm (nerveFace i (cast (hobj (n + 1)) x))) ∧
        (∀ {n} (i : Fin (n + 1)) (x : K.obj n),
          K.degen i x = cast (hobj (n + 1)).symm (nerveDegen i (cast (hobj n) x))) ∧
        IsKanComplex K) ∧
    (∀ (C : Site) (G : GroupPresheaf C) (F : Presheaf C) (A : PresheafAction G F)
       (N : C.Obj) (n : Nat),
      Nonempty (Bijection (NerveSimplex (actionGroupoid G F A N) n)
        (F.sec N × (Fin n → G.sec N)))) ∧
    (∀ (C : Site) (G : InternalGroup C) (M : C.Obj) (α : InternalAction G M)
       (N : C.Obj) (n : Nat),
      Nonempty (Bijection (NerveSimplex (actionGroupoid (yonedaGroup G) (yoneda C M)
        (yonedaAction α) N) n) (C.Hom N (C.iterProd M G.obj n)))) ∧
    (∃ (C : Site) (_ : IsSubcanonical C) (G₀ : AbstractGroup) (G : GroupSheaf C),
      ¬ IsStack (actionPshGrpd (constGroupPresheaf C G₀) (termSheaf C).toPresheaf
          (termAction (constGroupPresheaf C G₀))) ∧
      ¬ IsStack (actionPshGrpd G.toGroupPresheaf (termSheaf C).toPresheaf
          (termAction G.toGroupPresheaf))) ∧
    (∀ (C : Site), IsSubcanonical C →
      ∀ (G : GroupSheaf C) (F : Sheaf C)
        (A : PresheafAction G.toGroupPresheaf F.toPresheaf),
      ∃ (Bun : PshGrpd.{1} C) (η : PshGrpdHom (actionPshGrpd G.toGroupPresheaf F.toPresheaf A) Bun),
        (∃ hObj : ∀ N, (Bun.grpd N).Obj = EquivBundle G F A N,
          ∀ N P Q, (Bun.grpd N).Hom P Q =
            ULift.{1, 0} (EquivBundleIso (cast (hObj N) P) (cast (hObj N) Q))) ∧
        IsStackification.{0, 1, w} (actionPshGrpd G.toGroupPresheaf F.toPresheaf A) Bun η) ∧
    (∀ (C : Site), IsSubcanonical C →
      ∀ (G : GroupSheaf C),
      ∃ (Bun : PshGrpd.{1} C) (BG : PshGrpd.{1} C),
        (∃ hObj : ∀ N, (Bun.grpd N).Obj =
            EquivBundle G (termSheaf C) (termAction G.toGroupPresheaf) N,
          ∀ N P Q, (Bun.grpd N).Hom P Q =
            ULift.{1, 0} (EquivBundleIso (cast (hObj N) P) (cast (hObj N) Q))) ∧
        (∃ hObj : ∀ N, (BG.grpd N).Obj = PrincipalBundle G N,
          ∀ N P Q, (BG.grpd N).Hom P Q =
            ULift.{1, 0} (BundleIso (cast (hObj N) P) (cast (hObj N) Q))) ∧
        IsStack BG ∧
        (∀ N, ∃ F : GrpdFunctor (Bun.grpd N) (BG.grpd N), IsGrpdEquiv F)) ∧
    (∀ (C : Site) (G : InternalGroup C) (G₀ : AbstractGroup) (M : C.Obj)
       (α : InternalAction G M)
       (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier),
      (∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b)) →
      (∀ {U V} (f : C.Hom V U) (a : C.Hom U G.obj), (φ V).toFun (C.comp a f) = (φ U).toFun a) →
      ∃ (A₀ : PresheafAction (constGroupPresheaf C G₀) (yoneda C M)),
        (∀ U g x, A₀.act ((φ U).toFun g) x = (yonedaAction α).act g x) ∧
        (∀ N, ∃ (KZ KX : SSet.{0}),
          (∀ n, KZ.obj n = NerveSimplex (actionGroupoid (yonedaGroup G) (yoneda C M)
            (yonedaAction α) N) n) ∧
          (∀ n, KX.obj n = NerveSimplex (actionGroupoid (constGroupPresheaf C G₀) (yoneda C M)
            A₀ N) n) ∧
          Nonempty (SSetIso KZ KX))) := by
  sorry

end OMA.S_mo_221326
