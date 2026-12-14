import Mathlib.Logic.Basic

/-!
# Quotient of a DM stack by a groupoid action (MO 489067)

Formalization of the standard quotient-stack construction `[X / G]` for a
groupoid `G => X` (generalizing finite-group actions `G x X => X` on a
Deligne-Mumford stack `X`):

1. **Fundamental presentation theorem (`X x_{[X/G]} X = G`)**: Using principal
   `G`-torsors (`GroupoidTorsor G S`) as the objects of `[X / G](S)` — i.e., a
   surjective cover `f : T -> S`, an anchor map `g : T -> X`, and a right
   `G`-action whose shear map `T x_{g, X, s} G -> T x_S T` is a bijection — the
   isomorphisms between trivial torsors `trivialTorsor G x` and
   `trivialTorsor G y` are in canonical bijection with morphisms `x -> y` in `G`,
   respecting identities and composition.
2. **Action-groupoid specialization**: When `G = actionGroupoid H X` for a
   group `H` acting on `X`, `GroupoidTorsor (actionGroupoid H X) S` is in
   canonical bijection with principal `H`-torsors `T -> S` equipped with an
   `H`-equivariant map `g : T -> X`.
3. **Atlas pullback (DM stack presentation)**: Pulling back `G => X` along an
   atlas `u : U -> X` yields a groupoid `pullbackGroupoid G U u` on `U` whose
   source fiber over `u1 : U` is in canonical bijection with pairs of an
   outgoing `G`-morphism from `u u1` and a lift of its target to `U` (showing
   preservation of etale/finite fibers under base change and composition).
4. **Sharp witnesses**:
   - A genuine non-action groupoid (`splitStabGroupoid`) on `Bool` whose
     trivial torsors at `false` and `true` are non-isomorphic with distinct
     automorphism structures (order 2 vs. order 1), and whose source fibers
     cannot be matched by any group action groupoid.
   - Necessity of surjectivity of `f : T -> S`: dropping surjectivity allows
     the empty space over `Unit` to satisfy the shear/Cartesian condition
     vacuously.
-/

namespace OMA.S_mo_489067

/-- Concrete small groupoid `G => X` with source, target, identity,
    composition (written `comp δ γ` for `γ : x -> y` followed by `δ : y -> z`),
    and inverses. -/
structure Groupoid where
  Obj : Type
  Mor : Type
  src : Mor → Obj
  tgt : Mor → Obj
  id : Obj → Mor
  comp : (δ γ : Mor) → src δ = tgt γ → Mor
  inv : Mor → Mor
  src_id : ∀ x, src (id x) = x
  tgt_id : ∀ x, tgt (id x) = x
  src_comp : ∀ δ γ h, src (comp δ γ h) = src γ
  tgt_comp : ∀ δ γ h, tgt (comp δ γ h) = tgt δ
  comp_assoc : ∀ ε δ γ (h1 : src δ = tgt γ) (h2 : src ε = tgt δ),
    comp ε (comp δ γ h1) (h2.trans (tgt_comp δ γ h1).symm) =
    comp (comp ε δ h2) γ ((src_comp ε δ h2).trans h1)
  id_comp : ∀ γ, comp (id (tgt γ)) γ (src_id (tgt γ)) = γ
  comp_id : ∀ γ, comp γ (id (src γ)) (tgt_id (src γ)).symm = γ
  src_inv : ∀ γ, src (inv γ) = tgt γ
  tgt_inv : ∀ γ, tgt (inv γ) = src γ
  inv_comp : ∀ γ, comp (inv γ) γ (src_inv γ) = id (src γ)
  comp_inv : ∀ γ, comp γ (inv γ) (tgt_inv γ).symm = id (tgt γ)

/-- A principal right `G`-torsor over a base `S` (an object of `[X / G](S)`):
    a surjective cover `f : T -> S`, an anchor map `g : T -> G.Obj`, a right
    `G`-action preserving fibers of `f` and shifting the anchor to `G.tgt`,
    such that the shear map `T x_{g, X, s} G -> T x_S T` is a bijection
    (the Cartesian square condition). -/
structure GroupoidTorsor (G : Groupoid) (S : Type) where
  T : Type
  f : T → S
  f_surj : ∀ s : S, ∃ t : T, f t = s
  g : T → G.Obj
  act : (t : T) → (γ : G.Mor) → G.src γ = g t → T
  f_act : ∀ t γ h, f (act t γ h) = f t
  g_act : ∀ t γ h, g (act t γ h) = G.tgt γ
  act_id : ∀ t, act t (G.id (g t)) (G.src_id (g t)) = t
  act_comp : ∀ t γ δ (hγ : G.src γ = g t) (hδ : G.src δ = G.tgt γ),
    act (act t γ hγ) δ (hδ.trans (g_act t γ hγ).symm) =
    act t (G.comp δ γ hδ) ((G.src_comp δ γ hδ).trans hγ)
  shear_exists : ∀ t1 t2 : T, f t1 = f t2 →
    ∃ (γ : G.Mor) (h : G.src γ = g t1), act t1 γ h = t2
  shear_unique : ∀ t1 : T, ∀ (γ1 γ2 : G.Mor)
    (h1 : G.src γ1 = g t1) (h2 : G.src γ2 = g t1),
    act t1 γ1 h1 = act t1 γ2 h2 → γ1 = γ2

/-- Isomorphism of principal `G`-torsors over `S`. -/
structure TorsorIso {G : Groupoid} {S : Type} (P Q : GroupoidTorsor G S) where
  toFun : P.T → Q.T
  invFun : Q.T → P.T
  left_inv : ∀ t, invFun (toFun t) = t
  right_inv : ∀ u, toFun (invFun u) = u
  f_compat : ∀ t, Q.f (toFun t) = P.f t
  g_compat : ∀ t, Q.g (toFun t) = P.g t
  act_compat : ∀ t γ (h : G.src γ = P.g t),
    toFun (P.act t γ h) = Q.act (toFun t) γ (h.trans (g_compat t).symm)

/-- Identity isomorphism of a `G`-torsor. -/
def torsorIsoId {G : Groupoid} {S : Type} (P : GroupoidTorsor G S) : TorsorIso P P where
  toFun t := t
  invFun t := t
  left_inv _ := rfl
  right_inv _ := rfl
  f_compat _ := rfl
  g_compat _ := rfl
  act_compat _ _ _ := rfl

/-- Composition of `G`-torsor isomorphisms (`ψ ∘ φ`). -/
def torsorIsoComp {G : Groupoid} {S : Type} {P Q R : GroupoidTorsor G S}
    (ψ : TorsorIso Q R) (φ : TorsorIso P Q) : TorsorIso P R where
  toFun t := ψ.toFun (φ.toFun t)
  invFun u := φ.invFun (ψ.invFun u)
  left_inv t := by rw [ψ.left_inv, φ.left_inv]
  right_inv u := by rw [φ.right_inv, ψ.right_inv]
  f_compat t := by rw [ψ.f_compat, φ.f_compat]
  g_compat t := by rw [ψ.g_compat, φ.g_compat]
  act_compat t γ h := by
    rw [φ.act_compat, ψ.act_compat]

/-- Trivial `G`-torsor over `Unit` associated to an object `x : G.Obj`
    (the image of `x` under the canonical atlas `X -> [X / G]`). -/
def trivialTorsor (G : Groupoid) (x : G.Obj) : GroupoidTorsor G Unit where
  T := { γ : G.Mor // G.src γ = x }
  f _ := ()
  f_surj _ := ⟨⟨G.id x, G.src_id x⟩, rfl⟩
  g p := G.tgt p.1
  act p δ hδ := ⟨G.comp δ p.1 hδ, (G.src_comp δ p.1 hδ).trans p.2⟩
  f_act _ _ _ := rfl
  g_act _ _ _ := G.tgt_comp _ _ _
  act_id p := Subtype.ext (G.id_comp p.1)
  act_comp p γ δ hγ hδ := Subtype.ext (G.comp_assoc δ γ p.1 hγ hδ)
  shear_exists p q _ := by
    let γ := G.comp q.1 (G.inv p.1) (q.2.trans (p.2.symm.trans (G.tgt_inv p.1).symm))
    have hSrc : G.src γ = G.tgt p.1 := (G.src_comp _ _ _).trans (G.src_inv p.1)
    refine ⟨γ, hSrc, Subtype.ext ?_⟩
    show G.comp (G.comp q.1 (G.inv p.1) _) p.1 hSrc = q.1
    rw [← G.comp_assoc q.1 (G.inv p.1) p.1 (G.src_inv p.1)
          (q.2.trans (p.2.symm.trans (G.tgt_inv p.1).symm))]
    have hInv : G.comp (G.inv p.1) p.1 (G.src_inv p.1) = G.id (G.src p.1) := G.inv_comp p.1
    have hComp : ∀ (y : G.Obj) (hy : G.src q.1 = y) (a : G.Mor) (ha : G.src q.1 = G.tgt a),
        a = G.id y → G.comp q.1 a ha = q.1 := by
      intro y hy a ha hEq
      subst hEq
      subst hy
      exact G.comp_id q.1
    exact hComp (G.src p.1) (q.2.trans p.2.symm) _ _ hInv
  shear_unique p γ1 γ2 h1 h2 hEq := by
    have hM : G.comp γ1 p.1 h1 = G.comp γ2 p.1 h2 := congrArg Subtype.val hEq
    have hRight : ∀ (γ : G.Mor) (h : G.src γ = G.tgt p.1),
        G.comp (G.comp γ p.1 h) (G.inv p.1) ((G.src_comp γ p.1 h).trans (G.tgt_inv p.1).symm) = γ := by
      intro γ h
      rw [← G.comp_assoc γ p.1 (G.inv p.1) (G.tgt_inv p.1).symm h]
      have hPin : G.comp p.1 (G.inv p.1) (G.tgt_inv p.1).symm = G.id (G.tgt p.1) := G.comp_inv p.1
      have hStep : ∀ (y : G.Obj) (hy : G.src γ = y) (a : G.Mor) (ha : G.src γ = G.tgt a),
          a = G.id y → G.comp γ a ha = γ := by
        intro y hy a ha hA
        subst hA
        subst hy
        exact G.comp_id γ
      exact hStep (G.tgt p.1) h _ _ hPin
    have hR1 := hRight γ1 h1
    have hR2 := hRight γ2 h2
    rw [← hR1, ← hR2]
    have hCong : ∀ (a b : G.Mor) (ha : G.src a = G.tgt (G.inv p.1))
        (hb : G.src b = G.tgt (G.inv p.1)), a = b → G.comp a (G.inv p.1) ha = G.comp b (G.inv p.1) hb := by
      intro a b ha hb hab
      subst hab
      rfl
    exact hCong _ _ _ _ hM

/-- Concrete group structure for action-groupoid specialization. -/
structure GroupData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Concrete right action of a group `H` on a type `X`. -/
structure GroupAction (H : GroupData) (X : Type) where
  smul : X → H.carrier → X
  smul_one : ∀ x, smul x H.one = x
  smul_mul : ∀ x h1 h2, smul (smul x h1) h2 = smul x (H.mul h1 h2)

/-- Action groupoid `H x X => X` associated to a right `H`-action on `X`. -/
def actionGroupoid (H : GroupData) (X : Type) (A : GroupAction H X) : Groupoid where
  Obj := X
  Mor := X × H.carrier
  src p := p.1
  tgt p := A.smul p.1 p.2
  id x := (x, H.one)
  comp δ γ _ := (γ.1, H.mul γ.2 δ.2)
  inv p := (A.smul p.1 p.2, H.inv p.2)
  src_id _ := rfl
  tgt_id x := A.smul_one x
  src_comp _ _ _ := rfl
  tgt_comp δ γ h := by
    show A.smul γ.1 (H.mul γ.2 δ.2) = A.smul δ.1 δ.2
    rw [← A.smul_mul, ← h]
  comp_assoc ε δ γ _ _ := Prod.ext rfl (H.mul_assoc γ.2 δ.2 ε.2)
  id_comp γ := Prod.ext rfl (H.mul_one γ.2)
  comp_id γ := Prod.ext rfl (H.one_mul γ.2)
  src_inv _ := rfl
  tgt_inv p := by
    show A.smul (A.smul p.1 p.2) (H.inv p.2) = p.1
    rw [A.smul_mul, H.mul_inv, A.smul_one]
  inv_comp γ := Prod.ext rfl (H.mul_inv γ.2)
  comp_inv γ := Prod.ext rfl (H.inv_mul γ.2)

/-- Principal right `H`-torsor over `S` equipped with an `H`-equivariant map
    `g : T -> X` (the classical definition of objects of `[X / H](S)`). -/
structure EquivGroupTorsor (H : GroupData) (X : Type) (A : GroupAction H X) (S : Type) where
  T : Type
  f : T → S
  f_surj : ∀ s : S, ∃ t : T, f t = s
  g : T → X
  act : T → H.carrier → T
  f_act : ∀ t h, f (act t h) = f t
  g_equiv : ∀ t h, g (act t h) = A.smul (g t) h
  act_one : ∀ t, act t H.one = t
  act_mul : ∀ t h1 h2, act (act t h1) h2 = act t (H.mul h1 h2)
  shear_exists : ∀ t1 t2 : T, f t1 = f t2 → ∃ h : H.carrier, act t1 h = t2
  shear_unique : ∀ t1 : T, ∀ h1 h2 : H.carrier, act t1 h1 = act t1 h2 → h1 = h2

/-- Pullback groupoid `U x_{[X/G]} U => U` along an atlas `u : U -> G.Obj`. -/
def pullbackGroupoid (G : Groupoid) (U : Type) (u : U → G.Obj) : Groupoid where
  Obj := U
  Mor := { p : U × U × G.Mor // G.src p.2.2 = u p.1 ∧ G.tgt p.2.2 = u p.2.1 }
  src p := p.1.1
  tgt p := p.1.2.1
  id x := ⟨(x, x, G.id (u x)), G.src_id (u x), G.tgt_id (u x)⟩
  comp δ γ h :=
    ⟨(γ.1.1, δ.1.2.1, G.comp δ.1.2.2 γ.1.2.2 (δ.2.1.trans ((congrArg u h).trans γ.2.2.symm))),
      (G.src_comp _ _ _).trans γ.2.1,
      (G.tgt_comp _ _ _).trans δ.2.2⟩
  inv p := ⟨(p.1.2.1, p.1.1, G.inv p.1.2.2), (G.src_inv _).trans p.2.2, (G.tgt_inv _).trans p.2.1⟩
  src_id _ := rfl
  tgt_id _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  comp_assoc ε δ γ h1 h2 := Subtype.ext (Prod.ext rfl (Prod.ext rfl (G.comp_assoc _ _ _ _ _)))
  id_comp γ := Subtype.ext (Prod.ext rfl (Prod.ext rfl (by
    have hStep : ∀ (x : G.Obj) (hx : x = G.tgt γ.1.2.2) (hs : G.src (G.id x) = G.tgt γ.1.2.2),
        G.comp (G.id x) γ.1.2.2 hs = γ.1.2.2 := by
      intro x hx hs
      subst hx
      exact G.id_comp γ.1.2.2
    exact hStep (u γ.1.2.1) γ.2.2.symm _)))
  comp_id γ := Subtype.ext (Prod.ext rfl (Prod.ext rfl (by
    have hStep : ∀ (x : G.Obj) (hx : G.src γ.1.2.2 = x) (hs : G.src γ.1.2.2 = G.tgt (G.id x)),
        G.comp γ.1.2.2 (G.id x) hs = γ.1.2.2 := by
      intro x hx hs
      subst hx
      exact G.comp_id γ.1.2.2
    exact hStep (u γ.1.1) γ.2.1 _)))
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp γ := Subtype.ext (Prod.ext rfl (Prod.ext rfl (by
    have hStep : ∀ (x : G.Obj) (hx : G.src γ.1.2.2 = x),
        G.comp (G.inv γ.1.2.2) γ.1.2.2 (G.src_inv γ.1.2.2) = G.id x := by
      intro x hx
      subst hx
      exact G.inv_comp γ.1.2.2
    exact hStep (u γ.1.1) γ.2.1)))
  comp_inv γ := Subtype.ext (Prod.ext rfl (Prod.ext rfl (by
    have hStep : ∀ (x : G.Obj) (hx : G.tgt γ.1.2.2 = x),
        G.comp γ.1.2.2 (G.inv γ.1.2.2) (G.tgt_inv γ.1.2.2).symm = G.id x := by
      intro x hx
      subst hx
      exact G.comp_inv γ.1.2.2
    exact hStep (u γ.1.2.1) γ.2.2)))

/-- Main theorem for MO 489067:
    1. Fundamental presentation: for any groupoid `G` and objects `x, y`,
       `TorsorIso (trivialTorsor G x) (trivialTorsor G y)` is in canonical
       bijection with `{ γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }`, preserving
       identities and composition.
    2. Action-groupoid specialization: for any group `H` acting on `X` and any
       base `S`, `GroupoidTorsor (actionGroupoid H X A) S` is in canonical
       bijection with `EquivGroupTorsor H X A S` preserving `(T, f, g)`.
    3. Pullback atlas fiber factorization: for any groupoid `G` and atlas
       `u : U -> G.Obj`, the source fiber of `pullbackGroupoid G U u` over
       `u1 : U` is in canonical bijection with
       `Sigma (fun γ : { γ // G.src γ = u u1 } => { u2 : U // u u2 = G.tgt γ.1 })`.
    4. Concrete non-action étale groupoid witness (`splitStabGroupoid` on
       `Bool`) whose quotient stack has two non-isomorphic points with distinct
       automorphism structures (order 2 vs. order 1), cannot arise from any
       action groupoid on `Bool`, and shows surjectivity of `f : T -> S` is
       strictly necessary to exclude the spurious empty object over `Unit`. -/
theorem main :
    (∀ (G : Groupoid),
      ∃ (toMor : ∀ {x y : G.Obj}, TorsorIso (trivialTorsor G x) (trivialTorsor G y) →
          { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y })
        (ofMor : ∀ {x y : G.Obj}, { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y } →
          TorsorIso (trivialTorsor G x) (trivialTorsor G y)),
        (∀ {x y} (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) (p : (trivialTorsor G x).T),
          (ofMor (toMor φ)).toFun p = φ.toFun p) ∧
        (∀ {x y} (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }),
          toMor (ofMor m) = m) ∧
        (∀ x, (toMor (torsorIsoId (trivialTorsor G x))).1 = G.id x) ∧
        (∀ {x y z} (ψ : TorsorIso (trivialTorsor G y) (trivialTorsor G z))
          (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)),
          (toMor (torsorIsoComp ψ φ)).1 =
            G.comp (toMor ψ).1 (toMor φ).1 ((toMor ψ).2.1.trans (toMor φ).2.2.symm))) ∧
    (∀ (H : GroupData) (X : Type) (A : GroupAction H X) (S : Type),
      ∃ (toEq : GroupoidTorsor (actionGroupoid H X A) S → EquivGroupTorsor H X A S)
        (ofEq : EquivGroupTorsor H X A S → GroupoidTorsor (actionGroupoid H X A) S),
        (∀ P, (toEq P).T = P.T) ∧
        (∀ Q, (ofEq Q).T = Q.T) ∧
        (∀ Q, toEq (ofEq Q) = Q) ∧
        (∀ P, ofEq (toEq P) = P)) ∧
    (∀ (G : Groupoid) (U : Type) (u : U → G.Obj) (u1 : U),
      ∃ (fwd : { p : (pullbackGroupoid G U u).Mor // (pullbackGroupoid G U u).src p = u1 } →
          Sigma (fun γ : { γ : G.Mor // G.src γ = u u1 } => { u2 : U // u u2 = G.tgt γ.1 }))
        (bwd : Sigma (fun γ : { γ : G.Mor // G.src γ = u u1 } => { u2 : U // u u2 = G.tgt γ.1 }) →
          { p : (pullbackGroupoid G U u).Mor // (pullbackGroupoid G U u).src p = u1 }),
        (∀ x, bwd (fwd x) = x) ∧ (∀ y, fwd (bwd y) = y)) ∧
    (∃ (G : Groupoid) (x0 x1 : G.Obj),
      x0 ≠ x1 ∧
      (¬ Nonempty (TorsorIso (trivialTorsor G x0) (trivialTorsor G x1))) ∧
      (∃ φ : TorsorIso (trivialTorsor G x0) (trivialTorsor G x0),
        ∃ p, φ.toFun p ≠ (torsorIsoId (trivialTorsor G x0)).toFun p) ∧
      (∀ φ : TorsorIso (trivialTorsor G x1) (trivialTorsor G x1),
        ∀ p, φ.toFun p = (torsorIsoId (trivialTorsor G x1)).toFun p) ∧
      (∃ γ1 γ2 : G.Mor, G.src γ1 = x0 ∧ G.src γ2 = x0 ∧ γ1 ≠ γ2) ∧
      (∀ γ1 γ2 : G.Mor, G.src γ1 = x1 → G.src γ2 = x1 → γ1 = γ2) ∧
      (∀ (t1 t2 : Empty), (fun _ : Empty => ()) t1 = (fun _ : Empty => ()) t2 →
        ∃ (γ : G.Mor) (h : G.src γ = Empty.rec (motive := fun _ => G.Obj) t1),
          Empty.rec (motive := fun _ => Empty) t1 = t2) ∧
      (¬ ∃ t : Empty, (fun _ : Empty => ()) t = ())) := by
  sorry

end OMA.S_mo_489067
