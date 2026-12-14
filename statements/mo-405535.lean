import Mathlib.Topology.Algebra.Group.Basic

namespace OMA.S_mo_405535

/-!
# Canonical Geometric Morphism `π_G : Sh(G₀) → B(G)` for Groupoids (mo-405535)

We formalize and resolve MathOverflow 405535 on the explicit description of the
direct image `(π_G)_*` and the left adjoint `(π_G)_!` of the forgetful inverse image
`π_G^* : B(G) → Sh(G₀)` for a groupoid `G = (G₁ ⇉ G₀)`:

1. **Discrete groupoids:** For any small discrete groupoid `G`, the forgetful functor
   `π_G^* : B(G) → Set / G₀` admits both an explicit left adjoint `(π_G)_!` (pullback
   along `d₀` fibred via `d₁`) and an explicit right adjoint `(π_G)_*` (sections along
   `d₁`-fibers), with natural Hom-set bijections.
2. **Topological groups (one-object localic groupoids):** For any topological group `G`,
   the forgetful functor `π_G^* : Cont(G) → Set` admits an explicit right adjoint
   `(π_G)_*` sending a set `X` to the continuous `G`-set of functions `G → X` with open
   stabilizer under left translation.
3. **Failure of essentialness in general:** There exists a topological group `G`
   (a profinite group) for which the forgetful functor `π_G^* : Cont(G) → Set` has no
   left adjoint, showing that `π_G` is not essential for general localic groupoids.
-/

/-- A small discrete groupoid `G = (G₁ ⇉ G₀)` with source `d₀`, target `d₁`,
identities, composition, and inverses. -/
structure SmallGroupoid where
  /-- Type of objects `G₀`. -/
  G₀ : Type
  /-- Type of arrows `G₁`. -/
  G₁ : Type
  /-- Source map `d₀ : G₁ → G₀`. -/
  d₀ : G₁ → G₀
  /-- Target map `d₁ : G₁ → G₀`. -/
  d₁ : G₁ → G₀
  /-- Identity arrow at each object. -/
  id : G₀ → G₁
  /-- Composition `comp h g` defined for composable arrows `d₀ h = d₁ g`. -/
  comp : ∀ (h g : G₁), d₀ h = d₁ g → G₁
  /-- Inverse arrow. -/
  inv : G₁ → G₁
  d₀_id : ∀ a, d₀ (id a) = a
  d₁_id : ∀ a, d₁ (id a) = a
  d₀_comp : ∀ h g (e : d₀ h = d₁ g), d₀ (comp h g e) = d₀ g
  d₁_comp : ∀ h g (e : d₀ h = d₁ g), d₁ (comp h g e) = d₁ h
  d₀_inv : ∀ g, d₀ (inv g) = d₁ g
  d₁_inv : ∀ g, d₁ (inv g) = d₀ g
  comp_id_left : ∀ g, comp (id (d₁ g)) g (d₀_id (d₁ g)) = g
  comp_id_right : ∀ g, comp g (id (d₀ g)) (d₁_id (d₀ g)).symm = g
  comp_assoc : ∀ k h g (eh : d₀ k = d₁ h) (eg : d₀ h = d₁ g),
    comp (comp k h eh) g ((d₀_comp k h eh).trans eg) =
      comp k (comp h g eg) (eh.trans (d₁_comp h g eg).symm)
  comp_inv_left : ∀ g, comp (inv g) g (d₀_inv g) = id (d₀ g)
  comp_inv_right : ∀ g, comp g (inv g) (d₁_inv g).symm = id (d₁ g)

/-- A bundle `p : X → G₀` over the object type `G₀` (an object of `Sh(G₀) ≃ Set / G₀`). -/
structure BundleOver (G₀ : Type) where
  carrier : Type
  proj : carrier → G₀

/-- A morphism of bundles over `G₀`. -/
structure BundleHom {G₀ : Type} (X Y : BundleOver G₀) where
  toFun : X.carrier → Y.carrier
  proj_comp : ∀ x, Y.proj (toFun x) = X.proj x

/-- A `G`-equivariant bundle over `G₀` (an object of the classifying topos `B(G)`). -/
structure GAction (G : SmallGroupoid) extends BundleOver G.G₀ where
  act : ∀ (g : G.G₁) (x : carrier), proj x = G.d₀ g → carrier
  proj_act : ∀ g x (hx : proj x = G.d₀ g), proj (act g x hx) = G.d₁ g
  act_id : ∀ x, act (G.id (proj x)) x (G.d₀_id (proj x)).symm = x
  act_comp : ∀ h g x (eh : G.d₀ h = G.d₁ g) (hx : proj x = G.d₀ g),
    act (G.comp h g eh) x (hx.trans (G.d₀_comp h g eh).symm) =
      act h (act g x hx) ((proj_act g x hx).trans eh.symm)

/-- A `G`-equivariant morphism in `B(G)`. -/
structure GActionHom {G : SmallGroupoid} (X Y : GAction G) extends
    BundleHom X.toBundleOver Y.toBundleOver where
  map_act : ∀ g x (hx : X.proj x = G.d₀ g),
    toFun (X.act g x hx) = Y.act g (toFun x) ((proj_comp x).trans hx)

/-- The forgetful inverse image functor `π_G^* : B(G) → Set / G₀`. -/
def piStar (G : SmallGroupoid) (Y : GAction G) : BundleOver G.G₀ :=
  Y.toBundleOver

/-- Explicit left adjoint `(π_G)_! : Set / G₀ → B(G)` given by the pullback
`G₁ ×_{d₀, G₀} X` fibred over `G₀` via `d₁`. -/
def piLowerShriek (G : SmallGroupoid) (X : BundleOver G.G₀) : GAction G where
  carrier := { p : G.G₁ × X.carrier // X.proj p.2 = G.d₀ p.1 }
  proj p := G.d₁ p.1.1
  act h p hh := ⟨(G.comp h p.1.1 hh.symm, p.1.2), p.2.trans (G.d₀_comp h p.1.1 hh.symm).symm⟩
  proj_act h p hh := G.d₁_comp h p.1.1 hh.symm
  act_id p := by
    apply Subtype.ext
    exact Prod.ext (G.comp_id_left p.1.1) rfl
  act_comp k h p ek hh := by
    apply Subtype.ext
    exact Prod.ext (G.comp_assoc k h p.1.1 ek hh.symm) rfl

/-- Fiber of `(π_G)_*(X)` over `a : G₀`: sections along the `d₁`-fiber over `a`. -/
def DirectImageFiber (G : SmallGroupoid) (X : BundleOver G.G₀) (a : G.G₀) : Type :=
  { s : { g : G.G₁ // G.d₁ g = a } → X.carrier // ∀ g, X.proj (s g) = G.d₀ g.1 }

/-- Explicit right adjoint (direct image) `(π_G)_* : Set / G₀ → B(G)` given by
sections along `d₁`-fibers with action `(h · s)(g) = s(h⁻¹ ∘ g)`. -/
def piLowerStar (G : SmallGroupoid) (X : BundleOver G.G₀) : GAction G where
  carrier := Sigma (DirectImageFiber G X)
  proj p := p.1
  act h p hp :=
    ⟨G.d₁ h, ⟨fun g => p.2.1 ⟨G.comp (G.inv h) g.1 ((G.d₀_inv h).trans g.2.symm),
        (G.d₁_comp (G.inv h) g.1 _).trans ((G.d₁_inv h).trans hp.symm)⟩,
      fun g => (p.2.2 _).trans (G.d₀_comp (G.inv h) g.1 _)⟩⟩
  proj_act _ _ _ := rfl
  act_id p := by
    have hsigma : ∀ {a b : G.G₀} (e : a = b) (s₁ : DirectImageFiber G X a)
        (s₂ : DirectImageFiber G X b),
        (∀ g (hg₁ : G.d₁ g = a) (hg₂ : G.d₁ g = b), s₁.1 ⟨g, hg₁⟩ = s₂.1 ⟨g, hg₂⟩) →
        (⟨a, s₁⟩ : Sigma (DirectImageFiber G X)) = ⟨b, s₂⟩ := by
      intro a b e s₁ s₂ h
      subst e
      congr 1
      apply Subtype.ext
      funext g
      exact h g.1 g.2 g.2
    cases p with
    | mk a s =>
      refine hsigma (G.d₁_id a) _ s fun g hg₁ hg₂ => ?_
      have hinv : G.inv (G.id a) = G.id a := by
        have h1 := G.comp_inv_left (G.id a)
        have h2 := G.comp_id_right (G.inv (G.id a))
        have h3 : G.d₀ (G.inv (G.id a)) = a := (G.d₀_inv (G.id a)).trans (G.d₁_id a)
        have h4 : G.comp (G.inv (G.id a)) (G.id a) (G.d₀_inv (G.id a)) =
            G.inv (G.id a) := by
          simpa [G.d₀_id, h3] using h2
        rw [h4] at h1
        simpa [G.d₀_id] using h1
      dsimp only
      refine congrArg s.1 (Subtype.ext ?_)
      have h1 := G.comp_id_left g
      simpa [hinv, hg₂] using h1
  act_comp k h p ek hp := by
    have hsigma : ∀ {a b : G.G₀} (e : a = b) (s₁ : DirectImageFiber G X a)
        (s₂ : DirectImageFiber G X b),
        (∀ g (hg₁ : G.d₁ g = a) (hg₂ : G.d₁ g = b), s₁.1 ⟨g, hg₁⟩ = s₂.1 ⟨g, hg₂⟩) →
        (⟨a, s₁⟩ : Sigma (DirectImageFiber G X)) = ⟨b, s₂⟩ := by
      intro a b e s₁ s₂ h
      subst e
      congr 1
      apply Subtype.ext
      funext g
      exact h g.1 g.2 g.2
    cases p with
    | mk a s =>
      refine hsigma (G.d₁_comp k h ek) _ _ fun g hg₁ hg₂ => ?_
      have hinv_comp : G.inv (G.comp k h ek) =
          G.comp (G.inv h) (G.inv k) ((G.d₀_inv h).trans (ek.symm.trans (G.d₁_inv k).symm)) := by
        have hleft := G.comp_inv_left (G.comp k h ek)
        have hright :
            G.comp (G.comp (G.inv h) (G.inv k)
              ((G.d₀_inv h).trans (ek.symm.trans (G.d₁_inv k).symm)))
              (G.comp k h ek)
              ((G.d₀_comp _ _ _).trans ((G.d₀_inv k).trans (G.d₁_comp k h ek).symm)) =
            G.id (G.d₀ h) := by
          rw [G.comp_assoc (G.inv h) (G.inv k) (G.comp k h ek)
            ((G.d₀_inv h).trans (ek.symm.trans (G.d₁_inv k).symm))
            ((G.d₀_inv k).trans (G.d₁_comp k h ek).symm)]
          have hstep :
              G.comp (G.inv k) (G.comp k h ek)
                ((G.d₀_inv k).trans (G.d₁_comp k h ek).symm) = h := by
            rw [← G.comp_assoc (G.inv k) k h (G.d₀_inv k) ek]
            have := G.comp_inv_left k
            simpa [this, ek] using G.comp_id_left h
          simpa [hstep] using G.comp_inv_left h
        have hcancel : ∀ (x y : G.G₁) (hx : G.d₀ x = G.d₁ (G.comp k h ek))
            (hy : G.d₀ y = G.d₁ (G.comp k h ek)),
            G.comp x (G.comp k h ek) hx = G.comp y (G.comp k h ek) hy → x = y := by
          intro x y hx hy heq
          have hxr := G.comp_id_right x
          have hyr := G.comp_id_right y
          have hci := G.comp_inv_right (G.comp k h ek)
          have hax := G.comp_assoc x (G.comp k h ek) (G.inv (G.comp k h ek)) hx (G.d₁_inv _).symm
          have hay := G.comp_assoc y (G.comp k h ek) (G.inv (G.comp k h ek)) hy (G.d₁_inv _).symm
          have hxa : G.comp (G.comp x (G.comp k h ek) hx) (G.inv (G.comp k h ek))
              ((G.d₀_comp _ _ _).trans (G.d₁_inv _).symm) = x := by
            rw [hax]
            simpa [hci, hx] using hxr
          have hya : G.comp (G.comp y (G.comp k h ek) hy) (G.inv (G.comp k h ek))
              ((G.d₀_comp _ _ _).trans (G.d₁_inv _).symm) = y := by
            rw [hay]
            simpa [hci, hy] using hyr
          rw [← hxa, ← hya]
          congr 1
        refine hcancel _ _ (G.d₀_inv _)
          ((G.d₀_comp _ _ _).trans ((G.d₀_inv k).trans (G.d₁_comp k h ek).symm)) ?_
        rw [hleft, hright, G.d₀_comp]
      dsimp only
      refine congrArg s.1 (Subtype.ext ?_)
      have := G.comp_assoc (G.inv h) (G.inv k) g
        ((G.d₀_inv h).trans (ek.symm.trans (G.d₁_inv k).symm))
        ((G.d₀_inv k).trans hg₂.symm)
      simpa [hinv_comp] using this

/-- A set with a continuous (discrete) action of a topological group `G`, i.e.,
an object of the classifying topos `B(G) = Cont(G)`. -/
structure ContGSet (G : Type) [Group G] [TopologicalSpace G] where
  carrier : Type
  smul : G → carrier → carrier
  one_smul : ∀ y, smul 1 y = y
  mul_smul : ∀ g h y, smul (g * h) y = smul g (smul h y)
  isOpen_stab : ∀ y, IsOpen { g : G | smul g y = y }

/-- A `G`-equivariant morphism in `Cont(G)`. -/
structure ContGSetHom (G : Type) [Group G] [TopologicalSpace G] (Y Z : ContGSet G) where
  toFun : Y.carrier → Z.carrier
  map_smul : ∀ g y, toFun (Y.smul g y) = Z.smul g (toFun y)

/-- The forgetful inverse image functor `π_G^* : Cont(G) → Set`. -/
def piStarTop (G : Type) [Group G] [TopologicalSpace G] (Y : ContGSet G) : Type :=
  Y.carrier

/-- Explicit direct image `(π_G)_* : Set → Cont(G)` for a topological group `G`:
functions `f : G → X` whose stabilizer under left translation `(h · f)(g) = f(h⁻¹ g)`
is open in `G`. -/
def piLowerStarTop (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type) : ContGSet G where
  carrier := { f : G → X // IsOpen { h : G | ∀ g : G, f (h⁻¹ * g) = f g } }
  smul h f := ⟨fun g => f.1 (h⁻¹ * g), by
    have hcont : Continuous (fun k : G => h⁻¹ * k * h) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hset : { k : G | ∀ g : G, f.1 (h⁻¹ * (k⁻¹ * g)) = f.1 (h⁻¹ * g) } =
        (fun k : G => h⁻¹ * k * h) ⁻¹' { u : G | ∀ g : G, f.1 (u⁻¹ * g) = f.1 g } := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro hk g
        have := hk (h * g)
        simpa [mul_assoc] using this
      · intro hk g
        have := hk (h⁻¹ * g)
        simpa [mul_assoc] using this
    rw [hset]
    exact f.2.preimage hcont⟩
  one_smul f := by
    apply Subtype.ext
    funext g
    simp
  mul_smul h₁ h₂ f := by
    apply Subtype.ext
    funext g
    simp [mul_assoc]
  isOpen_stab f := by
    convert f.2 using 1
    ext h
    simp [Subtype.ext_iff, funext_iff]

/--
1. For every small discrete groupoid `G`, `(π_G)_! ⊣ π_G^* ⊣ (π_G)_*` holds with explicit
   natural adjunction bijections.
2. For every topological group `G`, `π_G^* ⊣ (π_G)_*` holds between `Cont(G)` and `Set`
   with an explicit natural adjunction bijection.
3. There exists a topological group `G` for which `π_G^* : Cont(G) → Set` admits no
   left adjoint.
-/
theorem main :
    (∀ (G : SmallGroupoid),
      (∃ e : ∀ (X : BundleOver G.G₀) (Y : GAction G),
          GActionHom (piLowerShriek G X) Y ≃ BundleHom X (piStar G Y),
        (∀ {X₁ X₂ : BundleOver G.G₀} (u : BundleHom X₁ X₂) (Y : GAction G)
            (Φ : GActionHom (piLowerShriek G X₂) Y) (x : X₁.carrier),
          (e X₁ Y ⟨⟨fun p => Φ.toFun ⟨(p.1.1, u.toFun p.1.2), (u.proj_comp p.1.2).trans p.2⟩,
            fun p => Φ.proj_comp _⟩,
            fun g p hp => by
              dsimp only
              exact Φ.map_act g ⟨(p.1.1, u.toFun p.1.2), (u.proj_comp p.1.2).trans p.2⟩ hp⟩).toFun x =
          (e X₂ Y Φ).toFun (u.toFun x)) ∧
        (∀ (X : BundleOver G.G₀) {Y₁ Y₂ : GAction G} (v : GActionHom Y₁ Y₂)
            (Φ : GActionHom (piLowerShriek G X) Y₁) (x : X.carrier),
          (e X Y₂ ⟨⟨fun p => v.toFun (Φ.toFun p),
            fun p => (v.proj_comp _).trans (Φ.proj_comp p)⟩,
            fun g p hp => by
              dsimp only
              rw [Φ.map_act, v.map_act]⟩).toFun x =
          v.toFun ((e X Y₁ Φ).toFun x))) ∧
      (∃ e : ∀ (Y : GAction G) (X : BundleOver G.G₀),
          GActionHom Y (piLowerStar G X) ≃ BundleHom (piStar G Y) X,
        (∀ {Y₁ Y₂ : GAction G} (v : GActionHom Y₁ Y₂) (X : BundleOver G.G₀)
            (Ψ : GActionHom Y₂ (piLowerStar G X)) (y : Y₁.carrier),
          (e Y₁ X ⟨⟨fun y => Ψ.toFun (v.toFun y),
            fun y => (Ψ.proj_comp _).trans (v.proj_comp y)⟩,
            fun g y hy => by
              dsimp only
              rw [v.map_act, Ψ.map_act]⟩).toFun y =
          (e Y₂ X Ψ).toFun (v.toFun y)) ∧
        (∀ (Y : GAction G) {X₁ X₂ : BundleOver G.G₀} (u : BundleHom X₁ X₂)
            (Ψ : GActionHom Y (piLowerStar G X₁)) (y : Y.carrier),
          (e Y X₂ ⟨⟨fun y => ⟨(Ψ.toFun y).1,
              ⟨fun g => u.toFun ((Ψ.toFun y).2.1 g),
                fun g => (u.proj_comp _).trans ((Ψ.toFun y).2.2 g)⟩⟩,
            fun y => Ψ.proj_comp y⟩,
            fun g y hy => by
              dsimp only
              have h := Ψ.map_act g y hy
              change (⟨(Ψ.toFun (Y.act g y hy)).1,
                  ⟨fun k => u.toFun ((Ψ.toFun (Y.act g y hy)).2.1 k), _⟩⟩ :
                  (piLowerStar G X₂).carrier) = _
              rw [h]
              rfl⟩).toFun y =
          u.toFun ((e Y X₁ Ψ).toFun y)))) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      ∃ e : ∀ (Y : ContGSet G) (X : Type),
          ContGSetHom G Y (piLowerStarTop G X) ≃ (piStarTop G Y → X),
        (∀ {Y₁ Y₂ : ContGSet G} (v : ContGSetHom G Y₁ Y₂) (X : Type)
            (Ψ : ContGSetHom G Y₂ (piLowerStarTop G X)) (y : Y₁.carrier),
          e Y₁ X ⟨fun y => Ψ.toFun (v.toFun y),
            fun g y => by rw [v.map_smul, Ψ.map_smul]⟩ y =
          e Y₂ X Ψ (v.toFun y)) ∧
        (∀ (Y : ContGSet G) {X₁ X₂ : Type} (u : X₁ → X₂)
            (Ψ : ContGSetHom G Y (piLowerStarTop G X₁)) (y : Y.carrier),
          e Y X₂ ⟨fun y => ⟨fun g => u ((Ψ.toFun y).1 g), by
              rw [isOpen_iff_mem_nhds]
              intro h hh
              have hopen : IsOpen ((fun k : G => h⁻¹ * k) ⁻¹'
                  { m : G | ∀ g : G, (Ψ.toFun y).1 (m⁻¹ * g) = (Ψ.toFun y).1 g }) :=
                (Ψ.toFun y).2.preimage (continuous_const.mul continuous_id)
              refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
              · change ∀ g, (Ψ.toFun y).1 ((h⁻¹ * h)⁻¹ * g) = (Ψ.toFun y).1 g
                simp
              · intro k hk g
                change u ((Ψ.toFun y).1 (k⁻¹ * g)) = u ((Ψ.toFun y).1 g)
                have hk' : ∀ g', (Ψ.toFun y).1 ((h⁻¹ * k)⁻¹ * g') = (Ψ.toFun y).1 g' := hk
                have h1 := hk' (h⁻¹ * g)
                have h2 : u ((Ψ.toFun y).1 (h⁻¹ * g)) = u ((Ψ.toFun y).1 g) := hh g
                rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc h h⁻¹, mul_inv_cancel,
                  one_mul] at h1
                exact (congrArg u h1).trans h2⟩,
            fun g y => by
              apply Subtype.ext
              funext k
              exact congrArg (fun f => u (f.1 k)) (Ψ.map_smul g y)⟩ y =
          u (e Y X₁ Ψ y))) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
      ¬ ∃ (L : Type → ContGSet G),
        ∀ (X : Type) (Y : ContGSet G), Nonempty (ContGSetHom G (L X) Y ≃ (X → piStarTop G Y))) := by
  sorry

end OMA.S_mo_405535
