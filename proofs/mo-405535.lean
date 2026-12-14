import OMAStatements.S_mo_405535
import Mathlib

open OMA.S_mo_405535

namespace OMA.P_mo_405535

theorem bundle_ext {A : Type} {X Y : BundleOver A} {f g : BundleHom X Y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem hom_ext {G : SmallGroupoid} {X Y : GAction G} {f g : GActionHom X Y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have he : f = g := bundle_ext h
      subst g
      rfl

theorem comp_congr (G : SmallGroupoid) {a b c d : G.G₁}
    {e : G.d₀ a = G.d₁ b} {e' : G.d₀ c = G.d₁ d}
    (ha : a = c) (hb : b = d) : G.comp a b e = G.comp c d e' := by
  subst c; subst d; rfl

theorem act_congr {G : SmallGroupoid} (Y : GAction G) {a b : G.G₁}
    {x y : Y.carrier} {e : Y.proj x = G.d₀ a} {e' : Y.proj y = G.d₀ b}
    (ha : a = b) (hb : x = y) : Y.act a x e = Y.act b y e' := by
  subst b; subst y; rfl

theorem inverse_of (G : SmallGroupoid) (a b : G.G₁)
    (e : G.d₀ a = G.d₁ b) (he : G.comp a b e = G.id (G.d₀ b)) :
    a = G.inv b := by
  calc
    a = G.comp a (G.id (G.d₀ a)) (G.d₁_id _).symm := (G.comp_id_right a).symm
    _ = G.comp a (G.comp b (G.inv b) (G.d₁_inv b).symm)
        (e.trans (G.d₁_comp _ _ _).symm) :=
      comp_congr G rfl (by rw [G.comp_inv_right, e])
    _ = G.comp (G.comp a b e) (G.inv b)
        ((G.d₀_comp _ _ _).trans (G.d₁_inv b).symm) :=
      (G.comp_assoc a b (G.inv b) e (G.d₁_inv b).symm).symm
    _ = G.comp (G.id (G.d₁ (G.inv b))) (G.inv b) (G.d₀_id _) :=
      comp_congr G (by rw [he, G.d₁_inv]) rfl
    _ = G.inv b := G.comp_id_left _

theorem inv_inv (G : SmallGroupoid) (a : G.G₁) : G.inv (G.inv a) = a :=
  (inverse_of G a (G.inv a) (G.d₁_inv a).symm
    (by rw [G.comp_inv_right, G.d₀_inv])).symm

theorem inv_id (G : SmallGroupoid) (a : G.G₀) : G.inv (G.id a) = G.id a := by
  symm
  apply inverse_of G (G.id a) (G.id a) ((G.d₀_id a).trans (G.d₁_id a).symm)
  calc
    _ = G.comp (G.id (G.d₁ (G.id a))) (G.id a) (G.d₀_id _) :=
      comp_congr G (congrArg G.id (G.d₁_id a).symm) rfl
    _ = G.id a := G.comp_id_left _
    _ = _ := congrArg G.id (G.d₀_id a).symm

theorem inv_comp (G : SmallGroupoid) (h g : G.G₁) (e : G.d₀ h = G.d₁ g) :
    G.inv (G.comp h g e) =
      G.comp (G.inv g) (G.inv h) ((G.d₀_inv g).trans (e.symm.trans (G.d₁_inv h).symm)) := by
  symm
  refine inverse_of G _ _ (by rw [G.d₀_comp, G.d₀_inv, G.d₁_comp]) ?_
  rw [G.comp_assoc (G.inv g) (G.inv h) (G.comp h g e)
    ((G.d₀_inv g).trans (e.symm.trans (G.d₁_inv h).symm))
    ((G.d₀_inv h).trans (G.d₁_comp h g e).symm)]
  have hs : G.comp (G.inv h) (G.comp h g e)
      ((G.d₀_inv h).trans (G.d₁_comp h g e).symm) = g := by
    rw [← G.comp_assoc (G.inv h) h g (G.d₀_inv h) e]
    calc
      _ = G.comp (G.id (G.d₁ g)) g (G.d₀_id _) :=
        comp_congr G (by rw [G.comp_inv_left, e]) rfl
      _ = g := G.comp_id_left _
  calc
    _ = G.comp (G.inv g) g (G.d₀_inv g) := comp_congr G rfl hs
    _ = _ := by rw [G.comp_inv_left, G.d₀_comp]

def leftEquiv (G : SmallGroupoid) (X : BundleOver G.G₀) (Y : GAction G) :
    GActionHom (piLowerShriek G X) Y ≃ BundleHom X (piStar G Y) where
  toFun F :=
    ⟨fun x => F.toFun ⟨(G.id (X.proj x), x), (G.d₀_id _).symm⟩,
      fun x => (F.proj_comp _).trans (G.d₁_id _)⟩
  invFun f :=
    ⟨⟨fun p => Y.act p.1.1 (f.toFun p.1.2) ((f.proj_comp _).trans p.2),
      fun p => Y.proj_act _ _ _⟩,
      fun g p hp => Y.act_comp g p.1.1 _ hp.symm _⟩
  left_inv F := by
    apply hom_ext
    funext p
    have h := F.map_act p.1.1 ⟨(G.id (X.proj p.1.2), p.1.2), (G.d₀_id _).symm⟩
      ((G.d₁_id _).trans p.2)
    have he : (piLowerShriek G X).act p.1.1
        ⟨(G.id (X.proj p.1.2), p.1.2), (G.d₀_id _).symm⟩
        ((G.d₁_id _).trans p.2) = p := by
      apply Subtype.ext
      apply Prod.ext
      · change G.comp p.1.1 (G.id (X.proj p.1.2)) _ = p.1.1
        calc
          _ = G.comp p.1.1 (G.id (G.d₀ p.1.1)) (G.d₁_id _).symm :=
            comp_congr G rfl (congrArg G.id p.2)
          _ = _ := G.comp_id_right _
      · rfl
    exact h.symm.trans (congrArg F.toFun he)
  right_inv f := by
    apply bundle_ext
    funext x
    let y : Y.carrier := f.toFun x
    change Y.act (G.id (X.proj x)) y _ = y
    calc
      _ = Y.act (G.id (Y.proj y)) y (G.d₀_id _).symm :=
        act_congr Y (congrArg G.id (f.proj_comp x).symm) rfl
      _ = _ := Y.act_id y

theorem sigma_ext (G : SmallGroupoid) (X : BundleOver G.G₀)
    (p q : Sigma (DirectImageFiber G X)) (e : p.1 = q.1)
    (h : ∀ g (hg₁ : G.d₁ g = p.1) (hg₂ : G.d₁ g = q.1),
      p.2.1 ⟨g, hg₁⟩ = q.2.1 ⟨g, hg₂⟩) : p = q := by
  obtain ⟨a,s⟩ := p
  obtain ⟨b,t⟩ := q
  dsimp at e h
  subst b
  congr 1
  apply Subtype.ext
  funext g
  exact h g.1 g.2 g.2

def ev (G : SmallGroupoid) (X : BundleOver G.G₀)
    (p : (piLowerStar G X).carrier) : X.carrier :=
  p.2.1 ⟨G.id p.1, G.d₁_id _⟩

theorem ev_act (G : SmallGroupoid) (X : BundleOver G.G₀)
    (h : G.G₁) (p : (piLowerStar G X).carrier) (hp : p.1 = G.d₀ h) :
    ev G X ((piLowerStar G X).act h p hp) =
      p.2.1 ⟨G.inv h, (G.d₁_inv h).trans hp.symm⟩ := by
  apply congrArg p.2.1
  apply Subtype.ext
  change G.comp (G.inv h) (G.id (G.d₁ h)) _ = G.inv h
  calc
    _ = G.comp (G.inv h) (G.id (G.d₀ (G.inv h))) (G.d₁_id _).symm :=
      comp_congr G rfl (congrArg G.id (G.d₀_inv h).symm)
    _ = _ := G.comp_id_right _

def rightEquiv (G : SmallGroupoid) (Y : GAction G) (X : BundleOver G.G₀) :
    GActionHom Y (piLowerStar G X) ≃ BundleHom (piStar G Y) X where
  toFun F :=
    ⟨fun y => ev G X (F.toFun y),
      fun y => ((F.toFun y).2.2 _).trans ((G.d₀_id _).trans (F.proj_comp y))⟩
  invFun f :=
    ⟨⟨fun y => ⟨Y.proj y, ⟨fun g => f.toFun (Y.act (G.inv g.1) y
      (g.2.symm.trans (G.d₀_inv g.1).symm)),
      fun g => (f.proj_comp _).trans ((Y.proj_act _ _ _).trans (G.d₁_inv _))⟩⟩,
      fun y => rfl⟩,
      fun h y hy => by
        apply sigma_ext G X _ _ (Y.proj_act h y hy)
        intro k hk₁ hk₂
        change f.toFun (Y.act (G.inv k) (Y.act h y hy) _) =
          f.toFun (Y.act (G.inv (G.comp (G.inv h) k _)) y _)
        apply congrArg f.toFun
        rw [← Y.act_comp (G.inv k) h y ((G.d₀_inv k).trans hk₂) hy]
        apply act_congr Y _ rfl
        calc
          _ = G.comp (G.inv k) (G.inv (G.inv h)) _ :=
            comp_congr G rfl (inv_inv G h).symm
          _ = _ := (inv_comp G (G.inv h) k _).symm⟩
  left_inv F := by
    apply hom_ext
    funext y
    apply sigma_ext G X _ _ (F.proj_comp y).symm
    intro k hk₁ hk₂
    change G.d₁ k = Y.proj y at hk₁
    have hy : Y.proj y = G.d₀ (G.inv k) := hk₁.symm.trans (G.d₀_inv k).symm
    have hp : (F.toFun y).1 = G.d₀ (G.inv k) := (F.proj_comp y).trans hy
    change ev G X (F.toFun (Y.act (G.inv k) y hy)) =
      (F.toFun y).2.1 ⟨k, hk₂⟩
    calc
      _ = ev G X ((piLowerStar G X).act (G.inv k) (F.toFun y) hp) :=
        congrArg (ev G X) (F.map_act (G.inv k) y hy)
      _ = (F.toFun y).2.1 ⟨G.inv (G.inv k), (G.d₁_inv _).trans hp.symm⟩ :=
        ev_act G X (G.inv k) (F.toFun y) hp
      _ = _ := congrArg (F.toFun y).2.1 (Subtype.ext (inv_inv G k))
  right_inv f := by
    apply bundle_ext
    funext y
    change f.toFun (Y.act (G.inv (G.id (Y.proj y))) y _) = f.toFun y
    let f' : Y.carrier → X.carrier := f.toFun
    apply congrArg f'
    let z : Y.carrier := y
    change Y.act (G.inv (G.id (Y.proj z))) z _ = z
    calc
      _ = Y.act (G.id (Y.proj z)) z (G.d₀_id _).symm :=
        act_congr Y (inv_id G _) rfl
      _ = _ := Y.act_id z

theorem topHom_ext {G : Type} [Group G] [TopologicalSpace G] {Y Z : ContGSet G}
    {f g : ContGSetHom G Y Z} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

def topEquiv (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Y : ContGSet G) (X : Type) :
    ContGSetHom G Y (piLowerStarTop G X) ≃ (piStarTop G Y → X) where
  toFun F y := (F.toFun y).1 1
  invFun f :=
    ⟨fun y => ⟨fun g => f (Y.smul g⁻¹ y), by
      rw [isOpen_iff_mem_nhds]
      intro h hh
      have ho := (Y.isOpen_stab y).preimage (continuous_const.mul continuous_id :
          Continuous (fun k : G => h⁻¹ * k))
      refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
      · change Y.smul (h⁻¹ * h) y = y
        simp [Y.one_smul]
      · intro k hk g
        change Y.smul (h⁻¹ * k) y = y at hk
        change f (Y.smul (k⁻¹ * g)⁻¹ y) = f (Y.smul g⁻¹ y)
        have hky := congrArg (Y.smul h) hk
        rw [← Y.mul_smul] at hky
        simp [← mul_assoc] at hky
        simpa [mul_inv_rev, Y.mul_smul, hky] using hh g⟩,
      fun g y => by
        apply Subtype.ext
        funext k
        change f (Y.smul k⁻¹ (Y.smul g y)) = f (Y.smul (g⁻¹ * k)⁻¹ y)
        simp [mul_inv_rev, Y.mul_smul]⟩
  left_inv F := by
    apply topHom_ext
    funext y
    apply Subtype.ext
    funext g
    have h := congrArg (fun a : (piLowerStarTop G X).carrier => a.1 1) (F.map_smul g⁻¹ y)
    change (F.toFun (Y.smul g⁻¹ y)).1 1 = (F.toFun y).1 ((g⁻¹)⁻¹ * 1) at h
    simpa using h
  right_inv f := by
    funext y
    change Y.carrier at y
    change f (Y.smul (1 : G)⁻¹ y) = f y
    let f' : Y.carrier → X := f
    exact congrArg f' (by rw [inv_one]; exact Y.one_smul y)


end OMA.P_mo_405535

open OMA.P_mo_405535

theorem OMA.solution : type_of% @OMA.S_mo_405535.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G
    refine ⟨⟨leftEquiv G, ?_, ?_⟩, ?_⟩
    · intro X₁ X₂ u Y Φ x
      change Φ.toFun ⟨(G.id (X₁.proj x), u.toFun x), _⟩ =
        Φ.toFun ⟨(G.id (X₂.proj (u.toFun x)), u.toFun x), _⟩
      apply congrArg Φ.toFun
      apply Subtype.ext
      exact Prod.ext (congrArg G.id (u.proj_comp x).symm) rfl
    · intros
      rfl
    · exact ⟨rightEquiv G, by intros; rfl, by intros; rfl⟩
  · intro G _ _ _
    exact ⟨topEquiv G, by intros; rfl, by intros; rfl⟩
  · let H := Multiplicative ℤ
    let G := ℕ → H
    refine ⟨G, inferInstance, inferInstance, inferInstance, ?_⟩
    rintro ⟨L, hL⟩
    have hx : Nonempty (L PUnit).carrier := by
      by_contra hn
      let E : ContGSet G :=
        { carrier := Empty
          smul := fun _ x => x
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl
          isOpen_stab := fun x => x.elim }
      let F : ContGSetHom G (L PUnit) E :=
        ⟨fun x => (hn ⟨x⟩).elim, fun _ x => (hn ⟨x⟩).elim⟩
      obtain ⟨e⟩ := hL PUnit E
      exact Empty.elim (e F PUnit.unit)
    obtain ⟨x⟩ := hx
    obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.mp ((L PUnit).isOpen_stab x) 1
      ((L PUnit).one_smul x)
    obtain ⟨n, hn⟩ := I.exists_notMem
    let k : G := fun i => if i = n then Multiplicative.ofAdd (1 : ℤ) else 1
    have hk : (L PUnit).smul k x = x := hs (by
      intro i hi
      have hne : i ≠ n := fun he => hn (he ▸ hi)
      simpa [k, hne] using (hu i hi).2)
    let Y : ContGSet G :=
      { carrier := H
        smul := fun g a => g n * a
        one_smul := fun a => one_mul a
        mul_smul := fun g h a => mul_assoc (g n) (h n) a
        isOpen_stab := fun a => by
          change IsOpen ((fun g : ℕ → H => g n) ⁻¹' { t : H | t * a = a })
          exact (isOpen_discrete { t : H | t * a = a }).preimage (continuous_apply n) }
    obtain ⟨e⟩ := hL PUnit Y
    let F := e.symm (fun _ => (1 : H))
    have he := F.map_smul k x
    rw [hk] at he
    change F.toFun x = k n * F.toFun x at he
    have hkn : k n = 1 := mul_right_cancel (he.symm.trans (one_mul _).symm)
    change Multiplicative.ofAdd (if n = n then (1 : ℤ) else 0) = 1 at hkn
    simpa using hkn
