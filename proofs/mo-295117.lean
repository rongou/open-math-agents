import OMAStatements.S_mo_295117

namespace OMA.S_mo_295117.Proof
open OMA.S_mo_295117

/-! # Proof of MathOverflow 295117

Constructive, choice-free proof of `OMA.S_mo_295117.main`:
1. Coend formula for left Kan extension and adjunction `f_! ⊣ f^*` for arbitrary `C, D, M`.
2. Full simplicial identities, `π₀ ≃ TypeCoend`, extra-degeneracy resolution of representables,
   and functoriality + levelwise homotopy invariance of the two-sided bar construction.
3. Explicit chain-complex witness on the walking span showing failure of naive coends and
   quasi-isomorphism invariance of the normalized bar homotopy pushout.
4. Non-degenerate positive witness for `TypeCoend`.
-/

/-! ## Section 1: Clause 1 — Coend Formula for Left Kan Extension (`f_! ⊣ f^*`) -/

private theorem coendWedge_ext {C M : SmallCat} {G : ContraFunctor C}
    {X : CatFunctor C M} {Y : M.Obj} {w₁ w₂ : CoendWedge C M G X Y}
    (h : ∀ c g, w₁.app c g = w₂.app c g) : w₁ = w₂ := by
  cases w₁; cases w₂
  congr 1
  funext c g
  exact h c g

private theorem natTrans_ext {C D : SmallCat} {F G : CatFunctor C D}
    {α β : NatTrans F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β
  congr 1
  funext X
  exact h X

private theorem clause1_kan_adjunction
    (C D M : SmallCat) (f : CatFunctor C D) (X : CatFunctor C M)
    (E : D.Obj → M.Obj)
    (hE : ∀ d : D.Obj, IsCoend C M (repContra f d) X (E d)) :
    ∃ (lan : CatFunctor D M),
      (∀ d, lan.obj d = E d) ∧
      (∀ Y : CatFunctor D M,
        Nonempty (Equiv (NatTrans lan Y) (NatTrans X (compFunctor Y f)))) := by
  let postWedge : {d₁ d₂ : D.Obj} → D.Hom d₁ d₂ →
      CoendWedge C M (repContra f d₁) X (E d₂) := fun {d₁ d₂} v =>
    { app := fun c g => (hE d₂).unit.app c (D.comp v g)
      dinatural := fun {c₀ c₁} u g => by
        change D.Hom (f.obj c₁) d₁ at g
        show (hE d₂).unit.app c₀ (D.comp v (D.comp g (f.map u))) =
          M.comp ((hE d₂).unit.app c₁ (D.comp v g)) (X.map u)
        rw [← D.comp_assoc]
        exact (hE d₂).unit.dinatural u (D.comp v g) }
  let lanMap : {d₁ d₂ : D.Obj} → D.Hom d₁ d₂ → M.Hom (E d₁) (E d₂) :=
    fun {d₁ d₂} v => ((hE d₁).univ (E d₂)).invFun (postWedge v)
  have hlanMap_app : ∀ {d₁ d₂ : D.Obj} (v : D.Hom d₁ d₂) (c : C.Obj) (g : D.Hom (f.obj c) d₁),
      M.comp (lanMap v) ((hE d₁).unit.app c g) = (hE d₂).unit.app c (D.comp v g) := by
    intro d₁ d₂ v c g
    have h1 : (hE d₁).unit.postComp (lanMap v) = postWedge v := by
      rw [← (hE d₁).univ_toFun (E d₂) (lanMap v)]
      exact ((hE d₁).univ (E d₂)).right_inv (postWedge v)
    exact congrFun (congrFun (congrArg CoendWedge.app h1) c) g
  have huniv_inj : ∀ {d : D.Obj} {Y : M.Obj} (h₁ h₂ : M.Hom (E d) Y),
      (∀ (c : C.Obj) (g : D.Hom (f.obj c) d), M.comp h₁ ((hE d).unit.app c g) = M.comp h₂ ((hE d).unit.app c g)) →
      h₁ = h₂ := by
    intro d Y h₁ h₂ h
    have hw : (hE d).unit.postComp h₁ = (hE d).unit.postComp h₂ :=
      coendWedge_ext h
    rw [← (hE d).univ_toFun Y h₁, ← (hE d).univ_toFun Y h₂] at hw
    have h3 := congrArg ((hE d).univ Y).invFun hw
    have hl1 := ((hE d).univ Y).left_inv h₁
    have hl2 := ((hE d).univ Y).left_inv h₂
    exact hl1.symm.trans (h3.trans hl2)
  let lan : CatFunctor D M := {
    obj := E
    map := lanMap
    map_id := fun d => huniv_inj _ _ (fun c g => by
      rw [hlanMap_app, D.id_comp, M.id_comp])
    map_comp := fun {d₁ d₂ d₃} w v => huniv_inj _ _ (fun c g => by
      rw [hlanMap_app, M.comp_assoc, hlanMap_app, hlanMap_app, D.comp_assoc])
  }
  refine ⟨lan, fun _ => rfl, fun Y => ⟨?_⟩⟩
  let toFun : NatTrans lan Y → NatTrans X (compFunctor Y f) := fun α =>
    { app := fun c => M.comp (α.app (f.obj c)) ((hE (f.obj c)).unit.app c (D.id (f.obj c)))
      naturality := fun {c₀ c₁} u => by
        show M.comp (M.comp (α.app (f.obj c₁)) ((hE (f.obj c₁)).unit.app c₁ (D.id (f.obj c₁)))) (X.map u) =
          M.comp (Y.map (f.map u)) (M.comp (α.app (f.obj c₀)) ((hE (f.obj c₀)).unit.app c₀ (D.id (f.obj c₀))))
        rw [M.comp_assoc, ← (hE (f.obj c₁)).unit.dinatural u (D.id (f.obj c₁))]
        have hcomp : (repContra f (f.obj c₁)).map u (D.id (f.obj c₁)) = D.comp (f.map u) (D.id (f.obj c₀)) := by
          show D.comp (D.id (f.obj c₁)) (f.map u) = D.comp (f.map u) (D.id (f.obj c₀))
          rw [D.id_comp, D.comp_id]
        rw [hcomp, ← hlanMap_app (f.map u) c₀ (D.id (f.obj c₀)), ← M.comp_assoc]
        have hnat := α.naturality (f.map u)
        rw [hnat, M.comp_assoc] }
  let wedgeOfNat : NatTrans X (compFunctor Y f) → (d : D.Obj) →
      CoendWedge C M (repContra f d) X (Y.obj d) := fun β d =>
    { app := fun c g => M.comp (Y.map g) (β.app c)
      dinatural := fun {c₀ c₁} u g => by
        change D.Hom (f.obj c₁) d at g
        have hnat : M.comp (β.app c₁) (X.map u) = M.comp (Y.map (f.map u)) (β.app c₀) :=
          β.naturality u
        show M.comp (Y.map (D.comp g (f.map u))) (β.app c₀) =
          M.comp (M.comp (Y.map g) (β.app c₁)) (X.map u)
        rw [Y.map_comp]
        exact (M.comp_assoc (Y.map g) (Y.map (f.map u)) (β.app c₀)).trans
          ((congrArg (M.comp (Y.map g)) hnat.symm).trans
            (M.comp_assoc (Y.map g) (β.app c₁) (X.map u)).symm) }
  let invFun : NatTrans X (compFunctor Y f) → NatTrans lan Y := fun β =>
    { app := fun d => ((hE d).univ (Y.obj d)).invFun (wedgeOfNat β d)
      naturality := fun {d₁ d₂} v => huniv_inj _ _ (fun c g => by
        have hinv : ∀ (d : D.Obj) (c' : C.Obj) (g' : D.Hom (f.obj c') d),
            M.comp (((hE d).univ (Y.obj d)).invFun (wedgeOfNat β d)) ((hE d).unit.app c' g') =
              M.comp (Y.map g') (β.app c') := by
          intro d c' g'
          have h1 : (hE d).unit.postComp (((hE d).univ (Y.obj d)).invFun (wedgeOfNat β d)) =
              wedgeOfNat β d := by
            rw [← (hE d).univ_toFun (Y.obj d)]
            exact ((hE d).univ (Y.obj d)).right_inv (wedgeOfNat β d)
          exact congrFun (congrFun (congrArg CoendWedge.app h1) c') g'
        rw [M.comp_assoc]
        show M.comp (((hE d₂).univ (Y.obj d₂)).invFun (wedgeOfNat β d₂)) (M.comp (lanMap v) ((hE d₁).unit.app c g)) =
          M.comp (M.comp (Y.map v) (((hE d₁).univ (Y.obj d₁)).invFun (wedgeOfNat β d₁))) ((hE d₁).unit.app c g)
        rw [hlanMap_app, hinv d₂ c (D.comp v g), M.comp_assoc, hinv d₁ c g, Y.map_comp]
        exact M.comp_assoc (Y.map v) (Y.map g) (β.app c)) }
  refine {
    toFun := toFun
    invFun := invFun
    left_inv := fun α => natTrans_ext (fun d => huniv_inj _ _ (fun c g => by
      have hinv : (hE d).unit.postComp ((invFun (toFun α)).app d) = wedgeOfNat (toFun α) d := by
        rw [← (hE d).univ_toFun (Y.obj d)]
        exact ((hE d).univ (Y.obj d)).right_inv (wedgeOfNat (toFun α) d)
      have happ : M.comp ((invFun (toFun α)).app d) ((hE d).unit.app c g) =
          M.comp (Y.map g) (M.comp (α.app (f.obj c)) ((hE (f.obj c)).unit.app c (D.id (f.obj c)))) :=
        congrFun (congrFun (congrArg CoendWedge.app hinv) c) g
      rw [happ, ← M.comp_assoc, ← α.naturality g, M.comp_assoc]
      show M.comp (α.app d) (M.comp (lanMap g) ((hE (f.obj c)).unit.app c (D.id (f.obj c)))) =
        M.comp (α.app d) ((hE d).unit.app c g)
      rw [hlanMap_app, D.comp_id]))
    right_inv := fun β => natTrans_ext (fun c => by
      have hinv : (hE (f.obj c)).unit.postComp ((invFun β).app (f.obj c)) =
          wedgeOfNat β (f.obj c) := by
        rw [← (hE (f.obj c)).univ_toFun (Y.obj (f.obj c))]
        exact ((hE (f.obj c)).univ (Y.obj (f.obj c))).right_inv (wedgeOfNat β (f.obj c))
      have happ : M.comp ((invFun β).app (f.obj c)) ((hE (f.obj c)).unit.app c (D.id (f.obj c))) =
          M.comp (Y.map (D.id (f.obj c))) (β.app c) :=
        congrFun (congrFun (congrArg CoendWedge.app hinv) c) (D.id (f.obj c))
      show M.comp ((invFun β).app (f.obj c)) ((hE (f.obj c)).unit.app c (D.id (f.obj c))) = β.app c
      rw [happ, Y.map_id]
      exact M.id_comp (β.app c))
  }

/-! ## Section 2: Clause 2 — Two-Sided Bar Construction (Homotopy Coend) -/

private theorem homCast_heq {C : SmallCat} {X Y X' Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    HEq (homCast hX hY f) f := by
  cases hX; cases hY; exact HEq.rfl

private theorem eq_ndrec_heq {α : Type} {P : α → Type} {a b : α} (x : P a) (h : a = b) :
    HEq (Eq.ndrec (motive := P) x h) x := by
  cases h; exact HEq.rfl

private theorem barElem_ext_heq {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    {b₁ b₂ : BarElem C G X n}
    (hobj : ∀ i, b₁.obj i = b₂.obj i)
    (hmor : ∀ i, HEq (b₁.mor i) (b₂.mor i))
    (hg : HEq b₁.g b₂.g)
    (hx : HEq b₁.x b₂.x) :
    b₁ = b₂ := by
  cases b₁; cases b₂
  have ho : _ = _ := funext hobj
  dsimp only at ho hmor hg hx
  subst ho
  congr 1
  · funext i; exact eq_of_heq (hmor i)
  · exact eq_of_heq hg
  · exact eq_of_heq hx

private theorem barFace_obj {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) (i : Fin (n + 1)) :
    (barFace k b).obj i =
      if i.1 < k.1 then b.obj ⟨i.1, by omega⟩ else b.obj ⟨i.1 + 1, by omega⟩ := by
  unfold barFace
  by_cases hk0 : k.1 = 0
  · rw [dif_pos hk0]
    have hlt : ¬(i.1 < k.1) := by omega
    rw [if_neg hlt]
  · rw [dif_neg hk0]
    by_cases hkn : k.1 = n + 1
    · rw [dif_pos hkn]
      have hlt : i.1 < k.1 := by have := i.2; omega
      rw [if_pos hlt]
    · rw [dif_neg hkn]

private theorem barFace_mor_lt {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) (i : Fin n) (hlt : i.1 + 1 < k.1) :
    HEq ((barFace k b).mor i) (b.mor ⟨i.1, by omega⟩) := by
  unfold barFace
  have hk0 : k.1 ≠ 0 := by omega
  rw [dif_neg hk0]
  by_cases hkn : k.1 = n + 1
  · rw [dif_pos hkn]
  · rw [dif_neg hkn]; dsimp only; simp only [dif_pos hlt]; exact homCast_heq _ _ _

private theorem barFace_mor_eq {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) (i : Fin n) (heq : i.1 + 1 = k.1) :
    HEq ((barFace k b).mor i) (C.comp (b.mor ⟨i.1 + 1, by omega⟩) (b.mor ⟨i.1, by omega⟩)) := by
  unfold barFace
  have hk0 : k.1 ≠ 0 := by omega
  have hkn : k.1 ≠ n + 1 := by have := i.2; omega
  rw [dif_neg hk0, dif_neg hkn]; dsimp only
  have hnl : ¬(i.1 + 1 < k.1) := by omega
  simp only [dif_neg hnl, dif_pos heq]
  exact homCast_heq _ _ _

private theorem barFace_mor_gt {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) (i : Fin n) (hgt : k.1 < i.1 + 1) :
    HEq ((barFace k b).mor i) (b.mor ⟨i.1 + 1, by omega⟩) := by
  unfold barFace
  by_cases hk0 : k.1 = 0
  · rw [dif_pos hk0]
  · have hkn : k.1 ≠ n + 1 := by have := i.2; omega
    rw [dif_neg hk0, dif_neg hkn]; dsimp only
    have hnl : ¬(i.1 + 1 < k.1) := by omega
    have hne : i.1 + 1 ≠ k.1 := by omega
    simp only [dif_neg hnl, dif_neg hne]
    exact homCast_heq _ _ _

private theorem barFace_g_lt {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) (hkn : k.1 < n + 1) :
    HEq (barFace k b).g b.g := by
  unfold barFace
  by_cases hk0 : k.1 = 0
  · rw [dif_pos hk0]
  · rw [dif_neg hk0, dif_neg (by omega)]; exact eq_ndrec_heq _ _

private theorem barFace_g_eq {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) (hkn : k.1 = n + 1) :
    HEq (barFace k b).g (G.map (b.mor ⟨n, by omega⟩) b.g) := by
  unfold barFace
  have hk0 : k.1 ≠ 0 := by omega
  rw [dif_neg hk0, dif_pos hkn]

private theorem barFace_x_gt {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) (hk0 : 0 < k.1) :
    HEq (barFace k b).x b.x := by
  unfold barFace
  rw [dif_neg (by omega)]
  by_cases hkn : k.1 = n + 1
  · rw [dif_pos hkn]
  · rw [dif_neg hkn]; exact eq_ndrec_heq _ _

private theorem barFace_x_eq {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 2)) (b : BarElem C G X (n + 1)) (hk0 : k.1 = 0) :
    HEq (barFace k b).x (X.map (b.mor ⟨0, by omega⟩) b.x) := by
  unfold barFace
  rw [dif_pos hk0]

private theorem comp_heq {C : SmallCat} {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C.Obj}
    {g₁ : C.Hom Y₁ Z₁} {f₁ : C.Hom X₁ Y₁}
    {g₂ : C.Hom Y₂ Z₂} {f₂ : C.Hom X₂ Y₂}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (hg : HEq g₁ g₂) (hf : HEq f₁ f₂) :
    HEq (C.comp g₁ f₁) (C.comp g₂ f₂) := by
  subst hX; subst hY; subst hZ
  cases eq_of_heq hg; cases eq_of_heq hf; exact HEq.rfl

private theorem cov_map_heq {C : SmallCat} {X : CovFunctor C} {A₁ B₁ A₂ B₂ : C.Obj}
    {u₁ : C.Hom A₁ B₁} {u₂ : C.Hom A₂ B₂} {x₁ : X.obj A₁} {x₂ : X.obj A₂}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hu : HEq u₁ u₂) (hx : HEq x₁ x₂) :
    HEq (X.map u₁ x₁) (X.map u₂ x₂) := by
  subst hA; subst hB; cases eq_of_heq hu; cases eq_of_heq hx; exact HEq.rfl

private theorem contra_map_heq {C : SmallCat} {G : ContraFunctor C} {A₁ B₁ A₂ B₂ : C.Obj}
    {u₁ : C.Hom A₁ B₁} {u₂ : C.Hom A₂ B₂} {g₁ : G.obj B₁} {g₂ : G.obj B₂}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hu : HEq u₁ u₂) (hg : HEq g₁ g₂) :
    HEq (G.map u₁ g₁) (G.map u₂ g₂) := by
  subst hA; subst hB; cases eq_of_heq hu; cases eq_of_heq hg; exact HEq.rfl

private theorem fin_congr_heq {α : Nat → Type} {n : Nat} (f : (i : Fin n) → α i.1)
    {i j : Fin n} (h : i.1 = j.1) : HEq (f i) (f j) := by
  have hij : i = j := Fin.ext h
  subst hij; exact HEq.rfl

private theorem barFace_barFace
    (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1)
    (b : BarElem C G X (n + 2)) :
    barFace i (barFace j b) =
      barFace ⟨j.1 - 1, by have := j.2; omega⟩ (barFace ⟨i.1, by have := i.2; omega⟩ b) := by
  have hi_lt : i.1 < n + 2 := i.2
  have hj_lt : j.1 < n + 3 := j.2
  let i' : Fin (n + 3) := ⟨i.1, by omega⟩
  let j' : Fin (n + 2) := ⟨j.1 - 1, by omega⟩
  have hi' : i'.1 = i.1 := rfl
  have hj' : j'.1 = j.1 - 1 := rfl
  apply barElem_ext_heq
  · intro m
    have hm_lt : m.1 < n + 1 := m.2
    by_cases h1 : m.1 < i.1
    · rw [barFace_obj, if_pos h1, barFace_obj, if_pos (by dsimp only; omega)]
      rw [barFace_obj, if_pos (by dsimp only; omega), barFace_obj, if_pos (by dsimp only; omega)]
    · by_cases h2 : m.1 + 1 < j.1
      · rw [barFace_obj, if_neg h1, barFace_obj, if_pos (by dsimp only; omega)]
        rw [barFace_obj, if_pos (by dsimp only; omega), barFace_obj, if_neg (by dsimp only; omega)]
      · rw [barFace_obj, if_neg h1, barFace_obj, if_neg (by dsimp only; omega)]
        rw [barFace_obj, if_neg (by dsimp only; omega), barFace_obj, if_neg (by dsimp only; omega)]
  · intro m
    have hm_lt : m.1 < n := m.2
    by_cases hm1 : m.1 + 1 < i.1
    · have h1 := barFace_mor_lt i (barFace j b) m hm1
      have h2 := barFace_mor_lt j b ⟨m.1, by omega⟩ (by dsimp only; omega)
      have h3 := barFace_mor_lt j' (barFace i' b) m (by omega)
      have h4 := barFace_mor_lt i' b ⟨m.1, by omega⟩ (by dsimp only; omega)
      exact h1.trans (h2.trans (h4.symm.trans h3.symm))
    · by_cases hm2 : m.1 + 1 = i.1
      · have h1 := barFace_mor_eq i (barFace j b) m hm2
        have h4 := barFace_mor_eq i' b ⟨m.1, by omega⟩ (by dsimp only; omega)
        by_cases hj : m.1 + 2 < j.1
        · have h3 := barFace_mor_lt j' (barFace i' b) m (by omega)
          have h2a := barFace_mor_lt j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
          have h2b := barFace_mor_lt j b ⟨m.1, by omega⟩ (by dsimp only; omega)
          have hc : HEq (C.comp ((barFace j b).mor ⟨m.1 + 1, by omega⟩) ((barFace j b).mor ⟨m.1, by omega⟩))
                        (C.comp (b.mor ⟨m.1 + 1, by omega⟩) (b.mor ⟨m.1, by omega⟩)) :=
            comp_heq (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                     (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                     (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                     h2a h2b
          exact h1.trans (hc.trans (h4.symm.trans h3.symm))
        · have hj_eq : m.1 + 2 = j.1 := by omega
          have h2a := barFace_mor_eq j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
          have h2b := barFace_mor_lt j b ⟨m.1, by omega⟩ (by dsimp only; omega)
          have h3' := barFace_mor_eq j' (barFace i' b) m (by omega)
          have h4a := barFace_mor_gt i' b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
          have h4b := barFace_mor_eq i' b ⟨m.1, by omega⟩ (by dsimp only; omega)
          have hcL : HEq (C.comp ((barFace j b).mor ⟨m.1 + 1, by omega⟩) ((barFace j b).mor ⟨m.1, by omega⟩))
                         (C.comp (C.comp (b.mor ⟨m.1 + 2, by omega⟩) (b.mor ⟨m.1 + 1, by omega⟩)) (b.mor ⟨m.1, by omega⟩)) :=
            comp_heq (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                     (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                     (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                     h2a h2b
          have hcR : HEq (C.comp ((barFace i' b).mor ⟨m.1 + 1, by omega⟩) ((barFace i' b).mor ⟨m.1, by omega⟩))
                         (C.comp (b.mor ⟨m.1 + 2, by omega⟩) (C.comp (b.mor ⟨m.1 + 1, by omega⟩) (b.mor ⟨m.1, by omega⟩))) :=
            comp_heq (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                     (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                     (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                     h4a h4b
          have hassoc : HEq (C.comp (C.comp (b.mor ⟨m.1 + 2, by omega⟩) (b.mor ⟨m.1 + 1, by omega⟩)) (b.mor ⟨m.1, by omega⟩))
                            (C.comp (b.mor ⟨m.1 + 2, by omega⟩) (C.comp (b.mor ⟨m.1 + 1, by omega⟩) (b.mor ⟨m.1, by omega⟩))) :=
            heq_of_eq (C.comp_assoc _ _ _)
          exact h1.trans (hcL.trans (hassoc.trans (hcR.symm.trans h3'.symm)))
      · have hgt_i : i.1 < m.1 + 1 := by omega
        have h1 := barFace_mor_gt i (barFace j b) m hgt_i
        by_cases hj1 : m.1 + 2 < j.1
        · have h2 := barFace_mor_lt j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
          have h3 := barFace_mor_lt j' (barFace i' b) m (by omega)
          have h4 := barFace_mor_gt i' b ⟨m.1, by omega⟩ (by dsimp only; omega)
          exact h1.trans (h2.trans (h4.symm.trans h3.symm))
        · by_cases hj2 : m.1 + 2 = j.1
          · have h2 := barFace_mor_eq j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
            have h3 := barFace_mor_eq j' (barFace i' b) m (by omega)
            have h4a := barFace_mor_gt i' b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
            have h4b := barFace_mor_gt i' b ⟨m.1, by omega⟩ (by dsimp only; omega)
            have hcR : HEq (C.comp ((barFace i' b).mor ⟨m.1 + 1, by omega⟩) ((barFace i' b).mor ⟨m.1, by omega⟩))
                           (C.comp (b.mor ⟨m.1 + 2, by omega⟩) (b.mor ⟨m.1 + 1, by omega⟩)) :=
              comp_heq (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                       (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                       (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                       h4a h4b
            exact h1.trans (h2.trans (hcR.symm.trans h3.symm))
          · have h2 := barFace_mor_gt j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
            have h3 := barFace_mor_gt j' (barFace i' b) m (by omega)
            have h4 := barFace_mor_gt i' b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
            exact h1.trans (h2.trans (h4.symm.trans h3.symm))
  · -- g component
    by_cases hjn : j.1 < n + 2
    · have h1 := barFace_g_lt i (barFace j b) (by omega)
      have h2 := barFace_g_lt j b hjn
      have h3 := barFace_g_lt j' (barFace i' b) (by omega)
      have h4 := barFace_g_lt i' b (by omega)
      exact h1.trans (h2.trans (h4.symm.trans h3.symm))
    · have hj_eq : j.1 = n + 2 := by omega
      have hj'_eq : j'.1 = n + 1 := by omega
      by_cases hin : i.1 < n + 1
      · have h1 := barFace_g_lt i (barFace j b) hin
        have h2 := barFace_g_eq j b hj_eq
        have h3 := barFace_g_eq j' (barFace i' b) hj'_eq
        have h4m := barFace_mor_gt i' b ⟨n, by omega⟩ (by dsimp only; omega)
        have h4g := barFace_g_lt i' b (by omega)
        have hmap : HEq (G.map ((barFace i' b).mor ⟨n, by omega⟩) (barFace i' b).g)
                        (G.map (b.mor ⟨n + 1, by omega⟩) b.g) :=
          contra_map_heq (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                         (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                         h4m h4g
        exact h1.trans (h2.trans (hmap.symm.trans h3.symm))
      · have hi_eq : i.1 = n + 1 := by omega
        have h1 := barFace_g_eq i (barFace j b) hi_eq
        have h2m := barFace_mor_lt j b ⟨n, by omega⟩ (by dsimp only; omega)
        have h2g := barFace_g_eq j b hj_eq
        have h3 := barFace_g_eq j' (barFace i' b) hj'_eq
        have h4m := barFace_mor_eq i' b ⟨n, by omega⟩ (by dsimp only; omega)
        have h4g := barFace_g_lt i' b (by omega)
        have hL : HEq (G.map ((barFace j b).mor ⟨n, by omega⟩) (barFace j b).g)
                      (G.map (b.mor ⟨n, by omega⟩) (G.map (b.mor ⟨n + 1, by omega⟩) b.g)) :=
          contra_map_heq (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                         (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                         h2m h2g
        have hR : HEq (G.map ((barFace i' b).mor ⟨n, by omega⟩) (barFace i' b).g)
                      (G.map (C.comp (b.mor ⟨n + 1, by omega⟩) (b.mor ⟨n, by omega⟩)) b.g) :=
          contra_map_heq (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                         (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                         h4m h4g
        have hmc : HEq (G.map (b.mor ⟨n, by omega⟩) (G.map (b.mor ⟨n + 1, by omega⟩) b.g))
                       (G.map (C.comp (b.mor ⟨n + 1, by omega⟩) (b.mor ⟨n, by omega⟩)) b.g) :=
          heq_of_eq (G.map_comp (b.mor ⟨n + 1, by omega⟩) (b.mor ⟨n, by omega⟩) b.g).symm
        exact h1.trans (hL.trans (hmc.trans (hR.symm.trans h3.symm)))
  · -- x component
    by_cases hi0 : 0 < i.1
    · have h1 := barFace_x_gt i (barFace j b) hi0
      have h2 := barFace_x_gt j b (by omega)
      have h3 := barFace_x_gt j' (barFace i' b) (by omega)
      have h4 := barFace_x_gt i' b (by omega)
      exact h1.trans (h2.trans (h4.symm.trans h3.symm))
    · have hi_eq : i.1 = 0 := by omega
      by_cases hj1 : 1 < j.1
      · have h1 := barFace_x_eq i (barFace j b) hi_eq
        have h2m := barFace_mor_lt j b ⟨0, by omega⟩ (by dsimp only; omega)
        have h2x := barFace_x_gt j b (by omega)
        have h3 := barFace_x_gt j' (barFace i' b) (by omega)
        have h4 := barFace_x_eq i' b (by omega)
        have hL : HEq (X.map ((barFace j b).mor ⟨0, by omega⟩) (barFace j b).x)
                      (X.map (b.mor ⟨0, by omega⟩) b.x) :=
          cov_map_heq (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                      (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                      h2m h2x
        exact h1.trans (hL.trans (h4.symm.trans h3.symm))
      · have hj_eq : j.1 = 1 := by omega
        have hj'_eq : j'.1 = 0 := by omega
        have h1 := barFace_x_eq i (barFace j b) hi_eq
        have h2m := barFace_mor_eq j b ⟨0, by omega⟩ (by dsimp only; omega)
        have h2x := barFace_x_gt j b (by omega)
        have h3 := barFace_x_eq j' (barFace i' b) hj'_eq
        have h4m := barFace_mor_gt i' b ⟨0, by omega⟩ (by dsimp only; omega)
        have h4x := barFace_x_eq i' b (by omega)
        have hL : HEq (X.map ((barFace j b).mor ⟨0, by omega⟩) (barFace j b).x)
                      (X.map (C.comp (b.mor ⟨1, by omega⟩) (b.mor ⟨0, by omega⟩)) b.x) :=
          cov_map_heq (by rw [barFace_obj]; dsimp only; rw [if_pos (by omega)])
                      (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                      h2m h2x
        have hR : HEq (X.map ((barFace i' b).mor ⟨0, by omega⟩) (barFace i' b).x)
                      (X.map (b.mor ⟨1, by omega⟩) (X.map (b.mor ⟨0, by omega⟩) b.x)) :=
          cov_map_heq (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                      (by rw [barFace_obj]; dsimp only; rw [if_neg (by omega)])
                      h4m h4x
        have hmc : HEq (X.map (C.comp (b.mor ⟨1, by omega⟩) (b.mor ⟨0, by omega⟩)) b.x)
                       (X.map (b.mor ⟨1, by omega⟩) (X.map (b.mor ⟨0, by omega⟩) b.x)) :=
          heq_of_eq (X.map_comp (b.mor ⟨1, by omega⟩) (b.mor ⟨0, by omega⟩) b.x)
        exact h1.trans (hL.trans (hmc.trans (hR.symm.trans h3.symm)))

private theorem barDegen_obj {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 1)) (b : BarElem C G X n) (i : Fin (n + 2)) :
    (barDegen k b).obj i =
      if h : i.1 ≤ k.1 then b.obj ⟨i.1, by have := k.2; omega⟩ else b.obj ⟨i.1 - 1, by have := i.2; omega⟩ := by
  rfl

private theorem barDegen_mor_lt {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 1)) (b : BarElem C G X n) (i : Fin (n + 1)) (hlt : i.1 < k.1) :
    HEq ((barDegen k b).mor i) (b.mor ⟨i.1, by have := k.2; omega⟩) := by
  unfold barDegen; dsimp only; simp only [dif_pos hlt]; exact homCast_heq _ _ _

private theorem barDegen_mor_eq {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 1)) (b : BarElem C G X n) (i : Fin (n + 1)) (heq : i.1 = k.1) :
    HEq ((barDegen k b).mor i) (C.id (b.obj i)) := by
  unfold barDegen; dsimp only
  have hnl : ¬(i.1 < k.1) := by omega
  simp only [dif_neg hnl, dif_pos heq]; exact homCast_heq _ _ _

private theorem barDegen_mor_gt {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 1)) (b : BarElem C G X n) (i : Fin (n + 1)) (hgt : k.1 < i.1) :
    HEq ((barDegen k b).mor i) (b.mor ⟨i.1 - 1, by have := i.2; omega⟩) := by
  unfold barDegen; dsimp only
  have hnl : ¬(i.1 < k.1) := by omega
  have hne : i.1 ≠ k.1 := by omega
  simp only [dif_neg hnl, dif_neg hne]; exact homCast_heq _ _ _

private theorem barDegen_g {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 1)) (b : BarElem C G X n) :
    HEq (barDegen k b).g b.g := by
  unfold barDegen; dsimp only; exact eq_ndrec_heq _ _

private theorem barDegen_x {C : SmallCat} {G : ContraFunctor C} {X : CovFunctor C} {n : Nat}
    (k : Fin (n + 1)) (b : BarElem C G X n) :
    HEq (barDegen k b).x b.x := HEq.rfl

private theorem id_heq {C : SmallCat} {X₁ X₂ : C.Obj} (h : X₁ = X₂) :
    HEq (C.id X₁) (C.id X₂) := by
  subst h; exact HEq.rfl

private theorem barDegen_barDegen
    (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i.1 ≤ j.1)
    (b : BarElem C G X n) :
    barDegen i (barDegen j b) =
      barDegen ⟨j.1 + 1, by have := j.2; omega⟩ (barDegen ⟨i.1, by have := j.2; omega⟩ b) := by
  have hi_lt : i.1 < n + 2 := i.2
  have hj_lt : j.1 < n + 1 := j.2
  let i' : Fin (n + 1) := ⟨i.1, by omega⟩
  let j' : Fin (n + 2) := ⟨j.1 + 1, by omega⟩
  have hi' : i'.1 = i.1 := rfl
  have hj' : j'.1 = j.1 + 1 := rfl
  apply barElem_ext_heq
  · intro m
    have hm_lt : m.1 < n + 3 := m.2
    by_cases h1 : m.1 ≤ i.1
    · rw [barDegen_obj, dif_pos h1, barDegen_obj, dif_pos (by dsimp only; omega)]
      rw [barDegen_obj, dif_pos (by dsimp only; omega), barDegen_obj, dif_pos (by dsimp only; omega)]
    · by_cases h2 : m.1 ≤ j.1 + 1
      · rw [barDegen_obj, dif_neg h1, barDegen_obj, dif_pos (by dsimp only; omega)]
        rw [barDegen_obj, dif_pos (by dsimp only; omega), barDegen_obj, dif_neg (by dsimp only; omega)]
      · rw [barDegen_obj, dif_neg h1, barDegen_obj, dif_neg (by dsimp only; omega)]
        rw [barDegen_obj, dif_neg (by dsimp only; omega), barDegen_obj, dif_neg (by dsimp only; omega)]
  · intro m
    have hm_lt : m.1 < n + 2 := m.2
    by_cases h1 : m.1 < i.1
    · have a1 := barDegen_mor_lt i (barDegen j b) m h1
      have a2 := barDegen_mor_lt j b ⟨m.1, by omega⟩ (by dsimp only; omega)
      have a3 := barDegen_mor_lt j' (barDegen i' b) m (by omega)
      have a4 := barDegen_mor_lt i' b ⟨m.1, by omega⟩ (by dsimp only; omega)
      exact a1.trans (a2.trans (a4.symm.trans a3.symm))
    · by_cases h2 : m.1 = i.1
      · have a1 := barDegen_mor_eq i (barDegen j b) m h2
        have a3 := barDegen_mor_lt j' (barDegen i' b) m (by omega)
        have a4 := barDegen_mor_eq i' b ⟨m.1, by omega⟩ (by dsimp only; omega)
        have ho : (barDegen j b).obj m = b.obj ⟨m.1, by omega⟩ := by
          rw [barDegen_obj, dif_pos (by omega)]
        exact a1.trans ((id_heq ho).trans (a4.symm.trans a3.symm))
      · by_cases h3 : m.1 < j.1 + 1
        · have a1 := barDegen_mor_gt i (barDegen j b) m (by omega)
          have a2 := barDegen_mor_lt j b ⟨m.1 - 1, by omega⟩ (by dsimp only; omega)
          have a3 := barDegen_mor_lt j' (barDegen i' b) m (by omega)
          have a4 := barDegen_mor_gt i' b ⟨m.1, by omega⟩ (by dsimp only; omega)
          exact a1.trans (a2.trans (a4.symm.trans a3.symm))
        · by_cases h4 : m.1 = j.1 + 1
          · have a1 := barDegen_mor_gt i (barDegen j b) m (by omega)
            have a2 := barDegen_mor_eq j b ⟨m.1 - 1, by omega⟩ (by dsimp only; omega)
            have a3 := barDegen_mor_eq j' (barDegen i' b) m (by omega)
            have ho : (barDegen i' b).obj m = b.obj ⟨m.1 - 1, by omega⟩ := by
              rw [barDegen_obj, dif_neg (by omega)]
            exact a1.trans (a2.trans ((id_heq ho.symm).trans a3.symm))
          · have a1 := barDegen_mor_gt i (barDegen j b) m (by omega)
            have a2 := barDegen_mor_gt j b ⟨m.1 - 1, by omega⟩ (by dsimp only; omega)
            have a3 := barDegen_mor_gt j' (barDegen i' b) m (by omega)
            have a4 := barDegen_mor_gt i' b ⟨m.1 - 1, by omega⟩ (by dsimp only; omega)
            exact a1.trans (a2.trans (a4.symm.trans a3.symm))
  · exact (barDegen_g i _).trans ((barDegen_g j b).trans ((barDegen_g i' b).symm.trans (barDegen_g j' _).symm))
  · exact (barDegen_x i _).trans ((barDegen_x j b).trans ((barDegen_x i' b).symm.trans (barDegen_x j' _).symm))

private theorem barFace_barDegen
    (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
    (j : Fin (n + 1)) (b : BarElem C G X n) :
    barFace ⟨j.1, by have := j.2; omega⟩ (barDegen j b) = b ∧
    barFace ⟨j.1 + 1, by have := j.2; omega⟩ (barDegen j b) = b := by
  have hj_lt : j.1 < n + 1 := j.2
  constructor
  · -- d_j (s_j b) = b
    let j0 : Fin (n + 2) := ⟨j.1, by omega⟩
    have hj0v : j0.1 = j.1 := rfl
    apply barElem_ext_heq
    · intro m
      have hm_lt : m.1 < n + 1 := m.2
      rw [barFace_obj]
      by_cases h : m.1 < j.1
      · rw [if_pos h, barDegen_obj, dif_pos (by dsimp only; omega)]
      · rw [if_neg h, barDegen_obj, dif_neg (by dsimp only; omega)]; rfl
    · intro m
      have hm_lt : m.1 < n := m.2
      by_cases h1 : m.1 + 1 < j.1
      · exact (barFace_mor_lt j0 (barDegen j b) m (by omega)).trans
              (barDegen_mor_lt j b ⟨m.1, by omega⟩ (by dsimp only; omega))
      · by_cases h2 : m.1 + 1 = j.1
        · have a1 := barFace_mor_eq j0 (barDegen j b) m (by omega)
          have a2a := barDegen_mor_eq j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
          have a2b := barDegen_mor_lt j b ⟨m.1, by omega⟩ (by dsimp only; omega)
          have hc : HEq (C.comp ((barDegen j b).mor ⟨m.1 + 1, by omega⟩) ((barDegen j b).mor ⟨m.1, by omega⟩))
                        (C.comp (C.id (b.obj ⟨m.1 + 1, by omega⟩)) (b.mor m)) :=
            comp_heq (by rw [barDegen_obj]; dsimp only; rw [dif_pos (by omega)])
                     (by rw [barDegen_obj]; dsimp only; rw [dif_pos (by omega)])
                     (by rw [barDegen_obj]; dsimp only; rw [dif_neg (by omega)]; rfl)
                     a2a a2b
          exact a1.trans (hc.trans (heq_of_eq (C.id_comp (b.mor m))))
        · exact (barFace_mor_gt j0 (barDegen j b) m (by omega)).trans
                (barDegen_mor_gt j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega))
    · exact (barFace_g_lt j0 (barDegen j b) (by omega)).trans (barDegen_g j b)
    · by_cases hj0 : j.1 = 0
      · have a1 := barFace_x_eq j0 (barDegen j b) (by omega)
        have a2m := barDegen_mor_eq j b ⟨0, by omega⟩ (by dsimp only; omega)
        have a2x := barDegen_x j b
        have hmap : HEq (X.map ((barDegen j b).mor ⟨0, by omega⟩) (barDegen j b).x)
                        (X.map (C.id (b.obj ⟨0, by omega⟩)) b.x) :=
          cov_map_heq (by rw [barDegen_obj]; dsimp only; rw [dif_pos (by omega)])
                      (by rw [barDegen_obj]; dsimp only; rw [dif_neg (by omega)])
                      a2m a2x
        exact a1.trans (hmap.trans (heq_of_eq (X.map_id _ b.x)))
      · exact (barFace_x_gt j0 (barDegen j b) (by omega)).trans (barDegen_x j b)
  · -- d_{j+1} (s_j b) = b
    let j1 : Fin (n + 2) := ⟨j.1 + 1, by omega⟩
    have hj1v : j1.1 = j.1 + 1 := rfl
    apply barElem_ext_heq
    · intro m
      have hm_lt : m.1 < n + 1 := m.2
      rw [barFace_obj]
      by_cases h : m.1 < j.1 + 1
      · rw [if_pos h, barDegen_obj, dif_pos (by dsimp only; omega)]
      · rw [if_neg h, barDegen_obj, dif_neg (by dsimp only; omega)]; rfl
    · intro m
      have hm_lt : m.1 < n := m.2
      by_cases h1 : m.1 + 1 < j.1 + 1
      · exact (barFace_mor_lt j1 (barDegen j b) m (by omega)).trans
              (barDegen_mor_lt j b ⟨m.1, by omega⟩ (by dsimp only; omega))
      · by_cases h2 : m.1 + 1 = j.1 + 1
        · have a1 := barFace_mor_eq j1 (barDegen j b) m (by omega)
          have a2a := barDegen_mor_gt j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega)
          have a2b := barDegen_mor_eq j b ⟨m.1, by omega⟩ (by dsimp only; omega)
          have hc : HEq (C.comp ((barDegen j b).mor ⟨m.1 + 1, by omega⟩) ((barDegen j b).mor ⟨m.1, by omega⟩))
                        (C.comp (b.mor m) (C.id (b.obj ⟨m.1, by omega⟩))) :=
            comp_heq (by rw [barDegen_obj]; dsimp only; rw [dif_pos (by omega)])
                     (by rw [barDegen_obj]; dsimp only; rw [dif_neg (by omega)]; rfl)
                     (by rw [barDegen_obj]; dsimp only; rw [dif_neg (by omega)]; rfl)
                     a2a a2b
          exact a1.trans (hc.trans (heq_of_eq (C.comp_id (b.mor m))))
        · exact (barFace_mor_gt j1 (barDegen j b) m (by omega)).trans
                (barDegen_mor_gt j b ⟨m.1 + 1, by omega⟩ (by dsimp only; omega))
    · by_cases hjn : j.1 + 1 = n + 1
      · have a1 := barFace_g_eq j1 (barDegen j b) (by omega)
        have a2m := barDegen_mor_eq j b ⟨n, by omega⟩ (by dsimp only; omega)
        have a2g := barDegen_g j b
        have hmap : HEq (G.map ((barDegen j b).mor ⟨n, by omega⟩) (barDegen j b).g)
                        (G.map (C.id (b.obj ⟨n, by omega⟩)) b.g) :=
          contra_map_heq (by rw [barDegen_obj]; dsimp only; rw [dif_pos (by omega)])
                         (by rw [barDegen_obj]; dsimp only; rw [dif_neg (by omega)]; rfl)
                         a2m a2g
        exact a1.trans (hmap.trans (heq_of_eq (G.map_id _ b.g)))
      · exact (barFace_g_lt j1 (barDegen j b) (by omega)).trans (barDegen_g j b)
    · exact (barFace_x_gt j1 (barDegen j b) (by omega)).trans (barDegen_x j b)

private theorem barPi0_equiv_typeCoend
    (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) :
    Nonempty (Equiv (BarPi0 C G X) (TypeCoend C G X)) := by
  let toFun : BarPi0 C G X → TypeCoend C G X :=
    Quot.lift (fun b => Quot.mk _ ⟨b.obj ⟨0, by omega⟩, (b.g, b.x)⟩) (by
      intro a b hab
      rcases hab with ⟨e, rfl, rfl⟩
      exact (Quot.sound ⟨e.obj ⟨0, by omega⟩, e.obj ⟨1, by omega⟩, e.mor ⟨0, by omega⟩, e.g, e.x, rfl, rfl⟩).symm)
  let mkBar0 : (Sigma fun c : C.Obj => G.obj c × X.obj c) → BarElem C G X 0 := fun p =>
    { obj := fun _ => p.1
      mor := fun i => Fin.elim0 i
      g := p.2.1
      x := p.2.2 }
  let invFun : TypeCoend C G X → BarPi0 C G X :=
    Quot.lift (fun p => Quot.mk _ (mkBar0 p)) (by
      intro a b hab
      rcases hab with ⟨c₀, c₁, u, g, x, rfl, rfl⟩
      let e : BarElem C G X 1 := {
        obj := fun i => if i.1 = 0 then c₀ else c₁
        mor := fun i =>
          homCast (by have hi : i.1 = 0 := by have := i.2; omega
                      dsimp only; rw [if_pos hi])
                  (by dsimp only; rw [if_neg (by omega)])
                  u
        g := g
        x := x
      }
      have hd0 : barFace ⟨0, by omega⟩ e = mkBar0 ⟨c₁, (g, X.map u x)⟩ := by
        apply barElem_ext_heq
        · intro i; rfl
        · intro i; exact Fin.elim0 i
        · exact HEq.rfl
        · exact HEq.rfl
      have hd1 : barFace ⟨1, by omega⟩ e = mkBar0 ⟨c₀, (G.map u g, x)⟩ := by
        apply barElem_ext_heq
        · intro i
          have hi : i.1 = 0 := by have := i.2; omega
          rw [barFace_obj, if_pos (by dsimp only; omega)]
          dsimp only [e, mkBar0]; rw [if_pos hi]
        · intro i; exact Fin.elim0 i
        · exact HEq.rfl
        · exact HEq.rfl
      exact (Quot.sound ⟨e, hd0, hd1⟩).symm)
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun q => by
      induction q using Quot.ind with
      | _ b =>
        apply congrArg (Quot.mk _)
        apply barElem_ext_heq
        · intro i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
          subst hi; rfl
        · intro i; exact Fin.elim0 i
        · exact HEq.rfl
        · exact HEq.rfl
    right_inv := fun q => by
      induction q using Quot.ind with
      | _ p => rfl
  }⟩

private theorem barExtraDegen_props (C : SmallCat) (X : CovFunctor C) (c : C.Obj) :
    (∀ x : X.obj c, barAug c (barExtraDegenAug c x) = x) ∧
    (∀ (n : Nat) (b : BarElem C (repContraSelf C c) X n),
      barFace ⟨n + 1, by omega⟩ (barExtraDegen c b) = b) := by
  refine ⟨fun x => X.map_id c x, fun n b => ?_⟩
  let kn : Fin (n + 2) := ⟨n + 1, by omega⟩
  have hkn : kn.1 = n + 1 := rfl
  apply barElem_ext_heq
  · intro i
    rw [barFace_obj, if_pos (by have := i.2; omega)]
    unfold barExtraDegen; dsimp only
    rw [dif_pos (Nat.le_of_lt_succ i.2)]
  · intro i
    have a1 := barFace_mor_lt kn (barExtraDegen c b) i (by have := i.2; omega)
    have a2 : HEq ((barExtraDegen c b).mor ⟨i.1, by omega⟩) (b.mor i) := by
      unfold barExtraDegen; dsimp only; rw [dif_pos i.2]; exact homCast_heq _ _ _
    exact a1.trans a2
  · have a1 := barFace_g_eq kn (barExtraDegen c b) rfl
    have a2m : HEq ((barExtraDegen c b).mor ⟨n, by omega⟩) b.g := by
      unfold barExtraDegen; dsimp only; rw [dif_neg (Nat.lt_irrefl n)]; exact homCast_heq _ _ _
    have a2g : HEq (barExtraDegen c b).g (C.id c) := by
      unfold barExtraDegen; dsimp only; exact eq_ndrec_heq (P := (repContraSelf C c).obj) (C.id c) _
    have hmap : HEq ((repContraSelf C c).map ((barExtraDegen c b).mor ⟨n, by omega⟩) (barExtraDegen c b).g)
                    (C.comp (C.id c) b.g) :=
      contra_map_heq (by unfold barExtraDegen; dsimp only; rw [dif_pos (Nat.le_refl n)])
                     (by unfold barExtraDegen; dsimp only; rw [dif_neg (Nat.not_succ_le_self n)])
                     a2m a2g
    exact a1.trans (hmap.trans (heq_of_eq (C.id_comp b.g)))
  · have a1 := barFace_x_gt kn (barExtraDegen c b) (by omega)
    have a2 : HEq (barExtraDegen c b).x b.x := HEq.rfl
    exact a1.trans a2

private theorem barLan_invariance_and_functoriality
    (C D : SmallCat) (f : CatFunctor C D) (X X' : CovFunctor C)
    (τ : (c : C.Obj) → Equiv (X.obj c) (X'.obj c))
    (d : D.Obj) (n : Nat) :
    Function.Bijective (barMapX (repContra f d) (fun c => (τ c).toFun) (n := n)) ∧
    (∀ {d₁ d₂ d₃ : D.Obj} (w : D.Hom d₂ d₃) (v : D.Hom d₁ d₂)
       (b : BarElem C (repContra f d₁) X n),
      barLanMapD f X (D.comp w v) b = barLanMapD f X w (barLanMapD f X v b)) := by
  constructor
  · constructor
    · intro b₁ b₂ h
      have hinv := congrArg (barMapX (repContra f d) (fun c => (τ c).invFun) (n := n)) h
      have hcomp : ∀ b : BarElem C (repContra f d) X n,
          barMapX (repContra f d) (fun c => (τ c).invFun)
            (barMapX (repContra f d) (fun c => (τ c).toFun) b) = b := by
        intro b
        cases b with | mk obj mor g x =>
          unfold barMapX; dsimp only
          rw [(τ (obj ⟨0, by omega⟩)).left_inv x]
      rw [hcomp b₁, hcomp b₂] at hinv
      exact hinv
    · intro b'
      refine ⟨barMapX (repContra f d) (fun c => (τ c).invFun) b', ?_⟩
      cases b' with | mk obj mor g x =>
        unfold barMapX; dsimp only
        rw [(τ (obj ⟨0, by omega⟩)).right_inv x]
  · intro d₁ d₂ d₃ w v b
    unfold barLanMapD; dsimp only
    congr 1
    exact D.comp_assoc w v b.g

/-! ## Section 3: Clause 3 — Failure of Naive Coend vs. Homotopy Coend on the Walking Span -/

private theorem chHom_zeroCh_unique (n : Nat) (z : ChHomology zeroCh n) :
    z = chHomZero zeroCh n := by
  induction z using Quot.ind with
  | _ x =>
    rcases x with ⟨v, hv⟩
    cases v
    rfl

private theorem idChMap_qis (A : ChComplex) : IsQuasiIso (idChMap A) := by
  intro n
  have hid : chHomMap (idChMap A) n = id := by
    funext z
    induction z using Quot.ind with
    | _ x => rfl
  rw [hid]
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

private theorem coneIdCh_acyclic (n : Nat) (z : ChHomology coneIdCh n) :
    z = chHomZero coneIdCh n := by
  induction z using Quot.ind with
  | _ x =>
    cases n with
    | zero =>
      rcases x with ⟨v, hv⟩
      change Int at v
      apply Quot.sound
      exact ⟨v, by change v = v + -(0 : Int); omega⟩
    | succ k =>
      cases k with
      | zero =>
        rcases x with ⟨v, hv⟩
        have hv0 : v = (0 : Int) := hv
        have heq : (⟨v, hv⟩ : ChCycles coneIdCh 1) = ⟨(0 : Int), rfl⟩ := Subtype.ext hv0
        exact congrArg (Quot.mk _) heq
      | succ m =>
        rcases x with ⟨v, hv⟩
        cases v
        rfl

private theorem coneIdCh_to_zero_qis : IsQuasiIso (chMapToZero coneIdCh) := by
  intro n
  constructor
  · intro x y _
    rw [coneIdCh_acyclic n x, coneIdCh_acyclic n y]
  · intro y
    refine ⟨chHomZero coneIdCh n, ?_⟩
    exact (chHom_zeroCh_unique n _).trans (chHom_zeroCh_unique n y).symm

private theorem spanColimPrime_H1_nonzero :
    ∃ z : ChHomology spanColimPrimeCh 1, z ≠ chHomZero spanColimPrimeCh 1 := by
  let z : ChHomology spanColimPrimeCh 1 :=
    Quot.mk _ ⟨((1 : Int), (-1 : Int)), by change (1 : Int) + -1 = 0; rfl⟩
  let inv : ChHomology spanColimPrimeCh 1 → Int :=
    Quot.lift (fun c => c.1.1) (by
      intro x y hxy
      rcases hxy with ⟨_, hb⟩
      have h1 := congrArg Prod.fst hb
      change (0 : Int) = x.1.1 + -y.1.1 at h1
      omega)
  refine ⟨z, fun h => ?_⟩
  have h1 := congrArg inv h
  change (1 : Int) = 0 at h1
  cases h1

private theorem spanColimPrime_to_zero_not_qis : ¬ IsQuasiIso (chMapToZero spanColimPrimeCh) := by
  intro hq
  rcases spanColimPrime_H1_nonzero with ⟨z, hz⟩
  have hinj := (hq 1).1
  have heq : chHomMap (chMapToZero spanColimPrimeCh) 1 z =
      chHomMap (chMapToZero spanColimPrimeCh) 1 (chHomZero spanColimPrimeCh 1) :=
    (chHom_zeroCh_unique 1 _).trans (chHom_zeroCh_unique 1 _).symm
  exact hz (hinj heq)

private theorem spanHocolim_witness_qis :
    IsQuasiIso (spanHocolimMap
      (iL := incDeg0ToCone) (iR := incDeg0ToCone)
      (iL' := chMapToZero intDeg0Ch) (iR' := chMapToZero intDeg0Ch)
      (idChMap intDeg0Ch) (chMapToZero coneIdCh) (chMapToZero coneIdCh)
      (fun _ _ => rfl) (fun _ _ => rfl)) := by
  let H' := spanHocolim intDeg0Ch coneIdCh coneIdCh incDeg0ToCone incDeg0ToCone
  let H := spanHocolim intDeg0Ch zeroCh zeroCh (chMapToZero intDeg0Ch) (chMapToZero intDeg0Ch)
  let φ := spanHocolimMap
      (iL := incDeg0ToCone) (iR := incDeg0ToCone)
      (iL' := chMapToZero intDeg0Ch) (iR' := chMapToZero intDeg0Ch)
      (idChMap intDeg0Ch) (chMapToZero coneIdCh) (chMapToZero coneIdCh)
      (fun _ _ => rfl) (fun _ _ => rfl)
  intro n
  cases n with
  | zero =>
    have hH'0 : ∀ z : ChHomology H' 0, z = chHomZero H' 0 := by
      intro z
      induction z using Quot.ind with
      | _ x =>
        rcases x with ⟨⟨a, b⟩, _⟩
        change Int at a b
        apply Quot.sound
        refine ⟨(a, b, (0 : Int)), ?_⟩
        apply Prod.ext
        · change a + (0 : Int) = a + -(0 : Int); rfl
        · change b + -(0 : Int) = b + -(0 : Int); rfl
    have hH0 : ∀ z : ChHomology H 0, z = chHomZero H 0 := by
      intro z
      induction z using Quot.ind with
      | _ x =>
        rcases x with ⟨⟨u, v⟩, _⟩
        cases u; cases v; rfl
    constructor
    · intro x y _; rw [hH'0 x, hH'0 y]
    · intro y; refine ⟨chHomZero H' 0, (hH0 _).trans (hH0 y).symm⟩
  | succ k =>
    cases k with
    | zero =>
      -- Degree 1: both H_1(H') and H_1(H) are isomorphic to Int via the m-coordinate!
      let projH : ChHomology H 1 → Int :=
        Quot.lift (fun c => c.1.2.2) (by
          intro x y hxy
          rcases hxy with ⟨_, hb⟩
          have hm := congrArg (fun p => p.2.2) hb
          let vx : Int := x.1.2.2
          let vy : Int := y.1.2.2
          change (0 : Int) = vx + -vy at hm
          calc vx = vx + 0 := (Int.add_zero vx).symm
            _ = vx + (-vy + vy) := by rw [Int.add_left_neg]
            _ = (vx + -vy) + vy := (Int.add_assoc vx (-vy) vy).symm
            _ = 0 + vy := by rw [← hm]
            _ = vy := Int.zero_add vy)
      let liftH' : Int → ChHomology H' 1 := fun m =>
        Quot.mk _ ⟨(-m, m, m), by
          apply Prod.ext
          · change -m + m = 0; exact Int.add_left_neg m
          · change m + -m = 0; exact Int.add_right_neg m⟩
      have hleft : ∀ z : ChHomology H' 1, liftH' (projH (chHomMap φ 1 z)) = z := by
        intro z
        induction z using Quot.ind with
        | _ x =>
          rcases x with ⟨⟨l, r, m⟩, hx⟩
          change Int at l r m
          have hl : l + m = 0 := congrArg Prod.fst hx
          have hr : r + -m = 0 := congrArg Prod.snd hx
          have hlm : l = -m :=
            calc l = l + 0 := (Int.add_zero l).symm
              _ = l + (m + -m) := by rw [Int.add_right_neg]
              _ = (l + m) + -m := (Int.add_assoc l m (-m)).symm
              _ = 0 + -m := by rw [hl]
              _ = -m := Int.zero_add (-m)
          have hrm : r = m :=
            calc r = r + 0 := (Int.add_zero r).symm
              _ = r + (-m + m) := by rw [Int.add_left_neg]
              _ = (r + -m) + m := (Int.add_assoc r (-m) m).symm
              _ = 0 + m := by rw [hr]
              _ = m := Int.zero_add m
          apply congrArg (Quot.mk _)
          apply Subtype.ext
          exact Prod.ext hlm.symm (Prod.ext hrm.symm rfl)
      have hright : ∀ y : ChHomology H 1, chHomMap φ 1 (liftH' (projH y)) = y := by
        intro y
        induction y using Quot.ind with
        | _ x =>
          rcases x with ⟨⟨u, v, m⟩, _⟩
          cases u; cases v
          rfl
      constructor
      · intro x y hxy
        rw [← hleft x, ← hleft y, hxy]
      · intro y
        exact ⟨liftH' (projH y), hright y⟩
    | succ m =>
      -- Degree m + 2: both H'_{m+2} and H_{m+2} are PUnit × PUnit × PUnit!
      have hH'm : ∀ z : ChHomology H' (m + 2), z = chHomZero H' (m + 2) := by
        intro z
        induction z using Quot.ind with
        | _ x =>
          rcases x with ⟨⟨a, b, c⟩, _⟩
          cases a; cases b; cases c; rfl
      have hHm : ∀ z : ChHomology H (m + 2), z = chHomZero H (m + 2) := by
        intro z
        induction z using Quot.ind with
        | _ x =>
          rcases x with ⟨⟨a, b, c⟩, _⟩
          cases a; cases b; cases c; rfl
      constructor
      · intro x y _; rw [hH'm x, hH'm y]
      · intro y; refine ⟨chHomZero H' (m + 2), (hHm _).trans (hHm y).symm⟩

/-! ## Section 4: Clause 4 — Non-Degenerate Positive Witness for `TypeCoend` -/

private def unitCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private theorem clause4_positive_witness :
    ∃ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C)
      (a b : TypeCoend C G X), a ≠ b := by
  let G : ContraFunctor unitCat := {
    obj := fun _ => PUnit
    map := fun _ _ => PUnit.unit
    map_id := fun _ _ => rfl
    map_comp := fun _ _ _ => rfl
  }
  let X : CovFunctor unitCat := {
    obj := fun _ => Bool
    map := fun _ b => b
    map_id := fun _ _ => rfl
    map_comp := fun _ _ _ => rfl
  }
  let a : TypeCoend unitCat G X := Quot.mk _ ⟨PUnit.unit, (PUnit.unit, true)⟩
  let b : TypeCoend unitCat G X := Quot.mk _ ⟨PUnit.unit, (PUnit.unit, false)⟩
  let proj : TypeCoend unitCat G X → Bool :=
    Quot.lift (fun p => p.2.2) (by
      intro x y hxy
      rcases hxy with ⟨_, _, _, _, v, rfl, rfl⟩
      rfl)
  refine ⟨unitCat, G, X, a, b, fun h => ?_⟩
  have h1 := congrArg proj h
  cases h1

/-! ## Section 5: Assembly of `OMA.S_mo_295117.main` -/

theorem main_proof :
    (∀ (C D M : SmallCat) (f : CatFunctor C D) (X : CatFunctor C M)
       (E : D.Obj → M.Obj)
       (_hE : ∀ d : D.Obj, IsCoend C M (repContra f d) X (E d)),
       ∃ (lan : CatFunctor D M),
         (∀ d, lan.obj d = E d) ∧
         (∀ Y : CatFunctor D M,
           Nonempty (Equiv (NatTrans lan Y) (NatTrans X (compFunctor Y f))))) ∧
    ((∀ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
        (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1)
        (b : BarElem C G X (n + 2)),
        barFace i (barFace j b) =
          barFace ⟨j.1 - 1, by omega⟩ (barFace ⟨i.1, by omega⟩ b)) ∧
     (∀ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
        (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i.1 ≤ j.1)
        (b : BarElem C G X n),
        barDegen i (barDegen j b) =
          barDegen ⟨j.1 + 1, by omega⟩ (barDegen ⟨i.1, by omega⟩ b)) ∧
     (∀ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C) (n : Nat)
        (j : Fin (n + 1)) (b : BarElem C G X n),
        barFace ⟨j.1, by omega⟩ (barDegen j b) = b ∧
        barFace ⟨j.1 + 1, by omega⟩ (barDegen j b) = b) ∧
     (∀ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C),
        Nonempty (Equiv (BarPi0 C G X) (TypeCoend C G X))) ∧
     (∀ (C : SmallCat) (X : CovFunctor C) (c : C.Obj),
        (∀ x : X.obj c, barAug c (barExtraDegenAug c x) = x) ∧
        (∀ (n : Nat) (b : BarElem C (repContraSelf C c) X n),
          barFace ⟨n + 1, by omega⟩ (barExtraDegen c b) = b)) ∧
     (∀ (C D : SmallCat) (f : CatFunctor C D) (X X' : CovFunctor C)
        (τ : (c : C.Obj) → Equiv (X.obj c) (X'.obj c))
        (d : D.Obj) (n : Nat),
        Function.Bijective (barMapX (repContra f d) (fun c => (τ c).toFun) (n := n)) ∧
        (∀ {d₁ d₂ d₃ : D.Obj} (w : D.Hom d₂ d₃) (v : D.Hom d₁ d₂)
           (b : BarElem C (repContra f d₁) X n),
          barLanMapD f X (D.comp w v) b = barLanMapD f X w (barLanMapD f X v b)))) ∧
    (IsQuasiIso (idChMap intDeg0Ch) ∧
     IsQuasiIso (chMapToZero coneIdCh) ∧
     ¬ IsQuasiIso (chMapToZero spanColimPrimeCh) ∧
     (∃ z : ChHomology spanColimPrimeCh 1, z ≠ chHomZero spanColimPrimeCh 1) ∧
     IsQuasiIso (spanHocolimMap
       (iL := incDeg0ToCone) (iR := incDeg0ToCone)
       (iL' := chMapToZero intDeg0Ch) (iR' := chMapToZero intDeg0Ch)
       (idChMap intDeg0Ch) (chMapToZero coneIdCh) (chMapToZero coneIdCh)
       (fun _ _ => rfl) (fun _ _ => rfl))) ∧
    (∃ (C : SmallCat) (G : ContraFunctor C) (X : CovFunctor C)
       (a b : TypeCoend C G X), a ≠ b) :=
  ⟨clause1_kan_adjunction,
   ⟨barFace_barFace, barDegen_barDegen, barFace_barDegen,
    barPi0_equiv_typeCoend, barExtraDegen_props, barLan_invariance_and_functoriality⟩,
   ⟨idChMap_qis intDeg0Ch, coneIdCh_to_zero_qis, spanColimPrime_to_zero_not_qis,
    spanColimPrime_H1_nonzero, spanHocolim_witness_qis⟩,
   clause4_positive_witness⟩

end OMA.S_mo_295117.Proof

theorem OMA.solution : type_of% @OMA.S_mo_295117.main :=
  OMA.S_mo_295117.Proof.main_proof
