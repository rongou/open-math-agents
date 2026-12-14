import OMAStatements.S_mo_483624

open OMA.S_mo_483624

namespace OMA.P_mo_483624

section CoreHelpers

theorem castCell_heq {D : DoubleCat} {a b c d : D.Obj}
    {t₁ t₂ : D.HMap a b} {b₁ b₂ : D.HMap c d}
    {l₁ l₂ : D.VMap a c} {r₁ r₂ : D.VMap b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (α : D.Cell t₁ b₁ l₁ r₁) :
    HEq (castCell ht hb hl hr α) α := by
  cases ht; cases hb; cases hl; cases hr; exact HEq.rfl

theorem plift_heq {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) : HEq x y := by
  cases h; cases x; cases y; exact HEq.rfl

theorem TwoFunctor.ext_pointwise {S T : TwoCat} {F G : TwoFunctor S T}
    (hObj : ∀ a, F.onObj a = G.onObj a)
    (hMap : ∀ {a b} (f : S.Map a b), HEq (F.onMap f) (G.onMap f))
    (hCell : ∀ {a b} {f g : S.Map a b} (α : S.Cell2 f g), HEq (F.onCell2 α) (G.onCell2 α)) :
    F = G := by
  rcases F with ⟨o1, m1, i1, c1, k1, j1, v1, h1⟩
  rcases G with ⟨o2, m2, i2, c2, k2, j2, v2, h2⟩
  have hObj' : o1 = o2 := funext hObj
  cases hObj'
  have hMap' : @m1 = @m2 := by
    funext a b f; exact eq_of_heq (hMap f)
  cases hMap'
  have hCell' : @k1 = @k2 := by
    funext a b f g α; exact eq_of_heq (hCell α)
  cases hCell'
  rfl

theorem DoubleFunctor.ext_pointwise {D E : DoubleCat} {F G : DoubleFunctor D E}
    (hObj : ∀ a, F.onObj a = G.onObj a)
    (hHMap : ∀ {a b} (f : D.HMap a b), HEq (F.onHMap f) (G.onHMap f))
    (hVMap : ∀ {a b} (u : D.VMap a b), HEq (F.onVMap u) (G.onVMap u))
    (hCell : ∀ {a b c d} {t : D.HMap a b} {bt : D.HMap c d}
      {l : D.VMap a c} {r : D.VMap b d} (α : D.Cell t bt l r),
      HEq (F.onCell α) (G.onCell α)) :
    F = G := by
  rcases F with ⟨o1, hm1, hi1, hc1, vm1, vi1, vc1, k1, iv1, vv1, ih1, hh1⟩
  rcases G with ⟨o2, hm2, hi2, hc2, vm2, vi2, vc2, k2, iv2, vv2, ih2, hh2⟩
  have hObj' : o1 = o2 := funext hObj
  cases hObj'
  have hH' : @hm1 = @hm2 := by
    funext a b f; exact eq_of_heq (hHMap f)
  cases hH'
  have hV' : @vm1 = @vm2 := by
    funext a b u; exact eq_of_heq (hVMap u)
  cases hV'
  have hC' : @k1 = @k2 := by
    funext a b c d t bt l r α; exact eq_of_heq (hCell α)
  cases hC'
  rfl

theorem TwoFunctor.onMap_heq_of_eq {S T : TwoCat} {F G : TwoFunctor S T} (h : F = G)
    {a b : S.Obj} (f : S.Map a b) : HEq (F.onMap f) (G.onMap f) := by
  cases h; exact HEq.rfl

theorem TwoFunctor.onCell2_heq_of_eq {S T : TwoCat} {F G : TwoFunctor S T} (h : F = G)
    {a b : S.Obj} {f g : S.Map a b} (α : S.Cell2 f g) : HEq (F.onCell2 α) (G.onCell2 α) := by
  cases h; exact HEq.rfl

theorem DoubleFunctor.onHMap_heq_of_eq {D E : DoubleCat} {F G : DoubleFunctor D E} (h : F = G)
    {a b : D.Obj} (f : D.HMap a b) : HEq (F.onHMap f) (G.onHMap f) := by
  cases h; exact HEq.rfl

theorem DoubleFunctor.onVMap_heq_of_eq {D E : DoubleCat} {F G : DoubleFunctor D E} (h : F = G)
    {a b : D.Obj} (u : D.VMap a b) : HEq (F.onVMap u) (G.onVMap u) := by
  cases h; exact HEq.rfl

theorem DoubleFunctor.onCell_heq_of_eq {D E : DoubleCat} {F G : DoubleFunctor D E} (h : F = G)
    {a b c d : D.Obj} {t : D.HMap a b} {bt : D.HMap c d}
    {l : D.VMap a c} {r : D.VMap b d} (α : D.Cell t bt l r) :
    HEq (F.onCell α) (G.onCell α) := by
  cases h; exact HEq.rfl

theorem TwoFunctor.comp_id {S T : TwoCat} (F : TwoFunctor S T) :
    TwoFunctor.comp F (TwoFunctor.id S) = F := by
  cases F; rfl

theorem TwoFunctor.id_comp {S T : TwoCat} (F : TwoFunctor S T) :
    TwoFunctor.comp (TwoFunctor.id T) F = F := by
  cases F; rfl

theorem TwoFunctor.comp_assoc {R S T U : TwoCat}
    (H : TwoFunctor T U) (G : TwoFunctor S T) (F : TwoFunctor R S) :
    TwoFunctor.comp H (TwoFunctor.comp G F) = TwoFunctor.comp (TwoFunctor.comp H G) F := by
  cases H; cases G; cases F; rfl

theorem DoubleFunctor.comp_id {D E : DoubleCat} (F : DoubleFunctor D E) :
    DoubleFunctor.comp F (DoubleFunctor.id D) = F := by
  cases F; rfl

theorem DoubleFunctor.id_comp {D E : DoubleCat} (F : DoubleFunctor D E) :
    DoubleFunctor.comp (DoubleFunctor.id E) F = F := by
  cases F; rfl

theorem DoubleFunctor.comp_assoc {C D E G : DoubleCat}
    (H : DoubleFunctor E G) (K : DoubleFunctor D E) (F : DoubleFunctor C D) :
    DoubleFunctor.comp H (DoubleFunctor.comp K F) = DoubleFunctor.comp (DoubleFunctor.comp H K) F := by
  cases H; cases K; cases F; rfl

theorem uFunctor_id (D : DoubleCat) :
    uFunctor (DoubleFunctor.id D) = TwoFunctor.id (u D) := by
  apply TwoFunctor.ext_pointwise
  · intro _; rfl
  · intro _ _ _; exact HEq.rfl
  · intro _ _ _ _ _; exact HEq.rfl

theorem uFunctor_comp {C D E : DoubleCat} (G : DoubleFunctor D E) (F : DoubleFunctor C D) :
    uFunctor (DoubleFunctor.comp G F) = TwoFunctor.comp (uFunctor G) (uFunctor F) := by
  apply TwoFunctor.ext_pointwise
  · intro _; rfl
  · intro _ _ _; exact HEq.rfl
  · intro a b f g α
    dsimp only [uFunctor, TwoFunctor.comp, DoubleFunctor.comp]
    have h1 := castCell_heq rfl rfl ((DoubleFunctor.comp G F).onVid a)
      ((DoubleFunctor.comp G F).onVid b) (G.onCell (F.onCell α))
    have h2 := castCell_heq rfl rfl (G.onVid (F.onObj a)) (G.onVid (F.onObj b))
      (G.onCell (castCell rfl rfl (F.onVid a) (F.onVid b) (F.onCell α)))
    have h3 : HEq (G.onCell (castCell rfl rfl (F.onVid a) (F.onVid b) (F.onCell α)))
        (G.onCell (F.onCell α)) := by
      have hcong : ∀ {l₁ l₂ : D.VMap (F.onObj a) (F.onObj a)}
          {r₁ r₂ : D.VMap (F.onObj b) (F.onObj b)}
          (hl : l₁ = l₂) (hr : r₁ = r₂)
          (x : D.Cell (F.onHMap f) (F.onHMap g) l₁ r₁)
          (y : D.Cell (F.onHMap f) (F.onHMap g) l₂ r₂),
          HEq x y → HEq (G.onCell x) (G.onCell y) := by
        intro l₁ l₂ r₁ r₂ hl hr x y hxy; cases hl; cases hr; cases eq_of_heq hxy; exact HEq.rfl
      exact hcong (F.onVid a).symm (F.onVid b).symm _ _
        (castCell_heq rfl rfl (F.onVid a) (F.onVid b) (F.onCell α))
    exact h1.trans (h2.trans h3).symm

theorem inclFunctor_id (T : TwoCat) :
    inclFunctor (TwoFunctor.id T) = DoubleFunctor.id (incl T) := by
  apply DoubleFunctor.ext_pointwise
  · intro _; rfl
  · intro _ _ _; exact HEq.rfl
  · intro _ _ u; rcases u with ⟨rfl⟩; exact HEq.rfl
  · intro _ _ _ _ _ _ l r _; rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩; exact HEq.rfl

theorem inclFunctor_comp {R S T : TwoCat} (G : TwoFunctor S T) (F : TwoFunctor R S) :
    inclFunctor (TwoFunctor.comp G F) = DoubleFunctor.comp (inclFunctor G) (inclFunctor F) := by
  apply DoubleFunctor.ext_pointwise
  · intro _; rfl
  · intro _ _ _; exact HEq.rfl
  · intro _ _ u; rcases u with ⟨rfl⟩; exact HEq.rfl
  · intro _ _ _ _ _ _ l r _; rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩; exact HEq.rfl

def twoCellIsoRefl (T : TwoCat) {a b : T.Obj} (f : T.Map a b) : TwoCellIso T f f where
  toCell := T.id2 f
  invCell := T.id2 f
  inv_to := T.id2_vcomp2 _
  to_inv := T.id2_vcomp2 _

def twoCellIsoOfEq (T : TwoCat) {a b : T.Obj} {f g : T.Map a b} (h : f = g) : TwoCellIso T f g := by
  cases h; exact twoCellIsoRefl T f

def twoObjEquivRefl (T : TwoCat) (a : T.Obj) : TwoObjEquiv T a a where
  toMap := T.id1 a
  invMap := T.id1 a
  unit := twoCellIsoOfEq T (T.id1_comp1 (T.id1 a)).symm
  counit := twoCellIsoOfEq T (T.id1_comp1 (T.id1 a))

theorem isTwoEquiv_of_iso {S T : TwoCat} (F : TwoFunctor S T) (G : TwoFunctor T S)
    (hGF : TwoFunctor.comp G F = TwoFunctor.id S)
    (hFG : TwoFunctor.comp F G = TwoFunctor.id T) :
    IsTwoEquiv F := by
  have hFG_obj : ∀ y : T.Obj, F.onObj (G.onObj y) = y := fun y =>
    congrFun (congrArg TwoFunctor.onObj hFG) y
  have hGF_obj : ∀ x : S.Obj, G.onObj (F.onObj x) = x := fun x =>
    congrFun (congrArg TwoFunctor.onObj hGF) x
  have hFG_map : ∀ {a b : T.Obj} (g : T.Map a b), HEq (F.onMap (G.onMap g)) g :=
    fun g => TwoFunctor.onMap_heq_of_eq hFG g
  have hGF_map : ∀ {a b : S.Obj} (f : S.Map a b), HEq (G.onMap (F.onMap f)) f :=
    fun f => TwoFunctor.onMap_heq_of_eq hGF f
  have hFG_cell : ∀ {a b : T.Obj} {f g : T.Map a b} (β : T.Cell2 f g),
      HEq (F.onCell2 (G.onCell2 β)) β :=
    fun β => TwoFunctor.onCell2_heq_of_eq hFG β
  have hGF_cell : ∀ {a b : S.Obj} {f g : S.Map a b} (α : S.Cell2 f g),
      HEq (G.onCell2 (F.onCell2 α)) α :=
    fun α => TwoFunctor.onCell2_heq_of_eq hGF α
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨G.onObj y, ⟨?_⟩⟩
    rw [hFG_obj y]
    exact twoObjEquivRefl T y
  · intro x y g
    have hx : G.onObj (F.onObj x) = x := hGF_obj x
    have hy : G.onObj (F.onObj y) = y := hGF_obj y
    have hcastMap : ∀ {x₁ x₂ y₁ y₂ : S.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂) (u : S.Map x₁ y₁),
        ∃ v : S.Map x₂ y₂, HEq v u := by
      intro x₁ x₂ y₁ y₂ h1 h2 u; cases h1; cases h2; exact ⟨u, HEq.rfl⟩
    rcases hcastMap hx hy (G.onMap g) with ⟨f, hf⟩
    refine ⟨f, ⟨?_⟩⟩
    have hfg : F.onMap f = g := by
      apply eq_of_heq
      have hcong : ∀ {x₁ x₂ y₁ y₂ : S.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂)
          (u : S.Map x₁ y₁) (v : S.Map x₂ y₂), HEq u v → HEq (F.onMap u) (F.onMap v) := by
        intro x₁ x₂ y₁ y₂ h1 h2 u v huv; cases h1; cases h2; cases eq_of_heq huv; exact HEq.rfl
      exact (hcong hx.symm hy.symm f (G.onMap g) hf).trans (hFG_map g)
    rw [hfg]
    exact twoCellIsoRefl T g
  · intro x y f g β
    have hx : G.onObj (F.onObj x) = x := hGF_obj x
    have hy : G.onObj (F.onObj y) = y := hGF_obj y
    have hf : HEq (G.onMap (F.onMap f)) f := hGF_map f
    have hg : HEq (G.onMap (F.onMap g)) g := hGF_map g
    have hcastCell : ∀ {x₁ x₂ y₁ y₂ : S.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂)
        {f₁ g₁ : S.Map x₁ y₁} {f₂ g₂ : S.Map x₂ y₂}
        (hf12 : HEq f₁ f₂) (hg12 : HEq g₁ g₂) (u : S.Cell2 f₁ g₁),
        ∃ v : S.Cell2 f₂ g₂, HEq v u := by
      intro x₁ x₂ y₁ y₂ h1 h2 f₁ g₁ f₂ g₂ hf12 hg12 u
      cases h1; cases h2; cases eq_of_heq hf12; cases eq_of_heq hg12; exact ⟨u, HEq.rfl⟩
    rcases hcastCell hx hy hf hg (G.onCell2 β) with ⟨α, hα⟩
    refine ⟨α, ?_, ?_⟩
    · apply eq_of_heq
      have hcong : ∀ {x₁ x₂ y₁ y₂ : S.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂)
          {f₁ g₁ : S.Map x₁ y₁} {f₂ g₂ : S.Map x₂ y₂}
          (hf12 : HEq f₁ f₂) (hg12 : HEq g₁ g₂)
          (u : S.Cell2 f₁ g₁) (v : S.Cell2 f₂ g₂),
          HEq u v → HEq (F.onCell2 u) (F.onCell2 v) := by
        intro x₁ x₂ y₁ y₂ h1 h2 f₁ g₁ f₂ g₂ hf12 hg12 u v huv
        cases h1; cases h2; cases eq_of_heq hf12; cases eq_of_heq hg12; cases eq_of_heq huv
        exact HEq.rfl
      exact (hcong hx.symm hy.symm hf.symm hg.symm α (G.onCell2 β) hα).trans (hFG_cell β)
    · intro α' hα'
      apply eq_of_heq
      have h1 : HEq (G.onCell2 (F.onCell2 α')) (G.onCell2 β) := by rw [hα']
      exact (hGF_cell α').symm.trans (h1.trans hα.symm)

def uCocone {I : SmallCat} {F : DoubleDiag I} {L : DoubleCat}
    (cL : DoubleCocone F L) : TwoCocone (uDiag F) (u L) where
  leg i := uFunctor (cL.leg i)
  comm f := by
    dsimp only [uDiag]
    rw [← uFunctor_comp, cL.comm f]

theorem colimit_comparison_of_uColimit {I : SmallCat} {F : DoubleDiag I}
    {L : DoubleCat} {cL : DoubleCocone F L}
    {P : TwoCat} {cP : TwoCocone (uDiag F) P}
    (hL : IsDoubleColimit F L cL)
    (hP : IsTwoColimit (uDiag F) P cP)
    {M : DoubleCat} {cM : DoubleCocone F M}
    (hM : IsDoubleColimit F M cM)
    (huM : IsTwoColimit (uDiag F) (u M) (uCocone cM))
    (m : TwoFunctor P (u L))
    (hm : ∀ i : I.Obj, TwoFunctor.comp m (cP.leg i) = uFunctor (cL.leg i)) :
    (∃ inv : TwoFunctor (u L) P,
      TwoFunctor.comp inv m = TwoFunctor.id P ∧
      TwoFunctor.comp m inv = TwoFunctor.id (u L)) ∧
    IsTwoEquiv m := by
  rcases hL M cM with ⟨φ, hφ_comm, _⟩
  rcases hM L cL with ⟨ψ, hψ_comm, _⟩
  have hψφ : DoubleFunctor.comp ψ φ = DoubleFunctor.id L := by
    rcases hL L cL with ⟨idL, _, huniq⟩
    have h1 := huniq (DoubleFunctor.comp ψ φ) (fun i => by
      rw [← DoubleFunctor.comp_assoc, hφ_comm i, hψ_comm i])
    have h2 := huniq (DoubleFunctor.id L) (fun i => DoubleFunctor.id_comp _)
    exact h1.trans h2.symm
  rcases huM P cP with ⟨α, hα_comm, _⟩
  let inv : TwoFunctor (u L) P := TwoFunctor.comp α (uFunctor φ)
  have hinv_m : TwoFunctor.comp inv m = TwoFunctor.id P := by
    rcases hP P cP with ⟨idP, _, huniq⟩
    have h1 := huniq (TwoFunctor.comp inv m) (fun i => by
      dsimp only [inv]
      rw [← TwoFunctor.comp_assoc, ← TwoFunctor.comp_assoc, hm i]
      exact (congrArg (TwoFunctor.comp α)
        ((uFunctor_comp φ (cL.leg i)).symm.trans (congrArg uFunctor (hφ_comm i)))).trans (hα_comm i))
    have h2 := huniq (TwoFunctor.id P) (fun i => TwoFunctor.id_comp _)
    exact h1.trans h2.symm
  have hm_inv : TwoFunctor.comp m inv = TwoFunctor.id (u L) := by
    have h_uM_eq : TwoFunctor.comp (TwoFunctor.comp (uFunctor φ) m) α = TwoFunctor.id (u M) := by
      rcases huM (u M) (uCocone cM) with ⟨idM, _, huniq⟩
      have h1 := huniq (TwoFunctor.comp (TwoFunctor.comp (uFunctor φ) m) α) (fun i => by
        rw [← TwoFunctor.comp_assoc, hα_comm i, ← TwoFunctor.comp_assoc, hm i]
        exact (uFunctor_comp φ (cL.leg i)).symm.trans (congrArg uFunctor (hφ_comm i)))
      have h2 := huniq (TwoFunctor.id (u M)) (fun i => TwoFunctor.id_comp _)
      exact h1.trans h2.symm
    calc
      TwoFunctor.comp m inv
          = TwoFunctor.comp (TwoFunctor.id (u L)) (TwoFunctor.comp m inv) := (TwoFunctor.id_comp _).symm
      _ = TwoFunctor.comp (uFunctor (DoubleFunctor.comp ψ φ)) (TwoFunctor.comp m inv) := by
          rw [hψφ, uFunctor_id]
      _ = TwoFunctor.comp (TwoFunctor.comp (uFunctor ψ) (uFunctor φ)) (TwoFunctor.comp m (TwoFunctor.comp α (uFunctor φ))) := by
          rw [uFunctor_comp]
      _ = TwoFunctor.comp (uFunctor ψ) (TwoFunctor.comp (TwoFunctor.comp (TwoFunctor.comp (uFunctor φ) m) α) (uFunctor φ)) := by
          simp only [TwoFunctor.comp_assoc]
      _ = TwoFunctor.comp (uFunctor ψ) (uFunctor φ) := by
          rw [h_uM_eq, TwoFunctor.id_comp]
      _ = TwoFunctor.id (u L) := by
          rw [← uFunctor_comp, hψφ, uFunctor_id]
  exact ⟨⟨inv, hinv_m, hm_inv⟩, isTwoEquiv_of_iso m inv hinv_m hm_inv⟩

end CoreHelpers

section Part1_Adjunction

def unitIso (T : TwoCat) : TwoIso (u (incl T)) T where
  toFun :=
    { onObj := fun a => a
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun α => α
      onId2 := fun _ => rfl
      onVcomp2 := fun _ _ => rfl
      onHcomp2 := fun _ _ => HEq.rfl }
  invFun :=
    { onObj := fun a => a
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun α => α
      onId2 := fun _ => rfl
      onVcomp2 := fun _ _ => rfl
      onHcomp2 := fun _ _ => HEq.rfl }
  inv_to := rfl
  to_inv := rfl

def adjToU {T : TwoCat} {D : DoubleCat} (F : DoubleFunctor (incl T) D) : TwoFunctor T (u D) :=
  TwoFunctor.comp (uFunctor F) (unitIso T).invFun

def adjFromU {T : TwoCat} {D : DoubleCat} (G : TwoFunctor T (u D)) : DoubleFunctor (incl T) D where
  onObj := G.onObj
  onHMap := G.onMap
  onHid := G.onId1
  onHcomp := G.onComp1
  onVMap {a b} u := by
    rcases u with ⟨rfl⟩
    exact D.vid (G.onObj a)
  onVid _ := rfl
  onVcomp {a b c} v u := by
    rcases u with ⟨rfl⟩; rcases v with ⟨rfl⟩
    exact (D.vid_vcomp (D.vid (G.onObj a))).symm
  onCell {a b c d} {t bt l r} α := by
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact G.onCell2 α
  onIdv f := by
    exact heq_of_eq (G.onId2 f)
  onVcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} β α := by
    rcases l₁ with ⟨rfl⟩; rcases r₁ with ⟨rfl⟩; rcases l₂ with ⟨rfl⟩; rcases r₂ with ⟨rfl⟩
    change HEq (G.onCell2 (T.vcomp2 β α)) (D.vcomp2 (G.onCell2 β) (G.onCell2 α))
    rw [G.onVcomp2 β α]
    exact castCell_heq rfl rfl (D.vid_vcomp (D.vid (G.onObj a))) (D.vid_vcomp (D.vid (G.onObj b)))
      (D.vcomp2 (G.onCell2 β) (G.onCell2 α))
  onIdh {a c} u := by
    rcases u with ⟨rfl⟩
    change HEq (G.onCell2 (T.id2 (T.id1 a))) (D.idh (D.vid (G.onObj a)))
    rw [G.onId2 (T.id1 a), ← D.idv_hid (G.onObj a)]
    have h := G.onId1 a
    generalize G.onMap (T.id1 a) = f at h ⊢
    cases h
    exact HEq.rfl
  onHcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} β α := by
    rcases l with ⟨rfl⟩; rcases m with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact G.onHcomp2 β α

theorem adjFromU_adjToU {T : TwoCat} {D : DoubleCat} (F : DoubleFunctor (incl T) D) :
    adjFromU (adjToU F) = F := by
  apply DoubleFunctor.ext_pointwise
  · intro _; rfl
  · intro _ _ _; exact HEq.rfl
  · intro a b u
    rcases u with ⟨rfl⟩
    exact heq_of_eq (F.onVid a).symm
  · intro a b c d t bt l r α
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact castCell_heq rfl rfl (F.onVid a) (F.onVid b) (F.onCell α)

theorem adjToU_adjFromU {T : TwoCat} {D : DoubleCat} (G : TwoFunctor T (u D)) :
    adjToU (adjFromU G) = G := by
  apply TwoFunctor.ext_pointwise
  · intro _; rfl
  · intro _ _ _; exact HEq.rfl
  · intro a b f g α
    exact castCell_heq rfl rfl rfl rfl (G.onCell2 α)

theorem adjToU_nat_left {S T : TwoCat} {D : DoubleCat}
    (H : TwoFunctor S T) (F : DoubleFunctor (incl T) D) :
    adjToU (DoubleFunctor.comp F (inclFunctor H)) = TwoFunctor.comp (adjToU F) H := by
  apply TwoFunctor.ext_pointwise
  · intro _; rfl
  · intro _ _ _; exact HEq.rfl
  · intro a b f g α
    dsimp only [adjToU, uFunctor, TwoFunctor.comp, DoubleFunctor.comp, unitIso, inclFunctor]
    exact (castCell_heq rfl rfl ((DoubleFunctor.comp F (inclFunctor H)).onVid a)
      ((DoubleFunctor.comp F (inclFunctor H)).onVid b) (F.onCell (H.onCell2 α))).trans
      (castCell_heq rfl rfl (F.onVid (H.onObj a)) (F.onVid (H.onObj b)) (F.onCell (H.onCell2 α))).symm

theorem adjToU_nat_right {T : TwoCat} {D E : DoubleCat}
    (K : DoubleFunctor D E) (F : DoubleFunctor (incl T) D) :
    adjToU (DoubleFunctor.comp K F) = TwoFunctor.comp (uFunctor K) (adjToU F) := by
  dsimp only [adjToU]
  rw [uFunctor_comp, TwoFunctor.comp_assoc]

end Part1_Adjunction

section Part2a_VerticallyTrivial

def inclCocone {I : SmallCat} {G : TwoDiag I} {P : TwoCat}
    (cP : TwoCocone G P) : DoubleCocone (inclDiag G) (incl P) where
  leg i := inclFunctor (cP.leg i)
  comm f := by
    dsimp only [inclDiag]
    rw [← inclFunctor_comp, cP.comm f]

theorem part2a_vertically_trivial
    (I : SmallCat) (G : TwoDiag I) (L : DoubleCat) (cL : DoubleCocone (inclDiag G) L)
    (P : TwoCat) (cP : TwoCocone (uDiag (inclDiag G)) P)
    (hL : IsDoubleColimit (inclDiag G) L cL)
    (hP : IsTwoColimit (uDiag (inclDiag G)) P cP)
    (m : TwoFunctor P (u L))
    (hm : ∀ i : I.Obj, TwoFunctor.comp m (cP.leg i) = uFunctor (cL.leg i)) :
    (∃ inv : TwoFunctor (u L) P,
      TwoFunctor.comp inv m = TwoFunctor.id P ∧
      TwoFunctor.comp m inv = TwoFunctor.id (u L)) ∧
    IsTwoEquiv m := by
  let cPG : TwoCocone G P :=
    { leg := fun i => TwoFunctor.comp (cP.leg i) (unitIso (G.obj i)).invFun
      comm := fun {i j} f => by
        have hcomm : TwoFunctor.comp (cP.leg j) ((uDiag (inclDiag G)).map f) = cP.leg i :=
          cP.comm f
        apply TwoFunctor.ext_pointwise
        · intro a
          exact congrFun (congrArg TwoFunctor.onObj hcomm) a
        · intro a b k
          exact TwoFunctor.onMap_heq_of_eq hcomm k
        · intro a b k₁ k₂ α
          exact TwoFunctor.onCell2_heq_of_eq hcomm α }
  let cM : DoubleCocone (inclDiag G) (incl P) := inclCocone cPG
  have hM : IsDoubleColimit (inclDiag G) (incl P) cM := by
    intro E cE
    let cE' : TwoCocone (uDiag (inclDiag G)) (u E) := uCocone cE
    rcases hP (u E) cE' with ⟨g, hg_comm, hg_uniq⟩
    refine ⟨adjFromU g, ?_, ?_⟩
    · intro i
      have h1 : adjToU (DoubleFunctor.comp (adjFromU g) (inclFunctor (cPG.leg i))) =
          adjToU (cE.leg i) := by
        rw [adjToU_nat_left, adjToU_adjFromU]
        exact (TwoFunctor.comp_assoc g (cP.leg i) (unitIso (G.obj i)).invFun).trans
          (congrArg (fun k => TwoFunctor.comp k (unitIso (G.obj i)).invFun) (hg_comm i))
      have h2 := congrArg adjFromU h1
      exact (adjFromU_adjToU _).symm.trans (h2.trans (adjFromU_adjToU (cE.leg i)))
    · intro h' hh'
      have h1 : adjToU h' = g := by
        apply hg_uniq (adjToU h')
        intro i
        have hi : adjToU (DoubleFunctor.comp h' (inclFunctor (cPG.leg i))) = adjToU (cE.leg i) :=
          congrArg adjToU (hh' i)
        rw [adjToU_nat_left] at hi
        apply TwoFunctor.ext_pointwise
        · intro a
          exact congrFun (congrArg TwoFunctor.onObj hi) a
        · intro a b k
          exact TwoFunctor.onMap_heq_of_eq hi k
        · intro a b k₁ k₂ α
          exact TwoFunctor.onCell2_heq_of_eq hi α
      rw [← adjFromU_adjToU h', h1]
  have huM : IsTwoColimit (uDiag (inclDiag G)) (u (incl P)) (uCocone cM) := by
    intro T cT
    rcases hP T cT with ⟨g, hg_comm, hg_uniq⟩
    refine ⟨TwoFunctor.comp g (unitIso P).toFun, ?_, ?_⟩
    · intro i
      have hleg : TwoFunctor.comp (unitIso P).toFun ((uCocone cM).leg i) = cP.leg i := by
        apply TwoFunctor.ext_pointwise
        · intro _; rfl
        · intro _ _ _; exact HEq.rfl
        · intro _ _ _ _ _; exact HEq.rfl
      rw [← TwoFunctor.comp_assoc, hleg, hg_comm i]
    · intro h' hh'
      have h1 : TwoFunctor.comp h' (unitIso P).invFun = g := by
        apply hg_uniq
        intro i
        have hleg : TwoFunctor.comp (unitIso P).invFun (cP.leg i) = (uCocone cM).leg i := by
          apply TwoFunctor.ext_pointwise
          · intro _; rfl
          · intro _ _ _; exact HEq.rfl
          · intro _ _ _ _ _; exact HEq.rfl
        rw [← TwoFunctor.comp_assoc, hleg, hh' i]
      calc
        h' = TwoFunctor.comp h' (TwoFunctor.id _) := (TwoFunctor.comp_id _).symm
        _ = TwoFunctor.comp h' (TwoFunctor.comp (unitIso P).invFun (unitIso P).toFun) := by
            rw [(unitIso P).inv_to]
        _ = TwoFunctor.comp (TwoFunctor.comp h' (unitIso P).invFun) (unitIso P).toFun := by
            rw [TwoFunctor.comp_assoc]
        _ = TwoFunctor.comp g (unitIso P).toFun := by rw [h1]
  exact colimit_comparison_of_uColimit hL hP hM huM m hm

end Part2a_VerticallyTrivial

section Part2b_Coproducts

def CoprodObj {Idx : Type} (F : DoubleDiag (discreteCat Idx)) : Type :=
  Σ i : Idx, (F.obj i).Obj

def CoprodHMap {Idx : Type} (F : DoubleDiag (discreteCat Idx)) (a b : CoprodObj F) : Type :=
  match a, b with
  | ⟨i, x⟩, ⟨j, y⟩ => Σ' h : i = j, (F.obj j).HMap (h ▸ x) y

def CoprodVMap {Idx : Type} (F : DoubleDiag (discreteCat Idx)) (a b : CoprodObj F) : Type :=
  match a, b with
  | ⟨i, x⟩, ⟨j, y⟩ => Σ' h : i = j, (F.obj j).VMap (h ▸ x) y

def CoprodCell {Idx : Type} (F : DoubleDiag (discreteCat Idx))
    {a b c d : CoprodObj F}
    (t : CoprodHMap F a b) (bt : CoprodHMap F c d)
    (l : CoprodVMap F a c) (r : CoprodVMap F b d) : Type :=
  match a, b, c, d, t, bt, l, r with
  | ⟨i, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨rfl, t'⟩, ⟨rfl, bt'⟩, ⟨rfl, l'⟩, ⟨rfl, r'⟩ =>
    (F.obj i).Cell t' bt' l' r'

def coprodDoubleCat {Idx : Type} (F : DoubleDiag (discreteCat Idx)) : DoubleCat where
  Obj := CoprodObj F
  HMap := CoprodHMap F
  hid a := ⟨rfl, (F.obj a.1).hid a.2⟩
  hcomp {a b c} g f :=
    match a, b, c, f, g with
    | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨rfl, f'⟩, ⟨rfl, g'⟩ => ⟨rfl, (F.obj _).hcomp g' f'⟩
  hid_hcomp {a b} f := by
    rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; rcases f with ⟨rfl, f'⟩
    exact congrArg (PSigma.mk rfl) ((F.obj i).hid_hcomp f')
  hcomp_hid {a b} f := by
    rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; rcases f with ⟨rfl, f'⟩
    exact congrArg (PSigma.mk rfl) ((F.obj i).hcomp_hid f')
  hcomp_assoc {a b c d} h g f := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
    rcases f with ⟨rfl, f'⟩; rcases g with ⟨rfl, g'⟩; rcases h with ⟨rfl, h'⟩
    exact congrArg (PSigma.mk rfl) ((F.obj i).hcomp_assoc h' g' f')
  VMap := CoprodVMap F
  vid a := ⟨rfl, (F.obj a.1).vid a.2⟩
  vcomp {a b c} v u :=
    match a, b, c, u, v with
    | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨rfl, u'⟩, ⟨rfl, v'⟩ => ⟨rfl, (F.obj _).vcomp v' u'⟩
  vid_vcomp {a b} u := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases u with ⟨rfl, u'⟩
    exact congrArg (PSigma.mk rfl) ((F.obj i).vid_vcomp u')
  vcomp_vid {a b} u := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases u with ⟨rfl, u'⟩
    exact congrArg (PSigma.mk rfl) ((F.obj i).vcomp_vid u')
  vcomp_assoc {a b c d} w v u := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
    rcases u with ⟨rfl, u'⟩; rcases v with ⟨rfl, v'⟩; rcases w with ⟨rfl, w'⟩
    exact congrArg (PSigma.mk rfl) ((F.obj i).vcomp_assoc w' v' u')
  Cell := CoprodCell F
  idv {a b} f :=
    match a, b, f with
    | ⟨i, _⟩, ⟨_, _⟩, ⟨rfl, f'⟩ => (F.obj i).idv f'
  vcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} β α :=
    match a, b, c, d, e, f0, t, m, bt, l₁, r₁, l₂, r₂, β, α with
    | ⟨i, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩,
      ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, β', α' =>
      (F.obj i).vcomp2 β' α'
  idv_vcomp2 {a b c d} {t bt l r} α := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
    rcases t with ⟨rfl, _⟩; rcases bt with ⟨rfl, _⟩; rcases l with ⟨rfl, _⟩; rcases r with ⟨_, _⟩
    exact (F.obj i).idv_vcomp2 α
  vcomp2_idv {a b c d} {t bt l r} α := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
    rcases t with ⟨rfl, _⟩; rcases bt with ⟨rfl, _⟩; rcases l with ⟨rfl, _⟩; rcases r with ⟨_, _⟩
    exact (F.obj i).vcomp2_idv α
  vcomp2_assoc {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄} {h₁ h₂ h₃ h₄} {l₁ r₁ l₂ r₂ l₃ r₃} γ β α := by
    rcases a₁ with ⟨i, _⟩; rcases b₁ with ⟨_, _⟩; rcases a₂ with ⟨_, _⟩; rcases b₂ with ⟨_, _⟩
    rcases a₃ with ⟨_, _⟩; rcases b₃ with ⟨_, _⟩; rcases a₄ with ⟨_, _⟩; rcases b₄ with ⟨_, _⟩
    rcases h₁ with ⟨rfl, _⟩; rcases h₂ with ⟨rfl, _⟩; rcases h₃ with ⟨rfl, _⟩; rcases h₄ with ⟨rfl, _⟩
    rcases l₁ with ⟨rfl, _⟩; rcases r₁ with ⟨_, _⟩; rcases l₂ with ⟨rfl, _⟩; rcases r₂ with ⟨_, _⟩
    rcases l₃ with ⟨rfl, _⟩; rcases r₃ with ⟨_, _⟩
    exact (F.obj i).vcomp2_assoc γ β α
  idh {a c} u :=
    match a, c, u with
    | ⟨i, _⟩, ⟨_, _⟩, ⟨rfl, u'⟩ => (F.obj i).idh u'
  hcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} β α :=
    match a, b, c, d, e, f0, t₁, t₂, b₁, b₂, l, m, r, β, α with
    | ⟨i, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩,
      ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, β', α' =>
      (F.obj i).hcomp2 β' α'
  idh_hcomp2 {a b c d} {t bt l r} α := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
    rcases t with ⟨rfl, _⟩; rcases bt with ⟨rfl, _⟩; rcases l with ⟨rfl, _⟩; rcases r with ⟨_, _⟩
    exact (F.obj i).idh_hcomp2 α
  hcomp2_idh {a b c d} {t bt l r} α := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
    rcases t with ⟨rfl, _⟩; rcases bt with ⟨rfl, _⟩; rcases l with ⟨rfl, _⟩; rcases r with ⟨_, _⟩
    exact (F.obj i).hcomp2_idh α
  hcomp2_assoc {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄} {t₁ t₂ t₃ bt₁ bt₂ bt₃} {v₁ v₂ v₃ v₄} γ β α := by
    rcases a₁ with ⟨i, _⟩; rcases a₂ with ⟨_, _⟩; rcases a₃ with ⟨_, _⟩; rcases a₄ with ⟨_, _⟩
    rcases b₁ with ⟨_, _⟩; rcases b₂ with ⟨_, _⟩; rcases b₃ with ⟨_, _⟩; rcases b₄ with ⟨_, _⟩
    rcases t₁ with ⟨rfl, _⟩; rcases t₂ with ⟨rfl, _⟩; rcases t₃ with ⟨rfl, _⟩
    rcases bt₁ with ⟨rfl, _⟩; rcases bt₂ with ⟨rfl, _⟩; rcases bt₃ with ⟨rfl, _⟩
    rcases v₁ with ⟨rfl, _⟩; rcases v₂ with ⟨_, _⟩; rcases v₃ with ⟨_, _⟩; rcases v₄ with ⟨_, _⟩
    exact (F.obj i).hcomp2_assoc γ β α
  idv_hid a := (F.obj a.1).idv_hid a.2
  idv_hcomp {a b c} f' f := by
    rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩
    rcases f with ⟨rfl, f₁⟩; rcases f' with ⟨rfl, f₂⟩
    exact (F.obj i).idv_hcomp f₂ f₁
  idh_vcomp {a c e} u₂ u₁ := by
    rcases a with ⟨i, _⟩; rcases c with ⟨_, _⟩; rcases e with ⟨_, _⟩
    rcases u₁ with ⟨rfl, u₁'⟩; rcases u₂ with ⟨rfl, u₂'⟩
    exact (F.obj i).idh_vcomp u₂' u₁'
  interchange {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃} {t₁ t₂ m₁ m₂ bt₁ bt₂} {l₁ v₁ r₁ l₂ v₂ r₂} β' α' β α := by
    rcases a₁ with ⟨i, _⟩; rcases a₂ with ⟨_, _⟩; rcases a₃ with ⟨_, _⟩
    rcases b₁ with ⟨_, _⟩; rcases b₂ with ⟨_, _⟩; rcases b₃ with ⟨_, _⟩
    rcases c₁ with ⟨_, _⟩; rcases c₂ with ⟨_, _⟩; rcases c₃ with ⟨_, _⟩
    rcases t₁ with ⟨rfl, _⟩; rcases t₂ with ⟨rfl, _⟩
    rcases m₁ with ⟨rfl, _⟩; rcases m₂ with ⟨rfl, _⟩
    rcases bt₁ with ⟨rfl, _⟩; rcases bt₂ with ⟨rfl, _⟩
    rcases l₁ with ⟨rfl, _⟩; rcases v₁ with ⟨_, _⟩; rcases r₁ with ⟨_, _⟩
    rcases l₂ with ⟨rfl, _⟩; rcases v₂ with ⟨_, _⟩; rcases r₂ with ⟨_, _⟩
    exact (F.obj i).interchange β' α' β α

def coprodLeg {Idx : Type} (F : DoubleDiag (discreteCat Idx)) (i : Idx) :
    DoubleFunctor (F.obj i) (coprodDoubleCat F) where
  onObj x := ⟨i, x⟩
  onHMap f := ⟨rfl, f⟩
  onHid _ := rfl
  onHcomp _ _ := rfl
  onVMap u := ⟨rfl, u⟩
  onVid _ := rfl
  onVcomp _ _ := rfl
  onCell α := α
  onIdv _ := HEq.rfl
  onVcomp2 _ _ := HEq.rfl
  onIdh _ := HEq.rfl
  onHcomp2 _ _ := HEq.rfl

def coprodCocone {Idx : Type} (F : DoubleDiag (discreteCat Idx)) :
    DoubleCocone F (coprodDoubleCat F) where
  leg := coprodLeg F
  comm {i j} f := by
    rcases f with ⟨rfl⟩
    change DoubleFunctor.comp (coprodLeg F i) (F.map ((discreteCat Idx).id i)) = coprodLeg F i
    rw [F.map_id i, DoubleFunctor.comp_id]

theorem coprod_isDoubleColimit {Idx : Type} (F : DoubleDiag (discreteCat Idx)) :
    IsDoubleColimit F (coprodDoubleCat F) (coprodCocone F) := by
  intro E cE
  let h : DoubleFunctor (coprodDoubleCat F) E :=
    { onObj := fun p => (cE.leg p.1).onObj p.2
      onHMap := fun {a b} f =>
        match a, b, f with | ⟨i, _⟩, ⟨_, _⟩, ⟨rfl, f'⟩ => (cE.leg i).onHMap f'
      onHid := fun p => (cE.leg p.1).onHid p.2
      onHcomp := fun {a b c} g f => by
        rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩
        rcases f with ⟨rfl, f'⟩; rcases g with ⟨rfl, g'⟩
        exact (cE.leg i).onHcomp g' f'
      onVMap := fun {a b} u =>
        match a, b, u with | ⟨i, _⟩, ⟨_, _⟩, ⟨rfl, u'⟩ => (cE.leg i).onVMap u'
      onVid := fun p => (cE.leg p.1).onVid p.2
      onVcomp := fun {a b c} v u => by
        rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩
        rcases u with ⟨rfl, u'⟩; rcases v with ⟨rfl, v'⟩
        exact (cE.leg i).onVcomp v' u'
      onCell := fun {a b c d} {t bt l r} α =>
        match a, b, c, d, t, bt, l, r, α with
        | ⟨i, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, α' =>
          (cE.leg i).onCell α'
      onIdv := fun {a b} f => by
        rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases f with ⟨rfl, f'⟩
        exact (cE.leg i).onIdv f'
      onVcomp2 := fun {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} β α => by
        rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩
        rcases d with ⟨_, _⟩; rcases e with ⟨_, _⟩; rcases f0 with ⟨_, _⟩
        rcases t with ⟨rfl, _⟩; rcases m with ⟨rfl, _⟩; rcases bt with ⟨rfl, _⟩
        rcases l₁ with ⟨rfl, _⟩; rcases r₁ with ⟨_, _⟩; rcases l₂ with ⟨rfl, _⟩; rcases r₂ with ⟨_, _⟩
        exact (cE.leg i).onVcomp2 β α
      onIdh := fun {a c} u => by
        rcases a with ⟨i, _⟩; rcases c with ⟨_, _⟩; rcases u with ⟨rfl, u'⟩
        exact (cE.leg i).onIdh u'
      onHcomp2 := fun {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} β α => by
        rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩
        rcases d with ⟨_, _⟩; rcases e with ⟨_, _⟩; rcases f0 with ⟨_, _⟩
        rcases t₁ with ⟨rfl, _⟩; rcases t₂ with ⟨rfl, _⟩; rcases b₁ with ⟨rfl, _⟩; rcases b₂ with ⟨rfl, _⟩
        rcases l with ⟨rfl, _⟩; rcases m with ⟨_, _⟩; rcases r with ⟨_, _⟩
        exact (cE.leg i).onHcomp2 β α }
  refine ⟨h, ?_, ?_⟩
  · intro i
    apply DoubleFunctor.ext_pointwise
    · intro _; rfl
    · intro _ _ _; exact HEq.rfl
    · intro _ _ _; exact HEq.rfl
    · intro _ _ _ _ _ _ _ _ _; exact HEq.rfl
  · intro h' hh'
    apply DoubleFunctor.ext_pointwise
    · intro p; exact congrFun (congrArg DoubleFunctor.onObj (hh' p.1)) p.2
    · intro a b f
      rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases f with ⟨rfl, f'⟩
      exact DoubleFunctor.onHMap_heq_of_eq (hh' i) f'
    · intro a b u
      rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases u with ⟨rfl, u'⟩
      exact DoubleFunctor.onVMap_heq_of_eq (hh' i) u'
    · intro a b c d t bt l r α
      rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
      rcases t with ⟨rfl, _⟩; rcases bt with ⟨rfl, _⟩; rcases l with ⟨rfl, _⟩; rcases r with ⟨_, _⟩
      exact DoubleFunctor.onCell_heq_of_eq (hh' i) α

theorem coprod_isTwoColimit {Idx : Type} (F : DoubleDiag (discreteCat Idx)) :
    IsTwoColimit (uDiag F) (u (coprodDoubleCat F)) (uCocone (coprodCocone F)) := by
  intro T cT
  let h : TwoFunctor (u (coprodDoubleCat F)) T :=
    { onObj := fun p => (cT.leg p.1).onObj p.2
      onMap := fun {a b} f =>
        match a, b, f with | ⟨i, _⟩, ⟨_, _⟩, ⟨rfl, f'⟩ => (cT.leg i).onMap f'
      onId1 := fun p => (cT.leg p.1).onId1 p.2
      onComp1 := fun {a b c} g f => by
        rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩
        rcases f with ⟨rfl, f'⟩; rcases g with ⟨rfl, g'⟩
        exact (cT.leg i).onComp1 g' f'
      onCell2 := fun {a b} {f g} α =>
        match a, b, f, g, α with
        | ⟨i, _⟩, ⟨_, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, α' => (cT.leg i).onCell2 α'
      onId2 := fun {a b} f => by
        rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases f with ⟨rfl, f'⟩
        exact (cT.leg i).onId2 f'
      onVcomp2 := fun {a b} {f g h0} β α => by
        rcases a with ⟨i, a'⟩; rcases b with ⟨j, b'⟩
        rcases f with ⟨rfl, f'⟩; rcases g with ⟨_, g'⟩; rcases h0 with ⟨_, h'⟩
        have hEq : (u (coprodDoubleCat F)).vcomp2 β α = (u (F.obj i)).vcomp2 β α := by
          apply eq_of_heq
          exact (castCell_heq (D := coprodDoubleCat F) rfl rfl _ _ _).trans
            (castCell_heq (D := F.obj i) rfl rfl _ _ _).symm
        change (cT.leg i).onCell2 ((u (coprodDoubleCat F)).vcomp2 β α) =
          T.vcomp2 ((cT.leg i).onCell2 β) ((cT.leg i).onCell2 α)
        rw [hEq]
        exact (cT.leg i).onVcomp2 β α
      onHcomp2 := fun {a b c} {f g} {f' g'} β α => by
        rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩
        rcases f with ⟨rfl, _⟩; rcases g with ⟨_, _⟩; rcases f' with ⟨rfl, _⟩; rcases g' with ⟨_, _⟩
        exact (cT.leg i).onHcomp2 β α }
  refine ⟨h, ?_, ?_⟩
  · intro i
    apply TwoFunctor.ext_pointwise
    · intro _; rfl
    · intro _ _ _; exact HEq.rfl
    · intro _ _ _ _ _; exact HEq.rfl
  · intro h' hh'
    apply TwoFunctor.ext_pointwise
    · intro p; exact congrFun (congrArg TwoFunctor.onObj (hh' p.1)) p.2
    · intro a b f
      rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases f with ⟨rfl, f'⟩
      exact TwoFunctor.onMap_heq_of_eq (hh' i) f'
    · intro a b f g α
      rcases a with ⟨i, _⟩; rcases b with ⟨_, _⟩; rcases f with ⟨rfl, _⟩; rcases g with ⟨_, _⟩
      exact TwoFunctor.onCell2_heq_of_eq (hh' i) α

theorem part2b_coproducts
    (Idx : Type) (F : DoubleDiag (discreteCat Idx))
    (L : DoubleCat) (cL : DoubleCocone F L)
    (P : TwoCat) (cP : TwoCocone (uDiag F) P)
    (hL : IsDoubleColimit F L cL)
    (hP : IsTwoColimit (uDiag F) P cP)
    (m : TwoFunctor P (u L))
    (hm : ∀ i : Idx, TwoFunctor.comp m (cP.leg i) = uFunctor (cL.leg i)) :
    (∃ inv : TwoFunctor (u L) P,
      TwoFunctor.comp inv m = TwoFunctor.id P ∧
      TwoFunctor.comp m inv = TwoFunctor.id (u L)) ∧
    IsTwoEquiv m :=
  colimit_comparison_of_uColimit hL hP (coprod_isDoubleColimit F) (coprod_isTwoColimit F) m hm

end Part2b_Coproducts


section Part2c_DirectedColimits

noncomputable def quotOut {α : Sort _} {s : Setoid α} (q : Quotient s) : α :=
  Classical.choose (Quotient.exists_rep q)

theorem quotOut_eq {α : Sort _} {s : Setoid α} (q : Quotient s) :
    Quotient.mk s (quotOut q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

variable {Q : DirectedPreorder} (F : DoubleDiag (preorderCat Q))

def tr {i j : Q.Elem} (h : Q.le i j) : DoubleFunctor (F.obj i) (F.obj j) :=
  F.map ⟨h⟩

theorem tr_refl (i : Q.Elem) : tr F (Q.refl i) = DoubleFunctor.id (F.obj i) :=
  F.map_id i

theorem tr_trans {i j k : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k) :
    tr F (Q.trans h1 h2) = DoubleFunctor.comp (tr F h2) (tr F h1) :=
  F.map_comp ⟨h2⟩ ⟨h1⟩

theorem tr_refl_obj (i : Q.Elem) (x : (F.obj i).Obj) : (tr F (Q.refl i)).onObj x = x :=
  congrFun (congrArg DoubleFunctor.onObj (tr_refl F i)) x

theorem tr_refl_hmap (i : Q.Elem) {x y : (F.obj i).Obj} (f : (F.obj i).HMap x y) :
    HEq ((tr F (Q.refl i)).onHMap f) f :=
  DoubleFunctor.onHMap_heq_of_eq (tr_refl F i) f

theorem tr_refl_vmap (i : Q.Elem) {x y : (F.obj i).Obj} (u : (F.obj i).VMap x y) :
    HEq ((tr F (Q.refl i)).onVMap u) u :=
  DoubleFunctor.onVMap_heq_of_eq (tr_refl F i) u

theorem tr_refl_cell (i : Q.Elem) {a b c d : (F.obj i).Obj}
    {t : (F.obj i).HMap a b} {bt : (F.obj i).HMap c d}
    {l : (F.obj i).VMap a c} {r : (F.obj i).VMap b d}
    (α : (F.obj i).Cell t bt l r) :
    HEq ((tr F (Q.refl i)).onCell α) α :=
  DoubleFunctor.onCell_heq_of_eq (tr_refl F i) α

theorem tr_trans_obj {i j k : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k) (x : (F.obj i).Obj) :
    (tr F (Q.trans h1 h2)).onObj x = (tr F h2).onObj ((tr F h1).onObj x) :=
  congrFun (congrArg DoubleFunctor.onObj (tr_trans F h1 h2)) x

theorem tr_trans_hmap {i j k : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k)
    {x y : (F.obj i).Obj} (f : (F.obj i).HMap x y) :
    HEq ((tr F (Q.trans h1 h2)).onHMap f) ((tr F h2).onHMap ((tr F h1).onHMap f)) :=
  DoubleFunctor.onHMap_heq_of_eq (tr_trans F h1 h2) f

theorem tr_trans_vmap {i j k : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k)
    {x y : (F.obj i).Obj} (u : (F.obj i).VMap x y) :
    HEq ((tr F (Q.trans h1 h2)).onVMap u) ((tr F h2).onVMap ((tr F h1).onVMap u)) :=
  DoubleFunctor.onVMap_heq_of_eq (tr_trans F h1 h2) u

theorem tr_trans_cell {i j k : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k)
    {a b c d : (F.obj i).Obj}
    {t : (F.obj i).HMap a b} {bt : (F.obj i).HMap c d}
    {l : (F.obj i).VMap a c} {r : (F.obj i).VMap b d}
    (α : (F.obj i).Cell t bt l r) :
    HEq ((tr F (Q.trans h1 h2)).onCell α) ((tr F h2).onCell ((tr F h1).onCell α)) :=
  DoubleFunctor.onCell_heq_of_eq (tr_trans F h1 h2) α

theorem tr_obj_trans_eq {i j k m : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k)
    (h3 : Q.le i m) (h4 : Q.le m k) (x : (F.obj i).Obj) :
    (tr F h2).onObj ((tr F h1).onObj x) = (tr F h4).onObj ((tr F h3).onObj x) :=
  (tr_trans_obj F h1 h2 x).symm.trans (tr_trans_obj F h3 h4 x)

theorem tr_hmap_trans_heq {i j k m : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k)
    (h3 : Q.le i m) (h4 : Q.le m k) {x y : (F.obj i).Obj} (f : (F.obj i).HMap x y) :
    HEq ((tr F h2).onHMap ((tr F h1).onHMap f)) ((tr F h4).onHMap ((tr F h3).onHMap f)) :=
  (tr_trans_hmap F h1 h2 f).symm.trans (tr_trans_hmap F h3 h4 f)

theorem tr_vmap_trans_heq {i j k m : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k)
    (h3 : Q.le i m) (h4 : Q.le m k) {x y : (F.obj i).Obj} (u : (F.obj i).VMap x y) :
    HEq ((tr F h2).onVMap ((tr F h1).onVMap u)) ((tr F h4).onVMap ((tr F h3).onVMap u)) :=
  (tr_trans_vmap F h1 h2 u).symm.trans (tr_trans_vmap F h3 h4 u)

theorem tr_cell_trans_heq {i j k m : Q.Elem} (h1 : Q.le i j) (h2 : Q.le j k)
    (h3 : Q.le i m) (h4 : Q.le m k) {a b c d : (F.obj i).Obj}
    {t : (F.obj i).HMap a b} {bt : (F.obj i).HMap c d}
    {l : (F.obj i).VMap a c} {r : (F.obj i).VMap b d}
    (α : (F.obj i).Cell t bt l r) :
    HEq ((tr F h2).onCell ((tr F h1).onCell α)) ((tr F h4).onCell ((tr F h3).onCell α)) :=
  (tr_trans_cell F h1 h2 α).symm.trans (tr_trans_cell F h3 h4 α)

-- Congruence helpers
theorem df_onHMap_heq {D E : DoubleCat} (G : DoubleFunctor D E)
    {a₁ a₂ b₁ b₂ : D.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : D.HMap a₁ b₁} {f₂ : D.HMap a₂ b₂} (hf : HEq f₁ f₂) :
    HEq (G.onHMap f₁) (G.onHMap f₂) := by
  cases ha; cases hb; cases eq_of_heq hf; exact HEq.rfl

theorem df_onVMap_heq {D E : DoubleCat} (G : DoubleFunctor D E)
    {a₁ a₂ b₁ b₂ : D.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {u₁ : D.VMap a₁ b₁} {u₂ : D.VMap a₂ b₂} (hu : HEq u₁ u₂) :
    HEq (G.onVMap u₁) (G.onVMap u₂) := by
  cases ha; cases hb; cases eq_of_heq hu; exact HEq.rfl

theorem df_onCell_heq {D E : DoubleCat} (G : DoubleFunctor D E)
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : D.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {t₁ : D.HMap a₁ b₁} {t₂ : D.HMap a₂ b₂}
    {bt₁ : D.HMap c₁ d₁} {bt₂ : D.HMap c₂ d₂}
    {l₁ : D.VMap a₁ c₁} {l₂ : D.VMap a₂ c₂}
    {r₁ : D.VMap b₁ d₁} {r₂ : D.VMap b₂ d₂}
    (ht : HEq t₁ t₂) (hbt : HEq bt₁ bt₂) (hl : HEq l₁ l₂) (hr : HEq r₁ r₂)
    {α₁ : D.Cell t₁ bt₁ l₁ r₁} {α₂ : D.Cell t₂ bt₂ l₂ r₂} (hα : HEq α₁ α₂) :
    HEq (G.onCell α₁) (G.onCell α₂) := by
  cases ha; cases hb; cases hc; cases hd
  cases eq_of_heq ht; cases eq_of_heq hbt; cases eq_of_heq hl; cases eq_of_heq hr
  cases eq_of_heq hα; exact HEq.rfl

theorem tf_onMap_heq {S T : TwoCat} (G : TwoFunctor S T)
    {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : S.Map a₁ b₁} {f₂ : S.Map a₂ b₂} (hf : HEq f₁ f₂) :
    HEq (G.onMap f₁) (G.onMap f₂) := by
  cases ha; cases hb; cases eq_of_heq hf; exact HEq.rfl

theorem tf_onCell2_heq {S T : TwoCat} (G : TwoFunctor S T)
    {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ g₁ : S.Map a₁ b₁} {f₂ g₂ : S.Map a₂ b₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    {α₁ : S.Cell2 f₁ g₁} {α₂ : S.Cell2 f₂ g₂} (hα : HEq α₁ α₂) :
    HEq (G.onCell2 α₁) (G.onCell2 α₂) := by
  cases ha; cases hb; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hα; exact HEq.rfl

def castHMap {D : DoubleCat} {a₁ a₂ b₁ b₂ : D.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : D.HMap a₁ b₁) : D.HMap a₂ b₂ := by
  cases ha; cases hb; exact f

theorem castHMap_heq {D : DoubleCat} {a₁ a₂ b₁ b₂ : D.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : D.HMap a₁ b₁) : HEq (castHMap ha hb f) f := by
  cases ha; cases hb; exact HEq.rfl

def castVMap {D : DoubleCat} {a₁ a₂ b₁ b₂ : D.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (u : D.VMap a₁ b₁) : D.VMap a₂ b₂ := by
  cases ha; cases hb; exact u

theorem castVMap_heq {D : DoubleCat} {a₁ a₂ b₁ b₂ : D.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (u : D.VMap a₁ b₁) : HEq (castVMap ha hb u) u := by
  cases ha; cases hb; exact HEq.rfl

def castCellFull {D : DoubleCat} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : D.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {t₁ : D.HMap a₁ b₁} {t₂ : D.HMap a₂ b₂}
    {bt₁ : D.HMap c₁ d₁} {bt₂ : D.HMap c₂ d₂}
    {l₁ : D.VMap a₁ c₁} {l₂ : D.VMap a₂ c₂}
    {r₁ : D.VMap b₁ d₁} {r₂ : D.VMap b₂ d₂}
    (ht : HEq t₁ t₂) (hbt : HEq bt₁ bt₂) (hl : HEq l₁ l₂) (hr : HEq r₁ r₂)
    (α : D.Cell t₁ bt₁ l₁ r₁) : D.Cell t₂ bt₂ l₂ r₂ := by
  cases ha; cases hb; cases hc; cases hd
  cases eq_of_heq ht; cases eq_of_heq hbt; cases eq_of_heq hl; cases eq_of_heq hr
  exact α

theorem castCellFull_heq {D : DoubleCat} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : D.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {t₁ : D.HMap a₁ b₁} {t₂ : D.HMap a₂ b₂}
    {bt₁ : D.HMap c₁ d₁} {bt₂ : D.HMap c₂ d₂}
    {l₁ : D.VMap a₁ c₁} {l₂ : D.VMap a₂ c₂}
    {r₁ : D.VMap b₁ d₁} {r₂ : D.VMap b₂ d₂}
    (ht : HEq t₁ t₂) (hbt : HEq bt₁ bt₂) (hl : HEq l₁ l₂) (hr : HEq r₁ r₂)
    (α : D.Cell t₁ bt₁ l₁ r₁) :
    HEq (castCellFull ha hb hc hd ht hbt hl hr α) α := by
  cases ha; cases hb; cases hc; cases hd
  cases eq_of_heq ht; cases eq_of_heq hbt; cases eq_of_heq hl; cases eq_of_heq hr
  exact HEq.rfl

-- Layer 1: Objects
abbrev ObjRaw := Σ i : Q.Elem, (F.obj i).Obj

def ObjRel (p q : ObjRaw F) : Prop :=
  ∃ (k : Q.Elem) (hp : Q.le p.1 k) (hq : Q.le q.1 k),
    (tr F hp).onObj p.2 = (tr F hq).onObj q.2

theorem objRel_refl (p : ObjRaw F) : ObjRel F p p :=
  ⟨p.1, Q.refl p.1, Q.refl p.1, rfl⟩

theorem objRel_symm {p q : ObjRaw F} (h : ObjRel F p q) : ObjRel F q p := by
  rcases h with ⟨k, hp, hq, heq⟩
  exact ⟨k, hq, hp, heq.symm⟩

theorem objRel_trans {p q r : ObjRaw F} (h1 : ObjRel F p q) (h2 : ObjRel F q r) :
    ObjRel F p r := by
  rcases h1 with ⟨k1, hp1, hq1, heq1⟩
  rcases h2 with ⟨k2, hq2, hr2, heq2⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  refine ⟨k, Q.trans hp1 hk1, Q.trans hr2 hk2, ?_⟩
  calc
    (tr F (Q.trans hp1 hk1)).onObj p.2 = (tr F hk1).onObj ((tr F hp1).onObj p.2) := tr_trans_obj F hp1 hk1 p.2
    _ = (tr F hk1).onObj ((tr F hq1).onObj q.2) := by rw [heq1]
    _ = (tr F hk2).onObj ((tr F hq2).onObj q.2) := tr_obj_trans_eq F hq1 hk1 hq2 hk2 q.2
    _ = (tr F hk2).onObj ((tr F hr2).onObj r.2) := by rw [heq2]
    _ = (tr F (Q.trans hr2 hk2)).onObj r.2 := (tr_trans_obj F hr2 hk2 r.2).symm

def objSetoid : Setoid (ObjRaw F) where
  r := ObjRel F
  iseqv := ⟨objRel_refl F, objRel_symm F, objRel_trans F⟩

abbrev DirObj : Type := Quotient (objSetoid F)

abbrev mkObj (i : Q.Elem) (x : (F.obj i).Obj) : DirObj F :=
  Quotient.mk (objSetoid F) ⟨i, x⟩

theorem mkObj_tr {i j : Q.Elem} (h : Q.le i j) (x : (F.obj i).Obj) :
    mkObj F j ((tr F h).onObj x) = mkObj F i x := by
  apply Quotient.sound
  exact ⟨j, Q.refl j, h, tr_refl_obj F j _⟩

-- Layer 2: Horizontal 1-cells
structure HMapRaw (A B : DirObj F) where
  i : Q.Elem
  x : (F.obj i).Obj
  y : (F.obj i).Obj
  hx : mkObj F i x = A
  hy : mkObj F i y = B
  f : (F.obj i).HMap x y

def HMapRel {A B : DirObj F} (r₁ r₂ : HMapRaw F A B) : Prop :=
  ∃ (k : Q.Elem) (h1 : Q.le r₁.i k) (h2 : Q.le r₂.i k),
    (tr F h1).onObj r₁.x = (tr F h2).onObj r₂.x ∧
    (tr F h1).onObj r₁.y = (tr F h2).onObj r₂.y ∧
    HEq ((tr F h1).onHMap r₁.f) ((tr F h2).onHMap r₂.f)

theorem hmapRel_refl {A B : DirObj F} (r : HMapRaw F A B) : HMapRel F r r :=
  ⟨r.i, Q.refl r.i, Q.refl r.i, rfl, rfl, HEq.rfl⟩

theorem hmapRel_symm {A B : DirObj F} {r₁ r₂ : HMapRaw F A B} (h : HMapRel F r₁ r₂) :
    HMapRel F r₂ r₁ := by
  rcases h with ⟨k, h1, h2, hx, hy, hf⟩
  exact ⟨k, h2, h1, hx.symm, hy.symm, hf.symm⟩

theorem hmapRel_trans {A B : DirObj F} {r₁ r₂ r₃ : HMapRaw F A B}
    (h12 : HMapRel F r₁ r₂) (h23 : HMapRel F r₂ r₃) : HMapRel F r₁ r₃ := by
  rcases h12 with ⟨k1, ha1, hb1, hx1, hy1, hf1⟩
  rcases h23 with ⟨k2, hb2, hc2, hx2, hy2, hf2⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  refine ⟨k, Q.trans ha1 hk1, Q.trans hc2 hk2, ?_, ?_, ?_⟩
  · calc
      (tr F (Q.trans ha1 hk1)).onObj r₁.x = (tr F hk1).onObj ((tr F ha1).onObj r₁.x) := tr_trans_obj F ha1 hk1 r₁.x
      _ = (tr F hk1).onObj ((tr F hb1).onObj r₂.x) := by rw [hx1]
      _ = (tr F hk2).onObj ((tr F hb2).onObj r₂.x) := tr_obj_trans_eq F hb1 hk1 hb2 hk2 r₂.x
      _ = (tr F hk2).onObj ((tr F hc2).onObj r₃.x) := by rw [hx2]
      _ = (tr F (Q.trans hc2 hk2)).onObj r₃.x := (tr_trans_obj F hc2 hk2 r₃.x).symm
  · calc
      (tr F (Q.trans ha1 hk1)).onObj r₁.y = (tr F hk1).onObj ((tr F ha1).onObj r₁.y) := tr_trans_obj F ha1 hk1 r₁.y
      _ = (tr F hk1).onObj ((tr F hb1).onObj r₂.y) := by rw [hy1]
      _ = (tr F hk2).onObj ((tr F hb2).onObj r₂.y) := tr_obj_trans_eq F hb1 hk1 hb2 hk2 r₂.y
      _ = (tr F hk2).onObj ((tr F hc2).onObj r₃.y) := by rw [hy2]
      _ = (tr F (Q.trans hc2 hk2)).onObj r₃.y := (tr_trans_obj F hc2 hk2 r₃.y).symm
  · have hA := (tr_trans_hmap F ha1 hk1 r₁.f).trans (df_onHMap_heq (tr F hk1) hx1 hy1 hf1)
    have hB := tr_hmap_trans_heq F hb1 hk1 hb2 hk2 r₂.f
    have hC := (df_onHMap_heq (tr F hk2) hx2 hy2 hf2).trans (tr_trans_hmap F hc2 hk2 r₃.f).symm
    exact hA.trans (hB.trans hC)

def hmapSetoid (A B : DirObj F) : Setoid (HMapRaw F A B) where
  r := HMapRel F
  iseqv := ⟨hmapRel_refl F, hmapRel_symm F, hmapRel_trans F⟩

abbrev DirHMap (A B : DirObj F) : Type := Quotient (hmapSetoid F A B)

abbrev mkHMap {A B : DirObj F} (r : HMapRaw F A B) : DirHMap F A B :=
  Quotient.mk (hmapSetoid F A B) r

noncomputable def dirHid (A : DirObj F) : DirHMap F A A :=
  let p := quotOut A
  mkHMap F ⟨p.1, p.2, p.2, quotOut_eq A, quotOut_eq A, (F.obj p.1).hid p.2⟩

theorem dirHid_mkObj (i : Q.Elem) (x : (F.obj i).Obj) :
    dirHid F (mkObj F i x) = mkHMap F ⟨i, x, x, rfl, rfl, (F.obj i).hid x⟩ := by
  apply Quotient.sound
  have hex : ObjRel F (quotOut (mkObj F i x)) ⟨i, x⟩ :=
    Quotient.exact (quotOut_eq (mkObj F i x))
  rcases hex with ⟨k, h1, h2, hobj⟩
  refine ⟨k, h1, h2, hobj, hobj, ?_⟩
  have a1 := (tr F h1).onHid (quotOut (mkObj F i x)).2
  have a2 := (tr F h2).onHid x
  rw [a1, a2, hobj]

def hcompRawAt {A B C : DirObj F} (r₁ : HMapRaw F A B) (r₂ : HMapRaw F B C)
    {k : Q.Elem} (h1 : Q.le r₁.i k) (h2 : Q.le r₂.i k)
    (hy : (tr F h1).onObj r₁.y = (tr F h2).onObj r₂.x) : HMapRaw F A C where
  i := k
  x := (tr F h1).onObj r₁.x
  y := (tr F h2).onObj r₂.y
  hx := (mkObj_tr F h1 r₁.x).trans r₁.hx
  hy := (mkObj_tr F h2 r₂.y).trans r₂.hy
  f := (F.obj k).hcomp ((tr F h2).onHMap r₂.f) (castHMap rfl hy ((tr F h1).onHMap r₁.f))

theorem hcompRawAt_rel {A B C : DirObj F}
    {r₁ r₁' : HMapRaw F A B} {r₂ r₂' : HMapRaw F B C}
    (hr1 : HMapRel F r₁ r₁') (hr2 : HMapRel F r₂ r₂')
    {k : Q.Elem} (h1 : Q.le r₁.i k) (h2 : Q.le r₂.i k)
    (hy : (tr F h1).onObj r₁.y = (tr F h2).onObj r₂.x)
    {k' : Q.Elem} (h1' : Q.le r₁'.i k') (h2' : Q.le r₂'.i k')
    (hy' : (tr F h1').onObj r₁'.y = (tr F h2').onObj r₂'.x) :
    HMapRel F (hcompRawAt F r₁ r₂ h1 h2 hy) (hcompRawAt F r₁' r₂' h1' h2' hy') := by
  rcases hr1 with ⟨k1, a1, a1', hx1, hy1, hf1⟩
  rcases hr2 with ⟨k2, a2, a2', hx2, hy2, hf2⟩
  rcases Q.directed k k' with ⟨m1, hm_k, hm_k'⟩
  rcases Q.directed k1 k2 with ⟨m2, hm_1, hm_2⟩
  rcases Q.directed m1 m2 with ⟨m, hm1, hm2⟩
  let pk : Q.le k m := Q.trans hm_k hm1
  let pk' : Q.le k' m := Q.trans hm_k' hm1
  let p1 : Q.le k1 m := Q.trans hm_1 hm2
  let p2 : Q.le k2 m := Q.trans hm_2 hm2
  have hX : (tr F pk).onObj ((tr F h1).onObj r₁.x) = (tr F pk').onObj ((tr F h1').onObj r₁'.x) :=
    (tr_obj_trans_eq F h1 pk a1 p1 r₁.x).trans
      ((congrArg (tr F p1).onObj hx1).trans (tr_obj_trans_eq F a1' p1 h1' pk' r₁'.x))
  have hY : (tr F pk).onObj ((tr F h1).onObj r₁.y) = (tr F pk').onObj ((tr F h1').onObj r₁'.y) :=
    (tr_obj_trans_eq F h1 pk a1 p1 r₁.y).trans
      ((congrArg (tr F p1).onObj hy1).trans (tr_obj_trans_eq F a1' p1 h1' pk' r₁'.y))
  have hZ : (tr F pk).onObj ((tr F h2).onObj r₂.y) = (tr F pk').onObj ((tr F h2').onObj r₂'.y) :=
    (tr_obj_trans_eq F h2 pk a2 p2 r₂.y).trans
      ((congrArg (tr F p2).onObj hy2).trans (tr_obj_trans_eq F a2' p2 h2' pk' r₂'.y))
  refine ⟨m, pk, pk', hX, hZ, ?_⟩
  dsimp only [hcompRawAt]
  rw [(tr F pk).onHcomp, (tr F pk').onHcomp]
  have hfL : HEq ((tr F pk).onHMap (castHMap rfl hy ((tr F h1).onHMap r₁.f)))
      ((tr F pk').onHMap (castHMap rfl hy' ((tr F h1').onHMap r₁'.f))) := by
    have c1 := df_onHMap_heq (tr F pk) rfl hy.symm (castHMap_heq rfl hy ((tr F h1).onHMap r₁.f))
    have c2 := tr_hmap_trans_heq F h1 pk a1 p1 r₁.f
    have c3 := df_onHMap_heq (tr F p1) hx1 hy1 hf1
    have c4 := tr_hmap_trans_heq F a1' p1 h1' pk' r₁'.f
    have c5 := (df_onHMap_heq (tr F pk') rfl hy'.symm (castHMap_heq rfl hy' ((tr F h1').onHMap r₁'.f))).symm
    exact c1.trans (c2.trans (c3.trans (c4.trans c5)))
  have hfR : HEq ((tr F pk).onHMap ((tr F h2).onHMap r₂.f))
      ((tr F pk').onHMap ((tr F h2').onHMap r₂'.f)) := by
    have c2 := tr_hmap_trans_heq F h2 pk a2 p2 r₂.f
    have c3 := df_onHMap_heq (tr F p2) hx2 hy2 hf2
    have c4 := tr_hmap_trans_heq F a2' p2 h2' pk' r₂'.f
    exact c2.trans (c3.trans c4)
  have hY2 : (tr F pk).onObj ((tr F h2).onObj r₂.x) = (tr F pk').onObj ((tr F h2').onObj r₂'.x) := by
    rw [← hy, ← hy', hY]
  have hcong : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj m).Obj}
      (hx : x₁ = x₂) (hy0 : y₁ = y₂) (hz : z₁ = z₂)
      (u₁ : (F.obj m).HMap x₁ y₁) (u₂ : (F.obj m).HMap x₂ y₂)
      (v₁ : (F.obj m).HMap y₁ z₁) (v₂ : (F.obj m).HMap y₂ z₂),
      HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj m).hcomp v₁ u₁) ((F.obj m).hcomp v₂ u₂) := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy0 hz u₁ u₂ v₁ v₂ hu hv
    cases hx; cases hy0; cases hz; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
  exact hcong hX hY2 hZ _ _ _ _ hfL hfR

noncomputable def dirHcomp {A B C : DirObj F} (g : DirHMap F B C) (f : DirHMap F A B) :
    DirHMap F A C :=
  let r₁ := quotOut f
  let r₂ := quotOut g
  have hex : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ :=
    Quotient.exact (r₁.hy.trans r₂.hx.symm)
  let hk := Classical.choose_spec hex
  let h1 := Classical.choose hk
  let hh1 := Classical.choose_spec hk
  let h2 := Classical.choose hh1
  let hy := Classical.choose_spec hh1
  mkHMap F (hcompRawAt F r₁ r₂ h1 h2 hy)

theorem dirHcomp_mkHMap {A B C : DirObj F} (r₁ : HMapRaw F A B) (r₂ : HMapRaw F B C)
    {k : Q.Elem} (h1 : Q.le r₁.i k) (h2 : Q.le r₂.i k)
    (hy : (tr F h1).onObj r₁.y = (tr F h2).onObj r₂.x) :
    dirHcomp F (mkHMap F r₂) (mkHMap F r₁) = mkHMap F (hcompRawAt F r₁ r₂ h1 h2 hy) := by
  apply Quotient.sound
  have hr1 : HMapRel F (quotOut (mkHMap F r₁)) r₁ :=
    Quotient.exact (quotOut_eq (mkHMap F r₁))
  have hr2 : HMapRel F (quotOut (mkHMap F r₂)) r₂ :=
    Quotient.exact (quotOut_eq (mkHMap F r₂))
  exact hcompRawAt_rel F hr1 hr2 _ _ _ h1 h2 hy

theorem dirHcomp_same {A B C : DirObj F} {i : Q.Elem} {x y z : (F.obj i).Obj}
    (hx : mkObj F i x = A) (hy : mkObj F i y = B) (hz : mkObj F i z = C)
    (g : (F.obj i).HMap y z) (f : (F.obj i).HMap x y) :
    dirHcomp F (mkHMap F ⟨i, y, z, hy, hz, g⟩) (mkHMap F ⟨i, x, y, hx, hy, f⟩) =
    mkHMap F ⟨i, x, z, hx, hz, (F.obj i).hcomp g f⟩ := by
  rw [dirHcomp_mkHMap F ⟨i, x, y, hx, hy, f⟩ ⟨i, y, z, hy, hz, g⟩ (Q.refl i) (Q.refl i) rfl]
  apply Quotient.sound
  refine ⟨i, Q.refl i, Q.refl i, ?_, ?_, ?_⟩
  · exact tr_refl_obj F i _
  · exact tr_refl_obj F i _
  · dsimp only [hcompRawAt]
    have h1 := tr_refl_hmap F i ((F.obj i).hcomp ((tr F (Q.refl i)).onHMap g) (castHMap rfl rfl ((tr F (Q.refl i)).onHMap f)))
    have h2 := tr_refl_hmap F i ((F.obj i).hcomp g f)
    have hcong : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj i).Obj}
        (hx0 : x₁ = x₂) (hy0 : y₁ = y₂) (hz0 : z₁ = z₂)
        (u₁ : (F.obj i).HMap x₁ y₁) (u₂ : (F.obj i).HMap x₂ y₂)
        (v₁ : (F.obj i).HMap y₁ z₁) (v₂ : (F.obj i).HMap y₂ z₂),
        HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj i).hcomp v₁ u₁) ((F.obj i).hcomp v₂ u₂) := by
      intro x₁ x₂ y₁ y₂ z₁ z₂ hx0 hy0 hz0 u₁ u₂ v₁ v₂ hu hv
      cases hx0; cases hy0; cases hz0; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
    exact h1.trans ((hcong (tr_refl_obj F i x) (tr_refl_obj F i y) (tr_refl_obj F i z) _ _ _ _
      (tr_refl_hmap F i f) (tr_refl_hmap F i g)).trans h2.symm)

theorem dirHid_hcomp {A B : DirObj F} (f : DirHMap F A B) :
    dirHcomp F (dirHid F B) f = f := by
  refine Quotient.inductionOn f (fun r => ?_)
  rcases r with ⟨i, x, y, hx, hy, f'⟩
  cases hx; cases hy
  rw [dirHid_mkObj, dirHcomp_same, (F.obj i).hid_hcomp]

theorem dirHcomp_hid {A B : DirObj F} (f : DirHMap F A B) :
    dirHcomp F f (dirHid F A) = f := by
  refine Quotient.inductionOn f (fun r => ?_)
  rcases r with ⟨i, x, y, hx, hy, f'⟩
  cases hx; cases hy
  rw [dirHid_mkObj, dirHcomp_same, (F.obj i).hcomp_hid]

theorem mkHMap_tr {A B : DirObj F} (r : HMapRaw F A B) {k : Q.Elem} (h : Q.le r.i k) :
    mkHMap F ⟨k, (tr F h).onObj r.x, (tr F h).onObj r.y,
      (mkObj_tr F h r.x).trans r.hx, (mkObj_tr F h r.y).trans r.hy,
      (tr F h).onHMap r.f⟩ = mkHMap F r := by
  apply Quotient.sound
  exact ⟨k, Q.refl k, h, tr_refl_obj F k _, tr_refl_obj F k _, tr_refl_hmap F k _⟩

theorem dirHcomp_assoc {A B C D : DirObj F}
    (h : DirHMap F C D) (g : DirHMap F B C) (f : DirHMap F A B) :
    dirHcomp F h (dirHcomp F g f) = dirHcomp F (dirHcomp F h g) f := by
  refine Quotient.inductionOn₃ h g f (fun r₃ r₂ r₁ => ?_)
  have e12 : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ := Quotient.exact (r₁.hy.trans r₂.hx.symm)
  have e23 : ObjRel F ⟨r₂.i, r₂.y⟩ ⟨r₃.i, r₃.x⟩ := Quotient.exact (r₂.hy.trans r₃.hx.symm)
  rcases e12 with ⟨k1, h1_1, h2_1, hy12⟩
  rcases e23 with ⟨k2, h2_2, h3_2, hy23⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  let p1 : Q.le r₁.i k := Q.trans h1_1 hk1
  let p2 : Q.le r₂.i k := Q.trans h2_1 hk1
  let p3 : Q.le r₃.i k := Q.trans h3_2 hk2
  have eqY : (tr F p1).onObj r₁.y = (tr F p2).onObj r₂.x :=
    (tr_trans_obj F h1_1 hk1 r₁.y).trans
      ((congrArg (tr F hk1).onObj hy12).trans (tr_trans_obj F h2_1 hk1 r₂.x).symm)
  have eqZ : (tr F p2).onObj r₂.y = (tr F p3).onObj r₃.x :=
    (tr_trans_obj F h2_2 hk2 r₂.y).trans
      ((congrArg (tr F hk2).onObj hy23).trans (tr_trans_obj F h3_2 hk2 r₃.x).symm)
  change dirHcomp F (mkHMap F r₃) (dirHcomp F (mkHMap F r₂) (mkHMap F r₁)) =
    dirHcomp F (dirHcomp F (mkHMap F r₃) (mkHMap F r₂)) (mkHMap F r₁)
  rw [← mkHMap_tr F r₁ p1, ← mkHMap_tr F r₂ p2, ← mkHMap_tr F r₃ p3]
  have haux : ∀ {x1 y1 x2 y2 x3 y3 : (F.obj k).Obj}
      (hx1 : mkObj F k x1 = A) (hy1 : mkObj F k y1 = B)
      (hx2 : mkObj F k x2 = B) (hy2 : mkObj F k y2 = C)
      (hx3 : mkObj F k x3 = C) (hy3 : mkObj F k y3 = D)
      (f1 : (F.obj k).HMap x1 y1) (f2 : (F.obj k).HMap x2 y2) (f3 : (F.obj k).HMap x3 y3),
      y1 = x2 → y2 = x3 →
      dirHcomp F (mkHMap F ⟨k, x3, y3, hx3, hy3, f3⟩) (dirHcomp F (mkHMap F ⟨k, x2, y2, hx2, hy2, f2⟩) (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩)) =
      dirHcomp F (dirHcomp F (mkHMap F ⟨k, x3, y3, hx3, hy3, f3⟩) (mkHMap F ⟨k, x2, y2, hx2, hy2, f2⟩)) (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩) := by
    intro x1 y1 x2 y2 x3 y3 hx1 hy1 hx2 hy2 hx3 hy3 f1 f2 f3 hy hz
    cases hy; cases hz
    rw [dirHcomp_same, dirHcomp_same, dirHcomp_same, dirHcomp_same, (F.obj k).hcomp_assoc]
  exact haux _ _ _ _ _ _ _ _ _ eqY eqZ

-- Layer 3: Vertical 1-cells (exact mirror of Layer 2)
structure VMapRaw (A B : DirObj F) where
  i : Q.Elem
  x : (F.obj i).Obj
  y : (F.obj i).Obj
  hx : mkObj F i x = A
  hy : mkObj F i y = B
  u : (F.obj i).VMap x y

def VMapRel {A B : DirObj F} (r₁ r₂ : VMapRaw F A B) : Prop :=
  ∃ (k : Q.Elem) (h1 : Q.le r₁.i k) (h2 : Q.le r₂.i k),
    (tr F h1).onObj r₁.x = (tr F h2).onObj r₂.x ∧
    (tr F h1).onObj r₁.y = (tr F h2).onObj r₂.y ∧
    HEq ((tr F h1).onVMap r₁.u) ((tr F h2).onVMap r₂.u)

theorem vmapRel_refl {A B : DirObj F} (r : VMapRaw F A B) : VMapRel F r r :=
  ⟨r.i, Q.refl r.i, Q.refl r.i, rfl, rfl, HEq.rfl⟩

theorem vmapRel_symm {A B : DirObj F} {r₁ r₂ : VMapRaw F A B} (h : VMapRel F r₁ r₂) :
    VMapRel F r₂ r₁ := by
  rcases h with ⟨k, h1, h2, hx, hy, hu⟩
  exact ⟨k, h2, h1, hx.symm, hy.symm, hu.symm⟩

theorem vmapRel_trans {A B : DirObj F} {r₁ r₂ r₃ : VMapRaw F A B}
    (h12 : VMapRel F r₁ r₂) (h23 : VMapRel F r₂ r₃) : VMapRel F r₁ r₃ := by
  rcases h12 with ⟨k1, ha1, hb1, hx1, hy1, hu1⟩
  rcases h23 with ⟨k2, hb2, hc2, hx2, hy2, hu2⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  refine ⟨k, Q.trans ha1 hk1, Q.trans hc2 hk2, ?_, ?_, ?_⟩
  · calc
      (tr F (Q.trans ha1 hk1)).onObj r₁.x = (tr F hk1).onObj ((tr F ha1).onObj r₁.x) := tr_trans_obj F ha1 hk1 r₁.x
      _ = (tr F hk1).onObj ((tr F hb1).onObj r₂.x) := by rw [hx1]
      _ = (tr F hk2).onObj ((tr F hb2).onObj r₂.x) := tr_obj_trans_eq F hb1 hk1 hb2 hk2 r₂.x
      _ = (tr F hk2).onObj ((tr F hc2).onObj r₃.x) := by rw [hx2]
      _ = (tr F (Q.trans hc2 hk2)).onObj r₃.x := (tr_trans_obj F hc2 hk2 r₃.x).symm
  · calc
      (tr F (Q.trans ha1 hk1)).onObj r₁.y = (tr F hk1).onObj ((tr F ha1).onObj r₁.y) := tr_trans_obj F ha1 hk1 r₁.y
      _ = (tr F hk1).onObj ((tr F hb1).onObj r₂.y) := by rw [hy1]
      _ = (tr F hk2).onObj ((tr F hb2).onObj r₂.y) := tr_obj_trans_eq F hb1 hk1 hb2 hk2 r₂.y
      _ = (tr F hk2).onObj ((tr F hc2).onObj r₃.y) := by rw [hy2]
      _ = (tr F (Q.trans hc2 hk2)).onObj r₃.y := (tr_trans_obj F hc2 hk2 r₃.y).symm
  · have hA := (tr_trans_vmap F ha1 hk1 r₁.u).trans (df_onVMap_heq (tr F hk1) hx1 hy1 hu1)
    have hB := tr_vmap_trans_heq F hb1 hk1 hb2 hk2 r₂.u
    have hC := (df_onVMap_heq (tr F hk2) hx2 hy2 hu2).trans (tr_trans_vmap F hc2 hk2 r₃.u).symm
    exact hA.trans (hB.trans hC)

def vmapSetoid (A B : DirObj F) : Setoid (VMapRaw F A B) where
  r := VMapRel F
  iseqv := ⟨vmapRel_refl F, vmapRel_symm F, vmapRel_trans F⟩

abbrev DirVMap (A B : DirObj F) : Type := Quotient (vmapSetoid F A B)

abbrev mkVMap {A B : DirObj F} (r : VMapRaw F A B) : DirVMap F A B :=
  Quotient.mk (vmapSetoid F A B) r

noncomputable def dirVid (A : DirObj F) : DirVMap F A A :=
  let p := quotOut A
  mkVMap F ⟨p.1, p.2, p.2, quotOut_eq A, quotOut_eq A, (F.obj p.1).vid p.2⟩

theorem dirVid_mkObj (i : Q.Elem) (x : (F.obj i).Obj) :
    dirVid F (mkObj F i x) = mkVMap F ⟨i, x, x, rfl, rfl, (F.obj i).vid x⟩ := by
  apply Quotient.sound
  have hex : ObjRel F (quotOut (mkObj F i x)) ⟨i, x⟩ :=
    Quotient.exact (quotOut_eq (mkObj F i x))
  rcases hex with ⟨k, h1, h2, hobj⟩
  refine ⟨k, h1, h2, hobj, hobj, ?_⟩
  have a1 := (tr F h1).onVid (quotOut (mkObj F i x)).2
  have a2 := (tr F h2).onVid x
  rw [a1, a2, hobj]

def vcompRawAt {A B C : DirObj F} (r₁ : VMapRaw F A B) (r₂ : VMapRaw F B C)
    {k : Q.Elem} (h1 : Q.le r₁.i k) (h2 : Q.le r₂.i k)
    (hy : (tr F h1).onObj r₁.y = (tr F h2).onObj r₂.x) : VMapRaw F A C where
  i := k
  x := (tr F h1).onObj r₁.x
  y := (tr F h2).onObj r₂.y
  hx := (mkObj_tr F h1 r₁.x).trans r₁.hx
  hy := (mkObj_tr F h2 r₂.y).trans r₂.hy
  u := (F.obj k).vcomp ((tr F h2).onVMap r₂.u) (castVMap rfl hy ((tr F h1).onVMap r₁.u))

theorem vcompRawAt_rel {A B C : DirObj F}
    {r₁ r₁' : VMapRaw F A B} {r₂ r₂' : VMapRaw F B C}
    (hr1 : VMapRel F r₁ r₁') (hr2 : VMapRel F r₂ r₂')
    {k : Q.Elem} (h1 : Q.le r₁.i k) (h2 : Q.le r₂.i k)
    (hy : (tr F h1).onObj r₁.y = (tr F h2).onObj r₂.x)
    {k' : Q.Elem} (h1' : Q.le r₁'.i k') (h2' : Q.le r₂'.i k')
    (hy' : (tr F h1').onObj r₁'.y = (tr F h2').onObj r₂'.x) :
    VMapRel F (vcompRawAt F r₁ r₂ h1 h2 hy) (vcompRawAt F r₁' r₂' h1' h2' hy') := by
  rcases hr1 with ⟨k1, a1, a1', hx1, hy1, hu1⟩
  rcases hr2 with ⟨k2, a2, a2', hx2, hy2, hu2⟩
  rcases Q.directed k k' with ⟨m1, hm_k, hm_k'⟩
  rcases Q.directed k1 k2 with ⟨m2, hm_1, hm_2⟩
  rcases Q.directed m1 m2 with ⟨m, hm1, hm2⟩
  let pk : Q.le k m := Q.trans hm_k hm1
  let pk' : Q.le k' m := Q.trans hm_k' hm1
  let p1 : Q.le k1 m := Q.trans hm_1 hm2
  let p2 : Q.le k2 m := Q.trans hm_2 hm2
  have hX : (tr F pk).onObj ((tr F h1).onObj r₁.x) = (tr F pk').onObj ((tr F h1').onObj r₁'.x) :=
    (tr_obj_trans_eq F h1 pk a1 p1 r₁.x).trans
      ((congrArg (tr F p1).onObj hx1).trans (tr_obj_trans_eq F a1' p1 h1' pk' r₁'.x))
  have hY : (tr F pk).onObj ((tr F h1).onObj r₁.y) = (tr F pk').onObj ((tr F h1').onObj r₁'.y) :=
    (tr_obj_trans_eq F h1 pk a1 p1 r₁.y).trans
      ((congrArg (tr F p1).onObj hy1).trans (tr_obj_trans_eq F a1' p1 h1' pk' r₁'.y))
  have hZ : (tr F pk).onObj ((tr F h2).onObj r₂.y) = (tr F pk').onObj ((tr F h2').onObj r₂'.y) :=
    (tr_obj_trans_eq F h2 pk a2 p2 r₂.y).trans
      ((congrArg (tr F p2).onObj hy2).trans (tr_obj_trans_eq F a2' p2 h2' pk' r₂'.y))
  refine ⟨m, pk, pk', hX, hZ, ?_⟩
  dsimp only [vcompRawAt]
  rw [(tr F pk).onVcomp, (tr F pk').onVcomp]
  have huL : HEq ((tr F pk).onVMap (castVMap rfl hy ((tr F h1).onVMap r₁.u)))
      ((tr F pk').onVMap (castVMap rfl hy' ((tr F h1').onVMap r₁'.u))) := by
    have c1 := df_onVMap_heq (tr F pk) rfl hy.symm (castVMap_heq rfl hy ((tr F h1).onVMap r₁.u))
    have c2 := tr_vmap_trans_heq F h1 pk a1 p1 r₁.u
    have c3 := df_onVMap_heq (tr F p1) hx1 hy1 hu1
    have c4 := tr_vmap_trans_heq F a1' p1 h1' pk' r₁'.u
    have c5 := (df_onVMap_heq (tr F pk') rfl hy'.symm (castVMap_heq rfl hy' ((tr F h1').onVMap r₁'.u))).symm
    exact c1.trans (c2.trans (c3.trans (c4.trans c5)))
  have huR : HEq ((tr F pk).onVMap ((tr F h2).onVMap r₂.u))
      ((tr F pk').onVMap ((tr F h2').onVMap r₂'.u)) := by
    have c2 := tr_vmap_trans_heq F h2 pk a2 p2 r₂.u
    have c3 := df_onVMap_heq (tr F p2) hx2 hy2 hu2
    have c4 := tr_vmap_trans_heq F a2' p2 h2' pk' r₂'.u
    exact c2.trans (c3.trans c4)
  have hY2 : (tr F pk).onObj ((tr F h2).onObj r₂.x) = (tr F pk').onObj ((tr F h2').onObj r₂'.x) := by
    rw [← hy, ← hy', hY]
  have hcong : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj m).Obj}
      (hx : x₁ = x₂) (hy0 : y₁ = y₂) (hz : z₁ = z₂)
      (u₁ : (F.obj m).VMap x₁ y₁) (u₂ : (F.obj m).VMap x₂ y₂)
      (v₁ : (F.obj m).VMap y₁ z₁) (v₂ : (F.obj m).VMap y₂ z₂),
      HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj m).vcomp v₁ u₁) ((F.obj m).vcomp v₂ u₂) := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy0 hz u₁ u₂ v₁ v₂ hu hv
    cases hx; cases hy0; cases hz; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
  exact hcong hX hY2 hZ _ _ _ _ huL huR

noncomputable def dirVcomp {A B C : DirObj F} (v : DirVMap F B C) (u : DirVMap F A B) :
    DirVMap F A C :=
  let r₁ := quotOut u
  let r₂ := quotOut v
  have hex : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ :=
    Quotient.exact (r₁.hy.trans r₂.hx.symm)
  let hk := Classical.choose_spec hex
  let h1 := Classical.choose hk
  let hh1 := Classical.choose_spec hk
  let h2 := Classical.choose hh1
  let hy := Classical.choose_spec hh1
  mkVMap F (vcompRawAt F r₁ r₂ h1 h2 hy)

theorem dirVcomp_mkVMap {A B C : DirObj F} (r₁ : VMapRaw F A B) (r₂ : VMapRaw F B C)
    {k : Q.Elem} (h1 : Q.le r₁.i k) (h2 : Q.le r₂.i k)
    (hy : (tr F h1).onObj r₁.y = (tr F h2).onObj r₂.x) :
    dirVcomp F (mkVMap F r₂) (mkVMap F r₁) = mkVMap F (vcompRawAt F r₁ r₂ h1 h2 hy) := by
  apply Quotient.sound
  have hr1 : VMapRel F (quotOut (mkVMap F r₁)) r₁ :=
    Quotient.exact (quotOut_eq (mkVMap F r₁))
  have hr2 : VMapRel F (quotOut (mkVMap F r₂)) r₂ :=
    Quotient.exact (quotOut_eq (mkVMap F r₂))
  exact vcompRawAt_rel F hr1 hr2 _ _ _ h1 h2 hy

theorem dirVcomp_same {A B C : DirObj F} {i : Q.Elem} {x y z : (F.obj i).Obj}
    (hx : mkObj F i x = A) (hy : mkObj F i y = B) (hz : mkObj F i z = C)
    (v : (F.obj i).VMap y z) (u : (F.obj i).VMap x y) :
    dirVcomp F (mkVMap F ⟨i, y, z, hy, hz, v⟩) (mkVMap F ⟨i, x, y, hx, hy, u⟩) =
    mkVMap F ⟨i, x, z, hx, hz, (F.obj i).vcomp v u⟩ := by
  rw [dirVcomp_mkVMap F ⟨i, x, y, hx, hy, u⟩ ⟨i, y, z, hy, hz, v⟩ (Q.refl i) (Q.refl i) rfl]
  apply Quotient.sound
  refine ⟨i, Q.refl i, Q.refl i, ?_, ?_, ?_⟩
  · exact tr_refl_obj F i _
  · exact tr_refl_obj F i _
  · dsimp only [vcompRawAt]
    have h1 := tr_refl_vmap F i ((F.obj i).vcomp ((tr F (Q.refl i)).onVMap v) (castVMap rfl rfl ((tr F (Q.refl i)).onVMap u)))
    have h2 := tr_refl_vmap F i ((F.obj i).vcomp v u)
    have hcong : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj i).Obj}
        (hx0 : x₁ = x₂) (hy0 : y₁ = y₂) (hz0 : z₁ = z₂)
        (u₁ : (F.obj i).VMap x₁ y₁) (u₂ : (F.obj i).VMap x₂ y₂)
        (v₁ : (F.obj i).VMap y₁ z₁) (v₂ : (F.obj i).VMap y₂ z₂),
        HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj i).vcomp v₁ u₁) ((F.obj i).vcomp v₂ u₂) := by
      intro x₁ x₂ y₁ y₂ z₁ z₂ hx0 hy0 hz0 u₁ u₂ v₁ v₂ hu hv
      cases hx0; cases hy0; cases hz0; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
    exact h1.trans ((hcong (tr_refl_obj F i x) (tr_refl_obj F i y) (tr_refl_obj F i z) _ _ _ _
      (tr_refl_vmap F i u) (tr_refl_vmap F i v)).trans h2.symm)

theorem dirVid_vcomp {A B : DirObj F} (u : DirVMap F A B) :
    dirVcomp F (dirVid F B) u = u := by
  refine Quotient.inductionOn u (fun r => ?_)
  rcases r with ⟨i, x, y, hx, hy, u'⟩
  cases hx; cases hy
  rw [dirVid_mkObj, dirVcomp_same, (F.obj i).vid_vcomp]

theorem dirVcomp_vid {A B : DirObj F} (u : DirVMap F A B) :
    dirVcomp F u (dirVid F A) = u := by
  refine Quotient.inductionOn u (fun r => ?_)
  rcases r with ⟨i, x, y, hx, hy, u'⟩
  cases hx; cases hy
  rw [dirVid_mkObj, dirVcomp_same, (F.obj i).vcomp_vid]

theorem mkVMap_tr {A B : DirObj F} (r : VMapRaw F A B) {k : Q.Elem} (h : Q.le r.i k) :
    mkVMap F ⟨k, (tr F h).onObj r.x, (tr F h).onObj r.y,
      (mkObj_tr F h r.x).trans r.hx, (mkObj_tr F h r.y).trans r.hy,
      (tr F h).onVMap r.u⟩ = mkVMap F r := by
  apply Quotient.sound
  exact ⟨k, Q.refl k, h, tr_refl_obj F k _, tr_refl_obj F k _, tr_refl_vmap F k _⟩

theorem dirVcomp_assoc {A B C D : DirObj F}
    (w : DirVMap F C D) (v : DirVMap F B C) (u : DirVMap F A B) :
    dirVcomp F w (dirVcomp F v u) = dirVcomp F (dirVcomp F w v) u := by
  refine Quotient.inductionOn₃ w v u (fun r₃ r₂ r₁ => ?_)
  have e12 : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ := Quotient.exact (r₁.hy.trans r₂.hx.symm)
  have e23 : ObjRel F ⟨r₂.i, r₂.y⟩ ⟨r₃.i, r₃.x⟩ := Quotient.exact (r₂.hy.trans r₃.hx.symm)
  rcases e12 with ⟨k1, h1_1, h2_1, hy12⟩
  rcases e23 with ⟨k2, h2_2, h3_2, hy23⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  let p1 : Q.le r₁.i k := Q.trans h1_1 hk1
  let p2 : Q.le r₂.i k := Q.trans h2_1 hk1
  let p3 : Q.le r₃.i k := Q.trans h3_2 hk2
  have eqY : (tr F p1).onObj r₁.y = (tr F p2).onObj r₂.x :=
    (tr_trans_obj F h1_1 hk1 r₁.y).trans
      ((congrArg (tr F hk1).onObj hy12).trans (tr_trans_obj F h2_1 hk1 r₂.x).symm)
  have eqZ : (tr F p2).onObj r₂.y = (tr F p3).onObj r₃.x :=
    (tr_trans_obj F h2_2 hk2 r₂.y).trans
      ((congrArg (tr F hk2).onObj hy23).trans (tr_trans_obj F h3_2 hk2 r₃.x).symm)
  change dirVcomp F (mkVMap F r₃) (dirVcomp F (mkVMap F r₂) (mkVMap F r₁)) =
    dirVcomp F (dirVcomp F (mkVMap F r₃) (mkVMap F r₂)) (mkVMap F r₁)
  rw [← mkVMap_tr F r₁ p1, ← mkVMap_tr F r₂ p2, ← mkVMap_tr F r₃ p3]
  have haux : ∀ {x1 y1 x2 y2 x3 y3 : (F.obj k).Obj}
      (hx1 : mkObj F k x1 = A) (hy1 : mkObj F k y1 = B)
      (hx2 : mkObj F k x2 = B) (hy2 : mkObj F k y2 = C)
      (hx3 : mkObj F k x3 = C) (hy3 : mkObj F k y3 = D)
      (v1 : (F.obj k).VMap x1 y1) (v2 : (F.obj k).VMap x2 y2) (v3 : (F.obj k).VMap x3 y3),
      y1 = x2 → y2 = x3 →
      dirVcomp F (mkVMap F ⟨k, x3, y3, hx3, hy3, v3⟩) (dirVcomp F (mkVMap F ⟨k, x2, y2, hx2, hy2, v2⟩) (mkVMap F ⟨k, x1, y1, hx1, hy1, v1⟩)) =
      dirVcomp F (dirVcomp F (mkVMap F ⟨k, x3, y3, hx3, hy3, v3⟩) (mkVMap F ⟨k, x2, y2, hx2, hy2, v2⟩)) (mkVMap F ⟨k, x1, y1, hx1, hy1, v1⟩) := by
    intro x1 y1 x2 y2 x3 y3 hx1 hy1 hx2 hy2 hx3 hy3 v1 v2 v3 hy hz
    cases hy; cases hz
    rw [dirVcomp_same, dirVcomp_same, dirVcomp_same, dirVcomp_same, (F.obj k).vcomp_assoc]
  exact haux _ _ _ _ _ _ _ _ _ eqY eqZ

-- Layer 4: 2-cells
structure CellRaw {A B C D : DirObj F}
    (t : DirHMap F A B) (bt : DirHMap F C D)
    (l : DirVMap F A C) (r : DirVMap F B D) where
  i : Q.Elem
  a : (F.obj i).Obj
  b : (F.obj i).Obj
  c : (F.obj i).Obj
  d : (F.obj i).Obj
  ha : mkObj F i a = A
  hb : mkObj F i b = B
  hc : mkObj F i c = C
  hd : mkObj F i d = D
  t' : (F.obj i).HMap a b
  bt' : (F.obj i).HMap c d
  l' : (F.obj i).VMap a c
  r' : (F.obj i).VMap b d
  ht : mkHMap F ⟨i, a, b, ha, hb, t'⟩ = t
  hbt : mkHMap F ⟨i, c, d, hc, hd, bt'⟩ = bt
  hl : mkVMap F ⟨i, a, c, ha, hc, l'⟩ = l
  hr : mkVMap F ⟨i, b, d, hb, hd, r'⟩ = r
  α : (F.obj i).Cell t' bt' l' r'

def CellRel {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (s₁ s₂ : CellRaw F t bt l r) : Prop :=
  ∃ (k : Q.Elem) (h1 : Q.le s₁.i k) (h2 : Q.le s₂.i k),
    (tr F h1).onObj s₁.a = (tr F h2).onObj s₂.a ∧
    (tr F h1).onObj s₁.b = (tr F h2).onObj s₂.b ∧
    (tr F h1).onObj s₁.c = (tr F h2).onObj s₂.c ∧
    (tr F h1).onObj s₁.d = (tr F h2).onObj s₂.d ∧
    HEq ((tr F h1).onHMap s₁.t') ((tr F h2).onHMap s₂.t') ∧
    HEq ((tr F h1).onHMap s₁.bt') ((tr F h2).onHMap s₂.bt') ∧
    HEq ((tr F h1).onVMap s₁.l') ((tr F h2).onVMap s₂.l') ∧
    HEq ((tr F h1).onVMap s₁.r') ((tr F h2).onVMap s₂.r') ∧
    HEq ((tr F h1).onCell s₁.α) ((tr F h2).onCell s₂.α)

theorem cellRel_refl {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (s : CellRaw F t bt l r) : CellRel F s s :=
  ⟨s.i, Q.refl s.i, Q.refl s.i, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem cellRel_symm {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    {s₁ s₂ : CellRaw F t bt l r} (h : CellRel F s₁ s₂) : CellRel F s₂ s₁ := by
  rcases h with ⟨k, h1, h2, ha, hb, hc, hd, ht, hbt, hl, hr, hα⟩
  exact ⟨k, h2, h1, ha.symm, hb.symm, hc.symm, hd.symm, ht.symm, hbt.symm, hl.symm, hr.symm, hα.symm⟩

theorem cellRel_trans {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    {s₁ s₂ s₃ : CellRaw F t bt l r}
    (h12 : CellRel F s₁ s₂) (h23 : CellRel F s₂ s₃) : CellRel F s₁ s₃ := by
  rcases h12 with ⟨k1, p1, q1, ha1, hb1, hc1, hd1, ht1, hbt1, hl1, hr1, hα1⟩
  rcases h23 with ⟨k2, q2, r2, ha2, hb2, hc2, hd2, ht2, hbt2, hl2, hr2, hα2⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  refine ⟨k, Q.trans p1 hk1, Q.trans r2 hk2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (tr_trans_obj F p1 hk1 s₁.a).trans ((congrArg (tr F hk1).onObj ha1).trans
      ((tr_obj_trans_eq F q1 hk1 q2 hk2 s₂.a).trans ((congrArg (tr F hk2).onObj ha2).trans
        (tr_trans_obj F r2 hk2 s₃.a).symm)))
  · exact (tr_trans_obj F p1 hk1 s₁.b).trans ((congrArg (tr F hk1).onObj hb1).trans
      ((tr_obj_trans_eq F q1 hk1 q2 hk2 s₂.b).trans ((congrArg (tr F hk2).onObj hb2).trans
        (tr_trans_obj F r2 hk2 s₃.b).symm)))
  · exact (tr_trans_obj F p1 hk1 s₁.c).trans ((congrArg (tr F hk1).onObj hc1).trans
      ((tr_obj_trans_eq F q1 hk1 q2 hk2 s₂.c).trans ((congrArg (tr F hk2).onObj hc2).trans
        (tr_trans_obj F r2 hk2 s₃.c).symm)))
  · exact (tr_trans_obj F p1 hk1 s₁.d).trans ((congrArg (tr F hk1).onObj hd1).trans
      ((tr_obj_trans_eq F q1 hk1 q2 hk2 s₂.d).trans ((congrArg (tr F hk2).onObj hd2).trans
        (tr_trans_obj F r2 hk2 s₃.d).symm)))
  · exact ((tr_trans_hmap F p1 hk1 s₁.t').trans (df_onHMap_heq (tr F hk1) ha1 hb1 ht1)).trans
      ((tr_hmap_trans_heq F q1 hk1 q2 hk2 s₂.t').trans
        ((df_onHMap_heq (tr F hk2) ha2 hb2 ht2).trans (tr_trans_hmap F r2 hk2 s₃.t').symm))
  · exact ((tr_trans_hmap F p1 hk1 s₁.bt').trans (df_onHMap_heq (tr F hk1) hc1 hd1 hbt1)).trans
      ((tr_hmap_trans_heq F q1 hk1 q2 hk2 s₂.bt').trans
        ((df_onHMap_heq (tr F hk2) hc2 hd2 hbt2).trans (tr_trans_hmap F r2 hk2 s₃.bt').symm))
  · exact ((tr_trans_vmap F p1 hk1 s₁.l').trans (df_onVMap_heq (tr F hk1) ha1 hc1 hl1)).trans
      ((tr_vmap_trans_heq F q1 hk1 q2 hk2 s₂.l').trans
        ((df_onVMap_heq (tr F hk2) ha2 hc2 hl2).trans (tr_trans_vmap F r2 hk2 s₃.l').symm))
  · exact ((tr_trans_vmap F p1 hk1 s₁.r').trans (df_onVMap_heq (tr F hk1) hb1 hd1 hr1)).trans
      ((tr_vmap_trans_heq F q1 hk1 q2 hk2 s₂.r').trans
        ((df_onVMap_heq (tr F hk2) hb2 hd2 hr2).trans (tr_trans_vmap F r2 hk2 s₃.r').symm))
  · exact ((tr_trans_cell F p1 hk1 s₁.α).trans (df_onCell_heq (tr F hk1) ha1 hb1 hc1 hd1 ht1 hbt1 hl1 hr1 hα1)).trans
      ((tr_cell_trans_heq F q1 hk1 q2 hk2 s₂.α).trans
        ((df_onCell_heq (tr F hk2) ha2 hb2 hc2 hd2 ht2 hbt2 hl2 hr2 hα2).trans (tr_trans_cell F r2 hk2 s₃.α).symm))

def cellSetoid {A B C D : DirObj F}
    (t : DirHMap F A B) (bt : DirHMap F C D)
    (l : DirVMap F A C) (r : DirVMap F B D) : Setoid (CellRaw F t bt l r) where
  r := CellRel F
  iseqv := ⟨cellRel_refl F, cellRel_symm F, cellRel_trans F⟩

abbrev DirCell {A B C D : DirObj F}
    (t : DirHMap F A B) (bt : DirHMap F C D)
    (l : DirVMap F A C) (r : DirVMap F B D) : Type :=
  Quotient (cellSetoid F t bt l r)

abbrev mkCell {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (s : CellRaw F t bt l r) : DirCell F t bt l r :=
  Quotient.mk (cellSetoid F t bt l r) s

theorem mkCell_heq {A B C D : DirObj F}
    {t₁ t₂ : DirHMap F A B} {bt₁ bt₂ : DirHMap F C D}
    {l₁ l₂ : DirVMap F A C} {r₁ r₂ : DirVMap F B D}
    (ht : t₁ = t₂) (hbt : bt₁ = bt₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (s₁ : CellRaw F t₁ bt₁ l₁ r₁) (s₂ : CellRaw F t₂ bt₂ l₂ r₂)
    (hrel : ∃ (k : Q.Elem) (h1 : Q.le s₁.i k) (h2 : Q.le s₂.i k),
      (tr F h1).onObj s₁.a = (tr F h2).onObj s₂.a ∧
      (tr F h1).onObj s₁.b = (tr F h2).onObj s₂.b ∧
      (tr F h1).onObj s₁.c = (tr F h2).onObj s₂.c ∧
      (tr F h1).onObj s₁.d = (tr F h2).onObj s₂.d ∧
      HEq ((tr F h1).onHMap s₁.t') ((tr F h2).onHMap s₂.t') ∧
      HEq ((tr F h1).onHMap s₁.bt') ((tr F h2).onHMap s₂.bt') ∧
      HEq ((tr F h1).onVMap s₁.l') ((tr F h2).onVMap s₂.l') ∧
      HEq ((tr F h1).onVMap s₁.r') ((tr F h2).onVMap s₂.r') ∧
      HEq ((tr F h1).onCell s₁.α) ((tr F h2).onCell s₂.α)) :
    HEq (mkCell F s₁) (mkCell F s₂) := by
  cases ht; cases hbt; cases hl; cases hr
  exact heq_of_eq (Quotient.sound hrel)

theorem mkCell_heq_at_same {A B C D : DirObj F}
    {t₁ t₂ : DirHMap F A B} {bt₁ bt₂ : DirHMap F C D}
    {l₁ l₂ : DirVMap F A C} {r₁ r₂ : DirVMap F B D}
    (ht : t₁ = t₂) (hbt : bt₁ = bt₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (k : Q.Elem)
    (s₁ : CellRaw F t₁ bt₁ l₁ r₁) (s₂ : CellRaw F t₂ bt₂ l₂ r₂)
    (hi1 : s₁.i = k) (hi2 : s₂.i = k)
    (ha : HEq s₁.a s₂.a) (hb : HEq s₁.b s₂.b) (hc : HEq s₁.c s₂.c) (hd : HEq s₁.d s₂.d)
    (ht' : HEq s₁.t' s₂.t') (hbt' : HEq s₁.bt' s₂.bt')
    (hl' : HEq s₁.l' s₂.l') (hr' : HEq s₁.r' s₂.r')
    (hα : HEq s₁.α s₂.α) :
    HEq (mkCell F s₁) (mkCell F s₂) := by
  cases ht; cases hbt; cases hl; cases hr
  rcases s₁ with ⟨i1, a1, b1, c1, d1, ha1, hb1, hc1, hd1, t1', bt1', l1', r1', ht1, hbt1, hl1, hr1, α1⟩
  rcases s₂ with ⟨i2, a2, b2, c2, d2, ha2, hb2, hc2, hd2, t2', bt2', l2', r2', ht2, hbt2, hl2, hr2, α2⟩
  dsimp only at hi1 hi2 ha hb hc hd ht' hbt' hl' hr' hα
  cases hi1; cases hi2
  cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq hc; cases eq_of_heq hd
  cases eq_of_heq ht'; cases eq_of_heq hbt'; cases eq_of_heq hl'; cases eq_of_heq hr'
  cases eq_of_heq hα
  exact HEq.rfl

theorem dirHid_mkObj_eq {A : DirObj F} {i : Q.Elem} {x : (F.obj i).Obj} (hx : mkObj F i x = A) :
    mkHMap F ⟨i, x, x, hx, hx, (F.obj i).hid x⟩ = dirHid F A := by
  cases hx; exact (dirHid_mkObj F i x).symm

theorem dirVid_mkObj_eq {A : DirObj F} {i : Q.Elem} {x : (F.obj i).Obj} (hx : mkObj F i x = A) :
    mkVMap F ⟨i, x, x, hx, hx, (F.obj i).vid x⟩ = dirVid F A := by
  cases hx; exact (dirVid_mkObj F i x).symm

-- Vertical identity 2-cell
noncomputable def dirIdv {A B : DirObj F} (f : DirHMap F A B) :
    DirCell F f f (dirVid F A) (dirVid F B) :=
  let r := quotOut f
  mkCell F {
    i := r.i
    a := r.x, b := r.y, c := r.x, d := r.y
    ha := r.hx, hb := r.hy, hc := r.hx, hd := r.hy
    t' := r.f, bt' := r.f
    l' := (F.obj r.i).vid r.x, r' := (F.obj r.i).vid r.y
    ht := quotOut_eq f, hbt := quotOut_eq f
    hl := dirVid_mkObj_eq F r.hx
    hr := dirVid_mkObj_eq F r.hy
    α := (F.obj r.i).idv r.f
  }

theorem dirIdv_mkHMap {A B : DirObj F} (r : HMapRaw F A B) :
    dirIdv F (mkHMap F r) = mkCell F {
      i := r.i
      a := r.x, b := r.y, c := r.x, d := r.y
      ha := r.hx, hb := r.hy, hc := r.hx, hd := r.hy
      t' := r.f, bt' := r.f
      l' := (F.obj r.i).vid r.x, r' := (F.obj r.i).vid r.y
      ht := rfl, hbt := rfl
      hl := dirVid_mkObj_eq F r.hx
      hr := dirVid_mkObj_eq F r.hy
      α := (F.obj r.i).idv r.f
    } := by
  apply Quotient.sound
  have hr : HMapRel F (quotOut (mkHMap F r)) r := Quotient.exact (quotOut_eq (mkHMap F r))
  rcases hr with ⟨k, h1, h2, hx, hy, hf⟩
  refine ⟨k, h1, h2, hx, hy, hx, hy, hf, hf, ?_, ?_, ?_⟩
  · rw [(tr F h1).onVid, (tr F h2).onVid, hx]
  · rw [(tr F h1).onVid, (tr F h2).onVid, hy]
  · have c1 := (tr F h1).onIdv (quotOut (mkHMap F r)).f
    have c2 := (tr F h2).onIdv r.f
    have hcong : ∀ {x₁ x₂ y₁ y₂ : (F.obj k).Obj} (hx0 : x₁ = x₂) (hy0 : y₁ = y₂)
        (f₁ : (F.obj k).HMap x₁ y₁) (f₂ : (F.obj k).HMap x₂ y₂),
        HEq f₁ f₂ → HEq ((F.obj k).idv f₁) ((F.obj k).idv f₂) := by
      intro x₁ x₂ y₁ y₂ hx0 hy0 f₁ f₂ hfeq
      cases hx0; cases hy0; cases eq_of_heq hfeq; exact HEq.rfl
    exact c1.trans ((hcong hx hy _ _ hf).trans c2.symm)

-- Horizontal identity 2-cell
noncomputable def dirIdh {A C : DirObj F} (u : DirVMap F A C) :
    DirCell F (dirHid F A) (dirHid F C) u u :=
  let r := quotOut u
  mkCell F {
    i := r.i
    a := r.x, b := r.x, c := r.y, d := r.y
    ha := r.hx, hb := r.hx, hc := r.hy, hd := r.hy
    t' := (F.obj r.i).hid r.x, bt' := (F.obj r.i).hid r.y
    l' := r.u, r' := r.u
    ht := dirHid_mkObj_eq F r.hx
    hbt := dirHid_mkObj_eq F r.hy
    hl := quotOut_eq u, hr := quotOut_eq u
    α := (F.obj r.i).idh r.u
  }

theorem dirIdh_mkVMap {A C : DirObj F} (r : VMapRaw F A C) :
    dirIdh F (mkVMap F r) = mkCell F {
      i := r.i
      a := r.x, b := r.x, c := r.y, d := r.y
      ha := r.hx, hb := r.hx, hc := r.hy, hd := r.hy
      t' := (F.obj r.i).hid r.x, bt' := (F.obj r.i).hid r.y
      l' := r.u, r' := r.u
      ht := dirHid_mkObj_eq F r.hx
      hbt := dirHid_mkObj_eq F r.hy
      hl := rfl, hr := rfl
      α := (F.obj r.i).idh r.u
    } := by
  apply Quotient.sound
  have hr : VMapRel F (quotOut (mkVMap F r)) r := Quotient.exact (quotOut_eq (mkVMap F r))
  rcases hr with ⟨k, h1, h2, hx, hy, hu⟩
  refine ⟨k, h1, h2, hx, hx, hy, hy, ?_, ?_, hu, hu, ?_⟩
  · rw [(tr F h1).onHid, (tr F h2).onHid, hx]
  · rw [(tr F h1).onHid, (tr F h2).onHid, hy]
  · have c1 := (tr F h1).onIdh (quotOut (mkVMap F r)).u
    have c2 := (tr F h2).onIdh r.u
    have hcong : ∀ {x₁ x₂ y₁ y₂ : (F.obj k).Obj} (hx0 : x₁ = x₂) (hy0 : y₁ = y₂)
        (u₁ : (F.obj k).VMap x₁ y₁) (u₂ : (F.obj k).VMap x₂ y₂),
        HEq u₁ u₂ → HEq ((F.obj k).idh u₁) ((F.obj k).idh u₂) := by
      intro x₁ x₂ y₁ y₂ hx0 hy0 u₁ u₂ hueq
      cases hx0; cases hy0; cases eq_of_heq hueq; exact HEq.rfl
    exact c1.trans ((hcong hx hy _ _ hu).trans c2.symm)

-- Vertical composition of 2-cells
def vcomp2RawAt {A B C D E G : DirObj F}
    {t : DirHMap F A B} {m : DirHMap F C D} {bt : DirHMap F E G}
    {l₁ : DirVMap F A C} {r₁ : DirVMap F B D}
    {l₂ : DirVMap F C E} {r₂ : DirVMap F D G}
    (s₁ : CellRaw F t m l₁ r₁) (s₂ : CellRaw F m bt l₂ r₂)
    {k : Q.Elem} (h1 : Q.le s₁.i k) (h2 : Q.le s₂.i k)
    (hc : (tr F h1).onObj s₁.c = (tr F h2).onObj s₂.a)
    (hd : (tr F h1).onObj s₁.d = (tr F h2).onObj s₂.b)
    (hm : HEq ((tr F h1).onHMap s₁.bt') ((tr F h2).onHMap s₂.t')) :
    CellRaw F t bt (dirVcomp F l₂ l₁) (dirVcomp F r₂ r₁) where
  i := k
  a := (tr F h1).onObj s₁.a
  b := (tr F h1).onObj s₁.b
  c := (tr F h2).onObj s₂.c
  d := (tr F h2).onObj s₂.d
  ha := (mkObj_tr F h1 s₁.a).trans s₁.ha
  hb := (mkObj_tr F h1 s₁.b).trans s₁.hb
  hc := (mkObj_tr F h2 s₂.c).trans s₂.hc
  hd := (mkObj_tr F h2 s₂.d).trans s₂.hd
  t' := (tr F h1).onHMap s₁.t'
  bt' := (tr F h2).onHMap s₂.bt'
  l' := (F.obj k).vcomp ((tr F h2).onVMap s₂.l') (castVMap rfl hc ((tr F h1).onVMap s₁.l'))
  r' := (F.obj k).vcomp ((tr F h2).onVMap s₂.r') (castVMap rfl hd ((tr F h1).onVMap s₁.r'))
  ht := (mkHMap_tr F ⟨s₁.i, s₁.a, s₁.b, s₁.ha, s₁.hb, s₁.t'⟩ h1).trans s₁.ht
  hbt := (mkHMap_tr F ⟨s₂.i, s₂.c, s₂.d, s₂.hc, s₂.hd, s₂.bt'⟩ h2).trans s₂.hbt
  hl := (dirVcomp_mkVMap F ⟨s₁.i, s₁.a, s₁.c, s₁.ha, s₁.hc, s₁.l'⟩
      ⟨s₂.i, s₂.a, s₂.c, s₂.ha, s₂.hc, s₂.l'⟩ h1 h2 hc).symm.trans (congrArg₂ (dirVcomp F) s₂.hl s₁.hl)
  hr := (dirVcomp_mkVMap F ⟨s₁.i, s₁.b, s₁.d, s₁.hb, s₁.hd, s₁.r'⟩
      ⟨s₂.i, s₂.b, s₂.d, s₂.hb, s₂.hd, s₂.r'⟩ h1 h2 hd).symm.trans (congrArg₂ (dirVcomp F) s₂.hr s₁.hr)
  α := (F.obj k).vcomp2 ((tr F h2).onCell s₂.α)
    (castCellFull rfl rfl hc hd HEq.rfl hm
      (castVMap_heq rfl hc ((tr F h1).onVMap s₁.l')).symm
      (castVMap_heq rfl hd ((tr F h1).onVMap s₁.r')).symm
      ((tr F h1).onCell s₁.α))

theorem vcomp2RawAt_rel {A B C D E G : DirObj F}
    {t : DirHMap F A B} {m : DirHMap F C D} {bt : DirHMap F E G}
    {l₁ : DirVMap F A C} {r₁ : DirVMap F B D}
    {l₂ : DirVMap F C E} {r₂ : DirVMap F D G}
    {s₁ s₁' : CellRaw F t m l₁ r₁} {s₂ s₂' : CellRaw F m bt l₂ r₂}
    (hs1 : CellRel F s₁ s₁') (hs2 : CellRel F s₂ s₂')
    {k : Q.Elem} (h1 : Q.le s₁.i k) (h2 : Q.le s₂.i k)
    (hc : (tr F h1).onObj s₁.c = (tr F h2).onObj s₂.a)
    (hd : (tr F h1).onObj s₁.d = (tr F h2).onObj s₂.b)
    (hm : HEq ((tr F h1).onHMap s₁.bt') ((tr F h2).onHMap s₂.t'))
    {k' : Q.Elem} (h1' : Q.le s₁'.i k') (h2' : Q.le s₂'.i k')
    (hc' : (tr F h1').onObj s₁'.c = (tr F h2').onObj s₂'.a)
    (hd' : (tr F h1').onObj s₁'.d = (tr F h2').onObj s₂'.b)
    (hm' : HEq ((tr F h1').onHMap s₁'.bt') ((tr F h2').onHMap s₂'.t')) :
    CellRel F (vcomp2RawAt F s₁ s₂ h1 h2 hc hd hm) (vcomp2RawAt F s₁' s₂' h1' h2' hc' hd' hm') := by
  rcases hs1 with ⟨k1, a1, a1', ha1, hb1, hc1, hd1, ht1, hbt1, hl1, hr1, hα1⟩
  rcases hs2 with ⟨k2, a2, a2', ha2, hb2, hc2, hd2, ht2, hbt2, hl2, hr2, hα2⟩
  rcases Q.directed k k' with ⟨m1, hm_k, hm_k'⟩
  rcases Q.directed k1 k2 with ⟨m2, hm_1, hm_2⟩
  rcases Q.directed m1 m2 with ⟨q, hm1, hm2⟩
  let pk : Q.le k q := Q.trans hm_k hm1
  let pk' : Q.le k' q := Q.trans hm_k' hm1
  let p1 : Q.le k1 q := Q.trans hm_1 hm2
  let p2 : Q.le k2 q := Q.trans hm_2 hm2
  have eqA : (tr F pk).onObj ((tr F h1).onObj s₁.a) = (tr F pk').onObj ((tr F h1').onObj s₁'.a) :=
    (tr_obj_trans_eq F h1 pk a1 p1 s₁.a).trans ((congrArg (tr F p1).onObj ha1).trans (tr_obj_trans_eq F a1' p1 h1' pk' s₁'.a))
  have eqB : (tr F pk).onObj ((tr F h1).onObj s₁.b) = (tr F pk').onObj ((tr F h1').onObj s₁'.b) :=
    (tr_obj_trans_eq F h1 pk a1 p1 s₁.b).trans ((congrArg (tr F p1).onObj hb1).trans (tr_obj_trans_eq F a1' p1 h1' pk' s₁'.b))
  have eqC : (tr F pk).onObj ((tr F h2).onObj s₂.a) = (tr F pk').onObj ((tr F h2').onObj s₂'.a) :=
    (tr_obj_trans_eq F h2 pk a2 p2 s₂.a).trans ((congrArg (tr F p2).onObj ha2).trans (tr_obj_trans_eq F a2' p2 h2' pk' s₂'.a))
  have eqD : (tr F pk).onObj ((tr F h2).onObj s₂.b) = (tr F pk').onObj ((tr F h2').onObj s₂'.b) :=
    (tr_obj_trans_eq F h2 pk a2 p2 s₂.b).trans ((congrArg (tr F p2).onObj hb2).trans (tr_obj_trans_eq F a2' p2 h2' pk' s₂'.b))
  have eqE : (tr F pk).onObj ((tr F h2).onObj s₂.c) = (tr F pk').onObj ((tr F h2').onObj s₂'.c) :=
    (tr_obj_trans_eq F h2 pk a2 p2 s₂.c).trans ((congrArg (tr F p2).onObj hc2).trans (tr_obj_trans_eq F a2' p2 h2' pk' s₂'.c))
  have eqG : (tr F pk).onObj ((tr F h2).onObj s₂.d) = (tr F pk').onObj ((tr F h2').onObj s₂'.d) :=
    (tr_obj_trans_eq F h2 pk a2 p2 s₂.d).trans ((congrArg (tr F p2).onObj hd2).trans (tr_obj_trans_eq F a2' p2 h2' pk' s₂'.d))
  have eqT : HEq ((tr F pk).onHMap ((tr F h1).onHMap s₁.t')) ((tr F pk').onHMap ((tr F h1').onHMap s₁'.t')) :=
    (tr_hmap_trans_heq F h1 pk a1 p1 s₁.t').trans ((df_onHMap_heq (tr F p1) ha1 hb1 ht1).trans (tr_hmap_trans_heq F a1' p1 h1' pk' s₁'.t'))
  have eqM : HEq ((tr F pk).onHMap ((tr F h2).onHMap s₂.t')) ((tr F pk').onHMap ((tr F h2').onHMap s₂'.t')) :=
    (tr_hmap_trans_heq F h2 pk a2 p2 s₂.t').trans ((df_onHMap_heq (tr F p2) ha2 hb2 ht2).trans (tr_hmap_trans_heq F a2' p2 h2' pk' s₂'.t'))
  have eqBt : HEq ((tr F pk).onHMap ((tr F h2).onHMap s₂.bt')) ((tr F pk').onHMap ((tr F h2').onHMap s₂'.bt')) :=
    (tr_hmap_trans_heq F h2 pk a2 p2 s₂.bt').trans ((df_onHMap_heq (tr F p2) hc2 hd2 hbt2).trans (tr_hmap_trans_heq F a2' p2 h2' pk' s₂'.bt'))
  have eqL1 : HEq ((tr F pk).onVMap (castVMap rfl hc ((tr F h1).onVMap s₁.l')))
      ((tr F pk').onVMap (castVMap rfl hc' ((tr F h1').onVMap s₁'.l'))) :=
    (df_onVMap_heq (tr F pk) rfl hc.symm (castVMap_heq rfl hc _)).trans
      ((tr_vmap_trans_heq F h1 pk a1 p1 s₁.l').trans
        ((df_onVMap_heq (tr F p1) ha1 hc1 hl1).trans
          ((tr_vmap_trans_heq F a1' p1 h1' pk' s₁'.l').trans
            (df_onVMap_heq (tr F pk') rfl hc'.symm (castVMap_heq rfl hc' _)).symm)))
  have eqR1 : HEq ((tr F pk).onVMap (castVMap rfl hd ((tr F h1).onVMap s₁.r')))
      ((tr F pk').onVMap (castVMap rfl hd' ((tr F h1').onVMap s₁'.r'))) :=
    (df_onVMap_heq (tr F pk) rfl hd.symm (castVMap_heq rfl hd _)).trans
      ((tr_vmap_trans_heq F h1 pk a1 p1 s₁.r').trans
        ((df_onVMap_heq (tr F p1) hb1 hd1 hr1).trans
          ((tr_vmap_trans_heq F a1' p1 h1' pk' s₁'.r').trans
            (df_onVMap_heq (tr F pk') rfl hd'.symm (castVMap_heq rfl hd' _)).symm)))
  have eqL2 : HEq ((tr F pk).onVMap ((tr F h2).onVMap s₂.l')) ((tr F pk').onVMap ((tr F h2').onVMap s₂'.l')) :=
    (tr_vmap_trans_heq F h2 pk a2 p2 s₂.l').trans ((df_onVMap_heq (tr F p2) ha2 hc2 hl2).trans (tr_vmap_trans_heq F a2' p2 h2' pk' s₂'.l'))
  have eqR2 : HEq ((tr F pk).onVMap ((tr F h2).onVMap s₂.r')) ((tr F pk').onVMap ((tr F h2').onVMap s₂'.r')) :=
    (tr_vmap_trans_heq F h2 pk a2 p2 s₂.r').trans ((df_onVMap_heq (tr F p2) hb2 hd2 hr2).trans (tr_vmap_trans_heq F a2' p2 h2' pk' s₂'.r'))
  have eqA1 : HEq ((tr F pk).onCell (castCellFull rfl rfl hc hd HEq.rfl hm
        (castVMap_heq rfl hc ((tr F h1).onVMap s₁.l')).symm
        (castVMap_heq rfl hd ((tr F h1).onVMap s₁.r')).symm ((tr F h1).onCell s₁.α)))
      ((tr F pk').onCell (castCellFull rfl rfl hc' hd' HEq.rfl hm'
        (castVMap_heq rfl hc' ((tr F h1').onVMap s₁'.l')).symm
        (castVMap_heq rfl hd' ((tr F h1').onVMap s₁'.r')).symm ((tr F h1').onCell s₁'.α))) :=
    (df_onCell_heq (tr F pk) rfl rfl hc.symm hd.symm HEq.rfl hm.symm
      (castVMap_heq rfl hc _) (castVMap_heq rfl hd _) (castCellFull_heq _ _ _ _ _ _ _ _ _)).trans
      ((tr_cell_trans_heq F h1 pk a1 p1 s₁.α).trans
        ((df_onCell_heq (tr F p1) ha1 hb1 hc1 hd1 ht1 hbt1 hl1 hr1 hα1).trans
          ((tr_cell_trans_heq F a1' p1 h1' pk' s₁'.α).trans
            (df_onCell_heq (tr F pk') rfl rfl hc'.symm hd'.symm HEq.rfl hm'.symm
              (castVMap_heq rfl hc' _) (castVMap_heq rfl hd' _) (castCellFull_heq _ _ _ _ _ _ _ _ _)).symm)))
  have eqA2 : HEq ((tr F pk).onCell ((tr F h2).onCell s₂.α)) ((tr F pk').onCell ((tr F h2').onCell s₂'.α)) :=
    (tr_cell_trans_heq F h2 pk a2 p2 s₂.α).trans
      ((df_onCell_heq (tr F p2) ha2 hb2 hc2 hd2 ht2 hbt2 hl2 hr2 hα2).trans (tr_cell_trans_heq F a2' p2 h2' pk' s₂'.α))
  have hcongV : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj q).Obj}
      (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
      (u₁ : (F.obj q).VMap x₁ y₁) (u₂ : (F.obj q).VMap x₂ y₂)
      (v₁ : (F.obj q).VMap y₁ z₁) (v₂ : (F.obj q).VMap y₂ z₂),
      HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj q).vcomp v₁ u₁) ((F.obj q).vcomp v₂ u₂) := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz u₁ u₂ v₁ v₂ hu hv
    cases hx; cases hy; cases hz; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
  have hcongC : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ g₁ g₂ : (F.obj q).Obj}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc0 : c₁ = c₂) (hd0 : d₁ = d₂) (he : e₁ = e₂) (hg : g₁ = g₂)
      {t₁ : (F.obj q).HMap a₁ b₁} {t₂ : (F.obj q).HMap a₂ b₂}
      {m₁ : (F.obj q).HMap c₁ d₁} {m₂ : (F.obj q).HMap c₂ d₂}
      {bt₁ : (F.obj q).HMap e₁ g₁} {bt₂ : (F.obj q).HMap e₂ g₂}
      {l1₁ : (F.obj q).VMap a₁ c₁} {l1₂ : (F.obj q).VMap a₂ c₂}
      {r1₁ : (F.obj q).VMap b₁ d₁} {r1₂ : (F.obj q).VMap b₂ d₂}
      {l2₁ : (F.obj q).VMap c₁ e₁} {l2₂ : (F.obj q).VMap c₂ e₂}
      {r2₁ : (F.obj q).VMap d₁ g₁} {r2₂ : (F.obj q).VMap d₂ g₂}
      (α₁ : (F.obj q).Cell t₁ m₁ l1₁ r1₁) (α₂ : (F.obj q).Cell t₂ m₂ l1₂ r1₂)
      (β₁ : (F.obj q).Cell m₁ bt₁ l2₁ r2₁) (β₂ : (F.obj q).Cell m₂ bt₂ l2₂ r2₂),
      HEq t₁ t₂ → HEq m₁ m₂ → HEq bt₁ bt₂ →
      HEq l1₁ l1₂ → HEq r1₁ r1₂ → HEq l2₁ l2₂ → HEq r2₁ r2₂ →
      HEq α₁ α₂ → HEq β₁ β₂ →
      HEq ((F.obj q).vcomp2 β₁ α₁) ((F.obj q).vcomp2 β₂ α₂) := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ g₁ g₂ ha hb hc0 hd0 he hg
      t₁ t₂ m₁ m₂ bt₁ bt₂ l1₁ l1₂ r1₁ r1₂ l2₁ l2₂ r2₁ r2₂ α₁ α₂ β₁ β₂
      ht0 hm0 hbt0 hl10 hr10 hl20 hr20 hα0 hβ0
    cases ha; cases hb; cases hc0; cases hd0; cases he; cases hg
    cases eq_of_heq ht0; cases eq_of_heq hm0; cases eq_of_heq hbt0
    cases eq_of_heq hl10; cases eq_of_heq hr10; cases eq_of_heq hl20; cases eq_of_heq hr20
    cases eq_of_heq hα0; cases eq_of_heq hβ0; exact HEq.rfl
  refine ⟨q, pk, pk', eqA, eqB, eqE, eqG, eqT, eqBt, ?_, ?_, ?_⟩
  · dsimp only [vcomp2RawAt]; rw [(tr F pk).onVcomp, (tr F pk').onVcomp]
    exact hcongV eqA eqC eqE _ _ _ _ eqL1 eqL2
  · dsimp only [vcomp2RawAt]; rw [(tr F pk).onVcomp, (tr F pk').onVcomp]
    exact hcongV eqB eqD eqG _ _ _ _ eqR1 eqR2
  · dsimp only [vcomp2RawAt]
    exact ((tr F pk).onVcomp2 _ _).trans ((hcongC eqA eqB eqC eqD eqE eqG _ _ _ _ eqT eqM eqBt eqL1 eqR1 eqL2 eqR2 eqA1 eqA2).trans ((tr F pk').onVcomp2 _ _).symm)

noncomputable def dirVcomp2 {A B C D E G : DirObj F}
    {t : DirHMap F A B} {m : DirHMap F C D} {bt : DirHMap F E G}
    {l₁ : DirVMap F A C} {r₁ : DirVMap F B D}
    {l₂ : DirVMap F C E} {r₂ : DirVMap F D G}
    (β : DirCell F m bt l₂ r₂) (α : DirCell F t m l₁ r₁) :
    DirCell F t bt (dirVcomp F l₂ l₁) (dirVcomp F r₂ r₁) :=
  let s₁ := quotOut α
  let s₂ := quotOut β
  have hex : HMapRel F ⟨s₁.i, s₁.c, s₁.d, s₁.hc, s₁.hd, s₁.bt'⟩
      ⟨s₂.i, s₂.a, s₂.b, s₂.ha, s₂.hb, s₂.t'⟩ :=
    Quotient.exact (s₁.hbt.trans s₂.ht.symm)
  let hk := Classical.choose_spec hex
  let h1 := Classical.choose hk
  let hh1 := Classical.choose_spec hk
  let h2 := Classical.choose hh1
  let hh2 := Classical.choose_spec hh1
  mkCell F (vcomp2RawAt F s₁ s₂ h1 h2 hh2.1 hh2.2.1 hh2.2.2)

theorem dirVcomp2_mkCell {A B C D E G : DirObj F}
    {t : DirHMap F A B} {m : DirHMap F C D} {bt : DirHMap F E G}
    {l₁ : DirVMap F A C} {r₁ : DirVMap F B D}
    {l₂ : DirVMap F C E} {r₂ : DirVMap F D G}
    (s₁ : CellRaw F t m l₁ r₁) (s₂ : CellRaw F m bt l₂ r₂)
    {k : Q.Elem} (h1 : Q.le s₁.i k) (h2 : Q.le s₂.i k)
    (hc : (tr F h1).onObj s₁.c = (tr F h2).onObj s₂.a)
    (hd : (tr F h1).onObj s₁.d = (tr F h2).onObj s₂.b)
    (hm : HEq ((tr F h1).onHMap s₁.bt') ((tr F h2).onHMap s₂.t')) :
    dirVcomp2 F (mkCell F s₂) (mkCell F s₁) =
    mkCell F (vcomp2RawAt F s₁ s₂ h1 h2 hc hd hm) := by
  apply Quotient.sound
  have hs1 : CellRel F (quotOut (mkCell F s₁)) s₁ := Quotient.exact (quotOut_eq (mkCell F s₁))
  have hs2 : CellRel F (quotOut (mkCell F s₂)) s₂ := Quotient.exact (quotOut_eq (mkCell F s₂))
  exact vcomp2RawAt_rel F hs1 hs2 _ _ _ _ _ h1 h2 hc hd hm

-- Horizontal composition of 2-cells
def hcomp2RawAt {A B C D E G : DirObj F}
    {t₁ : DirHMap F A B} {t₂ : DirHMap F B C}
    {b₁ : DirHMap F D E} {b₂ : DirHMap F E G}
    {l : DirVMap F A D} {m : DirVMap F B E} {r : DirVMap F C G}
    (s₁ : CellRaw F t₁ b₁ l m) (s₂ : CellRaw F t₂ b₂ m r)
    {k : Q.Elem} (h1 : Q.le s₁.i k) (h2 : Q.le s₂.i k)
    (hb : (tr F h1).onObj s₁.b = (tr F h2).onObj s₂.a)
    (hd : (tr F h1).onObj s₁.d = (tr F h2).onObj s₂.c)
    (hm : HEq ((tr F h1).onVMap s₁.r') ((tr F h2).onVMap s₂.l')) :
    CellRaw F (dirHcomp F t₂ t₁) (dirHcomp F b₂ b₁) l r where
  i := k
  a := (tr F h1).onObj s₁.a
  b := (tr F h2).onObj s₂.b
  c := (tr F h1).onObj s₁.c
  d := (tr F h2).onObj s₂.d
  ha := (mkObj_tr F h1 s₁.a).trans s₁.ha
  hb := (mkObj_tr F h2 s₂.b).trans s₂.hb
  hc := (mkObj_tr F h1 s₁.c).trans s₁.hc
  hd := (mkObj_tr F h2 s₂.d).trans s₂.hd
  t' := (F.obj k).hcomp ((tr F h2).onHMap s₂.t') (castHMap rfl hb ((tr F h1).onHMap s₁.t'))
  bt' := (F.obj k).hcomp ((tr F h2).onHMap s₂.bt') (castHMap rfl hd ((tr F h1).onHMap s₁.bt'))
  l' := (tr F h1).onVMap s₁.l'
  r' := (tr F h2).onVMap s₂.r'
  ht := (dirHcomp_mkHMap F ⟨s₁.i, s₁.a, s₁.b, s₁.ha, s₁.hb, s₁.t'⟩
      ⟨s₂.i, s₂.a, s₂.b, s₂.ha, s₂.hb, s₂.t'⟩ h1 h2 hb).symm.trans (congrArg₂ (dirHcomp F) s₂.ht s₁.ht)
  hbt := (dirHcomp_mkHMap F ⟨s₁.i, s₁.c, s₁.d, s₁.hc, s₁.hd, s₁.bt'⟩
      ⟨s₂.i, s₂.c, s₂.d, s₂.hc, s₂.hd, s₂.bt'⟩ h1 h2 hd).symm.trans (congrArg₂ (dirHcomp F) s₂.hbt s₁.hbt)
  hl := (mkVMap_tr F ⟨s₁.i, s₁.a, s₁.c, s₁.ha, s₁.hc, s₁.l'⟩ h1).trans s₁.hl
  hr := (mkVMap_tr F ⟨s₂.i, s₂.b, s₂.d, s₂.hb, s₂.hd, s₂.r'⟩ h2).trans s₂.hr
  α := (F.obj k).hcomp2 ((tr F h2).onCell s₂.α)
    (castCellFull rfl hb rfl hd
      (castHMap_heq rfl hb ((tr F h1).onHMap s₁.t')).symm
      (castHMap_heq rfl hd ((tr F h1).onHMap s₁.bt')).symm
      HEq.rfl hm
      ((tr F h1).onCell s₁.α))

theorem hcomp2RawAt_rel {A B C D E G : DirObj F}
    {t₁ : DirHMap F A B} {t₂ : DirHMap F B C}
    {b₁ : DirHMap F D E} {b₂ : DirHMap F E G}
    {l : DirVMap F A D} {m : DirVMap F B E} {r : DirVMap F C G}
    {s₁ s₁' : CellRaw F t₁ b₁ l m} {s₂ s₂' : CellRaw F t₂ b₂ m r}
    (hs1 : CellRel F s₁ s₁') (hs2 : CellRel F s₂ s₂')
    {k : Q.Elem} (h1 : Q.le s₁.i k) (h2 : Q.le s₂.i k)
    (hb : (tr F h1).onObj s₁.b = (tr F h2).onObj s₂.a)
    (hd : (tr F h1).onObj s₁.d = (tr F h2).onObj s₂.c)
    (hm : HEq ((tr F h1).onVMap s₁.r') ((tr F h2).onVMap s₂.l'))
    {k' : Q.Elem} (h1' : Q.le s₁'.i k') (h2' : Q.le s₂'.i k')
    (hb' : (tr F h1').onObj s₁'.b = (tr F h2').onObj s₂'.a)
    (hd' : (tr F h1').onObj s₁'.d = (tr F h2').onObj s₂'.c)
    (hm' : HEq ((tr F h1').onVMap s₁'.r') ((tr F h2').onVMap s₂'.l')) :
    CellRel F (hcomp2RawAt F s₁ s₂ h1 h2 hb hd hm) (hcomp2RawAt F s₁' s₂' h1' h2' hb' hd' hm') := by
  rcases hs1 with ⟨k1, a1, a1', ha1, hb1, hc1, hd1, ht1, hbt1, hl1, hr1, hα1⟩
  rcases hs2 with ⟨k2, a2, a2', ha2, hb2, hc2, hd2, ht2, hbt2, hl2, hr2, hα2⟩
  rcases Q.directed k k' with ⟨m1, hm_k, hm_k'⟩
  rcases Q.directed k1 k2 with ⟨m2, hm_1, hm_2⟩
  rcases Q.directed m1 m2 with ⟨q, hm1, hm2⟩
  let pk : Q.le k q := Q.trans hm_k hm1
  let pk' : Q.le k' q := Q.trans hm_k' hm1
  let p1 : Q.le k1 q := Q.trans hm_1 hm2
  let p2 : Q.le k2 q := Q.trans hm_2 hm2
  have eqA : (tr F pk).onObj ((tr F h1).onObj s₁.a) = (tr F pk').onObj ((tr F h1').onObj s₁'.a) :=
    (tr_obj_trans_eq F h1 pk a1 p1 s₁.a).trans ((congrArg (tr F p1).onObj ha1).trans (tr_obj_trans_eq F a1' p1 h1' pk' s₁'.a))
  have eqB : (tr F pk).onObj ((tr F h2).onObj s₂.a) = (tr F pk').onObj ((tr F h2').onObj s₂'.a) :=
    (tr_obj_trans_eq F h2 pk a2 p2 s₂.a).trans ((congrArg (tr F p2).onObj ha2).trans (tr_obj_trans_eq F a2' p2 h2' pk' s₂'.a))
  have eqC : (tr F pk).onObj ((tr F h2).onObj s₂.b) = (tr F pk').onObj ((tr F h2').onObj s₂'.b) :=
    (tr_obj_trans_eq F h2 pk a2 p2 s₂.b).trans ((congrArg (tr F p2).onObj hb2).trans (tr_obj_trans_eq F a2' p2 h2' pk' s₂'.b))
  have eqD : (tr F pk).onObj ((tr F h1).onObj s₁.c) = (tr F pk').onObj ((tr F h1').onObj s₁'.c) :=
    (tr_obj_trans_eq F h1 pk a1 p1 s₁.c).trans ((congrArg (tr F p1).onObj hc1).trans (tr_obj_trans_eq F a1' p1 h1' pk' s₁'.c))
  have eqE : (tr F pk).onObj ((tr F h2).onObj s₂.c) = (tr F pk').onObj ((tr F h2').onObj s₂'.c) :=
    (tr_obj_trans_eq F h2 pk a2 p2 s₂.c).trans ((congrArg (tr F p2).onObj hc2).trans (tr_obj_trans_eq F a2' p2 h2' pk' s₂'.c))
  have eqG : (tr F pk).onObj ((tr F h2).onObj s₂.d) = (tr F pk').onObj ((tr F h2').onObj s₂'.d) :=
    (tr_obj_trans_eq F h2 pk a2 p2 s₂.d).trans ((congrArg (tr F p2).onObj hd2).trans (tr_obj_trans_eq F a2' p2 h2' pk' s₂'.d))
  have eqT1 : HEq ((tr F pk).onHMap (castHMap rfl hb ((tr F h1).onHMap s₁.t')))
      ((tr F pk').onHMap (castHMap rfl hb' ((tr F h1').onHMap s₁'.t'))) :=
    (df_onHMap_heq (tr F pk) rfl hb.symm (castHMap_heq rfl hb _)).trans
      ((tr_hmap_trans_heq F h1 pk a1 p1 s₁.t').trans
        ((df_onHMap_heq (tr F p1) ha1 hb1 ht1).trans
          ((tr_hmap_trans_heq F a1' p1 h1' pk' s₁'.t').trans
            (df_onHMap_heq (tr F pk') rfl hb'.symm (castHMap_heq rfl hb' _)).symm)))
  have eqB1 : HEq ((tr F pk).onHMap (castHMap rfl hd ((tr F h1).onHMap s₁.bt')))
      ((tr F pk').onHMap (castHMap rfl hd' ((tr F h1').onHMap s₁'.bt'))) :=
    (df_onHMap_heq (tr F pk) rfl hd.symm (castHMap_heq rfl hd _)).trans
      ((tr_hmap_trans_heq F h1 pk a1 p1 s₁.bt').trans
        ((df_onHMap_heq (tr F p1) hc1 hd1 hbt1).trans
          ((tr_hmap_trans_heq F a1' p1 h1' pk' s₁'.bt').trans
            (df_onHMap_heq (tr F pk') rfl hd'.symm (castHMap_heq rfl hd' _)).symm)))
  have eqT2 : HEq ((tr F pk).onHMap ((tr F h2).onHMap s₂.t')) ((tr F pk').onHMap ((tr F h2').onHMap s₂'.t')) :=
    (tr_hmap_trans_heq F h2 pk a2 p2 s₂.t').trans ((df_onHMap_heq (tr F p2) ha2 hb2 ht2).trans (tr_hmap_trans_heq F a2' p2 h2' pk' s₂'.t'))
  have eqB2 : HEq ((tr F pk).onHMap ((tr F h2).onHMap s₂.bt')) ((tr F pk').onHMap ((tr F h2').onHMap s₂'.bt')) :=
    (tr_hmap_trans_heq F h2 pk a2 p2 s₂.bt').trans ((df_onHMap_heq (tr F p2) hc2 hd2 hbt2).trans (tr_hmap_trans_heq F a2' p2 h2' pk' s₂'.bt'))
  have eqL : HEq ((tr F pk).onVMap ((tr F h1).onVMap s₁.l')) ((tr F pk').onVMap ((tr F h1').onVMap s₁'.l')) :=
    (tr_vmap_trans_heq F h1 pk a1 p1 s₁.l').trans ((df_onVMap_heq (tr F p1) ha1 hc1 hl1).trans (tr_vmap_trans_heq F a1' p1 h1' pk' s₁'.l'))
  have eqM : HEq ((tr F pk).onVMap ((tr F h2).onVMap s₂.l')) ((tr F pk').onVMap ((tr F h2').onVMap s₂'.l')) :=
    (tr_vmap_trans_heq F h2 pk a2 p2 s₂.l').trans ((df_onVMap_heq (tr F p2) ha2 hc2 hl2).trans (tr_vmap_trans_heq F a2' p2 h2' pk' s₂'.l'))
  have eqR : HEq ((tr F pk).onVMap ((tr F h2).onVMap s₂.r')) ((tr F pk').onVMap ((tr F h2').onVMap s₂'.r')) :=
    (tr_vmap_trans_heq F h2 pk a2 p2 s₂.r').trans ((df_onVMap_heq (tr F p2) hb2 hd2 hr2).trans (tr_vmap_trans_heq F a2' p2 h2' pk' s₂'.r'))
  have eqA1 : HEq ((tr F pk).onCell (castCellFull rfl hb rfl hd
        (castHMap_heq rfl hb ((tr F h1).onHMap s₁.t')).symm
        (castHMap_heq rfl hd ((tr F h1).onHMap s₁.bt')).symm
        HEq.rfl hm ((tr F h1).onCell s₁.α)))
      ((tr F pk').onCell (castCellFull rfl hb' rfl hd'
        (castHMap_heq rfl hb' ((tr F h1').onHMap s₁'.t')).symm
        (castHMap_heq rfl hd' ((tr F h1').onHMap s₁'.bt')).symm
        HEq.rfl hm' ((tr F h1').onCell s₁'.α))) :=
    (df_onCell_heq (tr F pk) rfl hb.symm rfl hd.symm
      (castHMap_heq rfl hb _) (castHMap_heq rfl hd _) HEq.rfl hm.symm (castCellFull_heq _ _ _ _ _ _ _ _ _)).trans
      ((tr_cell_trans_heq F h1 pk a1 p1 s₁.α).trans
        ((df_onCell_heq (tr F p1) ha1 hb1 hc1 hd1 ht1 hbt1 hl1 hr1 hα1).trans
          ((tr_cell_trans_heq F a1' p1 h1' pk' s₁'.α).trans
            (df_onCell_heq (tr F pk') rfl hb'.symm rfl hd'.symm
              (castHMap_heq rfl hb' _) (castHMap_heq rfl hd' _) HEq.rfl hm'.symm (castCellFull_heq _ _ _ _ _ _ _ _ _)).symm)))
  have eqA2 : HEq ((tr F pk).onCell ((tr F h2).onCell s₂.α)) ((tr F pk').onCell ((tr F h2').onCell s₂'.α)) :=
    (tr_cell_trans_heq F h2 pk a2 p2 s₂.α).trans
      ((df_onCell_heq (tr F p2) ha2 hb2 hc2 hd2 ht2 hbt2 hl2 hr2 hα2).trans (tr_cell_trans_heq F a2' p2 h2' pk' s₂'.α))
  have hcongH : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj q).Obj}
      (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
      (u₁ : (F.obj q).HMap x₁ y₁) (u₂ : (F.obj q).HMap x₂ y₂)
      (v₁ : (F.obj q).HMap y₁ z₁) (v₂ : (F.obj q).HMap y₂ z₂),
      HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj q).hcomp v₁ u₁) ((F.obj q).hcomp v₂ u₂) := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz u₁ u₂ v₁ v₂ hu hv
    cases hx; cases hy; cases hz; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
  have hcongC : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ g₁ g₂ : (F.obj q).Obj}
      (ha : a₁ = a₂) (hb0 : b₁ = b₂) (hc0 : c₁ = c₂) (hd0 : d₁ = d₂) (he : e₁ = e₂) (hg : g₁ = g₂)
      {t1₁ : (F.obj q).HMap a₁ b₁} {t1₂ : (F.obj q).HMap a₂ b₂}
      {t2₁ : (F.obj q).HMap b₁ c₁} {t2₂ : (F.obj q).HMap b₂ c₂}
      {b1₁ : (F.obj q).HMap d₁ e₁} {b1₂ : (F.obj q).HMap d₂ e₂}
      {b2₁ : (F.obj q).HMap e₁ g₁} {b2₂ : (F.obj q).HMap e₂ g₂}
      {l₁ : (F.obj q).VMap a₁ d₁} {l₂ : (F.obj q).VMap a₂ d₂}
      {m₁ : (F.obj q).VMap b₁ e₁} {m₂ : (F.obj q).VMap b₂ e₂}
      {r₁ : (F.obj q).VMap c₁ g₁} {r₂ : (F.obj q).VMap c₂ g₂}
      (α₁ : (F.obj q).Cell t1₁ b1₁ l₁ m₁) (α₂ : (F.obj q).Cell t1₂ b1₂ l₂ m₂)
      (β₁ : (F.obj q).Cell t2₁ b2₁ m₁ r₁) (β₂ : (F.obj q).Cell t2₂ b2₂ m₂ r₂),
      HEq t1₁ t1₂ → HEq t2₁ t2₂ → HEq b1₁ b1₂ → HEq b2₁ b2₂ →
      HEq l₁ l₂ → HEq m₁ m₂ → HEq r₁ r₂ →
      HEq α₁ α₂ → HEq β₁ β₂ →
      HEq ((F.obj q).hcomp2 β₁ α₁) ((F.obj q).hcomp2 β₂ α₂) := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ g₁ g₂ ha hb0 hc0 hd0 he hg
      t1₁ t1₂ t2₁ t2₂ b1₁ b1₂ b2₁ b2₂ l₁ l₂ m₁ m₂ r₁ r₂ α₁ α₂ β₁ β₂
      ht10 ht20 hb10 hb20 hl0 hm0 hr0 hα0 hβ0
    cases ha; cases hb0; cases hc0; cases hd0; cases he; cases hg
    cases eq_of_heq ht10; cases eq_of_heq ht20; cases eq_of_heq hb10; cases eq_of_heq hb20
    cases eq_of_heq hl0; cases eq_of_heq hm0; cases eq_of_heq hr0
    cases eq_of_heq hα0; cases eq_of_heq hβ0; exact HEq.rfl
  refine ⟨q, pk, pk', eqA, eqC, eqD, eqG, ?_, ?_, eqL, eqR, ?_⟩
  · dsimp only [hcomp2RawAt]; rw [(tr F pk).onHcomp, (tr F pk').onHcomp]
    exact hcongH eqA eqB eqC _ _ _ _ eqT1 eqT2
  · dsimp only [hcomp2RawAt]; rw [(tr F pk).onHcomp, (tr F pk').onHcomp]
    exact hcongH eqD eqE eqG _ _ _ _ eqB1 eqB2
  · dsimp only [hcomp2RawAt]
    exact ((tr F pk).onHcomp2 _ _).trans ((hcongC eqA eqB eqC eqD eqE eqG _ _ _ _ eqT1 eqT2 eqB1 eqB2 eqL eqM eqR eqA1 eqA2).trans ((tr F pk').onHcomp2 _ _).symm)

noncomputable def dirHcomp2 {A B C D E G : DirObj F}
    {t₁ : DirHMap F A B} {t₂ : DirHMap F B C}
    {b₁ : DirHMap F D E} {b₂ : DirHMap F E G}
    {l : DirVMap F A D} {m : DirVMap F B E} {r : DirVMap F C G}
    (β : DirCell F t₂ b₂ m r) (α : DirCell F t₁ b₁ l m) :
    DirCell F (dirHcomp F t₂ t₁) (dirHcomp F b₂ b₁) l r :=
  let s₁ := quotOut α
  let s₂ := quotOut β
  have hex : VMapRel F ⟨s₁.i, s₁.b, s₁.d, s₁.hb, s₁.hd, s₁.r'⟩
      ⟨s₂.i, s₂.a, s₂.c, s₂.ha, s₂.hc, s₂.l'⟩ :=
    Quotient.exact (s₁.hr.trans s₂.hl.symm)
  let hk := Classical.choose_spec hex
  let h1 := Classical.choose hk
  let hh1 := Classical.choose_spec hk
  let h2 := Classical.choose hh1
  let hh2 := Classical.choose_spec hh1
  mkCell F (hcomp2RawAt F s₁ s₂ h1 h2 hh2.1 hh2.2.1 hh2.2.2)

theorem dirHcomp2_mkCell {A B C D E G : DirObj F}
    {t₁ : DirHMap F A B} {t₂ : DirHMap F B C}
    {b₁ : DirHMap F D E} {b₂ : DirHMap F E G}
    {l : DirVMap F A D} {m : DirVMap F B E} {r : DirVMap F C G}
    (s₁ : CellRaw F t₁ b₁ l m) (s₂ : CellRaw F t₂ b₂ m r)
    {k : Q.Elem} (h1 : Q.le s₁.i k) (h2 : Q.le s₂.i k)
    (hb : (tr F h1).onObj s₁.b = (tr F h2).onObj s₂.a)
    (hd : (tr F h1).onObj s₁.d = (tr F h2).onObj s₂.c)
    (hm : HEq ((tr F h1).onVMap s₁.r') ((tr F h2).onVMap s₂.l')) :
    dirHcomp2 F (mkCell F s₂) (mkCell F s₁) =
    mkCell F (hcomp2RawAt F s₁ s₂ h1 h2 hb hd hm) := by
  apply Quotient.sound
  have hs1 : CellRel F (quotOut (mkCell F s₁)) s₁ := Quotient.exact (quotOut_eq (mkCell F s₁))
  have hs2 : CellRel F (quotOut (mkCell F s₂)) s₂ := Quotient.exact (quotOut_eq (mkCell F s₂))
  exact hcomp2RawAt_rel F hs1 hs2 _ _ _ _ _ h1 h2 hb hd hm

-- Lifting a CellRaw to a higher stage
def liftCellRaw {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (s : CellRaw F t bt l r) {k : Q.Elem} (h : Q.le s.i k) : CellRaw F t bt l r where
  i := k
  a := (tr F h).onObj s.a
  b := (tr F h).onObj s.b
  c := (tr F h).onObj s.c
  d := (tr F h).onObj s.d
  ha := (mkObj_tr F h s.a).trans s.ha
  hb := (mkObj_tr F h s.b).trans s.hb
  hc := (mkObj_tr F h s.c).trans s.hc
  hd := (mkObj_tr F h s.d).trans s.hd
  t' := (tr F h).onHMap s.t'
  bt' := (tr F h).onHMap s.bt'
  l' := (tr F h).onVMap s.l'
  r' := (tr F h).onVMap s.r'
  ht := (mkHMap_tr F ⟨s.i, s.a, s.b, s.ha, s.hb, s.t'⟩ h).trans s.ht
  hbt := (mkHMap_tr F ⟨s.i, s.c, s.d, s.hc, s.hd, s.bt'⟩ h).trans s.hbt
  hl := (mkVMap_tr F ⟨s.i, s.a, s.c, s.ha, s.hc, s.l'⟩ h).trans s.hl
  hr := (mkVMap_tr F ⟨s.i, s.b, s.d, s.hb, s.hd, s.r'⟩ h).trans s.hr
  α := (tr F h).onCell s.α

theorem mkCell_lift {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (s : CellRaw F t bt l r) {k : Q.Elem} (h : Q.le s.i k) :
    mkCell F (liftCellRaw F s h) = mkCell F s := by
  apply Quotient.sound
  exact ⟨k, Q.refl k, h, tr_refl_obj F k _, tr_refl_obj F k _, tr_refl_obj F k _, tr_refl_obj F k _,
    tr_refl_hmap F k _, tr_refl_hmap F k _, tr_refl_vmap F k _, tr_refl_vmap F k _, tr_refl_cell F k _⟩

-- Same-stage vertical & horizontal 2-cell composition lemmas
theorem dirVcomp2_same_stage {A B C D E G : DirObj F}
    {t : DirHMap F A B} {m : DirHMap F C D} {bt : DirHMap F E G}
    {l₁ : DirVMap F A C} {r₁ : DirVMap F B D}
    {l₂ : DirVMap F C E} {r₂ : DirVMap F D G}
    {k : Q.Elem} {a b c d e g : (F.obj k).Obj}
    (ha : mkObj F k a = A) (hb : mkObj F k b = B)
    (hc : mkObj F k c = C) (hd : mkObj F k d = D)
    (he : mkObj F k e = E) (hg : mkObj F k g = G)
    {t' : (F.obj k).HMap a b} {m' : (F.obj k).HMap c d} {bt' : (F.obj k).HMap e g}
    {l1' : (F.obj k).VMap a c} {r1' : (F.obj k).VMap b d}
    {l2' : (F.obj k).VMap c e} {r2' : (F.obj k).VMap d g}
    (ht : mkHMap F ⟨k, a, b, ha, hb, t'⟩ = t)
    (hm : mkHMap F ⟨k, c, d, hc, hd, m'⟩ = m)
    (hbt : mkHMap F ⟨k, e, g, he, hg, bt'⟩ = bt)
    (hl1 : mkVMap F ⟨k, a, c, ha, hc, l1'⟩ = l₁)
    (hr1 : mkVMap F ⟨k, b, d, hb, hd, r1'⟩ = r₁)
    (hl2 : mkVMap F ⟨k, c, e, hc, he, l2'⟩ = l₂)
    (hr2 : mkVMap F ⟨k, d, g, hd, hg, r2'⟩ = r₂)
    (β : (F.obj k).Cell m' bt' l2' r2') (α : (F.obj k).Cell t' m' l1' r1') :
    dirVcomp2 F
      (mkCell F ⟨k, c, d, e, g, hc, hd, he, hg, m', bt', l2', r2', hm, hbt, hl2, hr2, β⟩)
      (mkCell F ⟨k, a, b, c, d, ha, hb, hc, hd, t', m', l1', r1', ht, hm, hl1, hr1, α⟩) =
    mkCell F ⟨k, a, b, e, g, ha, hb, he, hg, t', bt',
      (F.obj k).vcomp l2' l1', (F.obj k).vcomp r2' r1',
      ht, hbt,
      by rw [← hl1, ← hl2, dirVcomp_same],
      by rw [← hr1, ← hr2, dirVcomp_same],
      (F.obj k).vcomp2 β α⟩ := by
  rw [dirVcomp2_mkCell F _ _ (Q.refl k) (Q.refl k) rfl rfl HEq.rfl]
  apply Quotient.sound
  refine ⟨k, Q.refl k, Q.refl k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tr_refl_obj F k _
  · exact tr_refl_obj F k _
  · exact tr_refl_obj F k _
  · exact tr_refl_obj F k _
  · exact (tr_refl_hmap F k _).trans ((tr_refl_hmap F k t').trans (tr_refl_hmap F k t').symm)
  · exact (tr_refl_hmap F k _).trans ((tr_refl_hmap F k bt').trans (tr_refl_hmap F k bt').symm)
  · dsimp only [vcomp2RawAt]
    have hcong : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj k).Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
        (u₁ : (F.obj k).VMap x₁ y₁) (u₂ : (F.obj k).VMap x₂ y₂)
        (v₁ : (F.obj k).VMap y₁ z₁) (v₂ : (F.obj k).VMap y₂ z₂),
        HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj k).vcomp v₁ u₁) ((F.obj k).vcomp v₂ u₂) := by
      intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz u₁ u₂ v₁ v₂ hu hv
      cases hx; cases hy; cases hz; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
    exact (tr_refl_vmap F k _).trans ((hcong (tr_refl_obj F k a) (tr_refl_obj F k c) (tr_refl_obj F k e) _ _ _ _
      (tr_refl_vmap F k l1') (tr_refl_vmap F k l2')).trans (tr_refl_vmap F k _).symm)
  · dsimp only [vcomp2RawAt]
    have hcong : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj k).Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
        (u₁ : (F.obj k).VMap x₁ y₁) (u₂ : (F.obj k).VMap x₂ y₂)
        (v₁ : (F.obj k).VMap y₁ z₁) (v₂ : (F.obj k).VMap y₂ z₂),
        HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj k).vcomp v₁ u₁) ((F.obj k).vcomp v₂ u₂) := by
      intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz u₁ u₂ v₁ v₂ hu hv
      cases hx; cases hy; cases hz; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
    exact (tr_refl_vmap F k _).trans ((hcong (tr_refl_obj F k b) (tr_refl_obj F k d) (tr_refl_obj F k g) _ _ _ _
      (tr_refl_vmap F k r1') (tr_refl_vmap F k r2')).trans (tr_refl_vmap F k _).symm)
  · dsimp only [vcomp2RawAt]
    have hcong : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ g₁ g₂ : (F.obj k).Obj}
        (ha0 : a₁ = a₂) (hb0 : b₁ = b₂) (hc0 : c₁ = c₂) (hd0 : d₁ = d₂) (he0 : e₁ = e₂) (hg0 : g₁ = g₂)
        {t₁ : (F.obj k).HMap a₁ b₁} {t₂ : (F.obj k).HMap a₂ b₂}
        {m₁ : (F.obj k).HMap c₁ d₁} {m₂ : (F.obj k).HMap c₂ d₂}
        {bt₁ : (F.obj k).HMap e₁ g₁} {bt₂ : (F.obj k).HMap e₂ g₂}
        {l1₁ : (F.obj k).VMap a₁ c₁} {l1₂ : (F.obj k).VMap a₂ c₂}
        {r1₁ : (F.obj k).VMap b₁ d₁} {r1₂ : (F.obj k).VMap b₂ d₂}
        {l2₁ : (F.obj k).VMap c₁ e₁} {l2₂ : (F.obj k).VMap c₂ e₂}
        {r2₁ : (F.obj k).VMap d₁ g₁} {r2₂ : (F.obj k).VMap d₂ g₂}
        (α₁ : (F.obj k).Cell t₁ m₁ l1₁ r1₁) (α₂ : (F.obj k).Cell t₂ m₂ l1₂ r1₂)
        (β₁ : (F.obj k).Cell m₁ bt₁ l2₁ r2₁) (β₂ : (F.obj k).Cell m₂ bt₂ l2₂ r2₂),
        HEq t₁ t₂ → HEq m₁ m₂ → HEq bt₁ bt₂ →
        HEq l1₁ l1₂ → HEq r1₁ r1₂ → HEq l2₁ l2₂ → HEq r2₁ r2₂ →
        HEq α₁ α₂ → HEq β₁ β₂ →
        HEq ((F.obj k).vcomp2 β₁ α₁) ((F.obj k).vcomp2 β₂ α₂) := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ g₁ g₂ ha0 hb0 hc0 hd0 he0 hg0
        t₁ t₂ m₁ m₂ bt₁ bt₂ l1₁ l1₂ r1₁ r1₂ l2₁ l2₂ r2₁ r2₂ α₁ α₂ β₁ β₂
        ht0 hm0 hbt0 hl10 hr10 hl20 hr20 hα0 hβ0
      cases ha0; cases hb0; cases hc0; cases hd0; cases he0; cases hg0
      cases eq_of_heq ht0; cases eq_of_heq hm0; cases eq_of_heq hbt0
      cases eq_of_heq hl10; cases eq_of_heq hr10; cases eq_of_heq hl20; cases eq_of_heq hr20
      cases eq_of_heq hα0; cases eq_of_heq hβ0; exact HEq.rfl
    exact (tr_refl_cell F k _).trans
      ((hcong (tr_refl_obj F k a) (tr_refl_obj F k b) (tr_refl_obj F k c) (tr_refl_obj F k d)
        (tr_refl_obj F k e) (tr_refl_obj F k g) _ _ _ _
        (tr_refl_hmap F k t') (tr_refl_hmap F k m') (tr_refl_hmap F k bt')
        (tr_refl_vmap F k l1') (tr_refl_vmap F k r1') (tr_refl_vmap F k l2') (tr_refl_vmap F k r2')
        ((castCellFull_heq _ _ _ _ _ _ _ _ _).trans (tr_refl_cell F k α)) (tr_refl_cell F k β)).trans
      (tr_refl_cell F k _).symm)

theorem dirHcomp2_same_stage {A B C D E G : DirObj F}
    {t₁ : DirHMap F A B} {t₂ : DirHMap F B C}
    {b₁ : DirHMap F D E} {b₂ : DirHMap F E G}
    {l : DirVMap F A D} {m : DirVMap F B E} {r : DirVMap F C G}
    {k : Q.Elem} {a b c d e g : (F.obj k).Obj}
    (ha : mkObj F k a = A) (hb : mkObj F k b = B) (hc : mkObj F k c = C)
    (hd : mkObj F k d = D) (he : mkObj F k e = E) (hg : mkObj F k g = G)
    {t1' : (F.obj k).HMap a b} {t2' : (F.obj k).HMap b c}
    {b1' : (F.obj k).HMap d e} {b2' : (F.obj k).HMap e g}
    {l' : (F.obj k).VMap a d} {m' : (F.obj k).VMap b e} {r' : (F.obj k).VMap c g}
    (ht1 : mkHMap F ⟨k, a, b, ha, hb, t1'⟩ = t₁)
    (ht2 : mkHMap F ⟨k, b, c, hb, hc, t2'⟩ = t₂)
    (hb1 : mkHMap F ⟨k, d, e, hd, he, b1'⟩ = b₁)
    (hb2 : mkHMap F ⟨k, e, g, he, hg, b2'⟩ = b₂)
    (hl : mkVMap F ⟨k, a, d, ha, hd, l'⟩ = l)
    (hm : mkVMap F ⟨k, b, e, hb, he, m'⟩ = m)
    (hr : mkVMap F ⟨k, c, g, hc, hg, r'⟩ = r)
    (β : (F.obj k).Cell t2' b2' m' r') (α : (F.obj k).Cell t1' b1' l' m') :
    dirHcomp2 F
      (mkCell F ⟨k, b, c, e, g, hb, hc, he, hg, t2', b2', m', r', ht2, hb2, hm, hr, β⟩)
      (mkCell F ⟨k, a, b, d, e, ha, hb, hd, he, t1', b1', l', m', ht1, hb1, hl, hm, α⟩) =
    mkCell F ⟨k, a, c, d, g, ha, hc, hd, hg,
      (F.obj k).hcomp t2' t1', (F.obj k).hcomp b2' b1', l', r',
      by rw [← ht1, ← ht2, dirHcomp_same],
      by rw [← hb1, ← hb2, dirHcomp_same],
      hl, hr, (F.obj k).hcomp2 β α⟩ := by
  rw [dirHcomp2_mkCell F _ _ (Q.refl k) (Q.refl k) rfl rfl HEq.rfl]
  apply Quotient.sound
  refine ⟨k, Q.refl k, Q.refl k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tr_refl_obj F k _
  · exact tr_refl_obj F k _
  · exact tr_refl_obj F k _
  · exact tr_refl_obj F k _
  · dsimp only [hcomp2RawAt]
    have hcong : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj k).Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
        (u₁ : (F.obj k).HMap x₁ y₁) (u₂ : (F.obj k).HMap x₂ y₂)
        (v₁ : (F.obj k).HMap y₁ z₁) (v₂ : (F.obj k).HMap y₂ z₂),
        HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj k).hcomp v₁ u₁) ((F.obj k).hcomp v₂ u₂) := by
      intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz u₁ u₂ v₁ v₂ hu hv
      cases hx; cases hy; cases hz; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
    exact (tr_refl_hmap F k _).trans ((hcong (tr_refl_obj F k a) (tr_refl_obj F k b) (tr_refl_obj F k c) _ _ _ _
      (tr_refl_hmap F k t1') (tr_refl_hmap F k t2')).trans (tr_refl_hmap F k _).symm)
  · dsimp only [hcomp2RawAt]
    have hcong : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : (F.obj k).Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
        (u₁ : (F.obj k).HMap x₁ y₁) (u₂ : (F.obj k).HMap x₂ y₂)
        (v₁ : (F.obj k).HMap y₁ z₁) (v₂ : (F.obj k).HMap y₂ z₂),
        HEq u₁ u₂ → HEq v₁ v₂ → HEq ((F.obj k).hcomp v₁ u₁) ((F.obj k).hcomp v₂ u₂) := by
      intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz u₁ u₂ v₁ v₂ hu hv
      cases hx; cases hy; cases hz; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
    exact (tr_refl_hmap F k _).trans ((hcong (tr_refl_obj F k d) (tr_refl_obj F k e) (tr_refl_obj F k g) _ _ _ _
      (tr_refl_hmap F k b1') (tr_refl_hmap F k b2')).trans (tr_refl_hmap F k _).symm)
  · exact (tr_refl_vmap F k _).trans ((tr_refl_vmap F k l').trans (tr_refl_vmap F k l').symm)
  · exact (tr_refl_vmap F k _).trans ((tr_refl_vmap F k r').trans (tr_refl_vmap F k r').symm)
  · dsimp only [hcomp2RawAt]
    have hcong : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ g₁ g₂ : (F.obj k).Obj}
        (ha0 : a₁ = a₂) (hb0 : b₁ = b₂) (hc0 : c₁ = c₂) (hd0 : d₁ = d₂) (he0 : e₁ = e₂) (hg0 : g₁ = g₂)
        {t1₁ : (F.obj k).HMap a₁ b₁} {t1₂ : (F.obj k).HMap a₂ b₂}
        {t2₁ : (F.obj k).HMap b₁ c₁} {t2₂ : (F.obj k).HMap b₂ c₂}
        {b1₁ : (F.obj k).HMap d₁ e₁} {b1₂ : (F.obj k).HMap d₂ e₂}
        {b2₁ : (F.obj k).HMap e₁ g₁} {b2₂ : (F.obj k).HMap e₂ g₂}
        {l₁ : (F.obj k).VMap a₁ d₁} {l₂ : (F.obj k).VMap a₂ d₂}
        {m₁ : (F.obj k).VMap b₁ e₁} {m₂ : (F.obj k).VMap b₂ e₂}
        {r₁ : (F.obj k).VMap c₁ g₁} {r₂ : (F.obj k).VMap c₂ g₂}
        (α₁ : (F.obj k).Cell t1₁ b1₁ l₁ m₁) (α₂ : (F.obj k).Cell t1₂ b1₂ l₂ m₂)
        (β₁ : (F.obj k).Cell t2₁ b2₁ m₁ r₁) (β₂ : (F.obj k).Cell t2₂ b2₂ m₂ r₂),
        HEq t1₁ t1₂ → HEq t2₁ t2₂ → HEq b1₁ b1₂ → HEq b2₁ b2₂ →
        HEq l₁ l₂ → HEq m₁ m₂ → HEq r₁ r₂ →
        HEq α₁ α₂ → HEq β₁ β₂ →
        HEq ((F.obj k).hcomp2 β₁ α₁) ((F.obj k).hcomp2 β₂ α₂) := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ g₁ g₂ ha0 hb0 hc0 hd0 he0 hg0
        t1₁ t1₂ t2₁ t2₂ b1₁ b1₂ b2₁ b2₂ l₁ l₂ m₁ m₂ r₁ r₂ α₁ α₂ β₁ β₂
        ht10 ht20 hb10 hb20 hl0 hm0 hr0 hα0 hβ0
      cases ha0; cases hb0; cases hc0; cases hd0; cases he0; cases hg0
      cases eq_of_heq ht10; cases eq_of_heq ht20; cases eq_of_heq hb10; cases eq_of_heq hb20
      cases eq_of_heq hl0; cases eq_of_heq hm0; cases eq_of_heq hr0
      cases eq_of_heq hα0; cases eq_of_heq hβ0; exact HEq.rfl
    exact (tr_refl_cell F k _).trans
      ((hcong (tr_refl_obj F k a) (tr_refl_obj F k b) (tr_refl_obj F k c) (tr_refl_obj F k d)
        (tr_refl_obj F k e) (tr_refl_obj F k g) _ _ _ _
        (tr_refl_hmap F k t1') (tr_refl_hmap F k t2') (tr_refl_hmap F k b1') (tr_refl_hmap F k b2')
        (tr_refl_vmap F k l') (tr_refl_vmap F k m') (tr_refl_vmap F k r')
        ((castCellFull_heq _ _ _ _ _ _ _ _ _).trans (tr_refl_cell F k α)) (tr_refl_cell F k β)).trans
      (tr_refl_cell F k _).symm)

-- Laws for DirCell
theorem dirIdv_vcomp2 {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (α : DirCell F t bt l r) :
    HEq (dirVcomp2 F (dirIdv F bt) α) α := by
  refine Quotient.inductionOn α (fun s => ?_)
  rcases s with ⟨i, a, b, c, d, ha, hb, hc, hd, t', bt', l', r', ht, hbt, hl, hr, α'⟩
  cases ht; cases hbt; cases hl; cases hr
  rw [dirIdv_mkHMap, dirVcomp2_same_stage]
  refine mkCell_heq_at_same F rfl rfl (dirVid_vcomp F _) (dirVid_vcomp F _) i _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq ((F.obj i).vid_vcomp l')
  · exact heq_of_eq ((F.obj i).vid_vcomp r')
  · exact (F.obj i).idv_vcomp2 α'

theorem dirVcomp2_idv {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (α : DirCell F t bt l r) :
    HEq (dirVcomp2 F α (dirIdv F t)) α := by
  refine Quotient.inductionOn α (fun s => ?_)
  rcases s with ⟨i, a, b, c, d, ha, hb, hc, hd, t', bt', l', r', ht, hbt, hl, hr, α'⟩
  cases ht; cases hbt; cases hl; cases hr
  rw [dirIdv_mkHMap, dirVcomp2_same_stage]
  refine mkCell_heq_at_same F rfl rfl (dirVcomp_vid F _) (dirVcomp_vid F _) i _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq ((F.obj i).vcomp_vid l')
  · exact heq_of_eq ((F.obj i).vcomp_vid r')
  · exact (F.obj i).vcomp2_idv α'

theorem dirVcomp2_assoc {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : DirObj F}
    {h₁ : DirHMap F A₁ B₁} {h₂ : DirHMap F A₂ B₂} {h₃ : DirHMap F A₃ B₃} {h₄ : DirHMap F A₄ B₄}
    {l₁ : DirVMap F A₁ A₂} {r₁ : DirVMap F B₁ B₂}
    {l₂ : DirVMap F A₂ A₃} {r₂ : DirVMap F B₂ B₃}
    {l₃ : DirVMap F A₃ A₄} {r₃ : DirVMap F B₃ B₄}
    (γ : DirCell F h₃ h₄ l₃ r₃) (β : DirCell F h₂ h₃ l₂ r₂) (α : DirCell F h₁ h₂ l₁ r₁) :
    HEq (dirVcomp2 F γ (dirVcomp2 F β α)) (dirVcomp2 F (dirVcomp2 F γ β) α) := by
  refine Quotient.inductionOn₃ γ β α (fun s₃ s₂ s₁ => ?_)
  have e12 : HMapRel F ⟨s₁.i, s₁.c, s₁.d, s₁.hc, s₁.hd, s₁.bt'⟩ ⟨s₂.i, s₂.a, s₂.b, s₂.ha, s₂.hb, s₂.t'⟩ :=
    Quotient.exact (s₁.hbt.trans s₂.ht.symm)
  have e23 : HMapRel F ⟨s₂.i, s₂.c, s₂.d, s₂.hc, s₂.hd, s₂.bt'⟩ ⟨s₃.i, s₃.a, s₃.b, s₃.ha, s₃.hb, s₃.t'⟩ :=
    Quotient.exact (s₂.hbt.trans s₃.ht.symm)
  rcases e12 with ⟨k1, h1_1, h2_1, hc12, hd12, hm12⟩
  rcases e23 with ⟨k2, h2_2, h3_2, hc23, hd23, hm23⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  let p1 : Q.le s₁.i k := Q.trans h1_1 hk1
  let p2 : Q.le s₂.i k := Q.trans h2_1 hk1
  let p3 : Q.le s₃.i k := Q.trans h3_2 hk2
  change HEq (dirVcomp2 F (mkCell F s₃) (dirVcomp2 F (mkCell F s₂) (mkCell F s₁)))
    (dirVcomp2 F (dirVcomp2 F (mkCell F s₃) (mkCell F s₂)) (mkCell F s₁))
  rw [← mkCell_lift F s₁ p1, ← mkCell_lift F s₂ p2, ← mkCell_lift F s₃ p3]
  have eqC12 : (liftCellRaw F s₁ p1).c = (liftCellRaw F s₂ p2).a :=
    (tr_trans_obj F h1_1 hk1 s₁.c).trans ((congrArg (tr F hk1).onObj hc12).trans (tr_trans_obj F h2_1 hk1 s₂.a).symm)
  have eqD12 : (liftCellRaw F s₁ p1).d = (liftCellRaw F s₂ p2).b :=
    (tr_trans_obj F h1_1 hk1 s₁.d).trans ((congrArg (tr F hk1).onObj hd12).trans (tr_trans_obj F h2_1 hk1 s₂.b).symm)
  have eqM12 : HEq (liftCellRaw F s₁ p1).bt' (liftCellRaw F s₂ p2).t' :=
    (tr_trans_hmap F h1_1 hk1 s₁.bt').trans ((df_onHMap_heq (tr F hk1) hc12 hd12 hm12).trans (tr_trans_hmap F h2_1 hk1 s₂.t').symm)
  have eqC23 : (liftCellRaw F s₂ p2).c = (liftCellRaw F s₃ p3).a :=
    (tr_trans_obj F h2_2 hk2 s₂.c).trans ((congrArg (tr F hk2).onObj hc23).trans (tr_trans_obj F h3_2 hk2 s₃.a).symm)
  have eqD23 : (liftCellRaw F s₂ p2).d = (liftCellRaw F s₃ p3).b :=
    (tr_trans_obj F h2_2 hk2 s₂.d).trans ((congrArg (tr F hk2).onObj hd23).trans (tr_trans_obj F h3_2 hk2 s₃.b).symm)
  have eqM23 : HEq (liftCellRaw F s₂ p2).bt' (liftCellRaw F s₃ p3).t' :=
    (tr_trans_hmap F h2_2 hk2 s₂.bt').trans ((df_onHMap_heq (tr F hk2) hc23 hd23 hm23).trans (tr_trans_hmap F h3_2 hk2 s₃.t').symm)
  have haux : ∀ (u₁ : CellRaw F h₁ h₂ l₁ r₁) (u₂ : CellRaw F h₂ h₃ l₂ r₂) (u₃ : CellRaw F h₃ h₄ l₃ r₃)
      (hi1 : u₁.i = k) (hi2 : u₂.i = k) (hi3 : u₃.i = k),
      HEq u₁.c u₂.a → HEq u₁.d u₂.b → HEq u₁.bt' u₂.t' →
      HEq u₂.c u₃.a → HEq u₂.d u₃.b → HEq u₂.bt' u₃.t' →
      HEq (dirVcomp2 F (mkCell F u₃) (dirVcomp2 F (mkCell F u₂) (mkCell F u₁)))
          (dirVcomp2 F (dirVcomp2 F (mkCell F u₃) (mkCell F u₂)) (mkCell F u₁)) := by
    intro u₁ u₂ u₃ hi1 hi2 hi3 ec12 ed12 em12 ec23 ed23 em23
    rcases u₁ with ⟨i1, a1, b1, c1, d1, ha1, hb1, hc1, hd1, t1', bt1', l1', r1', ht1, hbt1, hl1, hr1, α1⟩
    rcases u₂ with ⟨i2, a2, b2, c2, d2, ha2, hb2, hc2, hd2, t2', bt2', l2', r2', ht2, hbt2, hl2, hr2, α2⟩
    rcases u₃ with ⟨i3, a3, b3, c3, d3, ha3, hb3, hc3, hd3, t3', bt3', l3', r3', ht3, hbt3, hl3, hr3, α3⟩
    dsimp only at hi1 hi2 hi3 ec12 ed12 em12 ec23 ed23 em23
    cases hi1; cases hi2; cases hi3
    cases eq_of_heq ec12; cases eq_of_heq ed12; cases eq_of_heq em12
    cases eq_of_heq ec23; cases eq_of_heq ed23; cases eq_of_heq em23
    rw [dirVcomp2_same_stage, dirVcomp2_same_stage, dirVcomp2_same_stage, dirVcomp2_same_stage]
    refine mkCell_heq_at_same F rfl rfl (dirVcomp_assoc F l₃ l₂ l₁) (dirVcomp_assoc F r₃ r₂ r₁) k _ _ rfl rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ ?_
    · exact heq_of_eq ((F.obj k).vcomp_assoc l3' l2' l1')
    · exact heq_of_eq ((F.obj k).vcomp_assoc r3' r2' r1')
    · exact (F.obj k).vcomp2_assoc α3 α2 α1
  exact haux (liftCellRaw F s₁ p1) (liftCellRaw F s₂ p2) (liftCellRaw F s₃ p3) rfl rfl rfl
    (heq_of_eq eqC12) (heq_of_eq eqD12) eqM12 (heq_of_eq eqC23) (heq_of_eq eqD23) eqM23

theorem dirIdh_hcomp2 {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (α : DirCell F t bt l r) :
    HEq (dirHcomp2 F (dirIdh F r) α) α := by
  refine Quotient.inductionOn α (fun s => ?_)
  rcases s with ⟨i, a, b, c, d, ha, hb, hc, hd, t', bt', l', r', ht, hbt, hl, hr, α'⟩
  cases ht; cases hbt; cases hl; cases hr
  rw [dirIdh_mkVMap, dirHcomp2_same_stage]
  refine mkCell_heq_at_same F (dirHid_hcomp F _) (dirHid_hcomp F _) rfl rfl i _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ HEq.rfl HEq.rfl ?_
  · exact heq_of_eq ((F.obj i).hid_hcomp t')
  · exact heq_of_eq ((F.obj i).hid_hcomp bt')
  · exact (F.obj i).idh_hcomp2 α'

theorem dirHcomp2_idh {A B C D : DirObj F}
    {t : DirHMap F A B} {bt : DirHMap F C D}
    {l : DirVMap F A C} {r : DirVMap F B D}
    (α : DirCell F t bt l r) :
    HEq (dirHcomp2 F α (dirIdh F l)) α := by
  refine Quotient.inductionOn α (fun s => ?_)
  rcases s with ⟨i, a, b, c, d, ha, hb, hc, hd, t', bt', l', r', ht, hbt, hl, hr, α'⟩
  cases ht; cases hbt; cases hl; cases hr
  rw [dirIdh_mkVMap, dirHcomp2_same_stage]
  refine mkCell_heq_at_same F (dirHcomp_hid F _) (dirHcomp_hid F _) rfl rfl i _ _ rfl rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ HEq.rfl HEq.rfl ?_
  · exact heq_of_eq ((F.obj i).hcomp_hid t')
  · exact heq_of_eq ((F.obj i).hcomp_hid bt')
  · exact (F.obj i).hcomp2_idh α'

theorem dirHcomp2_assoc {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : DirObj F}
    {t₁ : DirHMap F A₁ A₂} {t₂ : DirHMap F A₂ A₃} {t₃ : DirHMap F A₃ A₄}
    {bt₁ : DirHMap F B₁ B₂} {bt₂ : DirHMap F B₂ B₃} {bt₃ : DirHMap F B₃ B₄}
    {v₁ : DirVMap F A₁ B₁} {v₂ : DirVMap F A₂ B₂} {v₃ : DirVMap F A₃ B₃} {v₄ : DirVMap F A₄ B₄}
    (γ : DirCell F t₃ bt₃ v₃ v₄) (β : DirCell F t₂ bt₂ v₂ v₃) (α : DirCell F t₁ bt₁ v₁ v₂) :
    HEq (dirHcomp2 F γ (dirHcomp2 F β α)) (dirHcomp2 F (dirHcomp2 F γ β) α) := by
  refine Quotient.inductionOn₃ γ β α (fun s₃ s₂ s₁ => ?_)
  have e12 : VMapRel F ⟨s₁.i, s₁.b, s₁.d, s₁.hb, s₁.hd, s₁.r'⟩ ⟨s₂.i, s₂.a, s₂.c, s₂.ha, s₂.hc, s₂.l'⟩ :=
    Quotient.exact (s₁.hr.trans s₂.hl.symm)
  have e23 : VMapRel F ⟨s₂.i, s₂.b, s₂.d, s₂.hb, s₂.hd, s₂.r'⟩ ⟨s₃.i, s₃.a, s₃.c, s₃.ha, s₃.hc, s₃.l'⟩ :=
    Quotient.exact (s₂.hr.trans s₃.hl.symm)
  rcases e12 with ⟨k1, h1_1, h2_1, hb12, hd12, hm12⟩
  rcases e23 with ⟨k2, h2_2, h3_2, hb23, hd23, hm23⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  let p1 : Q.le s₁.i k := Q.trans h1_1 hk1
  let p2 : Q.le s₂.i k := Q.trans h2_1 hk1
  let p3 : Q.le s₃.i k := Q.trans h3_2 hk2
  change HEq (dirHcomp2 F (mkCell F s₃) (dirHcomp2 F (mkCell F s₂) (mkCell F s₁)))
    (dirHcomp2 F (dirHcomp2 F (mkCell F s₃) (mkCell F s₂)) (mkCell F s₁))
  rw [← mkCell_lift F s₁ p1, ← mkCell_lift F s₂ p2, ← mkCell_lift F s₃ p3]
  have eqB12 : (liftCellRaw F s₁ p1).b = (liftCellRaw F s₂ p2).a :=
    (tr_trans_obj F h1_1 hk1 s₁.b).trans ((congrArg (tr F hk1).onObj hb12).trans (tr_trans_obj F h2_1 hk1 s₂.a).symm)
  have eqD12 : (liftCellRaw F s₁ p1).d = (liftCellRaw F s₂ p2).c :=
    (tr_trans_obj F h1_1 hk1 s₁.d).trans ((congrArg (tr F hk1).onObj hd12).trans (tr_trans_obj F h2_1 hk1 s₂.c).symm)
  have eqM12 : HEq (liftCellRaw F s₁ p1).r' (liftCellRaw F s₂ p2).l' :=
    (tr_trans_vmap F h1_1 hk1 s₁.r').trans ((df_onVMap_heq (tr F hk1) hb12 hd12 hm12).trans (tr_trans_vmap F h2_1 hk1 s₂.l').symm)
  have eqB23 : (liftCellRaw F s₂ p2).b = (liftCellRaw F s₃ p3).a :=
    (tr_trans_obj F h2_2 hk2 s₂.b).trans ((congrArg (tr F hk2).onObj hb23).trans (tr_trans_obj F h3_2 hk2 s₃.a).symm)
  have eqD23 : (liftCellRaw F s₂ p2).d = (liftCellRaw F s₃ p3).c :=
    (tr_trans_obj F h2_2 hk2 s₂.d).trans ((congrArg (tr F hk2).onObj hd23).trans (tr_trans_obj F h3_2 hk2 s₃.c).symm)
  have eqM23 : HEq (liftCellRaw F s₂ p2).r' (liftCellRaw F s₃ p3).l' :=
    (tr_trans_vmap F h2_2 hk2 s₂.r').trans ((df_onVMap_heq (tr F hk2) hb23 hd23 hm23).trans (tr_trans_vmap F h3_2 hk2 s₃.l').symm)
  have haux : ∀ (u₁ : CellRaw F t₁ bt₁ v₁ v₂) (u₂ : CellRaw F t₂ bt₂ v₂ v₃) (u₃ : CellRaw F t₃ bt₃ v₃ v₄)
      (hi1 : u₁.i = k) (hi2 : u₂.i = k) (hi3 : u₃.i = k),
      HEq u₁.b u₂.a → HEq u₁.d u₂.c → HEq u₁.r' u₂.l' →
      HEq u₂.b u₃.a → HEq u₂.d u₃.c → HEq u₂.r' u₃.l' →
      HEq (dirHcomp2 F (mkCell F u₃) (dirHcomp2 F (mkCell F u₂) (mkCell F u₁)))
          (dirHcomp2 F (dirHcomp2 F (mkCell F u₃) (mkCell F u₂)) (mkCell F u₁)) := by
    intro u₁ u₂ u₃ hi1 hi2 hi3 eb12 ed12 em12 eb23 ed23 em23
    rcases u₁ with ⟨i1, a1, b1, c1, d1, ha1, hb1, hc1, hd1, t1', bt1', l1', r1', ht1, hbt1, hl1, hr1, α1⟩
    rcases u₂ with ⟨i2, a2, b2, c2, d2, ha2, hb2, hc2, hd2, t2', bt2', l2', r2', ht2, hbt2, hl2, hr2, α2⟩
    rcases u₃ with ⟨i3, a3, b3, c3, d3, ha3, hb3, hc3, hd3, t3', bt3', l3', r3', ht3, hbt3, hl3, hr3, α3⟩
    dsimp only at hi1 hi2 hi3 eb12 ed12 em12 eb23 ed23 em23
    cases hi1; cases hi2; cases hi3
    cases eq_of_heq eb12; cases eq_of_heq ed12; cases eq_of_heq em12
    cases eq_of_heq eb23; cases eq_of_heq ed23; cases eq_of_heq em23
    rw [dirHcomp2_same_stage, dirHcomp2_same_stage, dirHcomp2_same_stage, dirHcomp2_same_stage]
    refine mkCell_heq_at_same F (dirHcomp_assoc F t₃ t₂ t₁) (dirHcomp_assoc F bt₃ bt₂ bt₁) rfl rfl k _ _ rfl rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ ?_ HEq.rfl HEq.rfl ?_
    · exact heq_of_eq ((F.obj k).hcomp_assoc t3' t2' t1')
    · exact heq_of_eq ((F.obj k).hcomp_assoc bt3' bt2' bt1')
    · exact (F.obj k).hcomp2_assoc α3 α2 α1
  exact haux (liftCellRaw F s₁ p1) (liftCellRaw F s₂ p2) (liftCellRaw F s₃ p3) rfl rfl rfl
    (heq_of_eq eqB12) (heq_of_eq eqD12) eqM12 (heq_of_eq eqB23) (heq_of_eq eqD23) eqM23

theorem dirIdv_hid (A : DirObj F) :
    dirIdv F (dirHid F A) = dirIdh F (dirVid F A) := by
  refine Quotient.inductionOn A (fun p => ?_)
  rcases p with ⟨i, x⟩
  apply eq_of_heq
  have h1 : HEq (dirIdv F (dirHid F (mkObj F i x))) (dirIdv F (mkHMap F ⟨i, x, x, rfl, rfl, (F.obj i).hid x⟩)) := by
    rw [dirHid_mkObj]
  have h2 : HEq (dirIdh F (dirVid F (mkObj F i x))) (dirIdh F (mkVMap F ⟨i, x, x, rfl, rfl, (F.obj i).vid x⟩)) := by
    rw [dirVid_mkObj]
  refine h1.trans (HEq.trans ?_ h2.symm)
  rw [dirIdv_mkHMap, dirIdh_mkVMap]
  exact mkCell_heq_at_same F (dirHid_mkObj F i x).symm (dirHid_mkObj F i x).symm (dirVid_mkObj F i x) (dirVid_mkObj F i x)
    i _ _ rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ((F.obj i).idv_hid x))

theorem dirIdv_hcomp {A B C : DirObj F} (g : DirHMap F B C) (f : DirHMap F A B) :
    dirIdv F (dirHcomp F g f) = dirHcomp2 F (dirIdv F g) (dirIdv F f) := by
  refine Quotient.inductionOn₂ g f (fun r₂ r₁ => ?_)
  have hex : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ := Quotient.exact (r₁.hy.trans r₂.hx.symm)
  rcases hex with ⟨k, h1, h2, hy⟩
  change dirIdv F (dirHcomp F (mkHMap F r₂) (mkHMap F r₁)) = dirHcomp2 F (dirIdv F (mkHMap F r₂)) (dirIdv F (mkHMap F r₁))
  rw [← mkHMap_tr F r₁ h1, ← mkHMap_tr F r₂ h2]
  have haux : ∀ {x1 y1 x2 y2 : (F.obj k).Obj}
      (hx1 : mkObj F k x1 = A) (hy1 : mkObj F k y1 = B)
      (hx2 : mkObj F k x2 = B) (hy2 : mkObj F k y2 = C)
      (f1 : (F.obj k).HMap x1 y1) (f2 : (F.obj k).HMap x2 y2), y1 = x2 →
      dirIdv F (dirHcomp F (mkHMap F ⟨k, x2, y2, hx2, hy2, f2⟩) (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩)) =
      dirHcomp2 F (dirIdv F (mkHMap F ⟨k, x2, y2, hx2, hy2, f2⟩)) (dirIdv F (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩)) := by
    intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 f1 f2 heq
    cases heq
    apply eq_of_heq
    have hL : HEq (dirIdv F (dirHcomp F (mkHMap F ⟨k, y1, y2, hx2, hy2, f2⟩) (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩)))
        (dirIdv F (mkHMap F ⟨k, x1, y2, hx1, hy2, (F.obj k).hcomp f2 f1⟩)) := by
      rw [dirHcomp_same F hx1 hy1 hy2 f2 f1]
    refine hL.trans ?_
    rw [dirIdv_mkHMap, dirIdv_mkHMap, dirIdv_mkHMap, dirHcomp2_same_stage]
    exact mkCell_heq_at_same F (dirHcomp_same F hx1 hy1 hy2 f2 f1).symm (dirHcomp_same F hx1 hy1 hy2 f2 f1).symm
      rfl rfl k _ _ rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (heq_of_eq ((F.obj k).idv_hcomp f2 f1))
  exact haux _ _ _ _ _ _ hy

theorem dirIdh_vcomp {A B C : DirObj F} (v : DirVMap F B C) (u : DirVMap F A B) :
    dirIdh F (dirVcomp F v u) = dirVcomp2 F (dirIdh F v) (dirIdh F u) := by
  refine Quotient.inductionOn₂ v u (fun r₂ r₁ => ?_)
  have hex : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ := Quotient.exact (r₁.hy.trans r₂.hx.symm)
  rcases hex with ⟨k, h1, h2, hy⟩
  change dirIdh F (dirVcomp F (mkVMap F r₂) (mkVMap F r₁)) = dirVcomp2 F (dirIdh F (mkVMap F r₂)) (dirIdh F (mkVMap F r₁))
  rw [← mkVMap_tr F r₁ h1, ← mkVMap_tr F r₂ h2]
  have haux : ∀ {x1 y1 x2 y2 : (F.obj k).Obj}
      (hx1 : mkObj F k x1 = A) (hy1 : mkObj F k y1 = B)
      (hx2 : mkObj F k x2 = B) (hy2 : mkObj F k y2 = C)
      (v1 : (F.obj k).VMap x1 y1) (v2 : (F.obj k).VMap x2 y2), y1 = x2 →
      dirIdh F (dirVcomp F (mkVMap F ⟨k, x2, y2, hx2, hy2, v2⟩) (mkVMap F ⟨k, x1, y1, hx1, hy1, v1⟩)) =
      dirVcomp2 F (dirIdh F (mkVMap F ⟨k, x2, y2, hx2, hy2, v2⟩)) (dirIdh F (mkVMap F ⟨k, x1, y1, hx1, hy1, v1⟩)) := by
    intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 v1 v2 heq
    cases heq
    apply eq_of_heq
    have hL : HEq (dirIdh F (dirVcomp F (mkVMap F ⟨k, y1, y2, hx2, hy2, v2⟩) (mkVMap F ⟨k, x1, y1, hx1, hy1, v1⟩)))
        (dirIdh F (mkVMap F ⟨k, x1, y2, hx1, hy2, (F.obj k).vcomp v2 v1⟩)) := by
      rw [dirVcomp_same F hx1 hy1 hy2 v2 v1]
    refine hL.trans ?_
    rw [dirIdh_mkVMap, dirIdh_mkVMap, dirIdh_mkVMap, dirVcomp2_same_stage]
    exact mkCell_heq_at_same F rfl rfl (dirVcomp_same F hx1 hy1 hy2 v2 v1).symm (dirVcomp_same F hx1 hy1 hy2 v2 v1).symm
      k _ _ rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (heq_of_eq ((F.obj k).idh_vcomp v2 v1))
  exact haux _ _ _ _ _ _ hy

theorem dirInterchange {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : DirObj F}
    {t₁ : DirHMap F A₁ A₂} {t₂ : DirHMap F A₂ A₃}
    {m₁ : DirHMap F B₁ B₂} {m₂ : DirHMap F B₂ B₃}
    {bt₁ : DirHMap F C₁ C₂} {bt₂ : DirHMap F C₂ C₃}
    {l₁ : DirVMap F A₁ B₁} {v₁ : DirVMap F A₂ B₂} {r₁ : DirVMap F A₃ B₃}
    {l₂ : DirVMap F B₁ C₁} {v₂ : DirVMap F B₂ C₂} {r₂ : DirVMap F B₃ C₃}
    (β₂ : DirCell F m₂ bt₂ v₂ r₂) (α₂ : DirCell F t₂ m₂ v₁ r₁)
    (β₁ : DirCell F m₁ bt₁ l₂ v₂) (α₁ : DirCell F t₁ m₁ l₁ v₁) :
    dirHcomp2 F (dirVcomp2 F β₂ α₂) (dirVcomp2 F β₁ α₁) =
    dirVcomp2 F (dirHcomp2 F β₂ β₁) (dirHcomp2 F α₂ α₁) := by
  refine Quotient.inductionOn₂ β₂ α₂ (fun sβ₂ sα₂ => Quotient.inductionOn₂ β₁ α₁ (fun sβ₁ sα₁ => ?_))
  have eV1 : HMapRel F ⟨sα₁.i, sα₁.c, sα₁.d, sα₁.hc, sα₁.hd, sα₁.bt'⟩ ⟨sβ₁.i, sβ₁.a, sβ₁.b, sβ₁.ha, sβ₁.hb, sβ₁.t'⟩ :=
    Quotient.exact (sα₁.hbt.trans sβ₁.ht.symm)
  have eV2 : HMapRel F ⟨sα₂.i, sα₂.c, sα₂.d, sα₂.hc, sα₂.hd, sα₂.bt'⟩ ⟨sβ₂.i, sβ₂.a, sβ₂.b, sβ₂.ha, sβ₂.hb, sβ₂.t'⟩ :=
    Quotient.exact (sα₂.hbt.trans sβ₂.ht.symm)
  have eH1 : VMapRel F ⟨sα₁.i, sα₁.b, sα₁.d, sα₁.hb, sα₁.hd, sα₁.r'⟩ ⟨sα₂.i, sα₂.a, sα₂.c, sα₂.ha, sα₂.hc, sα₂.l'⟩ :=
    Quotient.exact (sα₁.hr.trans sα₂.hl.symm)
  have eH2 : VMapRel F ⟨sβ₁.i, sβ₁.b, sβ₁.d, sβ₁.hb, sβ₁.hd, sβ₁.r'⟩ ⟨sβ₂.i, sβ₂.a, sβ₂.c, sβ₂.ha, sβ₂.hc, sβ₂.l'⟩ :=
    Quotient.exact (sβ₁.hr.trans sβ₂.hl.symm)
  rcases eV1 with ⟨k1, hα1_1, hβ1_1, hcV1, hdV1, hmV1⟩
  rcases eV2 with ⟨k2, hα2_2, hβ2_2, hcV2, hdV2, hmV2⟩
  rcases eH1 with ⟨k3, hα1_3, hα2_3, hbH1, hdH1, hmH1⟩
  rcases eH2 with ⟨k4, hβ1_4, hβ2_4, hbH2, hdH2, hmH2⟩
  rcases Q.directed k1 k2 with ⟨m12, hk1, hk2⟩
  rcases Q.directed k3 k4 with ⟨m34, hk3, hk4⟩
  rcases Q.directed m12 m34 with ⟨k, hm12, hm34⟩
  let q1 : Q.le k1 k := Q.trans hk1 hm12
  let q2 : Q.le k2 k := Q.trans hk2 hm12
  let q3 : Q.le k3 k := Q.trans hk3 hm34
  let q4 : Q.le k4 k := Q.trans hk4 hm34
  let pα1 : Q.le sα₁.i k := Q.trans hα1_1 q1
  let pβ1 : Q.le sβ₁.i k := Q.trans hβ1_1 q1
  let pα2 : Q.le sα₂.i k := Q.trans hα2_2 q2
  let pβ2 : Q.le sβ₂.i k := Q.trans hβ2_2 q2
  change dirHcomp2 F (dirVcomp2 F (mkCell F sβ₂) (mkCell F sα₂)) (dirVcomp2 F (mkCell F sβ₁) (mkCell F sα₁)) =
    dirVcomp2 F (dirHcomp2 F (mkCell F sβ₂) (mkCell F sβ₁)) (dirHcomp2 F (mkCell F sα₂) (mkCell F sα₁))
  rw [← mkCell_lift F sα₁ pα1, ← mkCell_lift F sβ₁ pβ1, ← mkCell_lift F sα₂ pα2, ← mkCell_lift F sβ₂ pβ2]
  have eqV1c : (liftCellRaw F sα₁ pα1).c = (liftCellRaw F sβ₁ pβ1).a :=
    (tr_trans_obj F hα1_1 q1 sα₁.c).trans ((congrArg (tr F q1).onObj hcV1).trans (tr_trans_obj F hβ1_1 q1 sβ₁.a).symm)
  have eqV1d : (liftCellRaw F sα₁ pα1).d = (liftCellRaw F sβ₁ pβ1).b :=
    (tr_trans_obj F hα1_1 q1 sα₁.d).trans ((congrArg (tr F q1).onObj hdV1).trans (tr_trans_obj F hβ1_1 q1 sβ₁.b).symm)
  have eqV1m : HEq (liftCellRaw F sα₁ pα1).bt' (liftCellRaw F sβ₁ pβ1).t' :=
    (tr_trans_hmap F hα1_1 q1 sα₁.bt').trans ((df_onHMap_heq (tr F q1) hcV1 hdV1 hmV1).trans (tr_trans_hmap F hβ1_1 q1 sβ₁.t').symm)
  have eqV2c : (liftCellRaw F sα₂ pα2).c = (liftCellRaw F sβ₂ pβ2).a :=
    (tr_trans_obj F hα2_2 q2 sα₂.c).trans ((congrArg (tr F q2).onObj hcV2).trans (tr_trans_obj F hβ2_2 q2 sβ₂.a).symm)
  have eqV2d : (liftCellRaw F sα₂ pα2).d = (liftCellRaw F sβ₂ pβ2).b :=
    (tr_trans_obj F hα2_2 q2 sα₂.d).trans ((congrArg (tr F q2).onObj hdV2).trans (tr_trans_obj F hβ2_2 q2 sβ₂.b).symm)
  have eqV2m : HEq (liftCellRaw F sα₂ pα2).bt' (liftCellRaw F sβ₂ pβ2).t' :=
    (tr_trans_hmap F hα2_2 q2 sα₂.bt').trans ((df_onHMap_heq (tr F q2) hcV2 hdV2 hmV2).trans (tr_trans_hmap F hβ2_2 q2 sβ₂.t').symm)
  have eqH1b : (liftCellRaw F sα₁ pα1).b = (liftCellRaw F sα₂ pα2).a :=
    (tr_trans_obj F hα1_3 q3 sα₁.b).trans ((congrArg (tr F q3).onObj hbH1).trans (tr_trans_obj F hα2_3 q3 sα₂.a).symm)
  have eqH1d : (liftCellRaw F sα₁ pα1).d = (liftCellRaw F sα₂ pα2).c :=
    (tr_trans_obj F hα1_3 q3 sα₁.d).trans ((congrArg (tr F q3).onObj hdH1).trans (tr_trans_obj F hα2_3 q3 sα₂.c).symm)
  have eqH1m : HEq (liftCellRaw F sα₁ pα1).r' (liftCellRaw F sα₂ pα2).l' :=
    (tr_trans_vmap F hα1_3 q3 sα₁.r').trans ((df_onVMap_heq (tr F q3) hbH1 hdH1 hmH1).trans (tr_trans_vmap F hα2_3 q3 sα₂.l').symm)
  have eqH2b : (liftCellRaw F sβ₁ pβ1).b = (liftCellRaw F sβ₂ pβ2).a :=
    (tr_trans_obj F hβ1_4 q4 sβ₁.b).trans ((congrArg (tr F q4).onObj hbH2).trans (tr_trans_obj F hβ2_4 q4 sβ₂.a).symm)
  have eqH2d : (liftCellRaw F sβ₁ pβ1).d = (liftCellRaw F sβ₂ pβ2).c :=
    (tr_trans_obj F hβ1_4 q4 sβ₁.d).trans ((congrArg (tr F q4).onObj hdH2).trans (tr_trans_obj F hβ2_4 q4 sβ₂.c).symm)
  have eqH2m : HEq (liftCellRaw F sβ₁ pβ1).r' (liftCellRaw F sβ₂ pβ2).l' :=
    (tr_trans_vmap F hβ1_4 q4 sβ₁.r').trans ((df_onVMap_heq (tr F q4) hbH2 hdH2 hmH2).trans (tr_trans_vmap F hβ2_4 q4 sβ₂.l').symm)
  have haux : ∀ (uα1 : CellRaw F t₁ m₁ l₁ v₁) (uβ1 : CellRaw F m₁ bt₁ l₂ v₂)
      (uα2 : CellRaw F t₂ m₂ v₁ r₁) (uβ2 : CellRaw F m₂ bt₂ v₂ r₂)
      (hi1 : uα1.i = k) (hi2 : uβ1.i = k) (hi3 : uα2.i = k) (hi4 : uβ2.i = k),
      HEq uα1.c uβ1.a → HEq uα1.d uβ1.b → HEq uα1.bt' uβ1.t' →
      HEq uα2.c uβ2.a → HEq uα2.d uβ2.b → HEq uα2.bt' uβ2.t' →
      HEq uα1.b uα2.a → HEq uα1.d uα2.c → HEq uα1.r' uα2.l' →
      HEq uβ1.b uβ2.a → HEq uβ1.d uβ2.c → HEq uβ1.r' uβ2.l' →
      dirHcomp2 F (dirVcomp2 F (mkCell F uβ2) (mkCell F uα2)) (dirVcomp2 F (mkCell F uβ1) (mkCell F uα1)) =
      dirVcomp2 F (dirHcomp2 F (mkCell F uβ2) (mkCell F uβ1)) (dirHcomp2 F (mkCell F uα2) (mkCell F uα1)) := by
    intro uα1 uβ1 uα2 uβ2 hi1 hi2 hi3 hi4 ev1c ev1d ev1m ev2c ev2d ev2m eh1b eh1d eh1m eh2b eh2d eh2m
    rcases uα1 with ⟨i1, a1, b1, c1, d1, ha1, hb1, hc1, hd1, t1', m1', l1', v1', ht1, hm1, hl1, hv1, α1⟩
    rcases uβ1 with ⟨i2, a2, b2, c2, d2, ha2, hb2, hc2, hd2, m1'', bt1', l2', v2', hm1', hbt1, hl2, hv2, β1⟩
    rcases uα2 with ⟨i3, a3, b3, c3, d3, ha3, hb3, hc3, hd3, t2', m2', v1'', r1', ht2, hm2, hv1', hr1, α2⟩
    rcases uβ2 with ⟨i4, a4, b4, c4, d4, ha4, hb4, hc4, hd4, m2'', bt2', v2'', r2', hm2', hbt2, hv2', hr2, β2⟩
    dsimp only at hi1 hi2 hi3 hi4 ev1c ev1d ev1m ev2c ev2d ev2m eh1b eh1d eh1m eh2b eh2d eh2m
    cases hi1; cases hi2; cases hi3; cases hi4
    cases eq_of_heq ev1c; cases eq_of_heq ev1d; cases eq_of_heq ev1m
    cases eq_of_heq ev2c; cases eq_of_heq ev2d; cases eq_of_heq ev2m
    cases eq_of_heq eh1b; cases eq_of_heq eh1d; cases eq_of_heq eh1m
    cases eq_of_heq eh2d; cases eq_of_heq eh2m
    rw [dirVcomp2_same_stage, dirVcomp2_same_stage, dirHcomp2_same_stage,
        dirHcomp2_same_stage, dirHcomp2_same_stage, dirVcomp2_same_stage]
    exact eq_of_heq (mkCell_heq_at_same F rfl rfl rfl rfl k _ _ rfl rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (heq_of_eq ((F.obj k).interchange β2 α2 β1 α1)))
  exact haux (liftCellRaw F sα₁ pα1) (liftCellRaw F sβ₁ pβ1) (liftCellRaw F sα₂ pα2) (liftCellRaw F sβ₂ pβ2)
    rfl rfl rfl rfl
    (heq_of_eq eqV1c) (heq_of_eq eqV1d) eqV1m (heq_of_eq eqV2c) (heq_of_eq eqV2d) eqV2m
    (heq_of_eq eqH1b) (heq_of_eq eqH1d) eqH1m (heq_of_eq eqH2b) (heq_of_eq eqH2d) eqH2m

-- Assemble the directed colimit double category
noncomputable def dirColimDoubleCat : DoubleCat where
  Obj := DirObj F
  HMap := DirHMap F
  hid := dirHid F
  hcomp := dirHcomp F
  hid_hcomp := dirHid_hcomp F
  hcomp_hid := dirHcomp_hid F
  hcomp_assoc := dirHcomp_assoc F
  VMap := DirVMap F
  vid := dirVid F
  vcomp := dirVcomp F
  vid_vcomp := dirVid_vcomp F
  vcomp_vid := dirVcomp_vid F
  vcomp_assoc := dirVcomp_assoc F
  Cell := DirCell F
  idv := dirIdv F
  vcomp2 := dirVcomp2 F
  idv_vcomp2 := dirIdv_vcomp2 F
  vcomp2_idv := dirVcomp2_idv F
  vcomp2_assoc := dirVcomp2_assoc F
  idh := dirIdh F
  hcomp2 := dirHcomp2 F
  idh_hcomp2 := dirIdh_hcomp2 F
  hcomp2_idh := dirHcomp2_idh F
  hcomp2_assoc := dirHcomp2_assoc F
  idv_hid := dirIdv_hid F
  idv_hcomp := dirIdv_hcomp F
  idh_vcomp := dirIdh_vcomp F
  interchange := dirInterchange F

-- Canonical cocone legs
noncomputable def dirColimLeg (i : Q.Elem) : DoubleFunctor (F.obj i) (dirColimDoubleCat F) where
  onObj x := mkObj F i x
  onHMap f := mkHMap F ⟨i, _, _, rfl, rfl, f⟩
  onHid x := (dirHid_mkObj F i x).symm
  onHcomp g f := (dirHcomp_same F rfl rfl rfl g f).symm
  onVMap u := mkVMap F ⟨i, _, _, rfl, rfl, u⟩
  onVid x := (dirVid_mkObj F i x).symm
  onVcomp v u := (dirVcomp_same F rfl rfl rfl v u).symm
  onCell α := mkCell F ⟨i, _, _, _, _, rfl, rfl, rfl, rfl, _, _, _, _, rfl, rfl, rfl, rfl, α⟩
  onIdv f := by
    change HEq (mkCell F _) (dirIdv F (mkHMap F ⟨i, _, _, rfl, rfl, f⟩))
    rw [dirIdv_mkHMap]
    exact mkCell_heq_at_same F rfl rfl (dirVid_mkObj F i _).symm (dirVid_mkObj F i _).symm i _ _ rfl rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  onVcomp2 β α := by
    change HEq (mkCell F _) (dirVcomp2 F _ _)
    rw [dirVcomp2_same_stage]
    exact mkCell_heq_at_same F rfl rfl (dirVcomp_same F rfl rfl rfl _ _).symm (dirVcomp_same F rfl rfl rfl _ _).symm
      i _ _ rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  onIdh u := by
    change HEq (mkCell F _) (dirIdh F (mkVMap F ⟨i, _, _, rfl, rfl, u⟩))
    rw [dirIdh_mkVMap]
    exact mkCell_heq_at_same F (dirHid_mkObj F i _).symm (dirHid_mkObj F i _).symm rfl rfl i _ _ rfl rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  onHcomp2 β α := by
    change HEq (mkCell F _) (dirHcomp2 F _ _)
    rw [dirHcomp2_same_stage]
    exact mkCell_heq_at_same F (dirHcomp_same F rfl rfl rfl _ _).symm (dirHcomp_same F rfl rfl rfl _ _).symm
      rfl rfl i _ _ rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

noncomputable def dirColimCocone : DoubleCocone F (dirColimDoubleCat F) where
  leg := dirColimLeg F
  comm {i j} h := by
    rcases h with ⟨hij⟩
    apply DoubleFunctor.ext_pointwise
    · intro x; exact mkObj_tr F hij x
    · intro x y f
      change HEq (mkHMap F ⟨j, (tr F hij).onObj x, (tr F hij).onObj y, rfl, rfl, (tr F hij).onHMap f⟩)
        (mkHMap F ⟨i, x, y, rfl, rfl, f⟩)
      have haux : ∀ {A₁ B₁ A₂ B₂ : DirObj F} (eA : A₁ = A₂) (eB : B₁ = B₂)
          (hx0 : mkObj F j ((tr F hij).onObj x) = A₁) (hy0 : mkObj F j ((tr F hij).onObj y) = B₁)
          (hx1 : mkObj F i x = A₂) (hy1 : mkObj F i y = B₂),
          HEq (mkHMap F ⟨j, (tr F hij).onObj x, (tr F hij).onObj y, hx0, hy0, (tr F hij).onHMap f⟩)
              (mkHMap F ⟨i, x, y, hx1, hy1, f⟩) := by
        intro A₁ B₁ A₂ B₂ eA eB hx0 hy0 hx1 hy1; cases eA; cases eB; cases hx1; cases hy1
        exact heq_of_eq (mkHMap_tr F ⟨i, x, y, rfl, rfl, f⟩ hij)
      exact haux (mkObj_tr F hij x) (mkObj_tr F hij y) rfl rfl rfl rfl
    · intro x y u
      change HEq (mkVMap F ⟨j, (tr F hij).onObj x, (tr F hij).onObj y, rfl, rfl, (tr F hij).onVMap u⟩)
        (mkVMap F ⟨i, x, y, rfl, rfl, u⟩)
      have haux : ∀ {A₁ B₁ A₂ B₂ : DirObj F} (eA : A₁ = A₂) (eB : B₁ = B₂)
          (hx0 : mkObj F j ((tr F hij).onObj x) = A₁) (hy0 : mkObj F j ((tr F hij).onObj y) = B₁)
          (hx1 : mkObj F i x = A₂) (hy1 : mkObj F i y = B₂),
          HEq (mkVMap F ⟨j, (tr F hij).onObj x, (tr F hij).onObj y, hx0, hy0, (tr F hij).onVMap u⟩)
              (mkVMap F ⟨i, x, y, hx1, hy1, u⟩) := by
        intro A₁ B₁ A₂ B₂ eA eB hx0 hy0 hx1 hy1; cases eA; cases eB; cases hx1; cases hy1
        exact heq_of_eq (mkVMap_tr F ⟨i, x, y, rfl, rfl, u⟩ hij)
      exact haux (mkObj_tr F hij x) (mkObj_tr F hij y) rfl rfl rfl rfl
    · intro a b c d t bt l r α
      change HEq (mkCell F ⟨j, (tr F hij).onObj a, (tr F hij).onObj b, (tr F hij).onObj c, (tr F hij).onObj d,
            rfl, rfl, rfl, rfl, (tr F hij).onHMap t, (tr F hij).onHMap bt, (tr F hij).onVMap l, (tr F hij).onVMap r,
            rfl, rfl, rfl, rfl, (tr F hij).onCell α⟩)
        (mkCell F ⟨i, a, b, c, d, rfl, rfl, rfl, rfl, t, bt, l, r, rfl, rfl, rfl, rfl, α⟩)
      have haux : ∀ {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : DirObj F}
          (eA : A₁ = A₂) (eB : B₁ = B₂) (eC : C₁ = C₂) (eD : D₁ = D₂)
          (ha0 : mkObj F j ((tr F hij).onObj a) = A₁) (hb0 : mkObj F j ((tr F hij).onObj b) = B₁)
          (hc0 : mkObj F j ((tr F hij).onObj c) = C₁) (hd0 : mkObj F j ((tr F hij).onObj d) = D₁)
          (ha1 : mkObj F i a = A₂) (hb1 : mkObj F i b = B₂) (hc1 : mkObj F i c = C₂) (hd1 : mkObj F i d = D₂),
          HEq (mkCell F ⟨j, (tr F hij).onObj a, (tr F hij).onObj b, (tr F hij).onObj c, (tr F hij).onObj d,
                ha0, hb0, hc0, hd0, (tr F hij).onHMap t, (tr F hij).onHMap bt, (tr F hij).onVMap l, (tr F hij).onVMap r,
                rfl, rfl, rfl, rfl, (tr F hij).onCell α⟩)
              (mkCell F ⟨i, a, b, c, d, ha1, hb1, hc1, hd1, t, bt, l, r, rfl, rfl, rfl, rfl, α⟩) := by
        intro A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ eA eB eC eD ha0 hb0 hc0 hd0 ha1 hb1 hc1 hd1
        cases eA; cases eB; cases eC; cases eD; cases ha1; cases hb1; cases hc1; cases hd1
        exact mkCell_heq F (mkHMap_tr F ⟨i, a, b, rfl, rfl, t⟩ hij)
          (mkHMap_tr F ⟨i, c, d, rfl, rfl, bt⟩ hij)
          (mkVMap_tr F ⟨i, a, c, rfl, rfl, l⟩ hij)
          (mkVMap_tr F ⟨i, b, d, rfl, rfl, r⟩ hij) _ _
          ⟨j, Q.refl j, hij, tr_refl_obj F j _, tr_refl_obj F j _, tr_refl_obj F j _, tr_refl_obj F j _,
            tr_refl_hmap F j _, tr_refl_hmap F j _, tr_refl_vmap F j _, tr_refl_vmap F j _,
            tr_refl_cell F j ((tr F hij).onCell α)⟩
      exact haux (mkObj_tr F hij a) (mkObj_tr F hij b) (mkObj_tr F hij c) (mkObj_tr F hij d)
        rfl rfl rfl rfl rfl rfl rfl rfl

-- Universal property in DoubleCat
theorem dirColim_isDoubleColimit :
    IsDoubleColimit F (dirColimDoubleCat F) (dirColimCocone F) := by
  intro E cE
  have commObj : ∀ {i j : Q.Elem} (h : Q.le i j) (x : (F.obj i).Obj),
      (cE.leg j).onObj ((tr F h).onObj x) = (cE.leg i).onObj x := fun h x =>
    congrFun (congrArg DoubleFunctor.onObj (cE.comm ⟨h⟩)) x
  have commHMap : ∀ {i j : Q.Elem} (h : Q.le i j) {x y : (F.obj i).Obj} (f : (F.obj i).HMap x y),
      HEq ((cE.leg j).onHMap ((tr F h).onHMap f)) ((cE.leg i).onHMap f) := fun {_ _} h {_ _} f =>
    DoubleFunctor.onHMap_heq_of_eq (cE.comm ⟨h⟩) f
  have commVMap : ∀ {i j : Q.Elem} (h : Q.le i j) {x y : (F.obj i).Obj} (u : (F.obj i).VMap x y),
      HEq ((cE.leg j).onVMap ((tr F h).onVMap u)) ((cE.leg i).onVMap u) := fun {_ _} h {_ _} u =>
    DoubleFunctor.onVMap_heq_of_eq (cE.comm ⟨h⟩) u
  have commCell : ∀ {i j : Q.Elem} (h : Q.le i j) {a b c d : (F.obj i).Obj}
      {t : (F.obj i).HMap a b} {bt : (F.obj i).HMap c d}
      {l : (F.obj i).VMap a c} {r : (F.obj i).VMap b d}
      (α : (F.obj i).Cell t bt l r),
      HEq ((cE.leg j).onCell ((tr F h).onCell α)) ((cE.leg i).onCell α) := fun {_ _} h {_ _ _ _ _ _ _ _} α =>
    DoubleFunctor.onCell_heq_of_eq (cE.comm ⟨h⟩) α
  let fObj : DirObj F → E.Obj :=
    Quotient.lift (fun p : ObjRaw F => (cE.leg p.1).onObj p.2) (by
      intro p q h
      rcases h with ⟨k, hp, hq, heq⟩
      exact (commObj hp p.2).symm.trans ((congrArg (cE.leg k).onObj heq).trans (commObj hq q.2)))
  let fHMap : ∀ {A B : DirObj F}, DirHMap F A B → E.HMap (fObj A) (fObj B) := fun {A B} =>
    Quotient.lift (fun r : HMapRaw F A B =>
      castHMap (congrArg fObj r.hx) (congrArg fObj r.hy) ((cE.leg r.i).onHMap r.f)) (by
      intro r₁ r₂ h
      rcases h with ⟨k, h1, h2, hx, hy, hf⟩
      apply eq_of_heq
      exact (castHMap_heq _ _ _).trans
        ((commHMap h1 r₁.f).symm.trans
          ((df_onHMap_heq (cE.leg k) hx hy hf).trans
            ((commHMap h2 r₂.f).trans (castHMap_heq _ _ _).symm))))
  let fVMap : ∀ {A B : DirObj F}, DirVMap F A B → E.VMap (fObj A) (fObj B) := fun {A B} =>
    Quotient.lift (fun r : VMapRaw F A B =>
      castVMap (congrArg fObj r.hx) (congrArg fObj r.hy) ((cE.leg r.i).onVMap r.u)) (by
      intro r₁ r₂ h
      rcases h with ⟨k, h1, h2, hx, hy, hu⟩
      apply eq_of_heq
      exact (castVMap_heq _ _ _).trans
        ((commVMap h1 r₁.u).symm.trans
          ((df_onVMap_heq (cE.leg k) hx hy hu).trans
            ((commVMap h2 r₂.u).trans (castVMap_heq _ _ _).symm))))
  have fHMap_mk : ∀ {A B : DirObj F} (r : HMapRaw F A B),
      HEq (fHMap (mkHMap F r)) ((cE.leg r.i).onHMap r.f) := fun r =>
    castHMap_heq (congrArg fObj r.hx) (congrArg fObj r.hy) ((cE.leg r.i).onHMap r.f)
  have fVMap_mk : ∀ {A B : DirObj F} (r : VMapRaw F A B),
      HEq (fVMap (mkVMap F r)) ((cE.leg r.i).onVMap r.u) := fun r =>
    castVMap_heq (congrArg fObj r.hx) (congrArg fObj r.hy) ((cE.leg r.i).onVMap r.u)
  let fCell : ∀ {A B C D : DirObj F} {t : DirHMap F A B} {bt : DirHMap F C D}
      {l : DirVMap F A C} {r : DirVMap F B D},
      DirCell F t bt l r → E.Cell (fHMap t) (fHMap bt) (fVMap l) (fVMap r) := fun {A B C D t bt l r} =>
    Quotient.lift (fun s : CellRaw F t bt l r =>
      castCellFull (congrArg fObj s.ha) (congrArg fObj s.hb) (congrArg fObj s.hc) (congrArg fObj s.hd)
        ((fHMap_mk ⟨s.i, s.a, s.b, s.ha, s.hb, s.t'⟩).symm.trans (heq_of_eq (congrArg fHMap s.ht)))
        ((fHMap_mk ⟨s.i, s.c, s.d, s.hc, s.hd, s.bt'⟩).symm.trans (heq_of_eq (congrArg fHMap s.hbt)))
        ((fVMap_mk ⟨s.i, s.a, s.c, s.ha, s.hc, s.l'⟩).symm.trans (heq_of_eq (congrArg fVMap s.hl)))
        ((fVMap_mk ⟨s.i, s.b, s.d, s.hb, s.hd, s.r'⟩).symm.trans (heq_of_eq (congrArg fVMap s.hr)))
        ((cE.leg s.i).onCell s.α)) (by
      intro s₁ s₂ h
      rcases h with ⟨k, h1, h2, ha, hb, hc, hd, ht, hbt, hl, hr, hα⟩
      apply eq_of_heq
      exact (castCellFull_heq _ _ _ _ _ _ _ _ _).trans
        ((commCell h1 s₁.α).symm.trans
          ((df_onCell_heq (cE.leg k) ha hb hc hd ht hbt hl hr hα).trans
            ((commCell h2 s₂.α).trans (castCellFull_heq _ _ _ _ _ _ _ _ _).symm))))
  let Φ : DoubleFunctor (dirColimDoubleCat F) E := {
    onObj := fObj
    onHMap := fHMap
    onHid := fun A => by
      refine Quotient.inductionOn A (fun p => ?_)
      rcases p with ⟨i, x⟩
      change fHMap (dirHid F (mkObj F i x)) = E.hid (fObj (mkObj F i x))
      rw [dirHid_mkObj]
      exact (cE.leg i).onHid x
    onHcomp := fun {A B C} g f => by
      refine Quotient.inductionOn₂ g f (fun r₂ r₁ => ?_)
      have hex : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ := Quotient.exact (r₁.hy.trans r₂.hx.symm)
      rcases hex with ⟨k, h1, h2, hy⟩
      change fHMap (dirHcomp F (mkHMap F r₂) (mkHMap F r₁)) = E.hcomp (fHMap (mkHMap F r₂)) (fHMap (mkHMap F r₁))
      rw [← mkHMap_tr F r₁ h1, ← mkHMap_tr F r₂ h2]
      have haux : ∀ {x1 y1 x2 y2 : (F.obj k).Obj}
          (hx1 : mkObj F k x1 = A) (hy1 : mkObj F k y1 = B)
          (hx2 : mkObj F k x2 = B) (hy2 : mkObj F k y2 = C)
          (f1 : (F.obj k).HMap x1 y1) (f2 : (F.obj k).HMap x2 y2), y1 = x2 →
          fHMap (dirHcomp F (mkHMap F ⟨k, x2, y2, hx2, hy2, f2⟩) (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩)) =
          E.hcomp (fHMap (mkHMap F ⟨k, x2, y2, hx2, hy2, f2⟩)) (fHMap (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩)) := by
        intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 f1 f2 heq
        cases heq; cases hx1; cases hy1; cases hy2
        rw [dirHcomp_same F rfl rfl rfl f2 f1]; exact (cE.leg k).onHcomp f2 f1
      exact haux _ _ _ _ _ _ hy
    onVMap := fVMap
    onVid := fun A => by
      refine Quotient.inductionOn A (fun p => ?_)
      rcases p with ⟨i, x⟩
      change fVMap (dirVid F (mkObj F i x)) = E.vid (fObj (mkObj F i x))
      rw [dirVid_mkObj]
      exact (cE.leg i).onVid x
    onVcomp := fun {A B C} v u => by
      refine Quotient.inductionOn₂ v u (fun r₂ r₁ => ?_)
      have hex : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ := Quotient.exact (r₁.hy.trans r₂.hx.symm)
      rcases hex with ⟨k, h1, h2, hy⟩
      change fVMap (dirVcomp F (mkVMap F r₂) (mkVMap F r₁)) = E.vcomp (fVMap (mkVMap F r₂)) (fVMap (mkVMap F r₁))
      rw [← mkVMap_tr F r₁ h1, ← mkVMap_tr F r₂ h2]
      have haux : ∀ {x1 y1 x2 y2 : (F.obj k).Obj}
          (hx1 : mkObj F k x1 = A) (hy1 : mkObj F k y1 = B)
          (hx2 : mkObj F k x2 = B) (hy2 : mkObj F k y2 = C)
          (v1 : (F.obj k).VMap x1 y1) (v2 : (F.obj k).VMap x2 y2), y1 = x2 →
          fVMap (dirVcomp F (mkVMap F ⟨k, x2, y2, hx2, hy2, v2⟩) (mkVMap F ⟨k, x1, y1, hx1, hy1, v1⟩)) =
          E.vcomp (fVMap (mkVMap F ⟨k, x2, y2, hx2, hy2, v2⟩)) (fVMap (mkVMap F ⟨k, x1, y1, hx1, hy1, v1⟩)) := by
        intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 v1 v2 heq
        cases heq; cases hx1; cases hy1; cases hy2
        rw [dirVcomp_same F rfl rfl rfl v2 v1]; exact (cE.leg k).onVcomp v2 v1
      exact haux _ _ _ _ _ _ hy
    onCell := fCell
    onIdv := fun {A B} f => by
      refine Quotient.inductionOn f (fun r => ?_)
      rcases r with ⟨i, x, y, hx, hy, f'⟩
      cases hx; cases hy
      change HEq (fCell (dirIdv F (mkHMap F ⟨i, x, y, rfl, rfl, f'⟩))) (E.idv _)
      rw [dirIdv_mkHMap]
      exact (castCellFull_heq _ _ _ _ _ _ _ _ _).trans ((cE.leg i).onIdv f')
    onVcomp2 := fun {A B C D E0 G} {t m bt l₁ r₁ l₂ r₂} β α => by
      refine Quotient.inductionOn₂ β α (fun s₂ s₁ => ?_)
      have hex : HMapRel F ⟨s₁.i, s₁.c, s₁.d, s₁.hc, s₁.hd, s₁.bt'⟩ ⟨s₂.i, s₂.a, s₂.b, s₂.ha, s₂.hb, s₂.t'⟩ :=
        Quotient.exact (s₁.hbt.trans s₂.ht.symm)
      rcases hex with ⟨k, h1, h2, hc, hd, hm⟩
      change HEq (fCell (dirVcomp2 F (mkCell F s₂) (mkCell F s₁))) (E.vcomp2 (fCell (mkCell F s₂)) (fCell (mkCell F s₁)))
      rw [← mkCell_lift F s₁ h1, ← mkCell_lift F s₂ h2]
      have haux : ∀ (u₁ : CellRaw F t m l₁ r₁) (u₂ : CellRaw F m bt l₂ r₂)
          (hi1 : u₁.i = k) (hi2 : u₂.i = k),
          HEq u₁.c u₂.a → HEq u₁.d u₂.b → HEq u₁.bt' u₂.t' →
          HEq (fCell (dirVcomp2 F (mkCell F u₂) (mkCell F u₁))) (E.vcomp2 (fCell (mkCell F u₂)) (fCell (mkCell F u₁))) := by
        intro u₁ u₂ hi1 hi2 ec ed em
        rcases u₁ with ⟨i1, a1, b1, c1, d1, ha1, hb1, hc1, hd1, t1', bt1', l1', r1', ht1, hbt1, hl1, hr1, α1⟩
        rcases u₂ with ⟨i2, a2, b2, c2, d2, ha2, hb2, hc2, hd2, t2', bt2', l2', r2', ht2, hbt2, hl2, hr2, α2⟩
        dsimp only at hi1 hi2 ec ed em
        cases hi1; cases hi2; cases eq_of_heq ec; cases eq_of_heq ed; cases eq_of_heq em
        cases ha1; cases hb1; cases hc1; cases hd1; cases hc2; cases hd2
        cases ht1; cases hbt1; cases hbt2; cases hl1; cases hr1; cases hl2; cases hr2
        rw [dirVcomp2_same_stage F rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl α2 α1]
        exact (castCellFull_heq _ _ _ _ _ _ _ _ _).trans ((cE.leg k).onVcomp2 α2 α1)
      exact haux (liftCellRaw F s₁ h1) (liftCellRaw F s₂ h2) rfl rfl (heq_of_eq hc) (heq_of_eq hd) hm
    onIdh := fun {A C} u => by
      refine Quotient.inductionOn u (fun r => ?_)
      rcases r with ⟨i, x, y, hx, hy, u'⟩
      cases hx; cases hy
      change HEq (fCell (dirIdh F (mkVMap F ⟨i, x, y, rfl, rfl, u'⟩))) (E.idh _)
      rw [dirIdh_mkVMap]
      exact (castCellFull_heq _ _ _ _ _ _ _ _ _).trans ((cE.leg i).onIdh u')
    onHcomp2 := fun {A B C D E0 G} {t₁ t₂ b₁ b₂ l m r} β α => by
      refine Quotient.inductionOn₂ β α (fun s₂ s₁ => ?_)
      have hex : VMapRel F ⟨s₁.i, s₁.b, s₁.d, s₁.hb, s₁.hd, s₁.r'⟩ ⟨s₂.i, s₂.a, s₂.c, s₂.ha, s₂.hc, s₂.l'⟩ :=
        Quotient.exact (s₁.hr.trans s₂.hl.symm)
      rcases hex with ⟨k, h1, h2, hb, hd, hm⟩
      change HEq (fCell (dirHcomp2 F (mkCell F s₂) (mkCell F s₁))) (E.hcomp2 (fCell (mkCell F s₂)) (fCell (mkCell F s₁)))
      rw [← mkCell_lift F s₁ h1, ← mkCell_lift F s₂ h2]
      have haux : ∀ (u₁ : CellRaw F t₁ b₁ l m) (u₂ : CellRaw F t₂ b₂ m r)
          (hi1 : u₁.i = k) (hi2 : u₂.i = k),
          HEq u₁.b u₂.a → HEq u₁.d u₂.c → HEq u₁.r' u₂.l' →
          HEq (fCell (dirHcomp2 F (mkCell F u₂) (mkCell F u₁))) (E.hcomp2 (fCell (mkCell F u₂)) (fCell (mkCell F u₁))) := by
        intro u₁ u₂ hi1 hi2 eb ed em
        rcases u₁ with ⟨i1, a1, b1, c1, d1, ha1, hb1, hc1, hd1, t1', bt1', l1', r1', ht1, hbt1, hl1, hr1, α1⟩
        rcases u₂ with ⟨i2, a2, b2, c2, d2, ha2, hb2, hc2, hd2, t2', bt2', l2', r2', ht2, hbt2, hl2, hr2, α2⟩
        dsimp only at hi1 hi2 eb ed em
        cases hi1; cases hi2; cases eq_of_heq eb; cases eq_of_heq ed; cases eq_of_heq em
        cases ha1; cases hb1; cases hc1; cases hd1; cases hb2; cases hd2
        cases ht1; cases ht2; cases hbt1; cases hbt2; cases hl1; cases hr1; cases hr2
        rw [dirHcomp2_same_stage F rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl α2 α1]
        exact (castCellFull_heq _ _ _ _ _ _ _ _ _).trans ((cE.leg k).onHcomp2 α2 α1)
      exact haux (liftCellRaw F s₁ h1) (liftCellRaw F s₂ h2) rfl rfl (heq_of_eq hb) (heq_of_eq hd) hm
  }
  refine ⟨Φ, ?_, ?_⟩
  · intro i
    apply DoubleFunctor.ext_pointwise
    · intro x; rfl
    · intro x y f; exact HEq.rfl
    · intro x y u; exact HEq.rfl
    · intro a b c d t bt l r α; exact HEq.rfl
  · intro Ψ hΨ
    apply DoubleFunctor.ext_pointwise
    · intro A
      refine Quotient.inductionOn A (fun p => ?_)
      exact congrFun (congrArg DoubleFunctor.onObj (hΨ p.1)) p.2
    · intro A B f
      refine Quotient.inductionOn f (fun r => ?_)
      rcases r with ⟨i, x, y, hx, hy, f'⟩
      cases hx; cases hy
      exact DoubleFunctor.onHMap_heq_of_eq (hΨ i) f'
    · intro A B u
      refine Quotient.inductionOn u (fun r => ?_)
      rcases r with ⟨i, x, y, hx, hy, u'⟩
      cases hx; cases hy
      exact DoubleFunctor.onVMap_heq_of_eq (hΨ i) u'
    · intro A B C D t bt l r α
      refine Quotient.inductionOn α (fun s => ?_)
      rcases s with ⟨i, a, b, c, d, ha, hb, hc, hd, t', bt', l', r', ht, hbt, hl, hr, α'⟩
      cases ha; cases hb; cases hc; cases hd; cases ht; cases hbt; cases hl; cases hr
      exact DoubleFunctor.onCell_heq_of_eq (hΨ i) α'

-- Helper to cast a 2-cell in TwoCat
def castCell2 {T : TwoCat} {a₁ a₂ b₁ b₂ : T.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ g₁ : T.Map a₁ b₁} {f₂ g₂ : T.Map a₂ b₂} (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (α : T.Cell2 f₁ g₁) : T.Cell2 f₂ g₂ := by
  cases ha; cases hb; cases eq_of_heq hf; cases eq_of_heq hg; exact α

theorem castCell2_heq {T : TwoCat} {a₁ a₂ b₁ b₂ : T.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ g₁ : T.Map a₁ b₁} {f₂ g₂ : T.Map a₂ b₂} (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (α : T.Cell2 f₁ g₁) : HEq (castCell2 ha hb hf hg α) α := by
  cases ha; cases hb; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl

def castMap {T : TwoCat} {a₁ a₂ b₁ b₂ : T.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : T.Map a₁ b₁) : T.Map a₂ b₂ := by
  cases ha; cases hb; exact f

theorem castMap_heq {T : TwoCat} {a₁ a₂ b₁ b₂ : T.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : T.Map a₁ b₁) : HEq (castMap ha hb f) f := by
  cases ha; cases hb; exact HEq.rfl

-- Key lemma: every 2-cell in u(dirColimDoubleCat F) lifts to a 2-cell in u(F.obj k) at some stage k!
theorem uDirCell_exists_stage {A B : DirObj F} {t bt : DirHMap F A B}
    (s : CellRaw F t bt (dirVid F A) (dirVid F B)) :
    ∃ (k : Q.Elem) (h : Q.le s.i k),
      (tr F h).onObj s.a = (tr F h).onObj s.c ∧
      (tr F h).onObj s.b = (tr F h).onObj s.d ∧
      HEq ((tr F h).onVMap s.l') ((F.obj k).vid ((tr F h).onObj s.a)) ∧
      HEq ((tr F h).onVMap s.r') ((F.obj k).vid ((tr F h).onObj s.b)) := by
  have hl_eq : mkVMap F ⟨s.i, s.a, s.c, s.ha, s.hc, s.l'⟩ =
      mkVMap F ⟨s.i, s.a, s.a, s.ha, s.ha, (F.obj s.i).vid s.a⟩ :=
    s.hl.trans (dirVid_mkObj_eq F s.ha).symm
  have hr_eq : mkVMap F ⟨s.i, s.b, s.d, s.hb, s.hd, s.r'⟩ =
      mkVMap F ⟨s.i, s.b, s.b, s.hb, s.hb, (F.obj s.i).vid s.b⟩ :=
    s.hr.trans (dirVid_mkObj_eq F s.hb).symm
  have eL : VMapRel F ⟨s.i, s.a, s.c, s.ha, s.hc, s.l'⟩ ⟨s.i, s.a, s.a, s.ha, s.ha, (F.obj s.i).vid s.a⟩ :=
    Quotient.exact hl_eq
  have eR : VMapRel F ⟨s.i, s.b, s.d, s.hb, s.hd, s.r'⟩ ⟨s.i, s.b, s.b, s.hb, s.hb, (F.obj s.i).vid s.b⟩ :=
    Quotient.exact hr_eq
  rcases eL with ⟨k1, h1a, h1b, _, hc1, hl1⟩
  rcases eR with ⟨k2, h2a, h2b, _, hd2, hr2⟩
  rcases Q.directed k1 k2 with ⟨k, hk1, hk2⟩
  let h : Q.le s.i k := Q.trans h1a hk1
  refine ⟨k, h, ?_, ?_, ?_, ?_⟩
  · calc
      (tr F h).onObj s.a = (tr F hk1).onObj ((tr F h1b).onObj s.a) := tr_trans_obj F h1b hk1 s.a
      _ = (tr F hk1).onObj ((tr F h1a).onObj s.c) := by rw [← hc1]
      _ = (tr F h).onObj s.c := (tr_trans_obj F h1a hk1 s.c).symm
  · calc
      (tr F h).onObj s.b = (tr F hk2).onObj ((tr F h2b).onObj s.b) := tr_trans_obj F h2b hk2 s.b
      _ = (tr F hk2).onObj ((tr F h2a).onObj s.d) := by rw [← hd2]
      _ = (tr F h).onObj s.d := (tr_trans_obj F h2a hk2 s.d).symm
  · have c1 := tr_trans_vmap F h1a hk1 s.l'
    have c2 := df_onVMap_heq (tr F hk1) (congrFun (congrArg DoubleFunctor.onObj (rfl : tr F h1a = tr F h1b)) s.a) hc1 hl1
    have c3 := (tr_trans_vmap F h1b hk1 ((F.obj s.i).vid s.a)).symm
    have c4 : (tr F (Q.trans h1b hk1)).onVMap ((F.obj s.i).vid s.a) = (F.obj k).vid ((tr F h).onObj s.a) :=
      (tr F h).onVid s.a
    exact c1.trans (c2.trans (c3.trans (heq_of_eq c4)))
  · have c1 := tr_trans_vmap F h2a hk2 s.r'
    have c2 := df_onVMap_heq (tr F hk2) (congrFun (congrArg DoubleFunctor.onObj (rfl : tr F h2a = tr F h2b)) s.b) hd2 hr2
    have c3 := (tr_trans_vmap F h2b hk2 ((F.obj s.i).vid s.b)).symm
    have c4 : (tr F (Q.trans h2b hk2)).onVMap ((F.obj s.i).vid s.b) = (F.obj k).vid ((tr F h).onObj s.b) :=
      (tr F h).onVid s.b
    exact c1.trans (c2.trans (c3.trans (heq_of_eq c4)))

theorem uFunctor_onCell2_heq {D E : DoubleCat} (G : DoubleFunctor D E)
    {a b : D.Obj} {f g : D.HMap a b} (α : (u D).Cell2 f g) :
    HEq ((uFunctor G).onCell2 α) (G.onCell α) :=
  castCell_heq rfl rfl (G.onVid a) (G.onVid b) (G.onCell α)

-- Universal property of u(dirColimDoubleCat F) in TwoCat!


private theorem vid_heq_of_eq {D : DoubleCat} {x y : D.Obj} (h : x = y) :
    HEq (D.vid x) (D.vid y) := by cases h; exact HEq.rfl

private theorem uCommObj {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {i j : Q.Elem} (h : Q.le i j) (x : (F.obj i).Obj) :
    (cT.leg j).onObj ((tr F h).onObj x) = (cT.leg i).onObj x :=
  congrFun (congrArg TwoFunctor.onObj (cT.comm ⟨h⟩)) x

private theorem uCommMap {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {i j : Q.Elem} (h : Q.le i j) {x y : (F.obj i).Obj} (f : (F.obj i).HMap x y) :
    HEq ((cT.leg j).onMap ((tr F h).onHMap f)) ((cT.leg i).onMap f) :=
  TwoFunctor.onMap_heq_of_eq (cT.comm ⟨h⟩) f

private theorem uCommCell2 {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {i j : Q.Elem} (h : Q.le i j) {x y : (F.obj i).Obj}
    {f g : (F.obj i).HMap x y} (α : (u (F.obj i)).Cell2 f g) :
    HEq ((cT.leg j).onCell2 ((uFunctor (tr F h)).onCell2 α)) ((cT.leg i).onCell2 α) :=
  TwoFunctor.onCell2_heq_of_eq (cT.comm ⟨h⟩) α

private def uFObj {T : TwoCat} (cT : TwoCocone (uDiag F) T) : DirObj F → T.Obj :=
  Quotient.lift (fun p : ObjRaw F => (cT.leg p.1).onObj p.2) (by
    intro p q h
    rcases h with ⟨k, hp, hq, heq⟩
    exact (uCommObj F cT hp p.2).symm.trans ((congrArg (cT.leg k).onObj heq).trans (uCommObj F cT hq q.2)))

private def uFMap {T : TwoCat} (cT : TwoCocone (uDiag F) T) :
    ∀ {A B : DirObj F}, DirHMap F A B → T.Map (uFObj F cT A) (uFObj F cT B) := fun {A B} =>
  Quotient.lift (fun r : HMapRaw F A B =>
    castMap (congrArg (uFObj F cT) r.hx) (congrArg (uFObj F cT) r.hy) ((cT.leg r.i).onMap r.f)) (by
    intro r₁ r₂ h
    rcases h with ⟨k, h1, h2, hx, hy, hf⟩
    apply eq_of_heq
    exact (castMap_heq _ _ _).trans
      ((uCommMap F cT h1 r₁.f).symm.trans
        ((tf_onMap_heq (cT.leg k) hx hy hf).trans
          ((uCommMap F cT h2 r₂.f).trans (castMap_heq _ _ _).symm))))

private theorem uFMap_mk {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {A B : DirObj F} (r : HMapRaw F A B) :
    HEq (uFMap F cT (mkHMap F r)) ((cT.leg r.i).onMap r.f) :=
  castMap_heq (congrArg (uFObj F cT) r.hx) (congrArg (uFObj F cT) r.hy) ((cT.leg r.i).onMap r.f)

private def uEvalCellAt {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {A B : DirObj F} {t bt : DirHMap F A B}
    (s : CellRaw F t bt (dirVid F A) (dirVid F B))
    {k : Q.Elem} (h : Q.le s.i k)
    (hac : (tr F h).onObj s.a = (tr F h).onObj s.c)
    (hbd : (tr F h).onObj s.b = (tr F h).onObj s.d)
    (hl : HEq ((tr F h).onVMap s.l') ((F.obj k).vid ((tr F h).onObj s.a)))
    (hr : HEq ((tr F h).onVMap s.r') ((F.obj k).vid ((tr F h).onObj s.b))) :
    T.Cell2 (uFMap F cT t) (uFMap F cT bt) :=
  let bt_k : (F.obj k).HMap ((tr F h).onObj s.a) ((tr F h).onObj s.b) :=
    castHMap hac.symm hbd.symm ((tr F h).onHMap s.bt')
  let α_k : (u (F.obj k)).Cell2 ((tr F h).onHMap s.t') bt_k :=
    castCellFull rfl rfl hac.symm hbd.symm HEq.rfl
      (castHMap_heq hac.symm hbd.symm ((tr F h).onHMap s.bt')).symm hl hr ((tr F h).onCell s.α)
  castCell2
    (congrArg (uFObj F cT) ((mkObj_tr F h s.a).trans s.ha))
    (congrArg (uFObj F cT) ((mkObj_tr F h s.b).trans s.hb))
    ((uFMap_mk F cT ⟨k, (tr F h).onObj s.a, (tr F h).onObj s.b,
        (mkObj_tr F h s.a).trans s.ha, (mkObj_tr F h s.b).trans s.hb,
        (tr F h).onHMap s.t'⟩).symm.trans
      (heq_of_eq (congrArg (uFMap F cT) ((mkHMap_tr F ⟨s.i, s.a, s.b, s.ha, s.hb, s.t'⟩ h).trans s.ht))))
    ((tf_onMap_heq (cT.leg k) hac hbd (castHMap_heq hac.symm hbd.symm _)).trans
      ((uFMap_mk F cT ⟨k, (tr F h).onObj s.c, (tr F h).onObj s.d,
          (mkObj_tr F h s.c).trans s.hc, (mkObj_tr F h s.d).trans s.hd,
          (tr F h).onHMap s.bt'⟩).symm.trans
        (heq_of_eq (congrArg (uFMap F cT) ((mkHMap_tr F ⟨s.i, s.c, s.d, s.hc, s.hd, s.bt'⟩ h).trans s.hbt)))))
    ((cT.leg k).onCell2 α_k)

private theorem uEvalCellAt_indep {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {A B : DirObj F} {t bt : DirHMap F A B}
    {s₁ s₂ : CellRaw F t bt (dirVid F A) (dirVid F B)}
    (hs : CellRel F s₁ s₂)
    {k1 : Q.Elem} (h1 : Q.le s₁.i k1)
    (hac1 : (tr F h1).onObj s₁.a = (tr F h1).onObj s₁.c)
    (hbd1 : (tr F h1).onObj s₁.b = (tr F h1).onObj s₁.d)
    (hl1 : HEq ((tr F h1).onVMap s₁.l') ((F.obj k1).vid ((tr F h1).onObj s₁.a)))
    (hr1 : HEq ((tr F h1).onVMap s₁.r') ((F.obj k1).vid ((tr F h1).onObj s₁.b)))
    {k2 : Q.Elem} (h2 : Q.le s₂.i k2)
    (hac2 : (tr F h2).onObj s₂.a = (tr F h2).onObj s₂.c)
    (hbd2 : (tr F h2).onObj s₂.b = (tr F h2).onObj s₂.d)
    (hl2 : HEq ((tr F h2).onVMap s₂.l') ((F.obj k2).vid ((tr F h2).onObj s₂.a)))
    (hr2 : HEq ((tr F h2).onVMap s₂.r') ((F.obj k2).vid ((tr F h2).onObj s₂.b))) :
    uEvalCellAt F cT s₁ h1 hac1 hbd1 hl1 hr1 = uEvalCellAt F cT s₂ h2 hac2 hbd2 hl2 hr2 := by
  rcases hs with ⟨k0, a1, a2, ha0, hb0, hc0, hd0, ht0, hbt0, hl0, hr0, hα0⟩
  rcases Q.directed k1 k2 with ⟨m12, hm1, hm2⟩
  rcases Q.directed m12 k0 with ⟨q, hmq, hk0q⟩
  let p1 : Q.le k1 q := Q.trans hm1 hmq
  let p2 : Q.le k2 q := Q.trans hm2 hmq
  have eqA : (tr F p1).onObj ((tr F h1).onObj s₁.a) = (tr F p2).onObj ((tr F h2).onObj s₂.a) :=
    (tr_obj_trans_eq F h1 p1 a1 hk0q s₁.a).trans ((congrArg (tr F hk0q).onObj ha0).trans (tr_obj_trans_eq F a2 hk0q h2 p2 s₂.a))
  have eqB : (tr F p1).onObj ((tr F h1).onObj s₁.b) = (tr F p2).onObj ((tr F h2).onObj s₂.b) :=
    (tr_obj_trans_eq F h1 p1 a1 hk0q s₁.b).trans ((congrArg (tr F hk0q).onObj hb0).trans (tr_obj_trans_eq F a2 hk0q h2 p2 s₂.b))
  have eqT : HEq ((tr F p1).onHMap ((tr F h1).onHMap s₁.t')) ((tr F p2).onHMap ((tr F h2).onHMap s₂.t')) :=
    (tr_hmap_trans_heq F h1 p1 a1 hk0q s₁.t').trans ((df_onHMap_heq (tr F hk0q) ha0 hb0 ht0).trans (tr_hmap_trans_heq F a2 hk0q h2 p2 s₂.t'))
  have eqBt : HEq ((tr F p1).onHMap (castHMap hac1.symm hbd1.symm ((tr F h1).onHMap s₁.bt')))
      ((tr F p2).onHMap (castHMap hac2.symm hbd2.symm ((tr F h2).onHMap s₂.bt'))) :=
    (df_onHMap_heq (tr F p1) hac1 hbd1 (castHMap_heq hac1.symm hbd1.symm _)).trans
      ((tr_hmap_trans_heq F h1 p1 a1 hk0q s₁.bt').trans
        ((df_onHMap_heq (tr F hk0q) hc0 hd0 hbt0).trans
          ((tr_hmap_trans_heq F a2 hk0q h2 p2 s₂.bt').trans
            (df_onHMap_heq (tr F p2) hac2 hbd2 (castHMap_heq hac2.symm hbd2.symm _)).symm)))
  have eqCell : HEq ((uFunctor (tr F p1)).onCell2
        (castCellFull rfl rfl hac1.symm hbd1.symm HEq.rfl
          (castHMap_heq hac1.symm hbd1.symm ((tr F h1).onHMap s₁.bt')).symm hl1 hr1 ((tr F h1).onCell s₁.α)))
      ((uFunctor (tr F p2)).onCell2
        (castCellFull rfl rfl hac2.symm hbd2.symm HEq.rfl
          (castHMap_heq hac2.symm hbd2.symm ((tr F h2).onHMap s₂.bt')).symm hl2 hr2 ((tr F h2).onCell s₂.α))) := by
    have u1 : HEq ((uFunctor (tr F p1)).onCell2
        (castCellFull rfl rfl hac1.symm hbd1.symm HEq.rfl
          (castHMap_heq hac1.symm hbd1.symm ((tr F h1).onHMap s₁.bt')).symm hl1 hr1 ((tr F h1).onCell s₁.α)))
        ((tr F p1).onCell ((tr F h1).onCell s₁.α)) :=
      (uFunctor_onCell2_heq (tr F p1) _).trans
        (df_onCell_heq (tr F p1) rfl rfl hac1 hbd1 HEq.rfl (castHMap_heq hac1.symm hbd1.symm _)
          hl1.symm hr1.symm (castCellFull_heq _ _ _ _ _ _ _ _ _))
    have u2 : HEq ((uFunctor (tr F p2)).onCell2
        (castCellFull rfl rfl hac2.symm hbd2.symm HEq.rfl
          (castHMap_heq hac2.symm hbd2.symm ((tr F h2).onHMap s₂.bt')).symm hl2 hr2 ((tr F h2).onCell s₂.α)))
        ((tr F p2).onCell ((tr F h2).onCell s₂.α)) :=
      (uFunctor_onCell2_heq (tr F p2) _).trans
        (df_onCell_heq (tr F p2) rfl rfl hac2 hbd2 HEq.rfl (castHMap_heq hac2.symm hbd2.symm _)
          hl2.symm hr2.symm (castCellFull_heq _ _ _ _ _ _ _ _ _))
    exact u1.trans ((tr_cell_trans_heq F h1 p1 a1 hk0q s₁.α).trans
      ((df_onCell_heq (tr F hk0q) ha0 hb0 hc0 hd0 ht0 hbt0 hl0 hr0 hα0).trans
        ((tr_cell_trans_heq F a2 hk0q h2 p2 s₂.α).trans u2.symm)))
  apply eq_of_heq
  exact (castCell2_heq _ _ _ _ _).trans
    ((uCommCell2 F cT p1 _).symm.trans
      ((tf_onCell2_heq (cT.leg q) eqA eqB eqT eqBt eqCell).trans
        ((uCommCell2 F cT p2 _).trans (castCell2_heq _ _ _ _ _).symm)))


private noncomputable def uFCell2 {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {A B : DirObj F} {t bt : DirHMap F A B} :
    (u (dirColimDoubleCat F)).Cell2 t bt → T.Cell2 (uFMap F cT t) (uFMap F cT bt) :=
  Quotient.lift (fun s : CellRaw F t bt (dirVid F A) (dirVid F B) =>
    let hex := uDirCell_exists_stage F s
    let hk := Classical.choose_spec hex
    let h := Classical.choose hk
    let hh := Classical.choose_spec hk
    uEvalCellAt F cT s h hh.1 hh.2.1 hh.2.2.1 hh.2.2.2) (by
    intro s₁ s₂ hs
    dsimp only
    let hh1 := Classical.choose_spec (Classical.choose_spec (uDirCell_exists_stage F s₁))
    let hh2 := Classical.choose_spec (Classical.choose_spec (uDirCell_exists_stage F s₂))
    exact uEvalCellAt_indep F cT hs _ hh1.1 hh1.2.1 hh1.2.2.1 hh1.2.2.2 _ hh2.1 hh2.2.1 hh2.2.2.1 hh2.2.2.2)

private theorem uFCell2_at {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {A B : DirObj F} {t bt : DirHMap F A B}
    (s : CellRaw F t bt (dirVid F A) (dirVid F B))
    {k : Q.Elem} (h : Q.le s.i k)
    (hac : (tr F h).onObj s.a = (tr F h).onObj s.c)
    (hbd : (tr F h).onObj s.b = (tr F h).onObj s.d)
    (hl : HEq ((tr F h).onVMap s.l') ((F.obj k).vid ((tr F h).onObj s.a)))
    (hr : HEq ((tr F h).onVMap s.r') ((F.obj k).vid ((tr F h).onObj s.b))) :
    uFCell2 F cT (mkCell F s) = uEvalCellAt F cT s h hac hbd hl hr := by
  dsimp only [uFCell2, mkCell]
  let hh := Classical.choose_spec (Classical.choose_spec (uDirCell_exists_stage F s))
  exact uEvalCellAt_indep F cT (cellRel_refl F s) _ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 h hac hbd hl hr

private theorem uFCell2_same {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    (i : Q.Elem) {x y : (F.obj i).Obj}
    {f g : (F.obj i).HMap x y} (α : (u (F.obj i)).Cell2 f g) :
    HEq (uFCell2 F cT ((uFunctor (dirColimLeg F i)).onCell2 α)) ((cT.leg i).onCell2 α) := by
  have hcast : (uFunctor (dirColimLeg F i)).onCell2 α =
      mkCell F ⟨i, x, y, x, y, rfl, rfl, rfl, rfl, f, g, (F.obj i).vid x, (F.obj i).vid y,
        rfl, rfl, (dirVid_mkObj F i x).symm, (dirVid_mkObj F i y).symm, α⟩ :=
    eq_of_heq ((uFunctor_onCell2_heq (dirColimLeg F i) α).trans
      (mkCell_heq_at_same F rfl rfl (dirVid_mkObj F i x).symm (dirVid_mkObj F i y).symm
        i _ _ rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl))
  rw [hcast]
  refine (heq_of_eq (uFCell2_at F cT ⟨i, x, y, x, y, rfl, rfl, rfl, rfl, f, g, (F.obj i).vid x, (F.obj i).vid y,
    rfl, rfl, (dirVid_mkObj F i x).symm, (dirVid_mkObj F i y).symm, α⟩ (Q.refl i) rfl rfl
    (heq_of_eq ((tr F (Q.refl i)).onVid x)) (heq_of_eq ((tr F (Q.refl i)).onVid y)))).trans ?_
  refine (castCell2_heq _ _ _ _ _).trans ?_
  have hc1 := uCommCell2 F cT (Q.refl i) α
  have heq_cell : HEq (castCellFull rfl rfl rfl rfl HEq.rfl (castHMap_heq rfl rfl _).symm
        (heq_of_eq ((tr F (Q.refl i)).onVid x)) (heq_of_eq ((tr F (Q.refl i)).onVid y)) ((tr F (Q.refl i)).onCell α))
      ((uFunctor (tr F (Q.refl i))).onCell2 α) :=
    (castCellFull_heq _ _ _ _ _ _ _ _ _).trans (uFunctor_onCell2_heq (tr F (Q.refl i)) α).symm
  exact (tf_onCell2_heq (cT.leg i) rfl rfl HEq.rfl (castHMap_heq rfl rfl _) heq_cell).trans hc1

private theorem uFCell2_onVcomp2 {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {A B : DirObj F} {f g h : DirHMap F A B}
    (β : (u (dirColimDoubleCat F)).Cell2 g h) (α : (u (dirColimDoubleCat F)).Cell2 f g) :
    uFCell2 F cT ((u (dirColimDoubleCat F)).vcomp2 β α) =
    T.vcomp2 (uFCell2 F cT β) (uFCell2 F cT α) := by
  refine Quotient.inductionOn₂ β α (fun s₂ s₁ => ?_)
  rcases uDirCell_exists_stage F s₁ with ⟨k1, h1, hac1, hbd1, hl1, hr1⟩
  rcases uDirCell_exists_stage F s₂ with ⟨k2, h2, hac2, hbd2, hl2, hr2⟩
  have eM : HMapRel F ⟨s₁.i, s₁.c, s₁.d, s₁.hc, s₁.hd, s₁.bt'⟩ ⟨s₂.i, s₂.a, s₂.b, s₂.ha, s₂.hb, s₂.t'⟩ :=
    Quotient.exact (s₁.hbt.trans s₂.ht.symm)
  rcases eM with ⟨k3, h1_3, h2_3, hc3, hd3, hm3⟩
  rcases Q.directed k1 k2 with ⟨m12, hm1, hm2⟩
  rcases Q.directed m12 k3 with ⟨k, hmk, hk3⟩
  let q1 : Q.le k1 k := Q.trans hm1 hmk
  let q2 : Q.le k2 k := Q.trans hm2 hmk
  let p1 : Q.le s₁.i k := Q.trans h1 q1
  let p2 : Q.le s₂.i k := Q.trans h2 q2
  -- Lift both cells to u(F.obj k)
  have hac1' : (tr F p1).onObj s₁.a = (tr F p1).onObj s₁.c :=
    (tr_trans_obj F h1 q1 s₁.a).trans ((congrArg (tr F q1).onObj hac1).trans (tr_trans_obj F h1 q1 s₁.c).symm)
  have hbd1' : (tr F p1).onObj s₁.b = (tr F p1).onObj s₁.d :=
    (tr_trans_obj F h1 q1 s₁.b).trans ((congrArg (tr F q1).onObj hbd1).trans (tr_trans_obj F h1 q1 s₁.d).symm)
  have hac2' : (tr F p2).onObj s₂.a = (tr F p2).onObj s₂.c :=
    (tr_trans_obj F h2 q2 s₂.a).trans ((congrArg (tr F q2).onObj hac2).trans (tr_trans_obj F h2 q2 s₂.c).symm)
  have hbd2' : (tr F p2).onObj s₂.b = (tr F p2).onObj s₂.d :=
    (tr_trans_obj F h2 q2 s₂.b).trans ((congrArg (tr F q2).onObj hbd2).trans (tr_trans_obj F h2 q2 s₂.d).symm)
  have eqA : (tr F p1).onObj s₁.c = (tr F p2).onObj s₂.a :=
    (tr_trans_obj F h1_3 hk3 s₁.c).trans ((congrArg (tr F hk3).onObj hc3).trans (tr_trans_obj F h2_3 hk3 s₂.a).symm)
  have eqB : (tr F p1).onObj s₁.d = (tr F p2).onObj s₂.b :=
    (tr_trans_obj F h1_3 hk3 s₁.d).trans ((congrArg (tr F hk3).onObj hd3).trans (tr_trans_obj F h2_3 hk3 s₂.b).symm)
  have eqM : HEq ((tr F p1).onHMap s₁.bt') ((tr F p2).onHMap s₂.t') :=
    (tr_trans_hmap F h1_3 hk3 s₁.bt').trans ((df_onHMap_heq (tr F hk3) hc3 hd3 hm3).trans (tr_trans_hmap F h2_3 hk3 s₂.t').symm)
  have hl1' : HEq ((tr F p1).onVMap s₁.l') ((F.obj k).vid ((tr F p1).onObj s₁.a)) :=
    (tr_trans_vmap F h1 q1 s₁.l').trans ((df_onVMap_heq (tr F q1) rfl hac1.symm hl1).trans
      ((heq_of_eq ((tr F q1).onVid ((tr F h1).onObj s₁.a))).trans (vid_heq_of_eq (tr_trans_obj F h1 q1 s₁.a).symm)))
  have hr1' : HEq ((tr F p1).onVMap s₁.r') ((F.obj k).vid ((tr F p1).onObj s₁.b)) :=
    (tr_trans_vmap F h1 q1 s₁.r').trans ((df_onVMap_heq (tr F q1) rfl hbd1.symm hr1).trans
      ((heq_of_eq ((tr F q1).onVid ((tr F h1).onObj s₁.b))).trans (vid_heq_of_eq (tr_trans_obj F h1 q1 s₁.b).symm)))
  have hl2' : HEq ((tr F p2).onVMap s₂.l') ((F.obj k).vid ((tr F p2).onObj s₂.a)) :=
    (tr_trans_vmap F h2 q2 s₂.l').trans ((df_onVMap_heq (tr F q2) rfl hac2.symm hl2).trans
      ((heq_of_eq ((tr F q2).onVid ((tr F h2).onObj s₂.a))).trans (vid_heq_of_eq (tr_trans_obj F h2 q2 s₂.a).symm)))
  have hr2' : HEq ((tr F p2).onVMap s₂.r') ((F.obj k).vid ((tr F p2).onObj s₂.b)) :=
    (tr_trans_vmap F h2 q2 s₂.r').trans ((df_onVMap_heq (tr F q2) rfl hbd2.symm hr2).trans
      ((heq_of_eq ((tr F q2).onVid ((tr F h2).onObj s₂.b))).trans (vid_heq_of_eq (tr_trans_obj F h2 q2 s₂.b).symm)))
  let x := (tr F p1).onObj s₁.a
  let y := (tr F p1).onObj s₁.b
  have hx : mkObj F k x = A := (mkObj_tr F p1 s₁.a).trans s₁.ha
  have hy : mkObj F k y = B := (mkObj_tr F p1 s₁.b).trans s₁.hb
  let fk : (F.obj k).HMap x y := (tr F p1).onHMap s₁.t'
  let gk : (F.obj k).HMap x y := castHMap hac1'.symm hbd1'.symm ((tr F p1).onHMap s₁.bt')
  let hk' : (F.obj k).HMap x y := castHMap (hac1'.trans (eqA.trans hac2')).symm (hbd1'.trans (eqB.trans hbd2')).symm ((tr F p2).onHMap s₂.bt')
  let αk : (u (F.obj k)).Cell2 fk gk :=
    castCellFull rfl rfl hac1'.symm hbd1'.symm HEq.rfl (castHMap_heq _ _ _).symm hl1' hr1' ((tr F p1).onCell s₁.α)
  let βk : (u (F.obj k)).Cell2 gk hk' :=
    castCellFull (hac1'.trans eqA).symm (hbd1'.trans eqB).symm (hac1'.trans (eqA.trans hac2')).symm (hbd1'.trans (eqB.trans hbd2')).symm
      (eqM.symm.trans (castHMap_heq _ _ _).symm) (castHMap_heq _ _ _).symm
      (hl2'.trans (vid_heq_of_eq (hac1'.trans eqA).symm))
      (hr2'.trans (vid_heq_of_eq (hbd1'.trans eqB).symm))
      ((tr F p2).onCell s₂.α)
  have hfk : mkHMap F ⟨k, x, y, hx, hy, fk⟩ = f := (mkHMap_tr F ⟨s₁.i, s₁.a, s₁.b, s₁.ha, s₁.hb, s₁.t'⟩ p1).trans s₁.ht
  have hgk : mkHMap F ⟨k, x, y, hx, hy, gk⟩ = g := by
    have : mkHMap F ⟨k, x, y, hx, hy, gk⟩ = mkHMap F ⟨k, (tr F p1).onObj s₁.c, (tr F p1).onObj s₁.d,
        (mkObj_tr F p1 s₁.c).trans s₁.hc, (mkObj_tr F p1 s₁.d).trans s₁.hd, (tr F p1).onHMap s₁.bt'⟩ := by
      apply Quotient.sound
      exact ⟨k, Q.refl k, Q.refl k, congrArg (tr F (Q.refl k)).onObj hac1', congrArg (tr F (Q.refl k)).onObj hbd1',
        df_onHMap_heq (tr F (Q.refl k)) hac1' hbd1' (castHMap_heq _ _ _)⟩
    exact this.trans ((mkHMap_tr F ⟨s₁.i, s₁.c, s₁.d, s₁.hc, s₁.hd, s₁.bt'⟩ p1).trans s₁.hbt)
  have hhk : mkHMap F ⟨k, x, y, hx, hy, hk'⟩ = h := by
    have : mkHMap F ⟨k, x, y, hx, hy, hk'⟩ = mkHMap F ⟨k, (tr F p2).onObj s₂.c, (tr F p2).onObj s₂.d,
        (mkObj_tr F p2 s₂.c).trans s₂.hc, (mkObj_tr F p2 s₂.d).trans s₂.hd, (tr F p2).onHMap s₂.bt'⟩ := by
      apply Quotient.sound
      exact ⟨k, Q.refl k, Q.refl k, congrArg (tr F (Q.refl k)).onObj (hac1'.trans (eqA.trans hac2')),
        congrArg (tr F (Q.refl k)).onObj (hbd1'.trans (eqB.trans hbd2')),
        df_onHMap_heq (tr F (Q.refl k)) (hac1'.trans (eqA.trans hac2')) (hbd1'.trans (eqB.trans hbd2')) (castHMap_heq _ _ _)⟩
    exact this.trans ((mkHMap_tr F ⟨s₂.i, s₂.c, s₂.d, s₂.hc, s₂.hd, s₂.bt'⟩ p2).trans s₂.hbt)
  have hmk_heq : ∀ {A' B' : DirObj F} (hA : mkObj F k x = A') (hB : mkObj F k y = B')
      (u : (F.obj k).HMap x y),
      HEq (mkHMap F ⟨k, x, y, rfl, rfl, u⟩) (mkHMap F ⟨k, x, y, hA, hB, u⟩) := by
    intro A' B' hA hB u; cases hA; cases hB; exact HEq.rfl
  have haux : ∀ {A' B' : DirObj F} {f' g' h' : DirHMap F A' B'}
      (hA : mkObj F k x = A') (hB : mkObj F k y = B')
      (hf' : HEq (mkHMap F ⟨k, x, y, rfl, rfl, fk⟩) f')
      (hg' : HEq (mkHMap F ⟨k, x, y, rfl, rfl, gk⟩) g')
      (hh' : HEq (mkHMap F ⟨k, x, y, rfl, rfl, hk'⟩) h')
      (u₁ : CellRaw F f' g' (dirVid F A') (dirVid F B'))
      (u₂ : CellRaw F g' h' (dirVid F A') (dirVid F B'))
      (hrel1 : ∃ (m : Q.Elem) (h1 : Q.le u₁.i m) (h2 : Q.le k m),
        (tr F h1).onObj u₁.a = (tr F h2).onObj x ∧
        (tr F h1).onObj u₁.b = (tr F h2).onObj y ∧
        (tr F h1).onObj u₁.c = (tr F h2).onObj x ∧
        (tr F h1).onObj u₁.d = (tr F h2).onObj y ∧
        HEq ((tr F h1).onHMap u₁.t') ((tr F h2).onHMap fk) ∧
        HEq ((tr F h1).onHMap u₁.bt') ((tr F h2).onHMap gk) ∧
        HEq ((tr F h1).onVMap u₁.l') ((tr F h2).onVMap ((F.obj k).vid x)) ∧
        HEq ((tr F h1).onVMap u₁.r') ((tr F h2).onVMap ((F.obj k).vid y)) ∧
        HEq ((tr F h1).onCell u₁.α) ((tr F h2).onCell αk))
      (hrel2 : ∃ (m : Q.Elem) (h1 : Q.le u₂.i m) (h2 : Q.le k m),
        (tr F h1).onObj u₂.a = (tr F h2).onObj x ∧
        (tr F h1).onObj u₂.b = (tr F h2).onObj y ∧
        (tr F h1).onObj u₂.c = (tr F h2).onObj x ∧
        (tr F h1).onObj u₂.d = (tr F h2).onObj y ∧
        HEq ((tr F h1).onHMap u₂.t') ((tr F h2).onHMap gk) ∧
        HEq ((tr F h1).onHMap u₂.bt') ((tr F h2).onHMap hk') ∧
        HEq ((tr F h1).onVMap u₂.l') ((tr F h2).onVMap ((F.obj k).vid x)) ∧
        HEq ((tr F h1).onVMap u₂.r') ((tr F h2).onVMap ((F.obj k).vid y)) ∧
        HEq ((tr F h1).onCell u₂.α) ((tr F h2).onCell βk)),
      uFCell2 F cT ((u (dirColimDoubleCat F)).vcomp2 (mkCell F u₂) (mkCell F u₁)) =
      T.vcomp2 (uFCell2 F cT (mkCell F u₂)) (uFCell2 F cT (mkCell F u₁)) := by
    intro A' B' f' g' h' hA hB hf' hg' hh' u₁ u₂ hrel1 hrel2
    cases hA; cases hB; cases eq_of_heq hf'; cases eq_of_heq hg'; cases eq_of_heq hh'
    have hα_eq : mkCell F u₁ = (uFunctor (dirColimLeg F k)).onCell2 αk :=
      eq_of_heq ((mkCell_heq F rfl rfl (dirVid_mkObj F k x) (dirVid_mkObj F k y) u₁
        ⟨k, x, y, x, y, rfl, rfl, rfl, rfl, fk, gk, (F.obj k).vid x, (F.obj k).vid y,
          rfl, rfl, rfl, rfl, αk⟩ hrel1).trans (uFunctor_onCell2_heq (dirColimLeg F k) αk).symm)
    have hβ_eq : mkCell F u₂ = (uFunctor (dirColimLeg F k)).onCell2 βk :=
      eq_of_heq ((mkCell_heq F rfl rfl (dirVid_mkObj F k x) (dirVid_mkObj F k y) u₂
        ⟨k, x, y, x, y, rfl, rfl, rfl, rfl, gk, hk', (F.obj k).vid x, (F.obj k).vid y,
          rfl, rfl, rfl, rfl, βk⟩ hrel2).trans (uFunctor_onCell2_heq (dirColimLeg F k) βk).symm)
    have hcomp : (u (dirColimDoubleCat F)).vcomp2 (mkCell F u₂) (mkCell F u₁) =
        (uFunctor (dirColimLeg F k)).onCell2 ((u (F.obj k)).vcomp2 βk αk) :=
      (congrArg₂ (u (dirColimDoubleCat F)).vcomp2 hβ_eq hα_eq).trans
        ((uFunctor (dirColimLeg F k)).onVcomp2 βk αk).symm
    have c1 : uFCell2 F cT ((uFunctor (dirColimLeg F k)).onCell2 ((u (F.obj k)).vcomp2 βk αk)) =
        (cT.leg k).onCell2 ((u (F.obj k)).vcomp2 βk αk) :=
      eq_of_heq (uFCell2_same F cT k ((u (F.obj k)).vcomp2 βk αk))
    have c2 : uFCell2 F cT (mkCell F u₂) = (cT.leg k).onCell2 βk :=
      (congrArg (uFCell2 F cT) hβ_eq).trans (eq_of_heq (uFCell2_same F cT k βk))
    have c3 : uFCell2 F cT (mkCell F u₁) = (cT.leg k).onCell2 αk :=
      (congrArg (uFCell2 F cT) hα_eq).trans (eq_of_heq (uFCell2_same F cT k αk))
    exact ((congrArg (uFCell2 F cT) hcomp).trans (c1.trans ((cT.leg k).onVcomp2 βk αk))).trans
      (congrArg₂ T.vcomp2 c2.symm c3.symm)
  exact haux hx hy ((hmk_heq hx hy fk).trans (heq_of_eq hfk))
    ((hmk_heq hx hy gk).trans (heq_of_eq hgk)) ((hmk_heq hx hy hk').trans (heq_of_eq hhk)) s₁ s₂
    ⟨k, p1, Q.refl k,
      (tr_refl_obj F k x).symm, (tr_refl_obj F k y).symm,
      hac1'.symm.trans (tr_refl_obj F k x).symm, hbd1'.symm.trans (tr_refl_obj F k y).symm,
      (tr_refl_hmap F k fk).symm,
      (castHMap_heq hac1'.symm hbd1'.symm ((tr F p1).onHMap s₁.bt')).symm.trans (tr_refl_hmap F k gk).symm,
      hl1'.trans (tr_refl_vmap F k ((F.obj k).vid x)).symm,
      hr1'.trans (tr_refl_vmap F k ((F.obj k).vid y)).symm,
      (castCellFull_heq _ _ _ _ _ _ _ _ _).symm.trans (tr_refl_cell F k αk).symm⟩
    ⟨k, p2, Q.refl k,
      (hac1'.trans eqA).symm.trans (tr_refl_obj F k x).symm,
      (hbd1'.trans eqB).symm.trans (tr_refl_obj F k y).symm,
      (hac1'.trans (eqA.trans hac2')).symm.trans (tr_refl_obj F k x).symm,
      (hbd1'.trans (eqB.trans hbd2')).symm.trans (tr_refl_obj F k y).symm,
      (eqM.symm.trans (castHMap_heq _ _ _).symm).trans (tr_refl_hmap F k gk).symm,
      (castHMap_heq _ _ _).symm.trans (tr_refl_hmap F k hk').symm,
      (hl2'.trans (vid_heq_of_eq (hac1'.trans eqA).symm)).trans (tr_refl_vmap F k ((F.obj k).vid x)).symm,
      (hr2'.trans (vid_heq_of_eq (hbd1'.trans eqB).symm)).trans (tr_refl_vmap F k ((F.obj k).vid y)).symm,
      (castCellFull_heq _ _ _ _ _ _ _ _ _).symm.trans (tr_refl_cell F k βk).symm⟩


private theorem uFCell2_onHcomp2 {T : TwoCat} (cT : TwoCocone (uDiag F) T)
    {A B C : DirObj F} {f₁ g₁ : DirHMap F A B} {f₂ g₂ : DirHMap F B C}
    (β : (u (dirColimDoubleCat F)).Cell2 f₂ g₂) (α : (u (dirColimDoubleCat F)).Cell2 f₁ g₁) :
    HEq (uFCell2 F cT ((u (dirColimDoubleCat F)).hcomp2 β α))
      (T.hcomp2 (uFCell2 F cT β) (uFCell2 F cT α)) := by
  refine Quotient.inductionOn₂ β α (fun s₂ s₁ => ?_)
  rcases uDirCell_exists_stage F s₁ with ⟨k1, h1, hac1, hbd1, hl1, hr1⟩
  rcases uDirCell_exists_stage F s₂ with ⟨k2, h2, hac2, hbd2, hl2, hr2⟩
  have eB : ObjRel F ⟨s₁.i, s₁.b⟩ ⟨s₂.i, s₂.a⟩ := Quotient.exact (s₁.hb.trans s₂.ha.symm)
  rcases eB with ⟨k3, h1_3, h2_3, hb3⟩
  rcases Q.directed k1 k2 with ⟨m12, hm1, hm2⟩
  rcases Q.directed m12 k3 with ⟨k, hmk, hk3⟩
  let q1 : Q.le k1 k := Q.trans hm1 hmk
  let q2 : Q.le k2 k := Q.trans hm2 hmk
  let p1 : Q.le s₁.i k := Q.trans h1 q1
  let p2 : Q.le s₂.i k := Q.trans h2 q2
  have hac1' : (tr F p1).onObj s₁.a = (tr F p1).onObj s₁.c :=
    (tr_trans_obj F h1 q1 s₁.a).trans ((congrArg (tr F q1).onObj hac1).trans (tr_trans_obj F h1 q1 s₁.c).symm)
  have hbd1' : (tr F p1).onObj s₁.b = (tr F p1).onObj s₁.d :=
    (tr_trans_obj F h1 q1 s₁.b).trans ((congrArg (tr F q1).onObj hbd1).trans (tr_trans_obj F h1 q1 s₁.d).symm)
  have hac2' : (tr F p2).onObj s₂.a = (tr F p2).onObj s₂.c :=
    (tr_trans_obj F h2 q2 s₂.a).trans ((congrArg (tr F q2).onObj hac2).trans (tr_trans_obj F h2 q2 s₂.c).symm)
  have hbd2' : (tr F p2).onObj s₂.b = (tr F p2).onObj s₂.d :=
    (tr_trans_obj F h2 q2 s₂.b).trans ((congrArg (tr F q2).onObj hbd2).trans (tr_trans_obj F h2 q2 s₂.d).symm)
  have eqB : (tr F p1).onObj s₁.b = (tr F p2).onObj s₂.a :=
    (tr_trans_obj F h1_3 hk3 s₁.b).trans ((congrArg (tr F hk3).onObj hb3).trans (tr_trans_obj F h2_3 hk3 s₂.a).symm)
  have hl1' : HEq ((tr F p1).onVMap s₁.l') ((F.obj k).vid ((tr F p1).onObj s₁.a)) :=
    (tr_trans_vmap F h1 q1 s₁.l').trans ((df_onVMap_heq (tr F q1) rfl hac1.symm hl1).trans
      ((heq_of_eq ((tr F q1).onVid ((tr F h1).onObj s₁.a))).trans (vid_heq_of_eq (tr_trans_obj F h1 q1 s₁.a).symm)))
  have hr1' : HEq ((tr F p1).onVMap s₁.r') ((F.obj k).vid ((tr F p1).onObj s₁.b)) :=
    (tr_trans_vmap F h1 q1 s₁.r').trans ((df_onVMap_heq (tr F q1) rfl hbd1.symm hr1).trans
      ((heq_of_eq ((tr F q1).onVid ((tr F h1).onObj s₁.b))).trans (vid_heq_of_eq (tr_trans_obj F h1 q1 s₁.b).symm)))
  have hl2' : HEq ((tr F p2).onVMap s₂.l') ((F.obj k).vid ((tr F p2).onObj s₂.a)) :=
    (tr_trans_vmap F h2 q2 s₂.l').trans ((df_onVMap_heq (tr F q2) rfl hac2.symm hl2).trans
      ((heq_of_eq ((tr F q2).onVid ((tr F h2).onObj s₂.a))).trans (vid_heq_of_eq (tr_trans_obj F h2 q2 s₂.a).symm)))
  have hr2' : HEq ((tr F p2).onVMap s₂.r') ((F.obj k).vid ((tr F p2).onObj s₂.b)) :=
    (tr_trans_vmap F h2 q2 s₂.r').trans ((df_onVMap_heq (tr F q2) rfl hbd2.symm hr2).trans
      ((heq_of_eq ((tr F q2).onVid ((tr F h2).onObj s₂.b))).trans (vid_heq_of_eq (tr_trans_obj F h2 q2 s₂.b).symm)))
  let x := (tr F p1).onObj s₁.a
  let y := (tr F p1).onObj s₁.b
  let z := (tr F p2).onObj s₂.b
  have hx : mkObj F k x = A := (mkObj_tr F p1 s₁.a).trans s₁.ha
  have hy : mkObj F k y = B := (mkObj_tr F p1 s₁.b).trans s₁.hb
  have hz : mkObj F k z = C := (mkObj_tr F p2 s₂.b).trans s₂.hb
  let f1k : (F.obj k).HMap x y := (tr F p1).onHMap s₁.t'
  let g1k : (F.obj k).HMap x y := castHMap hac1'.symm hbd1'.symm ((tr F p1).onHMap s₁.bt')
  let f2k : (F.obj k).HMap y z := castHMap eqB.symm rfl ((tr F p2).onHMap s₂.t')
  let g2k : (F.obj k).HMap y z := castHMap (eqB.trans hac2').symm hbd2'.symm ((tr F p2).onHMap s₂.bt')
  let αk : (u (F.obj k)).Cell2 f1k g1k :=
    castCellFull rfl rfl hac1'.symm hbd1'.symm HEq.rfl (castHMap_heq _ _ _).symm hl1' hr1' ((tr F p1).onCell s₁.α)
  let βk : (u (F.obj k)).Cell2 f2k g2k :=
    castCellFull eqB.symm rfl (eqB.trans hac2').symm hbd2'.symm
      (castHMap_heq _ _ _).symm (castHMap_heq _ _ _).symm
      (hl2'.trans (vid_heq_of_eq eqB.symm)) hr2' ((tr F p2).onCell s₂.α)
  have hf1 : mkHMap F ⟨k, x, y, hx, hy, f1k⟩ = f₁ := (mkHMap_tr F ⟨s₁.i, s₁.a, s₁.b, s₁.ha, s₁.hb, s₁.t'⟩ p1).trans s₁.ht
  have hg1 : mkHMap F ⟨k, x, y, hx, hy, g1k⟩ = g₁ := by
    have : mkHMap F ⟨k, x, y, hx, hy, g1k⟩ = mkHMap F ⟨k, (tr F p1).onObj s₁.c, (tr F p1).onObj s₁.d,
        (mkObj_tr F p1 s₁.c).trans s₁.hc, (mkObj_tr F p1 s₁.d).trans s₁.hd, (tr F p1).onHMap s₁.bt'⟩ := by
      apply Quotient.sound
      exact ⟨k, Q.refl k, Q.refl k, congrArg (tr F (Q.refl k)).onObj hac1', congrArg (tr F (Q.refl k)).onObj hbd1',
        df_onHMap_heq (tr F (Q.refl k)) hac1' hbd1' (castHMap_heq _ _ _)⟩
    exact this.trans ((mkHMap_tr F ⟨s₁.i, s₁.c, s₁.d, s₁.hc, s₁.hd, s₁.bt'⟩ p1).trans s₁.hbt)
  have hf2 : mkHMap F ⟨k, y, z, hy, hz, f2k⟩ = f₂ := by
    have : mkHMap F ⟨k, y, z, hy, hz, f2k⟩ = mkHMap F ⟨k, (tr F p2).onObj s₂.a, (tr F p2).onObj s₂.b,
        (mkObj_tr F p2 s₂.a).trans s₂.ha, (mkObj_tr F p2 s₂.b).trans s₂.hb, (tr F p2).onHMap s₂.t'⟩ := by
      apply Quotient.sound
      exact ⟨k, Q.refl k, Q.refl k, congrArg (tr F (Q.refl k)).onObj eqB, rfl,
        df_onHMap_heq (tr F (Q.refl k)) eqB rfl (castHMap_heq eqB.symm rfl ((tr F p2).onHMap s₂.t'))⟩
    exact this.trans ((mkHMap_tr F ⟨s₂.i, s₂.a, s₂.b, s₂.ha, s₂.hb, s₂.t'⟩ p2).trans s₂.ht)
  have hg2 : mkHMap F ⟨k, y, z, hy, hz, g2k⟩ = g₂ := by
    have : mkHMap F ⟨k, y, z, hy, hz, g2k⟩ = mkHMap F ⟨k, (tr F p2).onObj s₂.c, (tr F p2).onObj s₂.d,
        (mkObj_tr F p2 s₂.c).trans s₂.hc, (mkObj_tr F p2 s₂.d).trans s₂.hd, (tr F p2).onHMap s₂.bt'⟩ := by
      apply Quotient.sound
      exact ⟨k, Q.refl k, Q.refl k, congrArg (tr F (Q.refl k)).onObj (eqB.trans hac2'),
        congrArg (tr F (Q.refl k)).onObj hbd2',
        df_onHMap_heq (tr F (Q.refl k)) (eqB.trans hac2') hbd2' (castHMap_heq _ _ _)⟩
    exact this.trans ((mkHMap_tr F ⟨s₂.i, s₂.c, s₂.d, s₂.hc, s₂.hd, s₂.bt'⟩ p2).trans s₂.hbt)
  have hmk_heq : ∀ {p q : (F.obj k).Obj} {A' B' : DirObj F}
      (hA : mkObj F k p = A') (hB : mkObj F k q = B') (u : (F.obj k).HMap p q),
      HEq (mkHMap F ⟨k, p, q, rfl, rfl, u⟩) (mkHMap F ⟨k, p, q, hA, hB, u⟩) := by
    intro p q A' B' hA hB u; cases hA; cases hB; exact HEq.rfl
  have haux : ∀ {A' B' C' : DirObj F} {f1' g1' : DirHMap F A' B'} {f2' g2' : DirHMap F B' C'}
      (hA : mkObj F k x = A') (hB : mkObj F k y = B') (hC : mkObj F k z = C')
      (hf1' : HEq (mkHMap F ⟨k, x, y, rfl, rfl, f1k⟩) f1')
      (hg1' : HEq (mkHMap F ⟨k, x, y, rfl, rfl, g1k⟩) g1')
      (hf2' : HEq (mkHMap F ⟨k, y, z, rfl, rfl, f2k⟩) f2')
      (hg2' : HEq (mkHMap F ⟨k, y, z, rfl, rfl, g2k⟩) g2')
      (u₁ : CellRaw F f1' g1' (dirVid F A') (dirVid F B'))
      (u₂ : CellRaw F f2' g2' (dirVid F B') (dirVid F C'))
      (hrel1 : ∃ (m : Q.Elem) (h1 : Q.le u₁.i m) (h2 : Q.le k m),
        (tr F h1).onObj u₁.a = (tr F h2).onObj x ∧
        (tr F h1).onObj u₁.b = (tr F h2).onObj y ∧
        (tr F h1).onObj u₁.c = (tr F h2).onObj x ∧
        (tr F h1).onObj u₁.d = (tr F h2).onObj y ∧
        HEq ((tr F h1).onHMap u₁.t') ((tr F h2).onHMap f1k) ∧
        HEq ((tr F h1).onHMap u₁.bt') ((tr F h2).onHMap g1k) ∧
        HEq ((tr F h1).onVMap u₁.l') ((tr F h2).onVMap ((F.obj k).vid x)) ∧
        HEq ((tr F h1).onVMap u₁.r') ((tr F h2).onVMap ((F.obj k).vid y)) ∧
        HEq ((tr F h1).onCell u₁.α) ((tr F h2).onCell αk))
      (hrel2 : ∃ (m : Q.Elem) (h1 : Q.le u₂.i m) (h2 : Q.le k m),
        (tr F h1).onObj u₂.a = (tr F h2).onObj y ∧
        (tr F h1).onObj u₂.b = (tr F h2).onObj z ∧
        (tr F h1).onObj u₂.c = (tr F h2).onObj y ∧
        (tr F h1).onObj u₂.d = (tr F h2).onObj z ∧
        HEq ((tr F h1).onHMap u₂.t') ((tr F h2).onHMap f2k) ∧
        HEq ((tr F h1).onHMap u₂.bt') ((tr F h2).onHMap g2k) ∧
        HEq ((tr F h1).onVMap u₂.l') ((tr F h2).onVMap ((F.obj k).vid y)) ∧
        HEq ((tr F h1).onVMap u₂.r') ((tr F h2).onVMap ((F.obj k).vid z)) ∧
        HEq ((tr F h1).onCell u₂.α) ((tr F h2).onCell βk)),
      HEq (uFCell2 F cT ((u (dirColimDoubleCat F)).hcomp2 (mkCell F u₂) (mkCell F u₁)))
        (T.hcomp2 (uFCell2 F cT (mkCell F u₂)) (uFCell2 F cT (mkCell F u₁))) := by
    intro A' B' C' f1' g1' f2' g2' hA hB hC hf1' hg1' hf2' hg2' u₁ u₂ hrel1 hrel2
    cases hA; cases hB; cases hC
    cases eq_of_heq hf1'; cases eq_of_heq hg1'; cases eq_of_heq hf2'; cases eq_of_heq hg2'
    have hα_eq : mkCell F u₁ = (uFunctor (dirColimLeg F k)).onCell2 αk :=
      eq_of_heq ((mkCell_heq F rfl rfl (dirVid_mkObj F k x) (dirVid_mkObj F k y) u₁
        ⟨k, x, y, x, y, rfl, rfl, rfl, rfl, f1k, g1k, (F.obj k).vid x, (F.obj k).vid y,
          rfl, rfl, rfl, rfl, αk⟩ hrel1).trans (uFunctor_onCell2_heq (dirColimLeg F k) αk).symm)
    have hβ_eq : mkCell F u₂ = (uFunctor (dirColimLeg F k)).onCell2 βk :=
      eq_of_heq ((mkCell_heq F rfl rfl (dirVid_mkObj F k y) (dirVid_mkObj F k z) u₂
        ⟨k, y, z, y, z, rfl, rfl, rfl, rfl, f2k, g2k, (F.obj k).vid y, (F.obj k).vid z,
          rfl, rfl, rfl, rfl, βk⟩ hrel2).trans (uFunctor_onCell2_heq (dirColimLeg F k) βk).symm)
    have hcomp : HEq ((u (dirColimDoubleCat F)).hcomp2 ((uFunctor (dirColimLeg F k)).onCell2 βk)
        ((uFunctor (dirColimLeg F k)).onCell2 αk))
        ((uFunctor (dirColimLeg F k)).onCell2 ((u (F.obj k)).hcomp2 βk αk)) :=
      ((uFunctor (dirColimLeg F k)).onHcomp2 βk αk).symm
    have c1 := uFCell2_same F cT k ((u (F.obj k)).hcomp2 βk αk)
    have c2 := uFCell2_same F cT k βk
    have c3 := uFCell2_same F cT k αk
    have hLHS : HEq (uFCell2 F cT ((u (dirColimDoubleCat F)).hcomp2 (mkCell F u₂) (mkCell F u₁)))
        ((cT.leg k).onCell2 ((u (F.obj k)).hcomp2 βk αk)) := by
      have hstep : HEq (uFCell2 F cT ((u (dirColimDoubleCat F)).hcomp2 (mkCell F u₂) (mkCell F u₁)))
          (uFCell2 F cT ((uFunctor (dirColimLeg F k)).onCell2 ((u (F.obj k)).hcomp2 βk αk))) := by
        have hf_eq : dirHcomp F (mkHMap F ⟨k, y, z, rfl, rfl, f2k⟩) (mkHMap F ⟨k, x, y, rfl, rfl, f1k⟩) =
            mkHMap F ⟨k, x, z, rfl, rfl, (F.obj k).hcomp f2k f1k⟩ := dirHcomp_same F rfl rfl rfl f2k f1k
        have hg_eq : dirHcomp F (mkHMap F ⟨k, y, z, rfl, rfl, g2k⟩) (mkHMap F ⟨k, x, y, rfl, rfl, g1k⟩) =
            mkHMap F ⟨k, x, z, rfl, rfl, (F.obj k).hcomp g2k g1k⟩ := dirHcomp_same F rfl rfl rfl g2k g1k
        have hfn : ∀ {t1 t2 bt1 bt2 : DirHMap F (mkObj F k x) (mkObj F k z)}
            (ht : t1 = t2) (hbt : bt1 = bt2)
            (v1 : (u (dirColimDoubleCat F)).Cell2 t1 bt1)
            (v2 : (u (dirColimDoubleCat F)).Cell2 t2 bt2),
            HEq v1 v2 → HEq (uFCell2 F cT v1) (uFCell2 F cT v2) := by
          intro t1 t2 bt1 bt2 ht hbt v1 v2 hv
          cases ht; cases hbt; cases eq_of_heq hv; exact HEq.rfl
        have hcomp' : HEq ((u (dirColimDoubleCat F)).hcomp2 (mkCell F u₂) (mkCell F u₁))
            ((uFunctor (dirColimLeg F k)).onCell2 ((u (F.obj k)).hcomp2 βk αk)) :=
          (heq_of_eq (congrArg₂ (u (dirColimDoubleCat F)).hcomp2 hβ_eq hα_eq)).trans hcomp
        exact hfn hf_eq hg_eq _ _ hcomp'
      exact hstep.trans c1
    have hRHS : HEq (T.hcomp2 (uFCell2 F cT (mkCell F u₂)) (uFCell2 F cT (mkCell F u₁)))
        (T.hcomp2 ((cT.leg k).onCell2 βk) ((cT.leg k).onCell2 αk)) :=
      heq_of_eq (congrArg₂ T.hcomp2
        ((congrArg (uFCell2 F cT) hβ_eq).trans (eq_of_heq c2))
        ((congrArg (uFCell2 F cT) hα_eq).trans (eq_of_heq c3)))
    exact hLHS.trans (((cT.leg k).onHcomp2 βk αk).trans hRHS.symm)
  exact haux hx hy hz
    ((hmk_heq hx hy f1k).trans (heq_of_eq hf1)) ((hmk_heq hx hy g1k).trans (heq_of_eq hg1))
    ((hmk_heq hy hz f2k).trans (heq_of_eq hf2)) ((hmk_heq hy hz g2k).trans (heq_of_eq hg2)) s₁ s₂
    ⟨k, p1, Q.refl k,
      (tr_refl_obj F k x).symm, (tr_refl_obj F k y).symm,
      hac1'.symm.trans (tr_refl_obj F k x).symm, hbd1'.symm.trans (tr_refl_obj F k y).symm,
      (tr_refl_hmap F k f1k).symm,
      (castHMap_heq hac1'.symm hbd1'.symm ((tr F p1).onHMap s₁.bt')).symm.trans (tr_refl_hmap F k g1k).symm,
      hl1'.trans (tr_refl_vmap F k ((F.obj k).vid x)).symm,
      hr1'.trans (tr_refl_vmap F k ((F.obj k).vid y)).symm,
      (castCellFull_heq _ _ _ _ _ _ _ _ _).symm.trans (tr_refl_cell F k αk).symm⟩
    ⟨k, p2, Q.refl k,
      eqB.symm.trans (tr_refl_obj F k y).symm, (tr_refl_obj F k z).symm,
      (eqB.trans hac2').symm.trans (tr_refl_obj F k y).symm, hbd2'.symm.trans (tr_refl_obj F k z).symm,
      (castHMap_heq eqB.symm rfl ((tr F p2).onHMap s₂.t')).symm.trans (tr_refl_hmap F k f2k).symm,
      (castHMap_heq _ _ _).symm.trans (tr_refl_hmap F k g2k).symm,
      (hl2'.trans (vid_heq_of_eq eqB.symm)).trans (tr_refl_vmap F k ((F.obj k).vid y)).symm,
      hr2'.trans (tr_refl_vmap F k ((F.obj k).vid z)).symm,
      (castCellFull_heq _ _ _ _ _ _ _ _ _).symm.trans (tr_refl_cell F k βk).symm⟩


private noncomputable def uColimFactor {T : TwoCat} (cT : TwoCocone (uDiag F) T) :
    TwoFunctor (u (dirColimDoubleCat F)) T where
  onObj := uFObj F cT
  onMap := uFMap F cT
  onId1 := fun A => by
    refine Quotient.inductionOn A (fun p => ?_)
    rcases p with ⟨i, x⟩
    change uFMap F cT (dirHid F (mkObj F i x)) = T.id1 (uFObj F cT (mkObj F i x))
    rw [dirHid_mkObj]
    exact (cT.leg i).onId1 x
  onComp1 := fun {A B C} g f => by
    refine Quotient.inductionOn₂ g f (fun r₂ r₁ => ?_)
    have hex : ObjRel F ⟨r₁.i, r₁.y⟩ ⟨r₂.i, r₂.x⟩ := Quotient.exact (r₁.hy.trans r₂.hx.symm)
    rcases hex with ⟨k, h1, h2, hy⟩
    change uFMap F cT (dirHcomp F (mkHMap F r₂) (mkHMap F r₁)) =
      T.comp1 (uFMap F cT (mkHMap F r₂)) (uFMap F cT (mkHMap F r₁))
    rw [← mkHMap_tr F r₁ h1, ← mkHMap_tr F r₂ h2]
    have haux : ∀ {x1 y1 x2 y2 : (F.obj k).Obj}
        (hx1 : mkObj F k x1 = A) (hy1 : mkObj F k y1 = B)
        (hx2 : mkObj F k x2 = B) (hy2 : mkObj F k y2 = C)
        (f1 : (F.obj k).HMap x1 y1) (f2 : (F.obj k).HMap x2 y2), y1 = x2 →
        uFMap F cT (dirHcomp F (mkHMap F ⟨k, x2, y2, hx2, hy2, f2⟩) (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩)) =
        T.comp1 (uFMap F cT (mkHMap F ⟨k, x2, y2, hx2, hy2, f2⟩)) (uFMap F cT (mkHMap F ⟨k, x1, y1, hx1, hy1, f1⟩)) := by
      intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 f1 f2 heq
      cases heq; cases hx1; cases hy1; cases hy2
      rw [dirHcomp_same F rfl rfl rfl f2 f1]; exact (cT.leg k).onComp1 f2 f1
    exact haux _ _ _ _ _ _ hy
  onCell2 := uFCell2 F cT
  onId2 := fun {A B} f => by
    refine Quotient.inductionOn f (fun r => ?_)
    rcases r with ⟨i, x, y, hx, hy, f'⟩
    cases hx; cases hy
    have h1 : (u (dirColimDoubleCat F)).id2 (mkHMap F ⟨i, x, y, rfl, rfl, f'⟩) =
        (uFunctor (dirColimLeg F i)).onCell2 ((u (F.obj i)).id2 f') :=
      ((uFunctor (dirColimLeg F i)).onId2 f').symm
    rw [h1]
    exact eq_of_heq ((uFCell2_same F cT i _).trans (heq_of_eq ((cT.leg i).onId2 f')))
  onVcomp2 := uFCell2_onVcomp2 F cT
  onHcomp2 := uFCell2_onHcomp2 F cT

theorem dirColim_isTwoColimit :
    IsTwoColimit (uDiag F) (u (dirColimDoubleCat F)) (uCocone (dirColimCocone F)) := by
  intro T cT
  refine ⟨uColimFactor F cT, ?_, ?_⟩
  · intro i
    apply TwoFunctor.ext_pointwise
    · intro x; rfl
    · intro x y f; exact HEq.rfl
    · intro x y f g α; exact uFCell2_same F cT i α
  · intro Ψ hΨ
    apply TwoFunctor.ext_pointwise
    · intro A
      refine Quotient.inductionOn A (fun p => ?_)
      exact congrFun (congrArg TwoFunctor.onObj (hΨ p.1)) p.2
    · intro A B f
      refine Quotient.inductionOn f (fun r => ?_)
      rcases r with ⟨i, x, y, hx, hy, f'⟩
      cases hx; cases hy
      exact TwoFunctor.onMap_heq_of_eq (hΨ i) f'
    · intro A B t bt α
      refine Quotient.inductionOn α (fun s => ?_)
      rcases uDirCell_exists_stage F s with ⟨k, h, hac, hbd, hl, hr⟩
      let x := (tr F h).onObj s.a
      let y := (tr F h).onObj s.b
      have hx : mkObj F k x = A := (mkObj_tr F h s.a).trans s.ha
      have hy : mkObj F k y = B := (mkObj_tr F h s.b).trans s.hb
      let fk : (F.obj k).HMap x y := (tr F h).onHMap s.t'
      let gk : (F.obj k).HMap x y := castHMap hac.symm hbd.symm ((tr F h).onHMap s.bt')
      let αk : (u (F.obj k)).Cell2 fk gk :=
        castCellFull rfl rfl hac.symm hbd.symm HEq.rfl (castHMap_heq _ _ _).symm hl hr ((tr F h).onCell s.α)
      have hfk : mkHMap F ⟨k, x, y, hx, hy, fk⟩ = t := (mkHMap_tr F ⟨s.i, s.a, s.b, s.ha, s.hb, s.t'⟩ h).trans s.ht
      have hgk : mkHMap F ⟨k, x, y, hx, hy, gk⟩ = bt := by
        have : mkHMap F ⟨k, x, y, hx, hy, gk⟩ = mkHMap F ⟨k, (tr F h).onObj s.c, (tr F h).onObj s.d,
            (mkObj_tr F h s.c).trans s.hc, (mkObj_tr F h s.d).trans s.hd, (tr F h).onHMap s.bt'⟩ := by
          apply Quotient.sound
          exact ⟨k, Q.refl k, Q.refl k, congrArg (tr F (Q.refl k)).onObj hac, congrArg (tr F (Q.refl k)).onObj hbd,
            df_onHMap_heq (tr F (Q.refl k)) hac hbd (castHMap_heq _ _ _)⟩
        exact this.trans ((mkHMap_tr F ⟨s.i, s.c, s.d, s.hc, s.hd, s.bt'⟩ h).trans s.hbt)
      have hmkCell_obj : ∀ {A' B' : DirObj F} {t' bt' : DirHMap F A' B'}
          (hA : mkObj F k x = A') (hB : mkObj F k y = B')
          (ht : HEq (mkHMap F ⟨k, x, y, rfl, rfl, fk⟩) t')
          (hbt : HEq (mkHMap F ⟨k, x, y, rfl, rfl, gk⟩) bt')
          (s' : CellRaw F t' bt' (dirVid F A') (dirVid F B'))
          (hrel : ∃ (m : Q.Elem) (h1 : Q.le s'.i m) (h2 : Q.le k m),
            (tr F h1).onObj s'.a = (tr F h2).onObj x ∧
            (tr F h1).onObj s'.b = (tr F h2).onObj y ∧
            (tr F h1).onObj s'.c = (tr F h2).onObj x ∧
            (tr F h1).onObj s'.d = (tr F h2).onObj y ∧
            HEq ((tr F h1).onHMap s'.t') ((tr F h2).onHMap fk) ∧
            HEq ((tr F h1).onHMap s'.bt') ((tr F h2).onHMap gk) ∧
            HEq ((tr F h1).onVMap s'.l') ((tr F h2).onVMap ((F.obj k).vid x)) ∧
            HEq ((tr F h1).onVMap s'.r') ((tr F h2).onVMap ((F.obj k).vid y)) ∧
            HEq ((tr F h1).onCell s'.α) ((tr F h2).onCell αk)),
          HEq (Ψ.onCell2 (mkCell F s')) ((uColimFactor F cT).onCell2 (mkCell F s')) := by
        intro A' B' t' bt' hA hB ht hbt s' hrel
        cases hA; cases hB; cases eq_of_heq ht; cases eq_of_heq hbt
        have hα_eq : mkCell F s' = (uFunctor (dirColimLeg F k)).onCell2 αk := by
          apply eq_of_heq
          exact (mkCell_heq F rfl rfl (dirVid_mkObj F k x) (dirVid_mkObj F k y) s'
            ⟨k, x, y, x, y, rfl, rfl, rfl, rfl, fk, gk, (F.obj k).vid x, (F.obj k).vid y,
              rfl, rfl, rfl, rfl, αk⟩ hrel).trans (uFunctor_onCell2_heq (dirColimLeg F k) αk).symm
        exact (heq_of_eq (congrArg Ψ.onCell2 hα_eq)).trans
          ((TwoFunctor.onCell2_heq_of_eq (hΨ k) αk).trans
            ((uFCell2_same F cT k αk).symm.trans (heq_of_eq (congrArg (uColimFactor F cT).onCell2 hα_eq)).symm))
      have hmk_heq : ∀ {A' B' : DirObj F} (hA : mkObj F k x = A') (hB : mkObj F k y = B')
          (f : (F.obj k).HMap x y),
          HEq (mkHMap F ⟨k, x, y, rfl, rfl, f⟩) (mkHMap F ⟨k, x, y, hA, hB, f⟩) := by
        intro A' B' hA hB f; cases hA; cases hB; exact HEq.rfl
      have hfk_heq : HEq (mkHMap F ⟨k, x, y, rfl, rfl, fk⟩) t :=
        (hmk_heq hx hy fk).trans (heq_of_eq hfk)
      have hgk_heq : HEq (mkHMap F ⟨k, x, y, rfl, rfl, gk⟩) bt :=
        (hmk_heq hx hy gk).trans (heq_of_eq hgk)
      exact hmkCell_obj hx hy hfk_heq hgk_heq s ⟨k, h, Q.refl k,
        (tr_refl_obj F k x).symm, (tr_refl_obj F k y).symm,
        hac.symm.trans (tr_refl_obj F k x).symm, hbd.symm.trans (tr_refl_obj F k y).symm,
        (tr_refl_hmap F k fk).symm,
        (castHMap_heq hac.symm hbd.symm ((tr F h).onHMap s.bt')).symm.trans (tr_refl_hmap F k gk).symm,
        hl.trans (tr_refl_vmap F k ((F.obj k).vid x)).symm,
        hr.trans (tr_refl_vmap F k ((F.obj k).vid y)).symm,
        (castCellFull_heq _ _ _ _ _ _ _ _ _).symm.trans (tr_refl_cell F k αk).symm⟩


theorem part2c_directed_colimits (Q : DirectedPreorder) (F : DoubleDiag (preorderCat Q))
    (L : DoubleCat) (cL : DoubleCocone F L)
    (P : TwoCat) (cP : TwoCocone (uDiag F) P)
    (hL : IsDoubleColimit F L cL) (hP : IsTwoColimit (uDiag F) P cP)
    (m : TwoFunctor P (u L))
    (hm : ∀ i : Q.Elem, TwoFunctor.comp m (cP.leg i) = uFunctor (cL.leg i)) :
    (∃ inv : TwoFunctor (u L) P,
      TwoFunctor.comp inv m = TwoFunctor.id P ∧
      TwoFunctor.comp m inv = TwoFunctor.id (u L)) ∧
    IsTwoEquiv m :=
  colimit_comparison_of_uColimit hL hP (dirColim_isDoubleColimit F) (dirColim_isTwoColimit F) m hm

end Part2c_DirectedColimits


section Part3_NonExample

def uSqIso (A : SmallCat) : TwoIso (u (sqDoubleCat A)) (disc2 A) where
  toFun :=
    { onObj := fun a => a
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun {_ _} {f g} α =>
        ⟨(A.id_comp f).symm.trans (α.down.trans (A.comp_id g))⟩
      onId2 := fun _ => rfl
      onVcomp2 := fun _ _ => rfl
      onHcomp2 := fun _ _ => HEq.rfl }
  invFun :=
    { onObj := fun a => a
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun {_ _} {f g} α =>
        ⟨(A.id_comp f).trans (α.down.trans (A.comp_id g).symm)⟩
      onId2 := fun _ => rfl
      onVcomp2 := fun _ _ => rfl
      onHcomp2 := fun _ _ => HEq.rfl }
  inv_to := rfl
  to_inv := rfl

def uSqHopIso (A : SmallCat) : TwoIso (u (sqHopDoubleCat A)) (disc2 (opCat A)) where
  toFun :=
    { onObj := fun a => a
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun {_ _} {f g} α =>
        ⟨(A.id_comp f).symm.trans (α.down.trans (A.comp_id g))⟩
      onId2 := fun _ => rfl
      onVcomp2 := fun _ _ => rfl
      onHcomp2 := fun _ _ => HEq.rfl }
  invFun :=
    { onObj := fun a => a
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun {_ _} {f g} α =>
        ⟨(A.id_comp f).trans (α.down.trans (A.comp_id g).symm)⟩
      onId2 := fun _ => rfl
      onVcomp2 := fun _ _ => rfl
      onHcomp2 := fun _ _ => HEq.rfl }
  inv_to := rfl
  to_inv := rfl

def uVIso (A : SmallCat) : TwoIso (u (vDoubleCat A)) (disc2 (discreteCat A.Obj)) where
  toFun :=
    { onObj := fun a => a
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun {_ _} {f g} _ => by
        rcases f with ⟨rfl⟩; rcases g with ⟨_⟩; exact ⟨rfl⟩
      onId2 := fun _ => rfl
      onVcomp2 := fun _ _ => rfl
      onHcomp2 := fun {_ _ _} {f g} {f' g'} _ _ => by
        rcases f with ⟨rfl⟩; rcases g with ⟨_⟩; rcases f' with ⟨rfl⟩; rcases g' with ⟨_⟩
        exact HEq.rfl }
  invFun :=
    { onObj := fun a => a
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun {_ _} {f g} _ => by
        rcases f with ⟨rfl⟩; rcases g with ⟨_⟩; exact ⟨rfl⟩
      onId2 := fun {_ _} f => by rcases f with ⟨rfl⟩; rfl
      onVcomp2 := fun {_ _} {f g h} _ _ => by
        rcases f with ⟨rfl⟩; rcases g with ⟨_⟩; rcases h with ⟨_⟩; rfl
      onHcomp2 := fun {_ _ _} {f g} {f' g'} _ _ => by
        rcases f with ⟨rfl⟩; rcases g with ⟨_⟩; rcases f' with ⟨rfl⟩; rcases g' with ⟨_⟩
        exact HEq.rfl }
  inv_to := by
    apply TwoFunctor.ext_pointwise
    · intro _; rfl
    · intro _ _ _; exact HEq.rfl
    · intro _ _ f g _; rcases f with ⟨rfl⟩; rcases g with ⟨_⟩; exact HEq.rfl
  to_inv := by
    apply TwoFunctor.ext_pointwise
    · intro _; rfl
    · intro _ _ _; exact HEq.rfl
    · intro _ _ f g _; rcases f with ⟨rfl⟩; rcases g with ⟨_⟩; exact HEq.rfl

def discOfTwo (P : TwoCat) : TwoCat where
  Obj := P.Obj
  Map := P.Map
  id1 := P.id1
  comp1 := P.comp1
  id1_comp1 := P.id1_comp1
  comp1_id1 := P.comp1_id1
  comp1_assoc := P.comp1_assoc
  Cell2 f g := PLift (f = g)
  id2 _ := ⟨rfl⟩
  vcomp2 β α := ⟨α.down.trans β.down⟩
  id2_vcomp2 _ := rfl
  vcomp2_id2 _ := rfl
  vcomp2_assoc _ _ _ := rfl
  hcomp2 β α := ⟨congrArg₂ P.comp1 β.down α.down⟩
  hcomp2_id2 _ _ := rfl
  hcomp2_id1_left {a b} {f g} _ :=
    plift_heq (by rw [P.id1_comp1, P.id1_comp1]) _ _
  hcomp2_id1_right {a b} {f g} _ :=
    plift_heq (by rw [P.comp1_id1, P.comp1_id1]) _ _
  hcomp2_assoc {a b c d} {f₁ g₁ f₂ g₂ f₃ g₃} _ _ _ :=
    plift_heq (by simp only [P.comp1_assoc]) _ _
  interchange _ _ _ _ := rfl

def fromDiscOfTwo (P : TwoCat) : TwoFunctor (discOfTwo P) P where
  onObj a := a
  onMap f := f
  onId1 _ := rfl
  onComp1 _ _ := rfl
  onCell2 {a b} {f g} α := by
    rcases α with ⟨rfl⟩; exact P.id2 f
  onId2 _ := rfl
  onVcomp2 {a b} {f g h} β α := by
    rcases α with ⟨rfl⟩; rcases β with ⟨rfl⟩; exact (P.id2_vcomp2 (P.id2 f)).symm
  onHcomp2 {a b c} {f g} {f' g'} β α := by
    rcases α with ⟨rfl⟩; rcases β with ⟨rfl⟩
    exact heq_of_eq (P.hcomp2_id2 f' f).symm

theorem colimit_locally_discrete {I : SmallCat} {G : TwoDiag I} {P : TwoCat}
    {cP : TwoCocone G P} (hP : IsTwoColimit G P cP)
    (hDisc : ∀ (i : I.Obj) {a b : (G.obj i).Obj} {f g : (G.obj i).Map a b},
      (G.obj i).Cell2 f g → f = g)
    (hSub : ∀ (i : I.Obj) {a b : (G.obj i).Obj} {f : (G.obj i).Map a b}
      (β : (G.obj i).Cell2 f f), β = (G.obj i).id2 f)
    {a b : P.Obj} {f g : P.Map a b} (α : P.Cell2 f g) : f = g := by
  let cD : TwoCocone G (discOfTwo P) :=
    { leg := fun i =>
        { onObj := (cP.leg i).onObj
          onMap := (cP.leg i).onMap
          onId1 := (cP.leg i).onId1
          onComp1 := (cP.leg i).onComp1
          onCell2 := fun β => ⟨congrArg (cP.leg i).onMap (hDisc i β)⟩
          onId2 := fun _ => rfl
          onVcomp2 := fun _ _ => rfl
          onHcomp2 := fun {_ _ _} {_ _} {_ _} _ _ =>
            plift_heq (by dsimp only [discOfTwo]; rw [(cP.leg i).onComp1, (cP.leg i).onComp1]) _ _ }
      comm := fun {i j} h => by
        have hc := cP.comm h
        apply TwoFunctor.ext_pointwise
        · intro x; exact congrFun (congrArg TwoFunctor.onObj hc) x
        · intro x y u; exact TwoFunctor.onMap_heq_of_eq hc u
        · intro x y u v β
          have huv : u = v := hDisc i β
          cases huv
          have hmap := TwoFunctor.onMap_heq_of_eq hc u
          have hobjx : ((cP.leg j).comp (G.map h)).onObj x = (cP.leg i).onObj x :=
            congrFun (congrArg TwoFunctor.onObj hc) x
          have hobjy : ((cP.leg j).comp (G.map h)).onObj y = (cP.leg i).onObj y :=
            congrFun (congrArg TwoFunctor.onObj hc) y
          exact plift_heq (by
            have hcongr : ∀ {x₁ x₂ y₁ y₂ : P.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
                (k₁ : P.Map x₁ y₁) (k₂ : P.Map x₂ y₂), HEq k₁ k₂ → (k₁ = k₁) = (k₂ = k₂) := by
              intro x₁ x₂ y₁ y₂ hx hy k₁ k₂ hk; cases hx; cases hy; cases eq_of_heq hk; rfl
            exact hcongr hobjx hobjy _ _ hmap) _ _ }
  rcases hP (discOfTwo P) cD with ⟨q, hq_comm, _⟩
  have hcomp_id : TwoFunctor.comp (fromDiscOfTwo P) q = TwoFunctor.id P := by
    rcases hP P cP with ⟨idP, _, huniq⟩
    have h1 := huniq (TwoFunctor.comp (fromDiscOfTwo P) q) (fun i => by
      rw [← TwoFunctor.comp_assoc, hq_comm i]
      apply TwoFunctor.ext_pointwise
      · intro _; rfl
      · intro _ _ _; exact HEq.rfl
      · intro x y u v β
        have huv : u = v := hDisc i β
        cases huv
        change HEq (P.id2 ((cP.leg i).onMap u)) ((cP.leg i).onCell2 β)
        rw [hSub i β, (cP.leg i).onId2 u])
    have h2 := huniq (TwoFunctor.id P) (fun i => TwoFunctor.id_comp _)
    exact h1.trans h2.symm
  have hqα : q.onMap f = q.onMap g := (q.onCell2 α).down
  have hf := TwoFunctor.onMap_heq_of_eq hcomp_id f
  have hg := TwoFunctor.onMap_heq_of_eq hcomp_id g
  exact eq_of_heq (hf.symm.trans ((heq_of_eq hqα).trans hg))

def T0Elem : Bool → Type
  | false => Bool
  | true => Unit

def PosetLe : ∀ (b : Bool), T0Elem b → T0Elem b → Prop
  | false, x, y => x = false ∨ y = true
  | true, _, _ => True

theorem PosetLe.refl (b : Bool) (x : T0Elem b) : PosetLe b x x := by
  cases b
  · cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  · trivial

theorem PosetLe.trans {b : Bool} {x y z : T0Elem b}
    (h1 : PosetLe b x y) (h2 : PosetLe b y z) : PosetLe b x z := by
  cases b
  · cases x
    · exact Or.inl rfl
    · cases y
      · rcases h1 with h | h <;> cases h
      · exact h2
  · trivial

structure T0Map (a b : Bool) where
  fn : T0Elem a → T0Elem b
  mono : ∀ {x y : T0Elem a}, PosetLe a x y → PosetLe b (fn x) (fn y)

theorem T0Map.ext {a b : Bool} {f g : T0Map a b} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

def T0Map.id (a : Bool) : T0Map a a where
  fn x := x
  mono h := h

def T0Map.comp {a b c : Bool} (g : T0Map b c) (f : T0Map a b) : T0Map a c where
  fn x := g.fn (f.fn x)
  mono h := g.mono (f.mono h)

def T0Le {a b : Bool} (f g : T0Map a b) : Prop :=
  ∀ x : T0Elem a, PosetLe b (f.fn x) (g.fn x)

def quintetQ : DoubleCat where
  Obj := Bool
  HMap := T0Map
  hid := T0Map.id
  hcomp := T0Map.comp
  hid_hcomp _ := T0Map.ext (fun _ => rfl)
  hcomp_hid _ := T0Map.ext (fun _ => rfl)
  hcomp_assoc _ _ _ := T0Map.ext (fun _ => rfl)
  VMap := T0Map
  vid := T0Map.id
  vcomp := T0Map.comp
  vid_vcomp _ := T0Map.ext (fun _ => rfl)
  vcomp_vid _ := T0Map.ext (fun _ => rfl)
  vcomp_assoc _ _ _ := T0Map.ext (fun _ => rfl)
  Cell t bt l r := PLift (T0Le (T0Map.comp r t) (T0Map.comp bt l))
  idv f := ⟨fun x => PosetLe.refl _ (f.fn x)⟩
  vcomp2 {_ _ _ _ _ _} {_ _ _ l₁ _ _ r₂} β α :=
    ⟨fun x => PosetLe.trans (r₂.mono (α.down x)) (β.down (l₁.fn x))⟩
  idv_vcomp2 _ := HEq.rfl
  vcomp2_idv _ := HEq.rfl
  vcomp2_assoc _ _ _ := HEq.rfl
  idh u := ⟨fun x => PosetLe.refl _ (u.fn x)⟩
  hcomp2 {_ _ _ _ _ _} {t₁ _ _ b₂ _ _ _} β α :=
    ⟨fun x => PosetLe.trans (β.down (t₁.fn x)) (b₂.mono (α.down x))⟩
  idh_hcomp2 _ := HEq.rfl
  hcomp2_idh _ := HEq.rfl
  hcomp2_assoc _ _ _ := HEq.rfl
  idv_hid _ := rfl
  idv_hcomp _ _ := rfl
  idh_vcomp _ _ := rfl
  interchange _ _ _ _ := rfl

def arrToT0 : ∀ {a b : Bool}, arrowCat.Hom a b → T0Map a b
  | false, false, _ => T0Map.id false
  | false, true, _ => { fn := fun _ => (), mono := fun _ => trivial }
  | true, false, h => False.elim (by rcases h.down with h1 | h1 <;> cases h1)
  | true, true, _ => T0Map.id true

def arrOpToT0 : ∀ {a b : Bool}, arrowCat.Hom b a → T0Map a b
  | false, false, _ => T0Map.id false
  | true, false, _ => { fn := fun _ => true, mono := fun _ => Or.inr rfl }
  | false, true, h => False.elim (by rcases h.down with h1 | h1 <;> cases h1)
  | true, true, _ => T0Map.id true

theorem arrToT0_comp {a b c : Bool} (g : arrowCat.Hom b c) (f : arrowCat.Hom a b) :
    arrToT0 (arrowCat.comp g f) = T0Map.comp (arrToT0 g) (arrToT0 f) := by
  cases a <;> cases b <;> cases c
  · rfl
  · rfl
  · rcases g.down with h | h <;> cases h
  · rfl
  · rcases f.down with h | h <;> cases h
  · rcases f.down with h | h <;> cases h
  · rcases g.down with h | h <;> cases h
  · rfl

theorem arrOpToT0_comp {a b c : Bool} (g : arrowCat.Hom c b) (f : arrowCat.Hom b a) :
    arrOpToT0 (arrowCat.comp f g) = T0Map.comp (arrOpToT0 g) (arrOpToT0 f) := by
  cases a <;> cases b <;> cases c
  · rfl
  · rcases g.down with h | h <;> cases h
  · rcases f.down with h | h <;> cases h
  · rcases f.down with h | h <;> cases h
  · rfl
  · rcases g.down with h | h <;> cases h
  · rfl
  · rfl

def sqToQ : DoubleFunctor (sqDoubleCat arrowCat) quintetQ where
  onObj a := a
  onHMap := arrToT0
  onHid a := by cases a <;> rfl
  onHcomp {a b c} g f := by
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · rcases g.down with h | h <;> cases h
    · rfl
    · rcases f.down with h | h <;> cases h
    · rcases f.down with h | h <;> cases h
    · rcases g.down with h | h <;> cases h
    · rfl
  onVMap := arrToT0
  onVid a := by cases a <;> rfl
  onVcomp {a b c} v u := by
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · rcases v.down with h | h <;> cases h
    · rfl
    · rcases u.down with h | h <;> cases h
    · rcases u.down with h | h <;> cases h
    · rcases v.down with h | h <;> cases h
    · rfl
  onCell {a b c d} {t bt l r} _ := ⟨by
    intro x
    cases a <;> cases b <;> cases c <;> cases d
    · exact PosetLe.refl false x
    · trivial
    · rcases bt.down with h | h <;> cases h
    · trivial
    · rcases r.down with h | h <;> cases h
    · trivial
    · rcases r.down with h | h <;> cases h
    · trivial
    · rcases l.down with h | h <;> cases h
    · trivial
    · rcases bt.down with h | h <;> cases h
    · trivial
    · rcases l.down with h | h <;> cases h
    · trivial
    · rcases r.down with h | h <;> cases h
    · trivial⟩
  onIdv {a b} _ := by cases a <;> cases b <;> exact HEq.rfl
  onVcomp2 {_ _ _ _ _ _} {_ _ _ l₁ r₁ l₂ r₂} _ _ :=
    plift_heq (by dsimp only [quintetQ, sqDoubleCat, sqHopDoubleCat]; rw [arrToT0_comp l₂ l₁, arrToT0_comp r₂ r₁]) _ _
  onIdh {a c} _ := by cases a <;> cases c <;> exact HEq.rfl
  onHcomp2 {_ _ _ _ _ _} {t₁ t₂ b₁ b₂ _ _ _} _ _ :=
    plift_heq (by dsimp only [quintetQ, sqDoubleCat]; rw [arrToT0_comp t₂ t₁, arrToT0_comp b₂ b₁]) _ _

def sqHopToQ : DoubleFunctor (sqHopDoubleCat arrowCat) quintetQ where
  onObj a := a
  onHMap := arrOpToT0
  onHid a := by cases a <;> rfl
  onHcomp {a b c} g f := by
    cases a <;> cases b <;> cases c
    · rfl
    · rcases g.down with h | h <;> cases h
    · rcases f.down with h | h <;> cases h
    · rcases f.down with h | h <;> cases h
    · rfl
    · rcases g.down with h | h <;> cases h
    · rfl
    · rfl
  onVMap := arrToT0
  onVid a := by cases a <;> rfl
  onVcomp {a b c} v u := by
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · rcases v.down with h | h <;> cases h
    · rfl
    · rcases u.down with h | h <;> cases h
    · rcases u.down with h | h <;> cases h
    · rcases v.down with h | h <;> cases h
    · rfl
  onCell {a b c d} {t bt l r} _ := ⟨by
    intro x
    cases a <;> cases b <;> cases c <;> cases d
    · exact PosetLe.refl false x
    · trivial
    · exact Or.inr rfl
    · trivial
    · rcases r.down with h | h <;> cases h
    · trivial
    · rcases r.down with h | h <;> cases h
    · trivial
    · rcases l.down with h | h <;> cases h
    · trivial
    · exact Or.inr rfl
    · trivial
    · rcases l.down with h | h <;> cases h
    · trivial
    · rcases r.down with h | h <;> cases h
    · trivial⟩
  onIdv {a b} _ := by cases a <;> cases b <;> exact HEq.rfl
  onVcomp2 {_ _ _ _ _ _} {_ _ _ l₁ r₁ l₂ r₂} _ _ :=
    plift_heq (by dsimp only [quintetQ, sqDoubleCat, sqHopDoubleCat]; rw [arrToT0_comp l₂ l₁, arrToT0_comp r₂ r₁]) _ _
  onIdh {a c} _ := by cases a <;> cases c <;> exact HEq.rfl
  onHcomp2 {_ _ _ _ _ _} {t₁ t₂ b₁ b₂ _ _ _} _ _ :=
    plift_heq (by dsimp only [quintetQ, sqHopDoubleCat]; rw [arrOpToT0_comp t₂ t₁, arrOpToT0_comp b₂ b₁]) _ _

theorem sqToQ_comm_v :
    DoubleFunctor.comp sqToQ (vToSq arrowCat) =
    DoubleFunctor.comp sqHopToQ (vToSqHop arrowCat) := by
  apply DoubleFunctor.ext_pointwise
  · intro a; cases a <;> rfl
  · intro a b f
    rcases f with ⟨rfl⟩
    cases a <;> exact HEq.rfl
  · intro a b u
    cases a <;> cases b <;> exact HEq.rfl
  · intro a b c d t bt l r _
    rcases t with ⟨rfl⟩; rcases bt with ⟨rfl⟩
    cases a <;> cases c <;> exact HEq.rfl

theorem part3_non_example_arrow :
    let F := doubleSpanDiag (vDoubleCat arrowCat) (sqDoubleCat arrowCat) (sqHopDoubleCat arrowCat)
      (vToSq arrowCat) (vToSqHop arrowCat)
    ∀ (B : DoubleCat) (cB : DoubleCocone F B)
      (P : TwoCat) (cP : TwoCocone (uDiag F) P),
      IsDoubleColimit F B cB →
      IsTwoColimit (uDiag F) P cP →
      ∀ (m : TwoFunctor P (u B)),
        (∀ i : SpanObj, TwoFunctor.comp m (cP.leg i) = uFunctor (cB.leg i)) →
        ¬ IsTwoEquiv m := by
  intro F B cB P cP hB hP m hm hEquiv
  let cQ : DoubleCocone F quintetQ :=
    { leg := fun x => match x with
        | SpanObj.apex => DoubleFunctor.comp sqToQ (vToSq arrowCat)
        | SpanObj.left => sqToQ
        | SpanObj.right => sqHopToQ
      comm := fun {x y} h => by
        cases h with
        | id _ =>
          cases x
          · exact DoubleFunctor.comp_id _
          · exact DoubleFunctor.comp_id _
          · exact DoubleFunctor.comp_id _
        | toLeft => rfl
        | toRight => exact sqToQ_comm_v.symm }
  rcases hB quintetQ cQ with ⟨Φ, hΦ_comm, _⟩
  let arr : arrowCat.Hom false true := ⟨Or.inl rfl⟩
  let sq1 : (sqDoubleCat arrowCat).Cell ((sqDoubleCat arrowCat).hid false) arr
      ((sqDoubleCat arrowCat).vid false) arr := ⟨rfl⟩
  let sq2 : (sqHopDoubleCat arrowCat).Cell ((sqHopDoubleCat arrowCat).hid false) arr
      arr ((sqHopDoubleCat arrowCat).vid false) := ⟨rfl⟩
  have hcommL : DoubleFunctor.comp (cB.leg SpanObj.left) (vToSq arrowCat) = cB.leg SpanObj.apex :=
    cB.comm SpanHom.toLeft
  have hcommR : DoubleFunctor.comp (cB.leg SpanObj.right) (vToSqHop arrowCat) = cB.leg SpanObj.apex :=
    cB.comm SpanHom.toRight
  have hL0 : (cB.leg SpanObj.left).onObj false = (cB.leg SpanObj.apex).onObj false :=
    congrFun (congrArg DoubleFunctor.onObj hcommL) false
  have hR0 : (cB.leg SpanObj.right).onObj false = (cB.leg SpanObj.apex).onObj false :=
    congrFun (congrArg DoubleFunctor.onObj hcommR) false
  have hL1 : (cB.leg SpanObj.left).onObj true = (cB.leg SpanObj.apex).onObj true :=
    congrFun (congrArg DoubleFunctor.onObj hcommL) true
  have hR1 : (cB.leg SpanObj.right).onObj true = (cB.leg SpanObj.apex).onObj true :=
    congrFun (congrArg DoubleFunctor.onObj hcommR) true
  have hmL : HEq ((cB.leg SpanObj.left).onVMap arr) ((cB.leg SpanObj.apex).onVMap arr) :=
    DoubleFunctor.onVMap_heq_of_eq hcommL arr
  have hmR : HEq ((cB.leg SpanObj.right).onVMap arr) ((cB.leg SpanObj.apex).onVMap arr) :=
    DoubleFunctor.onVMap_heq_of_eq hcommR arr
  have hmP_L : TwoFunctor.comp m (cP.leg SpanObj.left) = uFunctor (cB.leg SpanObj.left) := hm SpanObj.left
  have hmP_R : TwoFunctor.comp m (cP.leg SpanObj.right) = uFunctor (cB.leg SpanObj.right) := hm SpanObj.right
  have hmP_A : TwoFunctor.comp m (cP.leg SpanObj.apex) = uFunctor (cB.leg SpanObj.apex) := hm SpanObj.apex
  have hP_commL : TwoFunctor.comp (cP.leg SpanObj.left) (uFunctor (vToSq arrowCat)) = cP.leg SpanObj.apex :=
    cP.comm SpanHom.toLeft
  have hP_commR : TwoFunctor.comp (cP.leg SpanObj.right) (uFunctor (vToSqHop arrowCat)) = cP.leg SpanObj.apex :=
    cP.comm SpanHom.toRight
  have hPL0 : (cP.leg SpanObj.left).onObj false = (cP.leg SpanObj.apex).onObj false :=
    congrFun (congrArg TwoFunctor.onObj hP_commL) false
  have hPR0 : (cP.leg SpanObj.right).onObj false = (cP.leg SpanObj.apex).onObj false :=
    congrFun (congrArg TwoFunctor.onObj hP_commR) false
  have hPL1 : (cP.leg SpanObj.left).onObj true = (cP.leg SpanObj.apex).onObj true :=
    congrFun (congrArg TwoFunctor.onObj hP_commL) true
  have hPR1 : (cP.leg SpanObj.right).onObj true = (cP.leg SpanObj.apex).onObj true :=
    congrFun (congrArg TwoFunctor.onObj hP_commR) true
  let xP : P.Obj := (cP.leg SpanObj.apex).onObj false
  let yP : P.Obj := (cP.leg SpanObj.apex).onObj true
  let p_top : P.Map xP xP := P.id1 xP
  have hcastMap : ∀ {x₁ x₂ y₁ y₂ : P.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂) (u : P.Map x₁ y₁),
      ∃ v : P.Map x₂ y₂, HEq v u := by
    intro x₁ x₂ y₁ y₂ h1 h2 u; cases h1; cases h2; exact ⟨u, HEq.rfl⟩
  rcases hcastMap hPL0 hPL1 ((cP.leg SpanObj.left).onMap arr) with ⟨pL, hpL⟩
  rcases hcastMap hPR1 hPR0 ((cP.leg SpanObj.right).onMap arr) with ⟨pR, hpR⟩
  let p_bot : P.Map xP xP := P.comp1 pR pL
  have h_m_xP : m.onObj xP = (cB.leg SpanObj.apex).onObj false :=
    congrFun (congrArg TwoFunctor.onObj hmP_A) false
  have h_m_yP : m.onObj yP = (cB.leg SpanObj.apex).onObj true :=
    congrFun (congrArg TwoFunctor.onObj hmP_A) true
  have hm_pL : HEq (m.onMap pL) ((cB.leg SpanObj.left).onHMap arr) := by
    have hcong : ∀ {x₁ x₂ y₁ y₂ : P.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂)
        (u : P.Map x₁ y₁) (v : P.Map x₂ y₂), HEq u v → HEq (m.onMap u) (m.onMap v) := by
      intro x₁ x₂ y₁ y₂ h1 h2 u v huv; cases h1; cases h2; cases eq_of_heq huv; exact HEq.rfl
    exact (hcong hPL0.symm hPL1.symm pL _ hpL).trans (TwoFunctor.onMap_heq_of_eq hmP_L arr)
  have hm_pR : HEq (m.onMap pR) ((cB.leg SpanObj.right).onHMap arr) := by
    have hcong : ∀ {x₁ x₂ y₁ y₂ : P.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂)
        (u : P.Map x₁ y₁) (v : P.Map x₂ y₂), HEq u v → HEq (m.onMap u) (m.onMap v) := by
      intro x₁ x₂ y₁ y₂ h1 h2 u v huv; cases h1; cases h2; cases eq_of_heq huv; exact HEq.rfl
    exact (hcong hPR1.symm hPR0.symm pR _ hpR).trans (TwoFunctor.onMap_heq_of_eq hmP_R arr)
  have hη_exists : ∃ η : (u B).Cell2 (m.onMap p_top) (m.onMap p_bot), True := by
    have hcell_compose : ∀ {x0 y0 xL yL xR yR : B.Obj}
        (hxL : xL = x0) (hyL : yL = y0) (hxR : xR = x0) (hyR : yR = y0)
        {tL : B.HMap xL xL} {bL : B.HMap xL yL} {lL : B.VMap xL xL} {mL : B.VMap xL yL}
        {tR : B.HMap xR xR} {bR : B.HMap yR xR} {mR : B.VMap xR yR} {rR : B.VMap xR xR}
        {mA : B.VMap x0 y0}
        (htL : tL = B.hid xL) (hlL : lL = B.vid xL)
        (htR : tR = B.hid xR) (hrR : rR = B.vid xR)
        (hmL' : HEq mL mA) (hmR' : HEq mR mA)
        (c1 : B.Cell tL bL lL mL) (c2 : B.Cell tR bR mR rR)
        {mx0 my0 : B.Obj} (hmx : mx0 = x0) (hmy : my0 = y0)
        {fL : B.HMap mx0 my0} {fR : B.HMap my0 mx0}
        (hfL : HEq fL bL) (hfR : HEq fR bR),
        ∃ η : B.Cell (B.hid mx0) (B.hcomp fR fL) (B.vid mx0) (B.vid mx0), True := by
      intro x0 y0 xL yL xR yR hxL hyL hxR hyR tL bL lL mL tR bR mR rR mA
        htL hlL htR hrR hmL' hmR' c1 c2 mx0 my0 hmx hmy fL fR hfL hfR
      cases hxL; cases hyL; cases hxR; cases hyR; cases hmx; cases hmy
      cases htL; cases hlL; cases htR; cases hrR
      cases eq_of_heq hmL'; cases eq_of_heq hmR'
      cases eq_of_heq hfL; cases eq_of_heq hfR
      exact ⟨castCell (B.hid_hcomp (B.hid x0)) rfl rfl rfl (B.hcomp2 c2 c1), trivial⟩
    rcases hcell_compose hL0 hL1 hR0 hR1
      ((cB.leg SpanObj.left).onHid false) ((cB.leg SpanObj.left).onVid false)
      ((cB.leg SpanObj.right).onHid false) ((cB.leg SpanObj.right).onVid false)
      hmL hmR ((cB.leg SpanObj.left).onCell sq1) ((cB.leg SpanObj.right).onCell sq2)
      h_m_xP h_m_yP hm_pL hm_pR with ⟨η0, _⟩
    refine ⟨castCell (m.onId1 xP).symm (m.onComp1 pR pL).symm rfl rfl η0, trivial⟩
  rcases hη_exists with ⟨η, _⟩
  rcases hEquiv.2.2 η with ⟨α, _, _⟩
  have hp_eq : p_top = p_bot := by
    apply colimit_locally_discrete hP
    · intro i a b f g β
      cases i
      · rcases f with ⟨rfl⟩; rcases g with ⟨_⟩; rfl
      · exact β.down
      · exact β.down
    · intro i a b f β
      cases i
      · rcases f with ⟨rfl⟩; rfl
      · rfl
      · rfl
    · exact α
  -- Apply `Φ ∘ m` to `p_top = p_bot` to get `id_Bool = constTrue_Bool`!
  have hΦ_m_eq : Φ.onHMap (m.onMap p_top) = Φ.onHMap (m.onMap p_bot) := by
    rw [hp_eq]
  have hΦL : DoubleFunctor.comp Φ (cB.leg SpanObj.left) = sqToQ := hΦ_comm SpanObj.left
  have hΦR : DoubleFunctor.comp Φ (cB.leg SpanObj.right) = sqHopToQ := hΦ_comm SpanObj.right
  have hΦA : DoubleFunctor.comp Φ (cB.leg SpanObj.apex) = DoubleFunctor.comp sqToQ (vToSq arrowCat) :=
    hΦ_comm SpanObj.apex
  have hΦ_xP : Φ.onObj (m.onObj xP) = false := by
    rw [h_m_xP]
    exact congrFun (congrArg DoubleFunctor.onObj hΦA) false
  have hΦ_yP : Φ.onObj (m.onObj yP) = true := by
    rw [h_m_yP]
    exact congrFun (congrArg DoubleFunctor.onObj hΦA) true
  have hΦ_top : HEq (Φ.onHMap (m.onMap p_top)) (T0Map.id false) := by
    have h1 : Φ.onHMap (m.onMap p_top) = quintetQ.hid (Φ.onObj (m.onObj xP)) := by
      exact (congrArg Φ.onHMap (m.onId1 xP)).trans (Φ.onHid (m.onObj xP))
    rw [h1]
    generalize Φ.onObj (m.onObj xP) = b at hΦ_xP ⊢
    cases hΦ_xP
    exact HEq.rfl
  have hΦ_pL : HEq (Φ.onHMap (m.onMap pL)) (arrToT0 arr) := by
    have hcong : ∀ {x₁ x₂ y₁ y₂ : B.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂)
        (u : B.HMap x₁ y₁) (v : B.HMap x₂ y₂), HEq u v → HEq (Φ.onHMap u) (Φ.onHMap v) := by
      intro x₁ x₂ y₁ y₂ h1 h2 u v huv; cases h1; cases h2; cases eq_of_heq huv; exact HEq.rfl
    have h2 : HEq (Φ.onHMap ((cB.leg SpanObj.left).onHMap arr)) (arrToT0 arr) :=
      DoubleFunctor.onHMap_heq_of_eq hΦL arr
    exact (hcong (h_m_xP.trans hL0.symm) (h_m_yP.trans hL1.symm) _ _ hm_pL).trans h2
  have hΦ_pR : HEq (Φ.onHMap (m.onMap pR)) (arrOpToT0 arr) := by
    have hcong : ∀ {x₁ x₂ y₁ y₂ : B.Obj} (h1 : x₁ = x₂) (h2 : y₁ = y₂)
        (u : B.HMap x₁ y₁) (v : B.HMap x₂ y₂), HEq u v → HEq (Φ.onHMap u) (Φ.onHMap v) := by
      intro x₁ x₂ y₁ y₂ h1 h2 u v huv; cases h1; cases h2; cases eq_of_heq huv; exact HEq.rfl
    have h2 : HEq (Φ.onHMap ((cB.leg SpanObj.right).onHMap arr)) (arrOpToT0 arr) :=
      DoubleFunctor.onHMap_heq_of_eq hΦR arr
    exact (hcong (h_m_yP.trans hR1.symm) (h_m_xP.trans hR0.symm) _ _ hm_pR).trans h2
  have hΦ_bot : HEq (Φ.onHMap (m.onMap p_bot)) (T0Map.comp (arrOpToT0 arr) (arrToT0 arr)) := by
    have h1 : Φ.onHMap (m.onMap p_bot) =
        quintetQ.hcomp (Φ.onHMap (m.onMap pR)) (Φ.onHMap (m.onMap pL)) := by
      exact (congrArg Φ.onHMap (m.onComp1 pR pL)).trans (Φ.onHcomp (m.onMap pR) (m.onMap pL))
    rw [h1]
    have hcong : ∀ {x₁ x₂ y₁ y₂ : Bool} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (u₁ : T0Map x₁ y₁) (u₂ : T0Map x₂ y₂) (v₁ : T0Map y₁ x₁) (v₂ : T0Map y₂ x₂),
        HEq u₁ u₂ → HEq v₁ v₂ → HEq (T0Map.comp v₁ u₁) (T0Map.comp v₂ u₂) := by
      intro x₁ x₂ y₁ y₂ hx hy u₁ u₂ v₁ v₂ hu hv
      cases hx; cases hy; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
    exact hcong hΦ_xP hΦ_yP _ _ _ _ hΦ_pL hΦ_pR
  have hcontra : T0Map.id false = T0Map.comp (arrOpToT0 arr) (arrToT0 arr) :=
    eq_of_heq (hΦ_top.symm.trans ((heq_of_eq hΦ_m_eq).trans hΦ_bot))
  have hfalse_eq_true : (T0Map.id false).fn false = (T0Map.comp (arrOpToT0 arr) (arrToT0 arr)).fn false :=
    congrArg (fun k => k.fn false) hcontra
  cases hfalse_eq_true

end Part3_NonExample

section Part4_SharpObstruction

inductive M4 : Type
  | one
  | x
  | y
  | zero
  deriving DecidableEq

def M4.mul : M4 → M4 → M4
  | M4.one, a => a
  | a, M4.one => a
  | M4.x, M4.x => M4.x
  | M4.y, M4.y => M4.y
  | _, _ => M4.zero

theorem M4.one_mul (a : M4) : M4.mul M4.one a = a := by cases a <;> rfl
theorem M4.mul_one (a : M4) : M4.mul a M4.one = a := by cases a <;> rfl
theorem M4.mul_assoc (c b a : M4) : M4.mul c (M4.mul b a) = M4.mul (M4.mul c b) a := by
  cases c <;> cases b <;> cases a <;> rfl

def M4.act : Bool → M4 → M4
  | false, a => a
  | true, M4.one => M4.one
  | true, M4.x => M4.y
  | true, M4.y => M4.x
  | true, M4.zero => M4.zero

theorem M4.act_mul (u : Bool) (b a : M4) :
    M4.act u (M4.mul b a) = M4.mul (M4.act u b) (M4.act u a) := by
  cases u <;> cases b <;> cases a <;> rfl

theorem M4.act_act (u v : Bool) (a : M4) :
    M4.act u (M4.act v a) = M4.act (xor u v) a := by
  cases u <;> cases v <;> cases a <;> rfl

def obsC0 : TwoCat where
  Obj := Unit
  Map _ _ := M4
  id1 _ := M4.one
  comp1 := M4.mul
  id1_comp1 := M4.one_mul
  comp1_id1 := M4.mul_one
  comp1_assoc := M4.mul_assoc
  Cell2 f g := PLift (f = g)
  id2 _ := ⟨rfl⟩
  vcomp2 β α := ⟨α.down.trans β.down⟩
  id2_vcomp2 _ := rfl
  vcomp2_id2 _ := rfl
  vcomp2_assoc _ _ _ := rfl
  hcomp2 β α := ⟨congrArg₂ M4.mul β.down α.down⟩
  hcomp2_id2 _ _ := rfl
  hcomp2_id1_left {a b} {f g} _ := plift_heq (by rw [M4.one_mul, M4.one_mul]) _ _
  hcomp2_id1_right {a b} {f g} _ := plift_heq (by rw [M4.mul_one, M4.mul_one]) _ _
  hcomp2_assoc {a b c d} {f₁ g₁ f₂ g₂ f₃ g₃} _ _ _ :=
    plift_heq (by simp only [M4.mul_assoc]) _ _
  interchange _ _ _ _ := rfl

def T2Rel (f g : M4) : Prop :=
  f = g ∨ (f = M4.y ∧ g = M4.zero)

theorem T2Rel.trans {f g h : M4} (h1 : T2Rel f g) (h2 : T2Rel g h) : T2Rel f h := by
  rcases h1 with rfl | ⟨rfl, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨hc, _⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · cases hc

theorem T2Rel.mul {f g f' g' : M4} (h1 : T2Rel f g) (h2 : T2Rel f' g') :
    T2Rel (M4.mul f' f) (M4.mul g' g) := by
  rcases h1 with rfl | ⟨rfl, rfl⟩
  · rcases h2 with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · cases f <;> simp [M4.mul, T2Rel]
  · rcases h2 with rfl | ⟨rfl, rfl⟩
    · cases f' <;> simp [M4.mul, T2Rel]
    · simp [M4.mul, T2Rel]

def obsT2 : TwoCat where
  Obj := Unit
  Map _ _ := M4
  id1 _ := M4.one
  comp1 := M4.mul
  id1_comp1 := M4.one_mul
  comp1_id1 := M4.mul_one
  comp1_assoc := M4.mul_assoc
  Cell2 f g := PLift (T2Rel f g)
  id2 _ := ⟨Or.inl rfl⟩
  vcomp2 β α := ⟨T2Rel.trans α.down β.down⟩
  id2_vcomp2 _ := rfl
  vcomp2_id2 _ := rfl
  vcomp2_assoc _ _ _ := rfl
  hcomp2 β α := ⟨T2Rel.mul α.down β.down⟩
  hcomp2_id2 _ _ := rfl
  hcomp2_id1_left {a b} {f g} _ := plift_heq (by rw [M4.one_mul, M4.one_mul]) _ _
  hcomp2_id1_right {a b} {f g} _ := plift_heq (by rw [M4.mul_one, M4.mul_one]) _ _
  hcomp2_assoc {a b c d} {f₁ g₁ f₂ g₂ f₃ g₃} _ _ _ :=
    plift_heq (by simp only [M4.mul_assoc]) _ _
  interchange _ _ _ _ := rfl

def obsD1 : DoubleCat where
  Obj := Unit
  HMap _ _ := M4
  hid _ := M4.one
  hcomp := M4.mul
  hid_hcomp := M4.one_mul
  hcomp_hid := M4.mul_one
  hcomp_assoc := M4.mul_assoc
  VMap _ _ := Bool
  vid _ := false
  vcomp := xor
  vid_vcomp u := by cases u <;> rfl
  vcomp_vid u := by cases u <;> rfl
  vcomp_assoc w v u := by cases w <;> cases v <;> cases u <;> rfl
  Cell t bt l r := PLift (l = r ∧ M4.act l t = bt)
  idv _ := ⟨rfl, rfl⟩
  vcomp2 {_ _ _ _ _ _} {_ _ _ l₁ _ _ r₂} β α :=
    ⟨by rw [α.down.1, β.down.1], by rw [← M4.act_act, α.down.2, β.down.2]⟩
  idv_vcomp2 {a b c d} {t bt l r} _ :=
    plift_heq (by cases l <;> cases r <;> rfl) _ _
  vcomp2_idv {a b c d} {t bt l r} _ :=
    plift_heq (by cases l <;> cases r <;> rfl) _ _
  vcomp2_assoc {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄} {h₁ h₂ h₃ h₄} {l₁ r₁ l₂ r₂ l₃ r₃} _ _ _ :=
    plift_heq (by cases l₁ <;> cases l₂ <;> cases l₃ <;> cases r₁ <;> cases r₂ <;> cases r₃ <;> rfl) _ _
  idh u := ⟨rfl, by cases u <;> rfl⟩
  hcomp2 {_ _ _ _ _ _} {t₁ _ _ b₂ _ _ _} β α :=
    ⟨α.down.1.trans β.down.1, by rw [M4.act_mul, α.down.2, α.down.1, β.down.2]⟩
  idh_hcomp2 {a b c d} {t bt l r} _ :=
    plift_heq (by rw [M4.one_mul, M4.one_mul]) _ _
  hcomp2_idh {a b c d} {t bt l r} _ :=
    plift_heq (by rw [M4.mul_one, M4.mul_one]) _ _
  hcomp2_assoc {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄} {t₁ t₂ t₃ bt₁ bt₂ bt₃} {v₁ v₂ v₃ v₄} _ _ _ :=
    plift_heq (by simp only [M4.mul_assoc]) _ _
  idv_hid _ := rfl
  idv_hcomp _ _ := rfl
  idh_vcomp _ _ := rfl
  interchange _ _ _ _ := rfl

def obsF1 : DoubleFunctor (incl obsC0) obsD1 where
  onObj _ := ()
  onHMap f := f
  onHid _ := rfl
  onHcomp _ _ := rfl
  onVMap _ := false
  onVid _ := rfl
  onVcomp _ _ := rfl
  onCell {a b c d} {t bt l r} α := by
    rcases l with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact ⟨rfl, α.down⟩
  onIdv _ := HEq.rfl
  onVcomp2 {a b c d e f0} {t m bt l₁ r₁ l₂ r₂} _ _ := by
    rcases l₁ with ⟨rfl⟩; rcases r₁ with ⟨rfl⟩; rcases l₂ with ⟨rfl⟩; rcases r₂ with ⟨rfl⟩
    exact HEq.rfl
  onIdh {a c} u := by rcases u with ⟨rfl⟩; exact HEq.rfl
  onHcomp2 {a b c d e f0} {t₁ t₂ b₁ b₂ l m r} _ _ := by
    rcases l with ⟨rfl⟩; rcases m with ⟨rfl⟩; rcases r with ⟨rfl⟩
    exact HEq.rfl

def obsF2 : DoubleFunctor (incl obsC0) (incl obsT2) :=
  inclFunctor
    { onObj := fun _ => ()
      onMap := fun f => f
      onId1 := fun _ => rfl
      onComp1 := fun _ _ => rfl
      onCell2 := fun α => ⟨Or.inl α.down⟩
      onId2 := fun _ => rfl
      onVcomp2 := fun _ _ => rfl
      onHcomp2 := fun _ _ => HEq.rfl }

def uObsD1ToT2 : TwoFunctor (u obsD1) obsT2 where
  onObj _ := ()
  onMap f := f
  onId1 _ := rfl
  onComp1 _ _ := rfl
  onCell2 α := ⟨Or.inl α.down.2⟩
  onId2 _ := rfl
  onVcomp2 _ _ := rfl
  onHcomp2 _ _ := HEq.rfl

theorem part4_sharp_obstruction :
    ∃ (C₀ T₂ : TwoCat) (D₁ : DoubleCat)
      (f₁ : DoubleFunctor (incl C₀) D₁) (f₂ : DoubleFunctor (incl C₀) (incl T₂)),
      (∀ y : D₁.Obj, ∃ x : C₀.Obj, f₁.onObj x = y ∧ ∀ x', f₁.onObj x' = y → x' = x) ∧
      (∀ y : T₂.Obj, ∃ x : C₀.Obj, f₂.onObj x = y ∧ ∀ x', f₂.onObj x' = y → x' = x) ∧
      let F := doubleSpanDiag (incl C₀) D₁ (incl T₂) f₁ f₂
      ∀ (B : DoubleCat) (cB : DoubleCocone F B)
        (P : TwoCat) (cP : TwoCocone (uDiag F) P),
        IsDoubleColimit F B cB →
        IsTwoColimit (uDiag F) P cP →
        ∀ (m : TwoFunctor P (u B)),
          (∀ i : SpanObj, TwoFunctor.comp m (cP.leg i) = uFunctor (cB.leg i)) →
          ¬ IsTwoEquiv m := by
  refine ⟨obsC0, obsT2, obsD1, obsF1, obsF2, ?_, ?_, ?_⟩
  · intro y; cases y; exact ⟨(), rfl, fun x' _ => by cases x'; rfl⟩
  · intro y; cases y; exact ⟨(), rfl, fun x' _ => by cases x'; rfl⟩
  · intro F B cB P cP _ hP m hm hEquiv
    -- Build cocone `cT2 : TwoCocone (uDiag F) obsT2`
    let cT2 : TwoCocone (uDiag F) obsT2 :=
      { leg := fun x => match x with
          | SpanObj.apex => TwoFunctor.comp uObsD1ToT2 (uFunctor obsF1)
          | SpanObj.left => uObsD1ToT2
          | SpanObj.right => (unitIso obsT2).toFun
        comm := fun {x y} h => by
          cases h with
          | id _ =>
            cases x
            · exact TwoFunctor.comp_id _
            · exact TwoFunctor.comp_id _
            · exact TwoFunctor.comp_id _
          | toLeft => rfl
          | toRight =>
            apply TwoFunctor.ext_pointwise
            · intro _; rfl
            · intro _ _ _; exact HEq.rfl
            · intro _ _ _ _ _; exact HEq.rfl }
    rcases hP obsT2 cT2 with ⟨q, hq_comm, _⟩
    -- Build 2-cell `γ` in `u B` from `M4.x` to `M4.zero` via vertical composition:
    -- `α₁ : x => y` (vertical `true` in `obsD1`),
    -- `β  : y => zero` (vertical `rfl` in `incl obsT2`),
    -- `α₂ : zero => zero` (vertical `true` in `obsD1`).
    let α₁ : obsD1.Cell (a := ()) (b := ()) (c := ()) (d := ()) M4.x M4.y true true := ⟨rfl, rfl⟩
    let β  : (incl obsT2).Cell (a := ()) (b := ()) (c := ()) (d := ()) M4.y M4.zero ⟨rfl⟩ ⟨rfl⟩ :=
      ⟨Or.inr ⟨rfl, rfl⟩⟩
    let α₂ : obsD1.Cell (a := ()) (b := ()) (c := ()) (d := ()) M4.zero M4.zero true true := ⟨rfl, rfl⟩
    have hcommL : DoubleFunctor.comp (cB.leg SpanObj.left) obsF1 = cB.leg SpanObj.apex :=
      cB.comm SpanHom.toLeft
    have hcommR : DoubleFunctor.comp (cB.leg SpanObj.right) obsF2 = cB.leg SpanObj.apex :=
      cB.comm SpanHom.toRight
    have hL0 : (cB.leg SpanObj.left).onObj () = (cB.leg SpanObj.apex).onObj () :=
      congrFun (congrArg DoubleFunctor.onObj hcommL) ()
    have hR0 : (cB.leg SpanObj.right).onObj () = (cB.leg SpanObj.apex).onObj () :=
      congrFun (congrArg DoubleFunctor.onObj hcommR) ()
    have hLx : HEq ((cB.leg SpanObj.left).onHMap (a := ()) (b := ()) M4.x)
        ((cB.leg SpanObj.apex).onHMap (a := ()) (b := ()) M4.x) :=
      DoubleFunctor.onHMap_heq_of_eq hcommL M4.x
    have hLy : HEq ((cB.leg SpanObj.left).onHMap (a := ()) (b := ()) M4.y)
        ((cB.leg SpanObj.apex).onHMap (a := ()) (b := ()) M4.y) :=
      DoubleFunctor.onHMap_heq_of_eq hcommL M4.y
    have hLz : HEq ((cB.leg SpanObj.left).onHMap (a := ()) (b := ()) M4.zero)
        ((cB.leg SpanObj.apex).onHMap (a := ()) (b := ()) M4.zero) :=
      DoubleFunctor.onHMap_heq_of_eq hcommL M4.zero
    have hRy : HEq ((cB.leg SpanObj.right).onHMap (a := ()) (b := ()) M4.y)
        ((cB.leg SpanObj.apex).onHMap (a := ()) (b := ()) M4.y) :=
      DoubleFunctor.onHMap_heq_of_eq hcommR M4.y
    have hRz : HEq ((cB.leg SpanObj.right).onHMap (a := ()) (b := ()) M4.zero)
        ((cB.leg SpanObj.apex).onHMap (a := ()) (b := ()) M4.zero) :=
      DoubleFunctor.onHMap_heq_of_eq hcommR M4.zero
    have hmA : TwoFunctor.comp m (cP.leg SpanObj.apex) = uFunctor (cB.leg SpanObj.apex) :=
      hm SpanObj.apex
    have hm_obj : m.onObj ((cP.leg SpanObj.apex).onObj ()) = (cB.leg SpanObj.apex).onObj () :=
      congrFun (congrArg TwoFunctor.onObj hmA) ()
    have hm_x : HEq (m.onMap ((cP.leg SpanObj.apex).onMap (a := ()) (b := ()) M4.x))
        ((cB.leg SpanObj.apex).onHMap (a := ()) (b := ()) M4.x) :=
      TwoFunctor.onMap_heq_of_eq hmA M4.x
    have hm_z : HEq (m.onMap ((cP.leg SpanObj.apex).onMap (a := ()) (b := ()) M4.zero))
        ((cB.leg SpanObj.apex).onHMap (a := ()) (b := ()) M4.zero) :=
      TwoFunctor.onMap_heq_of_eq hmA M4.zero
    -- Vertical composition `true ^^ false ^^ true = false = vid` in `obsD1`!
    have hv_sq : B.vcomp ((cB.leg SpanObj.left).onVMap (a := ()) (b := ()) true)
        ((cB.leg SpanObj.left).onVMap (a := ()) (b := ()) true) =
        B.vid ((cB.leg SpanObj.left).onObj ()) :=
      ((cB.leg SpanObj.left).onVcomp (a := ()) (b := ()) (c := ()) true true).symm.trans
        ((cB.leg SpanObj.left).onVid ())
    have hγ_exists : ∃ γ : (u B).Cell2
        (m.onMap ((cP.leg SpanObj.apex).onMap (a := ()) (b := ()) M4.x))
        (m.onMap ((cP.leg SpanObj.apex).onMap (a := ()) (b := ()) M4.zero)), True := by
      have hcompose : ∀ {x0 xL xR mx0 : B.Obj}
          (hxL : xL = x0) (hxR : xR = x0) (hmx : mx0 = x0)
          {fx0 fy0 fz0 : B.HMap x0 x0}
          {fxL fyL fzL : B.HMap xL xL}
          {fyR fzR : B.HMap xR xR}
          {fxm fzm : B.HMap mx0 mx0}
          {vL : B.VMap xL xL} {vR : B.VMap xR xR}
          (hvL2 : B.vcomp vL vL = B.vid xL)
          (hvR : vR = B.vid xR)
          (hfxL : HEq fxL fx0) (hfyL : HEq fyL fy0) (hfzL : HEq fzL fz0)
          (hfyR : HEq fyR fy0) (hfzR : HEq fzR fz0)
          (hfxm : HEq fxm fx0) (hfzm : HEq fzm fz0)
          (c1 : B.Cell fxL fyL vL vL)
          (c2 : B.Cell fyR fzR vR vR)
          (c3 : B.Cell fzL fzL vL vL),
          ∃ γ : B.Cell fxm fzm (B.vid mx0) (B.vid mx0), True := by
        intro x0 xL xR mx0 hxL hxR hmx fx0 fy0 fz0 fxL fyL fzL fyR fzR fxm fzm vL vR
          hvL2 hvR hfxL hfyL hfzL hfyR hfzR hfxm hfzm c1 c2 c3
        cases hxL; cases hxR; cases hmx
        cases eq_of_heq hfxL; cases eq_of_heq hfyL; cases eq_of_heq hfzL
        cases eq_of_heq hfyR; cases eq_of_heq hfzR
        cases eq_of_heq hfxm; cases eq_of_heq hfzm
        cases hvR
        have hv : B.vcomp vL (B.vcomp (B.vid x0) vL) = B.vid x0 := by
          rw [B.vid_vcomp, hvL2]
        exact ⟨castCell rfl rfl hv hv (B.vcomp2 c3 (B.vcomp2 c2 c1)), trivial⟩
      exact hcompose hL0 hR0 hm_obj hv_sq ((cB.leg SpanObj.right).onVid ())
        hLx hLy hLz hRy hRz hm_x hm_z
        ((cB.leg SpanObj.left).onCell α₁)
        ((cB.leg SpanObj.right).onCell β)
        ((cB.leg SpanObj.left).onCell α₂)
    rcases hγ_exists with ⟨γ, _⟩
    -- Lift `γ` to `P` via fullness of `m` on 2-cells
    rcases hEquiv.2.2 γ with ⟨δ, _, _⟩
    -- Push `δ` into `obsT2` via `q`
    have hqA : TwoFunctor.comp q (cP.leg SpanObj.apex) = TwoFunctor.comp uObsD1ToT2 (uFunctor obsF1) :=
      hq_comm SpanObj.apex
    have hq_x : HEq (q.onMap ((cP.leg SpanObj.apex).onMap (a := ()) (b := ()) M4.x)) M4.x :=
      TwoFunctor.onMap_heq_of_eq hqA M4.x
    have hq_z : HEq (q.onMap ((cP.leg SpanObj.apex).onMap (a := ()) (b := ()) M4.zero)) M4.zero :=
      TwoFunctor.onMap_heq_of_eq hqA M4.zero
    have hq_cell : T2Rel M4.x M4.zero := by
      have hcell := (q.onCell2 δ).down
      have hx : q.onMap ((cP.leg SpanObj.apex).onMap (a := ()) (b := ()) M4.x) = M4.x := eq_of_heq hq_x
      have hz : q.onMap ((cP.leg SpanObj.apex).onMap (a := ()) (b := ()) M4.zero) = M4.zero := eq_of_heq hq_z
      rw [hx, hz] at hcell
      exact hcell
    rcases hq_cell with hc | ⟨hc, _⟩ <;> cases hc

end Part4_SharpObstruction


end OMA.P_mo_483624

theorem OMA.solution : type_of% @OMA.S_mo_483624.main := by
  refine ⟨⟨@OMA.P_mo_483624.adjToU, @OMA.P_mo_483624.adjFromU,
      @OMA.P_mo_483624.adjFromU_adjToU, @OMA.P_mo_483624.adjToU_adjFromU,
      @OMA.P_mo_483624.adjToU_nat_left, @OMA.P_mo_483624.adjToU_nat_right⟩,
    fun T => ⟨OMA.P_mo_483624.unitIso T⟩,
    OMA.P_mo_483624.part2a_vertically_trivial,
    OMA.P_mo_483624.part2b_coproducts,
    OMA.P_mo_483624.part2c_directed_colimits,
    fun A => ⟨⟨OMA.P_mo_483624.uSqIso A⟩, ⟨OMA.P_mo_483624.uSqHopIso A⟩, ⟨OMA.P_mo_483624.uVIso A⟩⟩,
    OMA.P_mo_483624.part3_non_example_arrow,
    OMA.P_mo_483624.part4_sharp_obstruction⟩
