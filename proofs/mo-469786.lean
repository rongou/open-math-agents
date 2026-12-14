import OMAStatements.S_mo_469786

namespace OMA.P_mo_469786

open OMA.S_mo_469786

/-! ## Constructive Direct-Limit Equivalence Relation Helpers -/

private theorem dirLimRel_refl (S : DirSystem) (p : Σ i : S.dir.Idx, S.obj i) :
    DirLimRel S p p :=
  ⟨p.1, S.dir.refl p.1, S.dir.refl p.1, rfl⟩

private theorem dirLimRel_symm (S : DirSystem) {p q : Σ i : S.dir.Idx, S.obj i}
    (h : DirLimRel S p q) : DirLimRel S q p := by
  rcases h with ⟨k, h1, h2, heq⟩
  exact ⟨k, h2, h1, heq.symm⟩

private theorem dirLimRel_trans (S : DirSystem) {p q r : Σ i : S.dir.Idx, S.obj i}
    (h12 : DirLimRel S p q) (h23 : DirLimRel S q r) : DirLimRel S p r := by
  rcases h12 with ⟨k1, hp1, hq1, heq1⟩
  rcases h23 with ⟨k2, hq2, hr2, heq2⟩
  rcases S.dir.directed k1 k2 with ⟨k, hk1, hk2⟩
  refine ⟨k, S.dir.trans hp1 hk1, S.dir.trans hr2 hk2, ?_⟩
  rw [S.map_comp hp1 hk1, heq1, ← S.map_comp hq1 hk1]
  rw [S.map_comp hr2 hk2, ← heq2, ← S.map_comp hq2 hk2]

private theorem dirLimRel_of_mk_eq (S : DirSystem) {p q : Σ i : S.dir.Idx, S.obj i}
    (h : Quot.mk (DirLimRel S) p = Quot.mk (DirLimRel S) q) :
    DirLimRel S p q := by
  let P : DirectLimit S → Prop :=
    Quot.lift (fun r => DirLimRel S p r) (fun a b hab =>
      propext ⟨fun hpa => dirLimRel_trans S hpa hab,
               fun hpb => dirLimRel_trans S hpb (dirLimRel_symm S hab)⟩)
  have hp : P (Quot.mk (DirLimRel S) p) := dirLimRel_refl S p
  rw [h] at hp
  exact hp

/-! ## Part 1: Continuity Implies Tautness for Regular Closed Subspaces -/

private def closedNbhdHomeo (X : TopSpace) (A : X.Carrier → Prop)
    (hreg : RegularClosed X A) :
    Homeo (subspaceTop X A) (invLimitTop (closedNbhdSystem X A)) where
  toMap :=
    { toFun := fun a =>
        ⟨fun F => ⟨a.1, F.interior_disjoint_compl a.1 (F.superset_interior a.1 a.2)⟩,
         fun _ => rfl⟩
      isOpen_preimage := by
        intro U hU
        let Fam := { W : X.Carrier → Prop //
          X.IsOpen W ∧ ∀ b : { x // A x }, W b.1 →
            U ⟨fun F => ⟨b.1, F.interior_disjoint_compl b.1 (F.superset_interior b.1 b.2)⟩,
               fun _ => rfl⟩ }
        refine ⟨fun x => ∃ p : Fam, p.1 x,
          X.isOpen_sUnion (fun p : Fam => p.1) (fun p : Fam => p.2.1), ?_⟩
        intro a
        constructor
        · intro ha
          rcases hU _ ha with ⟨F, V, hV, hVa, hsub⟩
          rcases hV with ⟨W, hW, hVW⟩
          refine ⟨⟨W, hW, fun b hb => hsub _ ((hVW _).mpr hb)⟩, (hVW _).mp hVa⟩
        · rintro ⟨p, hp⟩
          exact p.2.2 a hp }
  invMap :=
    { toFun := fun s =>
        ⟨(s.1 (closedNbhdSystem X A).dir.base).1,
         hreg.inter_eq _ (fun F => by
           have hcompat := s.2 (show (closedNbhdSystem X A).dir.le (closedNbhdSystem X A).dir.base F
             from fun _ _ h => h)
           have hval : (s.1 F).1 = (s.1 (closedNbhdSystem X A).dir.base).1 :=
             congrArg Subtype.val hcompat
           rw [← hval]
           exact (s.1 F).2)⟩
      isOpen_preimage := by
        rintro U ⟨W, hW, hUW⟩ s hs
        refine ⟨(closedNbhdSystem X A).dir.base,
          fun y => W y.1,
          ⟨W, hW, fun _ => Iff.rfl⟩,
          (hUW _).mp hs,
          fun t ht => (hUW _).mpr ht⟩ }
  left_inv a := Subtype.ext rfl
  right_inv s := by
    apply Subtype.ext
    funext F
    apply Subtype.ext
    have hcompat := s.2 (show (closedNbhdSystem X A).dir.le (closedNbhdSystem X A).dir.base F
      from fun _ _ h => h)
    exact (congrArg Subtype.val hcompat).symm

private def clToOpDirLim (F : ContraFunctor) (X : TopSpace) (A : X.Carrier → Prop) :
    DirectLimit (applyFunctor F (closedNbhdSystem X A)) →
      DirectLimit (applyFunctor F (openNbhdSystem X A)) :=
  Quot.lift
    (fun p =>
      let U : OpenNbhd X A := ⟨p.1.interior, p.1.interior_open, p.1.superset_interior⟩
      dirLimMk (applyFunctor F (openNbhdSystem X A)) U
        (F.map (subspaceIncl p.1.interior_disjoint_compl) p.2))
    (fun p q hrel => by
      rcases hrel with ⟨K, h1, h2, heq⟩
      dsimp [applyFunctor, closedNbhdSystem] at heq
      apply Quot.sound
      let UK : OpenNbhd X A := ⟨K.interior, K.interior_open, K.superset_interior⟩
      let Up : OpenNbhd X A := ⟨p.1.interior, p.1.interior_open, p.1.superset_interior⟩
      let Uq : OpenNbhd X A := ⟨q.1.interior, q.1.interior_open, q.1.superset_interior⟩
      let W : OpenNbhd X A :=
        ⟨fun x => Up.set x ∧ Uq.set x ∧ UK.set x,
         X.isOpen_inter Up.isOpen (X.isOpen_inter Uq.isOpen UK.isOpen),
         fun x hx => ⟨Up.superset x hx, Uq.superset x hx, UK.superset x hx⟩⟩
      refine ⟨W, fun _ h => h.1, fun _ h => h.2.1, ?_⟩
      dsimp [applyFunctor, openNbhdSystem]
      have hK1 : ∀ x, W.set x → K.set x := fun x hx => K.interior_disjoint_compl x hx.2.2
      have hp_eq : F.map (subspaceIncl (fun _ h => h.1 : ∀ x, W.set x → Up.set x))
          (F.map (subspaceIncl p.1.interior_disjoint_compl) p.2) =
          F.map (subspaceIncl hK1) (F.map (subspaceIncl h1) p.2) :=
        Eq.trans (F.map_comp (subspaceIncl p.1.interior_disjoint_compl)
            (subspaceIncl (fun _ h => h.1 : ∀ x, W.set x → Up.set x)) p.2).symm
          (Eq.trans (F.map_congr _ (ContinuousMap.comp (subspaceIncl h1) (subspaceIncl hK1))
            (fun _ => rfl) p.2) (F.map_comp (subspaceIncl h1) (subspaceIncl hK1) p.2))
      have hq_eq : F.map (subspaceIncl (fun _ h => h.2.1 : ∀ x, W.set x → Uq.set x))
          (F.map (subspaceIncl q.1.interior_disjoint_compl) q.2) =
          F.map (subspaceIncl hK1) (F.map (subspaceIncl h2) q.2) :=
        Eq.trans (F.map_comp (subspaceIncl q.1.interior_disjoint_compl)
            (subspaceIncl (fun _ h => h.2.1 : ∀ x, W.set x → Uq.set x)) q.2).symm
          (Eq.trans (F.map_congr _ (ContinuousMap.comp (subspaceIncl h2) (subspaceIncl hK1))
            (fun _ => rfl) q.2) (F.map_comp (subspaceIncl h2) (subspaceIncl hK1) q.2))
      exact Eq.trans hp_eq (Eq.trans (congrArg (F.map (subspaceIncl hK1)) heq) hq_eq.symm))

private theorem continuity_implies_tautness (X : TopSpace) (A : X.Carrier → Prop)
    (hreg : RegularClosed X A) (F : ContraFunctor)
    (hcont : IsContinuousAt F (closedNbhdSystem X A)) :
    IsTautAt F X A := by
  let H := closedNbhdHomeo X A hreg
  have hcomm : ∀ z : DirectLimit (applyFunctor F (closedNbhdSystem X A)),
      tautnessMap F X A (clToOpDirLim F X A z) =
        F.map H.toMap (continuityMap F (closedNbhdSystem X A) z) := by
    intro z
    refine Quot.inductionOn z ?_
    intro p
    dsimp [clToOpDirLim, tautnessMap, continuityMap, dirLimMk]
    exact Eq.trans (F.map_comp (subspaceIncl p.1.interior_disjoint_compl)
        (subspaceIncl p.1.superset_interior) p.2).symm
      (Eq.trans (F.map_congr _ (ContinuousMap.comp (invLimitProj (closedNbhdSystem X A) p.1) H.toMap)
        (fun _ => rfl) p.2) (F.map_comp (invLimitProj (closedNbhdSystem X A) p.1) H.toMap p.2))
  constructor
  · -- Injectivity of tautnessMap
    intro x y
    refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q hxy => ?_))
    rcases hreg.closed_nbhd_cofinal p.1 with ⟨F1, hF1⟩
    rcases hreg.closed_nbhd_cofinal q.1 with ⟨F2, hF2⟩
    let z1 : DirectLimit (applyFunctor F (closedNbhdSystem X A)) :=
      dirLimMk (applyFunctor F (closedNbhdSystem X A)) F1 (F.map (subspaceIncl hF1) p.2)
    let z2 : DirectLimit (applyFunctor F (closedNbhdSystem X A)) :=
      dirLimMk (applyFunctor F (closedNbhdSystem X A)) F2 (F.map (subspaceIncl hF2) q.2)
    have hz1 : F.map H.toMap (continuityMap F (closedNbhdSystem X A) z1) =
        tautnessMap F X A (Quot.mk _ p) := by
      dsimp [z1, continuityMap, tautnessMap, dirLimMk]
      exact Eq.trans (F.map_comp (invLimitProj (closedNbhdSystem X A) F1) H.toMap _).symm
        (Eq.trans (F.map_comp (subspaceIncl hF1) _ p.2).symm
          (F.map_congr _ (subspaceIncl p.1.superset) (fun _ => rfl) p.2))
    have hz2 : F.map H.toMap (continuityMap F (closedNbhdSystem X A) z2) =
        tautnessMap F X A (Quot.mk _ q) := by
      dsimp [z2, continuityMap, tautnessMap, dirLimMk]
      exact Eq.trans (F.map_comp (invLimitProj (closedNbhdSystem X A) F2) H.toMap _).symm
        (Eq.trans (F.map_comp (subspaceIncl hF2) _ q.2).symm
          (F.map_congr _ (subspaceIncl q.1.superset) (fun _ => rfl) q.2))
    have hcont_eq : continuityMap F (closedNbhdSystem X A) z1 =
        continuityMap F (closedNbhdSystem X A) z2 := by
      have h1 : F.map H.toMap (continuityMap F (closedNbhdSystem X A) z1) =
          F.map H.toMap (continuityMap F (closedNbhdSystem X A) z2) := by
        rw [hz1, hz2, hxy]
      have h2 := congrArg (F.map H.invMap) h1
      rw [← F.map_comp, ← F.map_comp] at h2
      have hid1 : F.map (ContinuousMap.comp H.toMap H.invMap)
          (continuityMap F (closedNbhdSystem X A) z1) =
          continuityMap F (closedNbhdSystem X A) z1 := by
        rw [F.map_congr _ (ContinuousMap.id _) H.right_inv, F.map_id]
      have hid2 : F.map (ContinuousMap.comp H.toMap H.invMap)
          (continuityMap F (closedNbhdSystem X A) z2) =
          continuityMap F (closedNbhdSystem X A) z2 := by
        rw [F.map_congr _ (ContinuousMap.id _) H.right_inv, F.map_id]
      rw [hid1, hid2] at h2
      exact h2
    have hzeq : z1 = z2 := hcont.1 hcont_eq
    have hrel := dirLimRel_of_mk_eq (applyFunctor F (closedNbhdSystem X A)) hzeq
    rcases hrel with ⟨F3, h13, h23, h3eq⟩
    dsimp [applyFunctor, closedNbhdSystem] at h3eq
    apply Quot.sound
    let W : OpenNbhd X A := ⟨F3.interior, F3.interior_open, F3.superset_interior⟩
    have hW1 : ∀ x, W.set x → p.1.set x := fun x hx => hF1 x (h13 x (F3.interior_disjoint_compl x hx))
    have hW2 : ∀ x, W.set x → q.1.set x := fun x hx => hF2 x (h23 x (F3.interior_disjoint_compl x hx))
    refine ⟨W, hW1, hW2, ?_⟩
    dsimp [applyFunctor, openNbhdSystem]
    have hl : F.map (subspaceIncl hW1) p.2 =
        F.map (subspaceIncl F3.interior_disjoint_compl)
          (F.map (subspaceIncl h13) (F.map (subspaceIncl hF1) p.2)) :=
      Eq.trans (F.map_congr (subspaceIncl hW1)
          (ContinuousMap.comp (subspaceIncl hF1)
            (ContinuousMap.comp (subspaceIncl h13) (subspaceIncl F3.interior_disjoint_compl)))
          (fun _ => rfl) p.2)
        (Eq.trans (F.map_comp (subspaceIncl hF1) _ p.2)
          (F.map_comp (subspaceIncl h13) (subspaceIncl F3.interior_disjoint_compl) _))
    have hr : F.map (subspaceIncl hW2) q.2 =
        F.map (subspaceIncl F3.interior_disjoint_compl)
          (F.map (subspaceIncl h23) (F.map (subspaceIncl hF2) q.2)) :=
      Eq.trans (F.map_congr (subspaceIncl hW2)
          (ContinuousMap.comp (subspaceIncl hF2)
            (ContinuousMap.comp (subspaceIncl h23) (subspaceIncl F3.interior_disjoint_compl)))
          (fun _ => rfl) q.2)
        (Eq.trans (F.map_comp (subspaceIncl hF2) _ q.2)
          (F.map_comp (subspaceIncl h23) (subspaceIncl F3.interior_disjoint_compl) _))
    exact Eq.trans hl (Eq.trans (congrArg (F.map (subspaceIncl F3.interior_disjoint_compl)) h3eq) hr.symm)
  · -- Surjectivity of tautnessMap
    intro v
    rcases hcont.2 (F.map H.invMap v) with ⟨z, hz⟩
    refine ⟨clToOpDirLim F X A z, ?_⟩
    rw [hcomm z, hz, ← F.map_comp,
        F.map_congr _ (ContinuousMap.id _) H.left_inv, F.map_id]

/-! ## Part 2: Cofinal Direct-Limit Equivalence (Capel Mechanism) -/

private def cofinalEquiv (S T : DirSystem) (c : CofinalComparison S T) :
    DirectLimit S ≃ DirectLimit T where
  toFun := Quot.lift (fun p => dirLimMk T (c.toIdx p.1) (c.toMap p.1 p.2)) (fun p q hrel => by
    rcases hrel with ⟨k, h1, h2, heq⟩
    have hc1 := c.to_compat h1 p.2
    have hc2 := c.to_compat h2 q.2
    have h1eq : dirLimMk T (c.toIdx p.1) (c.toMap p.1 p.2) =
        dirLimMk T (c.toIdx k) (c.toMap k (S.map h1 p.2)) := Quot.sound hc1
    have h2eq : dirLimMk T (c.toIdx q.1) (c.toMap q.1 q.2) =
        dirLimMk T (c.toIdx k) (c.toMap k (S.map h2 q.2)) := Quot.sound hc2
    rw [h1eq, h2eq, heq])
  invFun := Quot.lift (fun q => dirLimMk S (c.invIdx q.1) (c.invMap q.1 q.2)) (fun p q hrel => by
    rcases hrel with ⟨k, h1, h2, heq⟩
    have hc1 := c.inv_compat h1 p.2
    have hc2 := c.inv_compat h2 q.2
    have h1eq : dirLimMk S (c.invIdx p.1) (c.invMap p.1 p.2) =
        dirLimMk S (c.invIdx k) (c.invMap k (T.map h1 p.2)) := Quot.sound hc1
    have h2eq : dirLimMk S (c.invIdx q.1) (c.invMap q.1 q.2) =
        dirLimMk S (c.invIdx k) (c.invMap k (T.map h2 q.2)) := Quot.sound hc2
    rw [h1eq, h2eq, heq])
  left_inv x := by
    refine Quot.inductionOn x ?_
    intro p
    exact Quot.sound (c.left_cofinal p.1 p.2)
  right_inv y := by
    refine Quot.inductionOn y ?_
    intro q
    exact Quot.sound (c.right_cofinal q.1 q.2)

/-! ## Part 3: Tautness of `H⁰(-; ℤ)` (Locally Constant Functions) -/

private theorem h0_taut_injective (X : TopSpace) (A : X.Carrier → Prop) :
    Function.Injective (tautnessMap h0Functor X A) := by
  intro x y
  refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q hxy => ?_))
  have heqA : ∀ a : { a // A a },
      p.2.toFun ⟨a.1, p.1.superset a.1 a.2⟩ = q.2.toFun ⟨a.1, q.1.superset a.1 a.2⟩ := by
    intro a
    exact congrArg (fun (g : LocConst (subspaceTop X A)) => g.toFun a) hxy
  let Fam := { V : X.Carrier → Prop //
    X.IsOpen V ∧ ∀ z, V z →
      p.1.set z ∧ q.1.set z ∧
      ∀ (h1 : p.1.set z) (h2 : q.1.set z), p.2.toFun ⟨z, h1⟩ = q.2.toFun ⟨z, h2⟩ }
  let Wset : X.Carrier → Prop := fun z => ∃ r : Fam, r.1 z
  have hWopen : X.IsOpen Wset := X.isOpen_sUnion (fun r : Fam => r.1) (fun r : Fam => r.2.1)
  have hWsup : ∀ a, A a → Wset a := by
    intro a ha
    let m : Int := p.2.toFun ⟨a, p.1.superset a ha⟩
    rcases p.2.isOpen_fiber m with ⟨V1, hV1, hfp⟩
    rcases q.2.isOpen_fiber m with ⟨V2, hV2, hfq⟩
    let V : X.Carrier → Prop := fun z => p.1.set z ∧ q.1.set z ∧ V1 z ∧ V2 z
    have hVopen : X.IsOpen V :=
      X.isOpen_inter p.1.isOpen (X.isOpen_inter q.1.isOpen (X.isOpen_inter hV1 hV2))
    refine ⟨⟨V, hVopen, fun z hz => ⟨hz.1, hz.2.1, fun h1 h2 => ?_⟩⟩,
      ⟨p.1.superset a ha, q.1.superset a ha,
       (hfp ⟨a, p.1.superset a ha⟩).mp rfl,
       (hfq ⟨a, q.1.superset a ha⟩).mp (heqA ⟨a, ha⟩).symm⟩⟩
    have hm1 : p.2.toFun ⟨z, h1⟩ = m := (hfp ⟨z, h1⟩).mpr hz.2.2.1
    have hm2 : q.2.toFun ⟨z, h2⟩ = m := (hfq ⟨z, h2⟩).mpr hz.2.2.2
    rw [hm1, hm2]
  let W : OpenNbhd X A := ⟨Wset, hWopen, hWsup⟩
  apply Quot.sound
  refine ⟨W, fun z ⟨r, hr⟩ => (r.2.2 z hr).1, fun z ⟨r, hr⟩ => (r.2.2 z hr).2.1, ?_⟩
  dsimp [applyFunctor, openNbhdSystem, h0Functor, subspaceIncl]
  cases p with
  | mk U1 g1 =>
    cases q with
    | mk U2 g2 =>
      congr 1
      funext z
      rcases z.2 with ⟨r, hr⟩
      exact (r.2.2 z.1 hr).2.2 _ _

private theorem h0_taut_surjective (X : TopSpace) (A : X.Carrier → Prop)
    (hsep : FiberSeparable X A) :
    Function.Surjective (tautnessMap h0Functor X A) := by
  intro f
  rcases hsep f with ⟨sep, hopen, hmatch⟩
  let Wset : X.Carrier → Prop := fun x => ∃ m : Int, sep x = some m
  have hWopen : X.IsOpen Wset := X.isOpen_sUnion (fun m : Int => fun x => sep x = some m) hopen
  have hWsup : ∀ a, A a → Wset a := fun a ha => ⟨f.toFun ⟨a, ha⟩, hmatch ⟨a, ha⟩⟩
  let W : OpenNbhd X A := ⟨Wset, hWopen, hWsup⟩
  let gFun : { x // Wset x } → Int := fun x =>
    match h : sep x.1 with
    | some m => m
    | none => False.elim (by rcases x.2 with ⟨m, hm⟩; rw [hm] at h; cases h)
  have hgFun_eq : ∀ (x : { x // Wset x }) (m : Int), gFun x = m ↔ sep x.1 = some m := by
    intro x m
    dsimp [gFun]
    split
    · rename_i k hk
      constructor
      · rintro rfl; exact hk
      · intro hm; rw [hk] at hm; cases hm; rfl
    · rename_i hk
      rcases x.2 with ⟨k, hkx⟩
      rw [hkx] at hk; cases hk
  let g : LocConst (subspaceTop X W.set) :=
    { toFun := gFun
      isOpen_fiber := fun m => ⟨fun x => sep x = some m, hopen m, fun x => hgFun_eq x m⟩ }
  refine ⟨dirLimMk (applyFunctor h0Functor (openNbhdSystem X A)) W g, ?_⟩
  dsimp [tautnessMap, dirLimMk, h0Functor, subspaceIncl]
  cases f with
  | mk fFun hf =>
    congr 1
    funext a
    exact (hgFun_eq ⟨a.1, hWsup a.1 a.2⟩ (fFun a)).mpr (hmatch a)

/-! ## Part 4: Non-Degenerate Counterexample (`tailInvSystem`) -/

private theorem discrete_h0_taut (α : Type) (A : (discreteTop α).Carrier → Prop) :
    IsTautAt h0Functor (discreteTop α) A := by
  refine ⟨h0_taut_injective (discreteTop α) A, ?_⟩
  intro f
  let W : OpenNbhd (discreteTop α) A := ⟨A, trivial, fun _ h => h⟩
  refine ⟨dirLimMk (applyFunctor h0Functor (openNbhdSystem (discreteTop α) A)) W f, ?_⟩
  cases f with
  | mk fFun _ => rfl

private theorem tailInvLimit_empty (s : (invLimitTop tailInvSystem).Carrier) : False := by
  let k : Nat := (s.1 (0 : Nat)).1
  have hcompat := s.2 (show tailInvSystem.dir.le (0 : Nat) (k + 1 : Nat) from Nat.zero_le (k + 1))
  have hval : (s.1 (k + 1 : Nat)).1 = k := congrArg Subtype.val hcompat
  have hle : k + 1 ≤ (s.1 (k + 1 : Nat)).1 := (s.1 (k + 1 : Nat)).2
  omega

private def constLocConst (X : TopSpace) (c : Int) : LocConst X where
  toFun _ := c
  isOpen_fiber m := by
    by_cases h : c = m
    · subst h
      have heq : (fun _ : X.Carrier => c = c) = (fun _ => True) := by
        funext _; exact propext ⟨fun _ => trivial, fun _ => rfl⟩
      rw [heq]; exact X.isOpen_univ
    · have heq : (fun _ : X.Carrier => c = m) =
          (fun x : X.Carrier => ∃ i : Empty, (Empty.elim i : X.Carrier → Prop) x) := by
        funext _; exact propext ⟨fun hcm => False.elim (h hcm), fun ⟨i, _⟩ => Empty.elim i⟩
      rw [heq]
      exact X.isOpen_sUnion (fun i : Empty => (Empty.elim i : X.Carrier → Prop))
        (fun i => Empty.elim i)

private theorem part4_counterexample :
    (∀ (n : tailInvSystem.dir.Idx) (A : (tailInvSystem.space n).Carrier → Prop),
      IsTautAt h0Functor (tailInvSystem.space n) A) ∧
    ((invLimitTop tailInvSystem).Carrier → False) ∧
    (∃ u v : DirectLimit (applyFunctor h0Functor tailInvSystem), u ≠ v) ∧
    ¬ IsContinuousAt h0Functor tailInvSystem := by
  let u : DirectLimit (applyFunctor h0Functor tailInvSystem) :=
    dirLimMk (applyFunctor h0Functor tailInvSystem) (0 : Nat) (constLocConst (tailInvSystem.space (0 : Nat)) 0)
  let v : DirectLimit (applyFunctor h0Functor tailInvSystem) :=
    dirLimMk (applyFunctor h0Functor tailInvSystem) (0 : Nat) (constLocConst (tailInvSystem.space (0 : Nat)) 1)
  have huv : u ≠ v := by
    intro h
    have hrel := dirLimRel_of_mk_eq (applyFunctor h0Functor tailInvSystem) h
    rcases hrel with ⟨(k : Nat), _, _, heq⟩
    have hval := congrArg (fun (g : LocConst (tailInvSystem.space k)) =>
      g.toFun ⟨k, Nat.le_refl k⟩) heq
    dsimp [applyFunctor, tailInvSystem, h0Functor, constLocConst] at hval
    omega
  refine ⟨fun (n : Nat) A => discrete_h0_taut { k : Nat // n ≤ k } A, tailInvLimit_empty, ⟨u, v, huv⟩, ?_⟩
  intro hcont
  have hmap_eq : continuityMap h0Functor tailInvSystem u =
      continuityMap h0Functor tailInvSystem v := by
    dsimp [u, v, continuityMap, dirLimMk, h0Functor, constLocConst]
    congr 1
    funext s
    exact False.elim (tailInvLimit_empty s)
  exact huv (hcont.1 hmap_eq)

/-! ## Part 5: Non-Degenerate Positive Witness (`constFin2InvSystem`) -/

private theorem part5_positive :
    IsContinuousAt h0Functor constFin2InvSystem ∧
    ∃ u v : DirectLimit (applyFunctor h0Functor constFin2InvSystem), u ≠ v := by
  let u : DirectLimit (applyFunctor h0Functor constFin2InvSystem) :=
    dirLimMk (applyFunctor h0Functor constFin2InvSystem) (0 : Nat)
      (constLocConst (constFin2InvSystem.space (0 : Nat)) 0)
  let v : DirectLimit (applyFunctor h0Functor constFin2InvSystem) :=
    dirLimMk (applyFunctor h0Functor constFin2InvSystem) (0 : Nat)
      (constLocConst (constFin2InvSystem.space (0 : Nat)) 1)
  have huv : u ≠ v := by
    intro h
    have hrel := dirLimRel_of_mk_eq (applyFunctor h0Functor constFin2InvSystem) h
    rcases hrel with ⟨(k : Nat), _, _, heq⟩
    have hval := congrArg (fun (g : LocConst (constFin2InvSystem.space k)) =>
      g.toFun ⟨0, by omega⟩) heq
    dsimp [applyFunctor, constFin2InvSystem, h0Functor, constLocConst] at hval
    omega
  refine ⟨⟨?_, ?_⟩, ⟨u, v, huv⟩⟩
  · -- Injectivity of continuityMap on constFin2InvSystem
    intro x y
    refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q hxy => ?_))
    apply Quot.sound
    let m : Nat := max (p.1 : Nat) (q.1 : Nat)
    refine ⟨m, Nat.le_max_left (p.1 : Nat) (q.1 : Nat), Nat.le_max_right (p.1 : Nat) (q.1 : Nat), ?_⟩
    dsimp [applyFunctor, constFin2InvSystem, h0Functor, ContinuousMap.id]
    cases p with
    | mk i gp =>
      cases q with
      | mk j gq =>
        congr 1
        funext a
        let s : InvLimitCarrier constFin2InvSystem := ⟨fun _ => a, fun _ => rfl⟩
        exact congrArg (fun (g : LocConst (invLimitTop constFin2InvSystem)) => g.toFun s) hxy
  · -- Surjectivity of continuityMap on constFin2InvSystem
    intro g
    let g0 : LocConst (constFin2InvSystem.space (0 : Nat)) :=
      { toFun := fun a => g.toFun ⟨fun _ => a, fun _ => rfl⟩
        isOpen_fiber := fun _ => trivial }
    refine ⟨dirLimMk (applyFunctor h0Functor constFin2InvSystem) (0 : Nat) g0, ?_⟩
    dsimp [continuityMap, dirLimMk, h0Functor, invLimitProj, g0]
    cases g with
    | mk gFun hg =>
      congr 1
      funext s
      have hs : (⟨fun _ => s.1 (0 : Nat), fun _ => rfl⟩ : InvLimitCarrier constFin2InvSystem) = s := by
        apply Subtype.ext
        funext (n : Nat)
        exact (s.2 (Nat.zero_le n)).symm
      rw [hs]

/-! ## Assembly -/

private theorem main_proof :
    (∀ (X : TopSpace) (A : X.Carrier → Prop), RegularClosed X A →
      Nonempty (Homeo (subspaceTop X A) (invLimitTop (closedNbhdSystem X A))) ∧
      (∀ (F : ContraFunctor),
        IsContinuousAt F (closedNbhdSystem X A) → IsTautAt F X A)) ∧
    (∀ (S T : DirSystem), CofinalComparison S T → Nonempty (DirectLimit S ≃ DirectLimit T)) ∧
    (∀ (X : TopSpace) (A : X.Carrier → Prop),
      Function.Injective (tautnessMap h0Functor X A) ∧
      (FiberSeparable X A → IsTautAt h0Functor X A)) ∧
    ((∀ (n : tailInvSystem.dir.Idx) (A : (tailInvSystem.space n).Carrier → Prop),
        IsTautAt h0Functor (tailInvSystem.space n) A) ∧
     ((invLimitTop tailInvSystem).Carrier → False) ∧
     (∃ u v : DirectLimit (applyFunctor h0Functor tailInvSystem), u ≠ v) ∧
     ¬ IsContinuousAt h0Functor tailInvSystem) ∧
    (IsContinuousAt h0Functor constFin2InvSystem ∧
      ∃ u v : DirectLimit (applyFunctor h0Functor constFin2InvSystem), u ≠ v) :=
  ⟨fun X A hreg => ⟨⟨closedNbhdHomeo X A hreg⟩, continuity_implies_tautness X A hreg⟩,
   fun S T c => ⟨cofinalEquiv S T c⟩,
   fun X A => ⟨h0_taut_injective X A, fun hsep => ⟨h0_taut_injective X A, h0_taut_surjective X A hsep⟩⟩,
   part4_counterexample,
   part5_positive⟩

end OMA.P_mo_469786

theorem OMA.solution : type_of% @OMA.S_mo_469786.main :=
  OMA.P_mo_469786.main_proof
