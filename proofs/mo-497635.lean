import OMAStatements.S_mo_497635

namespace OMA.P_mo_497635
open OMA.S_mo_497635

private lemma openEmb_stratum_of_injP {S T : StratSpace} (f : StratMor S T)
    (hX : IsOpenEmbedding S.top T.top f.mapX)
    (hPinj : ∀ a b, f.mapP a = f.mapP b → a = b) (a : S.P) :
    IsOpenEmbedding
      (subspaceTop S.top (fun x => S.str x = a))
      (subspaceTop T.top (fun y => T.str y = f.mapP a))
      (fun x => ⟨f.mapX x.1, by rw [f.comm, x.2]⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ x₂ hEq
    exact Subtype.ext (hX.1 x₁.1 x₂.1 (congrArg Subtype.val hEq))
  · intro W ⟨V, hV, hWV⟩
    refine ⟨fun x => V (f.mapX x), hX.2.1 V hV, fun x => ?_⟩
    exact hWV ⟨f.mapX x.1, Eq.trans (f.comm x.1) (congrArg f.mapP x.2)⟩
  · intro W ⟨U, hU, hWU⟩
    refine ⟨fun y => ∃ x, U x ∧ f.mapX x = y, hX.2.2 U hU, fun y => ?_⟩
    constructor
    · intro ⟨x, hWx, hxy⟩
      exact ⟨x.1, (hWU x).1 hWx, congrArg Subtype.val hxy⟩
    · intro ⟨x, hUx, hxy⟩
      have hstr : S.str x = a := by
        apply hPinj
        rw [← f.comm, hxy, y.2]
      refine ⟨⟨x, hstr⟩, (hWU ⟨x, hstr⟩).2 hUx, Subtype.ext hxy⟩

private lemma v4_implies_v5 {S T : StratSpace} (f : StratMor S T) (h : IsOpenEmbV4 f) :
    IsOpenEmbV5 f :=
  ⟨h.1, fun a => openEmb_stratum_of_injP f h.1 h.2.1 a⟩

private lemma v5_implies_fh {S T : StratSpace} (f : StratMor S T) (h : IsOpenEmbV5 f) :
    IsOpenEmbFH f :=
  h.1

private lemma morV5NotV4_ok : IsOpenEmbV5 morV5NotV4 ∧ ¬ IsOpenEmbV4 morV5NotV4 := by
  constructor
  · refine ⟨⟨fun x₁ x₂ _ => by cases x₁; cases x₂; rfl,
      morV5NotV4.contX, fun _ _ => trivial⟩, fun a => ?_⟩
    cases a
    refine ⟨fun x₁ x₂ _ => Subtype.ext (by cases x₁.1; cases x₂.1; rfl),
      fun _ ⟨V, _, hWV⟩ => ⟨fun _ => V false, trivial, fun _ => hWV ⟨false, rfl⟩⟩,
      fun W _ => ⟨fun y => ∃ x, W x ∧ morV5NotV4.mapX x.1 = y, trivial, fun y => ?_⟩⟩
    constructor
    · intro ⟨x, hWx, hxy⟩
      exact ⟨x, hWx, congrArg Subtype.val hxy⟩
    · intro ⟨x, hWx, hxy⟩
      exact ⟨x, hWx, Subtype.ext hxy⟩
  · intro hV4
    have hOpen := hV4.2.2.2 (fun _ => True) (alexandroffTop stratPt0.poset).isOpen_univ
    have hTrue : ∃ u : Unit, True ∧ morV5NotV4.mapP u = true :=
      hOpen false true ⟨(), trivial, rfl⟩ (Or.inl rfl)
    let ⟨_, _, hEq⟩ := hTrue
    exact Bool.noConfusion hEq

private lemma morFHNotV5_ok : IsOpenEmbFH morFHNotV5 ∧ ¬ IsOpenEmbV5 morFHNotV5 := by
  constructor
  · refine ⟨fun _ _ h => h, morFHNotV5.contX, fun U hU a b ⟨x, hUx, hxa⟩ hab => ?_⟩
    exact ⟨b, hU x b hUx (by subst hxa; exact hab), rfl⟩
  · intro hV5
    have hOpen := (hV5.2 false).2.2 (fun _ => True) (subspaceTop _ _).isOpen_univ
    let ⟨V, hV, hVW⟩ := hOpen
    have hVfalse : V false :=
      (hVW ⟨false, rfl⟩).1 ⟨⟨false, rfl⟩, trivial, rfl⟩
    have hVtrue : V true := hV false true hVfalse (Or.inl rfl)
    have hInImg := (hVW ⟨true, rfl⟩).2 hVtrue
    let ⟨x, _, hEq⟩ := hInImg
    have h1 : x.1 = true := congrArg Subtype.val hEq
    have h2 : x.1 = false := x.2
    rw [h1] at h2
    exact Bool.noConfusion h2

private lemma openRestrict_v5_surj (T : StratSpace) (U : T.X → Prop) (hU : T.top.IsOpen U) :
    IsOpenEmbV5 (openRestrictIncl T U) ∧ ∀ q, ∃ x, (openRestrict T U).str x = q := by
  have hX : IsOpenEmbedding (openRestrict T U).top T.top (openRestrictIncl T U).mapX := by
    refine ⟨fun _ _ h => Subtype.ext h, (openRestrictIncl T U).contX, fun W ⟨V, hV, hWV⟩ => ?_⟩
    have hEq : (fun y => ∃ x : (openRestrict T U).X, W x ∧ (openRestrictIncl T U).mapX x = y) = (fun y => U y ∧ V y) := by
      funext y
      apply propext
      constructor
      · intro ⟨x, hWx, hxy⟩
        subst hxy
        exact ⟨x.2, (hWV x).1 hWx⟩
      · intro ⟨hUy, hVy⟩
        exact ⟨⟨y, hUy⟩, (hWV ⟨y, hUy⟩).2 hVy, rfl⟩
    rw [hEq]
    exact T.top.isOpen_inter hU hV
  refine ⟨⟨hX, fun a => openEmb_stratum_of_injP (openRestrictIncl T U) hX
      (fun _ _ h => Subtype.ext h) a⟩, fun q => ?_⟩
  let ⟨y, hUy, hyq⟩ := q.2
  exact ⟨⟨y, hUy⟩, Subtype.ext hyq⟩

private lemma openRestrict_v4_iff_openMap (T : StratSpace) :
    (∀ (U : T.X → Prop), T.top.IsOpen U → IsOpenEmbV4 (openRestrictIncl T U)) ↔
      OpenMap T.top (alexandroffTop T.poset) T.str := by
  constructor
  · intro hAll U hU
    have hOpenP := (hAll U hU).2.2.2 (fun _ => True) (alexandroffTop _).isOpen_univ
    have hEq : (fun q => ∃ p : {q : T.P // ∃ y, U y ∧ T.str y = q}, True ∧ p.1 = q) =
        (fun q => ∃ y, U y ∧ T.str y = q) := by
      funext q
      apply propext
      constructor
      · intro ⟨p, _, hpq⟩
        subst hpq
        exact p.2
      · intro hq
        exact ⟨⟨q, hq⟩, trivial, rfl⟩
    rw [← hEq]
    exact hOpenP
  · intro hOpen U hU
    refine ⟨(openRestrict_v5_surj T U hU).1.1,
      fun _ _ h => Subtype.ext h, (openRestrictIncl T U).contP, fun W hW a b ⟨p, hWp, hpa⟩ hab => ?_⟩
    subst hpa
    let ⟨y, hUy, hyp⟩ := p.2
    have hInImg : ∃ z, U z ∧ T.str z = b :=
      hOpen U hU p.1 b ⟨y, hUy, hyp⟩ hab
    exact ⟨⟨b, hInImg⟩, hW p ⟨b, hInImg⟩ hWp hab, rfl⟩

private lemma no_surj_v4_on_zero :
    ¬ ∃ (S : StratSpace) (f : StratMor S stratDisc01),
      IsOpenEmbV4 f ∧ (∀ p, ∃ x, S.str x = p) ∧ (∀ y, (∃ x, f.mapX x = y) ↔ y = false) := by
  intro ⟨S, f, hV4, hSurj, hImg⟩
  let ⟨x0, hx0⟩ := (hImg false).2 rfl
  have hf0 : f.mapP (S.str x0) = false := by
    have hc := f.comm x0
    rw [hx0] at hc
    exact hc.symm
  have hOpenP := hV4.2.2.2 (fun _ => True) (alexandroffTop S.poset).isOpen_univ
  have hTrue : ∃ p, True ∧ f.mapP p = true :=
    hOpenP false true ⟨S.str x0, trivial, hf0⟩ (Or.inl rfl)
  let ⟨p1, _, hp1⟩ := hTrue
  let ⟨x1, hx1⟩ := hSurj p1
  have hfx1 : f.mapX x1 = true := by
    have hc := f.comm x1
    rw [hx1, hp1] at hc
    exact hc
  have hBad : true = false := (hImg true).1 ⟨x1, hfx1⟩
  exact Bool.noConfusion hBad

lemma main_proof : type_of% @OMA.S_mo_497635.main :=
  ⟨v4_implies_v5, v5_implies_fh, morV5NotV4_ok, morFHNotV5_ok,
   openRestrict_v5_surj, openRestrict_v4_iff_openMap, no_surj_v4_on_zero⟩

end OMA.P_mo_497635

open OMA.S_mo_497635 OMA.P_mo_497635 in
theorem OMA.solution : type_of% @OMA.S_mo_497635.main :=
  main_proof
