import OMAStatements.S_mo_507653

namespace OMA.P_mo_507653

open Cardinal Ordinal Set OMA.S_mo_507653

universe u

/-! ### Section 1: Regular cardinal pigeonhole and indexed Knaster extraction -/

private lemma card_toType_ord (κ : Cardinal.{u}) : #(κ.ord.ToType) = κ := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

private lemma regular_pigeonhole {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {α β : Type u} {S : Set α} (hS : #S = κ) (f : α → β) :
    (∃ b : β, #{a ∈ S | f a = b} = κ) ∨ #(f '' S) = κ := by
  by_contra h
  push Not at h
  obtain ⟨hfib, himg⟩ := h
  have himg_le : #(f '' S) ≤ κ := (Cardinal.mk_image_le (f := f) (s := S)).trans_eq hS
  have himg_lt : #(f '' S) < κ := lt_of_le_of_ne himg_le himg
  have hfib_lt : ∀ b ∈ f '' S, #{a ∈ S | f a = b} < κ := by
    intro b _
    have hle : #{a ∈ S | f a = b} ≤ κ :=
      (Cardinal.mk_subtype_mono (fun a ha => ha.1)).trans_eq hS
    exact lt_of_le_of_ne hle (hfib b)
  have hS_eq : S = ⋃ b ∈ f '' S, {a ∈ S | f a = b} := by
    ext a
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · intro ha
      exact ⟨f a, ⟨a, ha, rfl⟩, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩
      exact ha
  have hlt : #S < κ := by
    rw [hS_eq]
    exact (Cardinal.card_biUnion_lt_iff_forall_of_isRegular hκ himg_lt).2 hfib_lt
  exact hlt.ne hS

private lemma knaster_indexed {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {P : Type u} [Preorder P] (hP : IsKappaKnaster κ P)
    {α : Type u} {S : Set α} (hS : #S = κ) (f : α → P) :
    ∃ I ⊆ S, #I = κ ∧ ∀ x ∈ I, ∀ y ∈ I, Compat (f x) (f y) := by
  rcases regular_pigeonhole hκ hS f with ⟨p, hp⟩ | himg
  · refine ⟨{a ∈ S | f a = p}, fun a ha => ha.1, hp, ?_⟩
    intro x hx y hy
    exact ⟨p, hx.2.ge, hy.2.ge⟩
  · obtain ⟨Y, hYsub, hYcard, hYcompat⟩ := hP (f '' S) himg
    have hchoose : ∀ y : Y, ∃ a ∈ S, f a = y.1 := fun y => hYsub y.2
    choose g hgS hgf using hchoose
    have hg_inj : Function.Injective g := by
      intro y₁ y₂ hEq
      apply Subtype.ext
      rw [← hgf y₁, ← hgf y₂, hEq]
    refine ⟨Set.range g, ?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact hgS y
    · rw [Cardinal.mk_range_eq g hg_inj, hYcard]
    · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
      rw [hgf y₁, hgf y₂]
      by_cases hEq : y₁.1 = y₂.1
      · exact ⟨y₁.1, le_rfl, hEq.le⟩
      · exact hYcompat y₁.2 y₂.2 hEq

private lemma unbounded_card_eq {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {S : Set κ.ord.ToType} (hUnb : ∀ γ : κ.ord.ToType, ∃ α ∈ S, γ ≤ α) :
    #S = κ := by
  have hle : #S ≤ κ := (Cardinal.mk_set_le S).trans_eq (card_toType_ord κ)
  by_contra hne
  have hlt : #S < κ := lt_of_le_of_ne hle hne
  let e : Set.Iio κ.ord ≃o κ.ord.ToType := Ordinal.ToType.mk
  let emb : S → Ordinal.{u} := fun s => (e.symm s.1).1
  have hbd : ∀ s : S, emb s < κ.ord := fun s => (e.symm s.1).2
  have hsup : ⨆ s : S, emb s < κ.ord :=
    Ordinal.iSup_lt_of_lt_cof (by rwa [hκ.cof_ord]) hbd
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  have hsucc : (⨆ s : S, emb s) + 1 < κ.ord := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt hsup
  let γ : κ.ord.ToType := e ⟨(⨆ s : S, emb s) + 1, hsucc⟩
  obtain ⟨α, hαS, hγα⟩ := hUnb γ
  have h1 : (⨆ s : S, emb s) + 1 ≤ emb ⟨α, hαS⟩ := by
    have hle' : (⟨(⨆ s : S, emb s) + 1, hsucc⟩ : Set.Iio κ.ord) ≤ e.symm α := by
      simpa [γ] using e.symm.monotone hγα
    exact hle'
  have h2 : emb ⟨α, hαS⟩ ≤ ⨆ s : S, emb s :=
    Ordinal.le_iSup emb ⟨α, hαS⟩
  exact not_lt_of_ge (h1.trans h2) (Order.lt_succ _)

private lemma antichain_contradiction {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {B : Type u} [CompleteBooleanAlgebra B] (hB : IsKappaKnaster κ (Pos B))
    (w : κ.ord.ToType → Pos B) (hdisj : ∀ i j, i ≠ j → (w i).1 ⊓ (w j).1 = ⊥) :
    False := by
  have hw_inj : Function.Injective w := by
    intro i j hEq
    by_contra hne
    have hbot : (w i).1 = ⊥ := by
      have h1 := hdisj i j hne
      rw [hEq, inf_idem] at h1
      rw [hEq]
      exact h1
    exact (w i).2 hbot
  have hcard : #(Set.range w) = κ := by
    rw [Cardinal.mk_range_eq w hw_inj, card_toType_ord κ]
  obtain ⟨Y, hYsub, hYcard, hYcompat⟩ := hB (Set.range w) hcard
  have h1lt : (1 : Cardinal.{u}) < #Y := by
    rw [hYcard]
    simpa using hκ.nat_lt 1
  have hnt : Nontrivial Y := Cardinal.one_lt_iff_nontrivial.mp h1lt
  obtain ⟨⟨x, hxY⟩, ⟨y, hyY⟩, hxy⟩ := exists_pair_ne Y
  have hxy' : x ≠ y := fun h => hxy (Subtype.ext h)
  obtain ⟨i, rfl⟩ := hYsub hxY
  obtain ⟨j, rfl⟩ := hYsub hyY
  have hij : i ≠ j := fun h => hxy' (congrArg w h)
  obtain ⟨r, hrx, hry⟩ := hYcompat hxY hyY hxy'
  have hrbot : r.1 ≤ ⊥ := (le_inf hrx hry).trans_eq (hdisj i j hij)
  exact r.2 (le_bot_iff.mp hrbot)

/-! ### Section 2: Kunen's tail lemma for κ-Knaster complete Boolean algebras -/

private lemma unboundedVal_ne_bot {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {B : Type u} [CompleteBooleanAlgebra B] (hB : IsKappaKnaster κ (Pos B))
    (p : κ.ord.ToType → Pos B) :
    unboundedVal κ (fun α => (p α).1) ≠ ⊥ := by
  let d : κ.ord.ToType → B :=
    fun γ => ⨆ α : { α : κ.ord.ToType // γ ≤ α }, (p α.1).1
  have hd_anti : Antitone d := by
    intro γ₁ γ₂ hle
    refine iSup_le fun α => ?_
    exact le_iSup_of_le ⟨α.1, hle.trans α.2⟩ le_rfl
  have hd_ne_bot : ∀ γ, d γ ≠ ⊥ := by
    intro γ hbot
    have hle : (p γ).1 ≤ d γ := le_iSup_of_le ⟨γ, le_rfl⟩ le_rfl
    rw [hbot] at hle
    exact (p γ).2 (le_bot_iff.mp hle)
  intro hunb_bot
  have hdrop : ∀ γ : κ.ord.ToType, ∃ δ : κ.ord.ToType, γ < δ ∧ d δ < d γ := by
    intro γ
    by_contra hno
    push Not at hno
    have hle_all : ∀ δ : κ.ord.ToType, d γ ≤ d δ := by
      intro δ
      rcases le_or_gt δ γ with hle | hlt
      · exact hd_anti hle
      · exact ((lt_or_eq_of_le (hd_anti hlt.le)).resolve_left (hno δ hlt)).ge
    have hle_inf : d γ ≤ ⨅ δ : κ.ord.ToType, d δ := le_iInf hle_all
    change d γ ≤ unboundedVal κ (fun α => (p α).1) at hle_inf
    rw [hunb_bot] at hle_inf
    exact hd_ne_bot γ (le_bot_iff.mp hle_inf)
  let e : Set.Iio κ.ord ≃o κ.ord.ToType := Ordinal.ToType.mk
  have hdrop_ord : ∀ (o : Ordinal.{u}) (ho : o < κ.ord),
      ∃ (o' : Ordinal.{u}) (ho' : o' < κ.ord), o < o' ∧
        d (e ⟨o', ho'⟩) < d (e ⟨o, ho⟩) := by
    intro o ho
    obtain ⟨δ, hlt, hdlt⟩ := hdrop (e ⟨o, ho⟩)
    refine ⟨(e.symm δ).1, (e.symm δ).2, ?_, ?_⟩
    · have h1 : (⟨o, ho⟩ : Set.Iio κ.ord) < e.symm δ := by
        simpa using e.symm.strictMono hlt
      exact h1
    · simpa using hdlt
  let step : Ordinal.{u} → Ordinal.{u} := fun o =>
    if ho : o < κ.ord then Classical.choose (hdrop_ord o ho) else o
  have hstep_lt : ∀ {o : Ordinal.{u}} (ho : o < κ.ord), step o < κ.ord := by
    intro o ho
    simp only [step, dif_pos ho]
    exact (Classical.choose_spec (hdrop_ord o ho)).1
  have hstep_gt : ∀ {o : Ordinal.{u}} (ho : o < κ.ord), o < step o := by
    intro o ho
    simp only [step, dif_pos ho]
    exact (Classical.choose_spec (hdrop_ord o ho)).2.1
  have hstep_d : ∀ {o : Ordinal.{u}} (ho : o < κ.ord),
      d (e ⟨step o, hstep_lt ho⟩) < d (e ⟨o, ho⟩) := by
    intro o ho
    have hspec := (Classical.choose_spec (hdrop_ord o ho)).2.2
    have hEq : (⟨step o, hstep_lt ho⟩ : Set.Iio κ.ord) =
        ⟨Classical.choose (hdrop_ord o ho), (Classical.choose_spec (hdrop_ord o ho)).1⟩ := by
      apply Subtype.ext
      simp [step, dif_pos ho]
    rw [hEq]
    exact hspec
  let f : Ordinal.{u} → Ordinal.{u} := fun o =>
    Ordinal.limitRecOn o
      (0 : Ordinal.{u})
      (fun _ prev => step prev)
      (fun l _ ih => ⨆ t : l.ToType, ih (Ordinal.ToType.mk.symm t).1 (Ordinal.ToType.mk.symm t).2)
  have hf_zero : f 0 = 0 := Ordinal.limitRecOn_zero _ _ _
  have hf_add_one : ∀ ξ, f (ξ + 1) = step (f ξ) := fun ξ =>
    Ordinal.limitRecOn_add_one ξ _ _ _
  have hf_limit : ∀ l (hl : Order.IsSuccLimit l),
      f l = ⨆ t : l.ToType, f (Ordinal.ToType.mk.symm t).1 := fun l hl =>
    Ordinal.limitRecOn_limit l _ _ _ hl
  have hf_lt : ∀ ξ, ξ < κ.ord → f ξ < κ.ord := by
    intro ξ
    refine Ordinal.limitRecOn ξ ?_ ?_ ?_
    · intro _
      rw [hf_zero]
      exact hκ.ord_pos
    · intro a ih ha
      rw [hf_add_one]
      exact hstep_lt (ih (lt_trans (Order.lt_succ a) ha))
    · intro l hl ih hlκ
      rw [hf_limit l hl]
      have hcard_l : #(l.ToType) < κ.ord.cof := by
        rw [hκ.cof_ord, Cardinal.mk_toType]
        exact Cardinal.lt_ord.mp hlκ
      exact Ordinal.iSup_lt_of_lt_cof hcard_l fun t =>
        ih (Ordinal.ToType.mk.symm t).1 (Ordinal.ToType.mk.symm t).2
          ((Ordinal.ToType.mk.symm t).2.trans hlκ)
  have hf_mono : ∀ ξ η, ξ < η → η < κ.ord → f ξ < f η := by
    intro ξ η
    revert ξ
    refine Ordinal.limitRecOn η ?_ ?_ ?_
    · intro ξ hlt _
      exact absurd hlt (not_lt_of_ge (zero_le))
    · intro a ih ξ hlt haκ
      have ha' : a < κ.ord := (Order.lt_succ a).trans haκ
      rw [hf_add_one]
      rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hlt) with hξa | rfl
      · exact (ih ξ hξa ha').trans (hstep_gt (hf_lt a ha'))
      · exact hstep_gt (hf_lt ξ ha')
    · intro l hl ih ξ hlt hlκ
      have hsucc_lt : ξ + 1 < l := by
        rw [← Order.succ_eq_add_one]
        exact hl.succ_lt hlt
      rw [hf_limit l hl]
      have h1 : f ξ < f (ξ + 1) := by
        rw [hf_add_one]
        exact hstep_gt (hf_lt ξ (hlt.trans hlκ))
      let t0 : l.ToType := Ordinal.ToType.mk ⟨ξ + 1, hsucc_lt⟩
      have h2 : f (ξ + 1) ≤ ⨆ t : l.ToType, f (Ordinal.ToType.mk.symm t).1 := by
        have hle := Ordinal.le_iSup (fun t : l.ToType => f (Ordinal.ToType.mk.symm t).1) t0
        simpa [t0] using hle
      exact h1.trans_le h2
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  let w : κ.ord.ToType → Pos B := fun α =>
    let ξ := (e.symm α).1
    let hξ : ξ < κ.ord := (e.symm α).2
    let hξs : ξ + 1 < κ.ord := by
      rw [← Order.succ_eq_add_one]
      exact hlim.succ_lt hξ
    ⟨d (e ⟨f ξ, hf_lt ξ hξ⟩) ⊓ (d (e ⟨f (ξ + 1), hf_lt _ hξs⟩))ᶜ, by
      intro hbot
      have hle : d (e ⟨f ξ, hf_lt ξ hξ⟩) ≤ d (e ⟨f (ξ + 1), hf_lt _ hξs⟩) :=
        sdiff_eq_bot_iff.mp (by rwa [_root_.sdiff_eq])
      have hlt : d (e ⟨f (ξ + 1), hf_lt _ hξs⟩) < d (e ⟨f ξ, hf_lt ξ hξ⟩) := by
        have hEq : (⟨f (ξ + 1), hf_lt _ hξs⟩ : Set.Iio κ.ord) =
            ⟨step (f ξ), hstep_lt (hf_lt ξ hξ)⟩ := by
          apply Subtype.ext
          exact hf_add_one ξ
        rw [hEq]
        exact hstep_d (hf_lt ξ hξ)
      exact not_lt_of_ge hle hlt⟩
  have hw_disj : ∀ α β, α ≠ β → (w α).1 ⊓ (w β).1 = ⊥ := by
    have hlt_disj : ∀ {α β : κ.ord.ToType}, α < β → (w α).1 ⊓ (w β).1 = ⊥ := by
      intro α β hαβ
      let ξ := (e.symm α).1
      let η := (e.symm β).1
      have hξ : ξ < κ.ord := (e.symm α).2
      have hη : η < κ.ord := (e.symm β).2
      have hξη : ξ < η := e.symm.strictMono hαβ
      have hsucc_le : ξ + 1 ≤ η := Order.succ_le_of_lt hξη
      have hξs : ξ + 1 < κ.ord := by
        rw [← Order.succ_eq_add_one]
        exact hlim.succ_lt hξ
      have hf_le : f (ξ + 1) ≤ f η := by
        rcases eq_or_lt_of_le hsucc_le with hEq | hlt
        · exact (congrArg f hEq).le
        · exact (hf_mono _ _ hlt hη).le
      have hd_le : d (e ⟨f η, hf_lt η hη⟩) ≤ d (e ⟨f (ξ + 1), hf_lt _ hξs⟩) :=
        hd_anti (e.monotone hf_le)
      have h1 : (w α).1 ≤ (d (e ⟨f (ξ + 1), hf_lt _ hξs⟩))ᶜ := inf_le_right
      have h2 : (w β).1 ≤ d (e ⟨f (ξ + 1), hf_lt _ hξs⟩) :=
        inf_le_left.trans hd_le
      exact le_bot_iff.mp ((inf_le_inf h1 h2).trans_eq (compl_inf_self _))
    intro α β hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_disj hlt
    · rw [inf_comm]
      exact hlt_disj hgt
  exact antichain_contradiction hκ hB w hw_disj

/-! ### Section 3: Two-step iteration of κ-Knaster forcings is κ-Knaster -/

private theorem twoStepIter_knaster {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (B : Type u) [CompleteBooleanAlgebra B] (Q : BValuedPreorder B)
    (hB : IsKappaKnaster κ (Pos B)) (hQ : ForcesKappaKnaster B κ Q) :
    IsKappaKnaster κ (TwoStepIter B Q) := by
  intro X hX
  have hcard : #(κ.ord.ToType) = #X := (card_toType_ord κ).trans hX.symm
  obtain ⟨eX⟩ := Cardinal.eq.mp hcard
  let p : κ.ord.ToType → Pos B := fun α => (eX α).1.fst
  let q : κ.ord.ToType → Q.Carrier := fun α => (eX α).1.snd
  have hu : unboundedVal κ (fun α => (p α).1) ≠ ⊥ := unboundedVal_ne_bot hκ hB p
  obtain ⟨a, ha_le, hu_le, ha_compat⟩ := hQ q (fun α => (p α).1)
  let S : Set κ.ord.ToType := { α | a α ≠ ⊥ }
  have hS_unb : ∀ γ : κ.ord.ToType, ∃ α ∈ S, γ ≤ α := by
    intro γ
    by_contra hno
    push Not at hno
    have hsup_bot : (⨆ α : { α : κ.ord.ToType // γ ≤ α }, a α.1) = ⊥ := by
      refine le_bot_iff.mp (iSup_le fun α => ?_)
      have hbot : a α.1 = ⊥ := by
        by_contra hne
        exact not_le_of_gt (hno α.1 hne) α.2
      exact hbot.le
    have hle_bot : unboundedVal κ (fun α => (p α).1) ≤ ⊥ :=
      (hu_le.trans (iInf_le _ γ)).trans_eq hsup_bot
    exact hu (le_bot_iff.mp hle_bot)
  have hS_card : #S = κ := unbounded_card_eq hκ hS_unb
  let fPos : S → Pos B := fun s => ⟨a s.1, s.2⟩
  have hUniv : #(Set.univ : Set S) = κ := by
    rw [Cardinal.mk_univ]
    exact hS_card
  obtain ⟨I, _, hIcard, hIcompat⟩ := knaster_indexed hκ hB hUniv fPos
  let emb : S → TwoStepIter B Q := fun s => (eX s.1).1
  have hemb_inj : Function.Injective emb := by
    intro s₁ s₂ hEq
    exact Subtype.ext (eX.injective (Subtype.ext hEq))
  refine ⟨emb '' I, ?_, ?_, ?_⟩
  · rintro _ ⟨s, _, rfl⟩
    exact (eX s.1).2
  · rw [Cardinal.mk_image_eq hemb_inj, hIcard]
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    obtain ⟨rB, hr₁, hr₂⟩ := hIcompat s₁ hs₁ s₂ hs₂
    have hinf_ne : a s₁.1 ⊓ a s₂.1 ≠ ⊥ := by
      intro hbot
      have hle : rB.1 ≤ ⊥ := (le_inf hr₁ hr₂).trans_eq hbot
      exact rB.2 (le_bot_iff.mp hle)
    have hle_compat : a s₁.1 ⊓ a s₂.1 ≤ compatVal Q (q s₁.1) (q s₂.1) :=
      ha_compat s₁.1 s₂.1
    have hdecomp : a s₁.1 ⊓ a s₂.1 =
        ⨆ r : Q.Carrier, (a s₁.1 ⊓ a s₂.1) ⊓ (Q.leVal r (q s₁.1) ⊓ Q.leVal r (q s₂.1)) := by
      rw [← inf_iSup_eq]
      exact (inf_eq_left.mpr hle_compat).symm
    have hex : ∃ r : Q.Carrier,
        (a s₁.1 ⊓ a s₂.1) ⊓ (Q.leVal r (q s₁.1) ⊓ Q.leVal r (q s₂.1)) ≠ ⊥ := by
      by_contra hall
      push Not at hall
      have hbot : a s₁.1 ⊓ a s₂.1 = ⊥ := by
        rw [hdecomp]
        exact iSup_eq_bot.mpr hall
      exact hinf_ne hbot
    obtain ⟨r, hr_ne⟩ := hex
    let z : TwoStepIter B Q :=
      ⟨⟨(a s₁.1 ⊓ a s₂.1) ⊓ (Q.leVal r (q s₁.1) ⊓ Q.leVal r (q s₂.1)), hr_ne⟩, r⟩
    refine ⟨z, ?_, ?_⟩
    · exact ⟨(inf_le_left.trans inf_le_left).trans (ha_le s₁.1),
        inf_le_right.trans inf_le_left⟩
    · exact ⟨(inf_le_left.trans inf_le_right).trans (ha_le s₂.1),
        inf_le_right.trans inf_le_right⟩

/-! ### Section 4: Equivalence with the regular-open Boolean completion RO(P)⁺ -/

private def principalRegOpen {P : Type u} [Preorder P] (p : P) :
    { U : RegOpen P // U.1.Nonempty } :=
  ⟨⟨{ x : P | ∀ y ≤ x, ∃ z ≤ y, z ≤ p }, by
      intro x
      constructor
      · intro hx y hy
        obtain ⟨z, hzy, hzp⟩ := hx y hy
        exact ⟨z, hzy, fun w hw => ⟨w, le_rfl, hw.trans hzp⟩⟩
      · intro h y hy
        obtain ⟨r, hry, hr⟩ := h y hy
        obtain ⟨z, hzr, hzp⟩ := hr r le_rfl
        exact ⟨z, hzr.trans hry, hzp⟩⟩,
    ⟨p, fun y hy => ⟨y, le_rfl, hy⟩⟩⟩

private lemma principalRegOpen_le_of_mem {P : Type u} [Preorder P]
    {U : { U : RegOpen P // U.1.Nonempty }} {p : P} (hp : p ∈ U.1.1) :
    principalRegOpen p ≤ U := by
  intro x hx
  rw [U.1.2 x]
  intro y hy
  obtain ⟨z, hzy, hzp⟩ := hx y hy
  have hzU : z ∈ U.1.1 := by
    rw [U.1.2 z]
    intro w hw
    exact (U.1.2 p).mp hp w (hw.trans hzp)
  exact ⟨z, hzy, hzU⟩

private lemma principalRegOpen_mono {P : Type u} [Preorder P] {p q : P} (h : p ≤ q) :
    principalRegOpen p ≤ principalRegOpen q :=
  fun _ hx y hy =>
    let ⟨z, hzy, hzp⟩ := hx y hy
    ⟨z, hzy, hzp.trans h⟩

private lemma compat_principalRegOpen_iff {P : Type u} [Preorder P] (p q : P) :
    Compat (principalRegOpen p) (principalRegOpen q) ↔ Compat p q := by
  constructor
  · rintro ⟨W, hWp, hWq⟩
    obtain ⟨x, hxW⟩ := W.2
    obtain ⟨z, hzx, hzp⟩ := hWp hxW x le_rfl
    obtain ⟨w, hwz, hwq⟩ := hWq hxW z hzx
    exact ⟨w, hwz.trans hzp, hwq⟩
  · rintro ⟨r, hrp, hrq⟩
    exact ⟨principalRegOpen r, principalRegOpen_mono hrp, principalRegOpen_mono hrq⟩

private theorem regOpen_knaster_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (P : Type u) [Preorder P] :
    IsKappaKnaster κ P ↔ IsKappaKnaster κ { U : RegOpen P // U.1.Nonempty } := by
  constructor
  · intro hP X hX
    let pick : { U : RegOpen P // U.1.Nonempty } → P := fun U => Classical.choose U.2
    have hpick : ∀ U, pick U ∈ U.1.1 := fun U => Classical.choose_spec U.2
    obtain ⟨Y, hYsub, hYcard, hYcompat⟩ := knaster_indexed hκ hP hX pick
    refine ⟨Y, hYsub, hYcard, ?_⟩
    intro U hU V hV _
    obtain ⟨r, hrU, hrV⟩ := hYcompat U hU V hV
    exact ⟨principalRegOpen r,
      (principalRegOpen_mono hrU).trans (principalRegOpen_le_of_mem (hpick U)),
      (principalRegOpen_mono hrV).trans (principalRegOpen_le_of_mem (hpick V))⟩
  · intro hRO X hX
    obtain ⟨Y, hYsub, hYcard, hYcompat⟩ := knaster_indexed hκ hRO hX principalRegOpen
    refine ⟨Y, hYsub, hYcard, ?_⟩
    intro p hp q hq _
    exact (compat_principalRegOpen_iff p q).mp (hYcompat p hp q hq)

end OMA.P_mo_507653

/-! ### Main solution -/

theorem OMA.solution : type_of% @OMA.S_mo_507653.main := by
  intro κ hκ
  exact ⟨OMA.P_mo_507653.twoStepIter_knaster hκ, OMA.P_mo_507653.regOpen_knaster_iff hκ⟩
