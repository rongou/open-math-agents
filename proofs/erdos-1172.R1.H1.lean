-- Credit: @longvvy
import OMAReductions.R_erdos_1172_R1

/- Adapted from @bigdegenenergy's erdos-1172.R2.H1 proof and R2 reduction.
   Extract the requested initial segment directly in each colour. -/
namespace OMA.P_erdos_1172_R1_H1

open Cardinal Ordinal

lemma exists_subset_orderTypeOf_eq {α β : Ordinal.{0}} {s : Set α.ToType}
    (hβ : β ≤ OMA.S_erdos_1172.orderTypeOf s) :
    ∃ t : Set α.ToType, t ⊆ s ∧ OMA.S_erdos_1172.orderTypeOf t = β := by
  rcases hβ.eq_or_lt with rfl | hlt
  · exact ⟨s, Set.Subset.rfl, rfl⟩
  · obtain ⟨x, hx⟩ := Ordinal.typein_surj ((· < ·) : s → s → Prop) hlt
    refine ⟨{y : α.ToType | y ∈ s ∧ y < x.1}, fun _ hy => hy.1, ?_⟩
    have e : {y : α.ToType | y ∈ s ∧ y < x.1} ≃o Set.Iio x :=
      { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        invFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact (OrderIso.ordinalType_congr e).trans ((Ordinal.type_Iio_lt x).trans hx)



private abbrev X := (ω_ 3 : Ordinal.{0}).ToType
private abbrev I := (ω_ 1 : Ordinal.{0}).ToType
private abbrev J := (ω_ 2 : Ordinal.{0}).ToType

private lemma mk_omega_toType (n : Ordinal.{0}) : #((ω_ n).ToType) = ℵ_ n := by
  rw [← Cardinal.ord_aleph, Cardinal.mk_ord_toType]

private lemma isRegular_aleph_two : (ℵ_ 2 : Cardinal.{0}).IsRegular := by
  have h2 : (2 : Ordinal.{0}) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2]
  exact Cardinal.isRegular_aleph_add_one 1

private lemma aleph_two_eq_succ_one : (ℵ_ 2 : Cardinal.{0}) = Order.succ (ℵ_ 1) := by
  have h2 : (2 : Ordinal.{0}) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, ← Cardinal.succ_aleph]

private lemma nonempty_J : Nonempty J := by
  rw [← Cardinal.mk_ne_zero_iff, mk_omega_toType]
  exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_aleph 2)).ne'

private lemma exists_gt_of_map (f : I → J) : ∃ γ : J, ∀ i : I, f i < γ := by
  let g : I → Ordinal.{0} := fun i => Ordinal.typein ((· < ·) : J → J → Prop) (f i)
  have hcof : #I < (ω_ 2 : Ordinal.{0}).cof := by
    rw [mk_omega_toType, isRegular_aleph_two.cof_omega_eq]
    exact Cardinal.aleph_lt_aleph.mpr one_lt_two
  have hg : ∀ i : I, g i < (ω_ 2 : Ordinal.{0}) := fun i => Ordinal.typein_lt_self (f i)
  have hl : (⨆ i : I, g i + 1) < (ω_ 2 : Ordinal.{0}) :=
    Ordinal.iSup_add_one_lt_of_lt_cof hcof hg
  have hl_lt : (⨆ i : I, g i + 1) < Ordinal.type ((· < ·) : J → J → Prop) := by
    rw [Ordinal.type_toType]
    exact hl
  refine ⟨Ordinal.enum ((· < ·) : J → J → Prop) ⟨⨆ i : I, g i + 1, hl_lt⟩, fun i => ?_⟩
  rw [← Ordinal.typein_lt_typein ((· < ·) : J → J → Prop), Ordinal.typein_enum]
  exact (Order.lt_add_one_iff.mpr le_rfl).trans_le
    (le_ciSup Ordinal.bddAbove_of_small i)

private lemma mk_Iio_J_le_I (ξ : J) : #{η : J // η < ξ} ≤ #I := by
  have hlt : #{η : J // η < ξ} < (ℵ_ 2 : Cardinal.{0}) := by
    have hcard : #{η : J // η < ξ} = (Ordinal.typein ((· < ·) : J → J → Prop) ξ).card := by
      rw [← Ordinal.type_Iio_lt ξ, Ordinal.card_type]
      rfl
    rw [hcard]
    have hlt_ord : Ordinal.typein ((· < ·) : J → J → Prop) ξ < (ℵ_ 2 : Cardinal.{0}).ord := by
      rw [Cardinal.ord_aleph]
      exact Ordinal.typein_lt_self ξ
    exact Cardinal.lt_ord.mp hlt_ord
  rw [aleph_two_eq_succ_one, Order.lt_succ_iff] at hlt
  rwa [mk_omega_toType]

private lemma nonempty_emb_Iio (ξ : J) : Nonempty ({η : J // η < ξ} ↪ I) :=
  Cardinal.mk_ne_zero_iff.mp
    (mt Cardinal.mk_embedding_eq_zero_iff_lt.mp (not_lt.mpr (mk_Iio_J_le_I ξ)))

private noncomputable def enumPred (ξ : J) : I → Option {η : J // η < ξ} :=
  let emb : {η : J // η < ξ} ↪ I := Classical.choice (nonempty_emb_Iio ξ)
  fun i => by
    classical
    exact if h : ∃ η : {η : J // η < ξ}, emb η = i then some (Classical.choose h) else none

private lemma enumPred_surj (ξ : J) (η : {η : J // η < ξ}) :
    ∃ i : I, enumPred ξ i = some η := by
  classical
  let emb : {η : J // η < ξ} ↪ I := Classical.choice (nonempty_emb_Iio ξ)
  refine ⟨emb η, ?_⟩
  change (if h : ∃ η', emb η' = emb η then some (Classical.choose h) else none) = some η
  have h : ∃ η', emb η' = emb η := ⟨η, rfl⟩
  rw [dif_pos h]
  congr 1
  exact emb.injective (Classical.choose_spec h)

private lemma mk_types_le (hch : (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2) {S : Set X} (hS : #S ≤ ℵ_ 2) :
    #(I → Option (S × Bool)) ≤ ℵ_ 2 := by
  have h2_le : (2 : Cardinal.{0}) ≤ ℵ_ 2 := by
    calc (2 : Cardinal.{0}) ≤ ℵ₀ := (Cardinal.natCast_lt_aleph0 (n := 2)).le
      _ ≤ ℵ_ 2 := Cardinal.aleph0_le_aleph 2
  have h1_le : (1 : Cardinal.{0}) ≤ ℵ_ 2 := by
    calc (1 : Cardinal.{0}) ≤ 2 := by norm_num
      _ ≤ ℵ_ 2 := h2_le
  have hopt : #(Option (S × Bool)) ≤ ℵ_ 2 := by
    rw [Cardinal.mk_option, Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_id, Cardinal.lift_id]
    calc #S * 2 + 1
        ≤ ℵ_ 2 * ℵ_ 2 + ℵ_ 2 := by gcongr
      _ = ℵ_ 2 + ℵ_ 2 := by rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 2)]
      _ = ℵ_ 2 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 2)
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_omega_toType]
  calc #(Option (S × Bool)) ^ ℵ_ 1
      ≤ (ℵ_ 2) ^ ℵ_ 1 := Cardinal.power_le_power_right hopt
    _ = ((2 : Cardinal.{0}) ^ ℵ_ 1) ^ ℵ_ 1 := by rw [hch]
    _ = (2 : Cardinal.{0}) ^ (ℵ_ 1 * ℵ_ 1) := by rw [← Cardinal.power_mul]
    _ = (2 : Cardinal.{0}) ^ ℵ_ 1 := by rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)]
    _ = ℵ_ 2 := hch

private def Realizes (c : X → X → Bool) (p : I → Option (X × Bool)) (x : X) : Prop :=
  ∀ i a b, p i = some (a, b) → a ≠ x ∧ c a x = b

private def liftType {S : Set X} (p : I → Option (S × Bool)) : I → Option (X × Bool) :=
  fun i => (p i).map fun ab => (ab.1.1, ab.2)

private noncomputable def step (c : X → X → Bool) (S : Set X) : Set X :=
  S ∪ Set.range (fun p : {p : I → Option (S × Bool) // ∃ y : X, Realizes c (liftType p) y} =>
    Classical.choose p.2)

private lemma mk_step_le (c : X → X → Bool) (hch : (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2)
    {S : Set X} (hS : #S ≤ ℵ_ 2) : #(step c S) ≤ ℵ_ 2 := by
  calc #(step c S)
      ≤ #S + #(Set.range (fun p : {p : I → Option (S × Bool) // ∃ y : X, Realizes c (liftType p) y} =>
          Classical.choose p.2)) := Cardinal.mk_union_le _ _
    _ ≤ #S + #{p : I → Option (S × Bool) // ∃ y : X, Realizes c (liftType p) y} := by
        gcongr
        exact Cardinal.mk_range_le
    _ ≤ #S + #(I → Option (S × Bool)) := by
        gcongr
        exact Cardinal.mk_subtype_le _
    _ ≤ ℵ_ 2 + ℵ_ 2 := add_le_add hS (mk_types_le hch hS)
    _ = ℵ_ 2 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 2)

private noncomputable def stage (c : X → X → Bool) : J → Set X :=
  WellFounded.fix (wellFounded_lt (α := J)) fun α rec =>
    step c (⋃ β : {β : J // β < α}, rec β.1 β.2)

private lemma stage_eq (c : X → X → Bool) (α : J) :
    stage c α = step c (⋃ β : {β : J // β < α}, stage c β.1) := by
  unfold stage
  rw [WellFounded.fix_eq]

private lemma mk_stage_le (c : X → X → Bool) (hch : (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2) :
    ∀ α : J, #(stage c α) ≤ ℵ_ 2 := by
  intro α
  refine WellFounded.induction (C := fun α : J => #(stage c α) ≤ ℵ_ 2)
    (wellFounded_lt (α := J)) α ?_
  intro α ih
  rw [stage_eq]
  apply mk_step_le c hch
  calc #(⋃ β : {β : J // β < α}, stage c β.1)
      ≤ #{β : J // β < α} * ⨆ β : {β : J // β < α}, #(stage c β.1) := Cardinal.mk_iUnion_le _
    _ ≤ #J * ℵ_ 2 := by
        gcongr
        · exact Cardinal.mk_subtype_le _
        · exact ciSup_le' fun β => ih β.1 β.2
    _ = ℵ_ 2 * ℵ_ 2 := by rw [mk_omega_toType]
    _ = ℵ_ 2 := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 2)

private def closureSet (c : X → X → Bool) : Set X :=
  ⋃ α : J, stage c α

private lemma mk_closureSet_le (c : X → X → Bool) (hch : (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2) :
    #(closureSet c) ≤ ℵ_ 2 := by
  calc #(closureSet c)
      ≤ #J * ⨆ α : J, #(stage c α) := Cardinal.mk_iUnion_le _
    _ ≤ #J * ℵ_ 2 := by
        gcongr
        exact ciSup_le' fun α => mk_stage_le c hch α
    _ = ℵ_ 2 * ℵ_ 2 := by rw [mk_omega_toType]
    _ = ℵ_ 2 := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 2)

private lemma exists_not_mem_closureSet (c : X → X → Bool)
    (hch : (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2) : ∃ z : X, z ∉ closureSet c := by
  by_contra hall
  push Not at hall
  have huniv : closureSet c = Set.univ := Set.eq_univ_of_forall hall
  have hle : (ℵ_ 3 : Cardinal.{0}) ≤ ℵ_ 2 := by
    calc (ℵ_ 3 : Cardinal.{0})
        = #X := (mk_omega_toType 3).symm
      _ = #(Set.univ : Set X) := (Cardinal.mk_univ (α := X)).symm
      _ = #(closureSet c) := by rw [huniv]
      _ ≤ ℵ_ 2 := mk_closureSet_le c hch
  have hlt : (ℵ_ 2 : Cardinal.{0}) < ℵ_ 3 := Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact not_lt_of_ge hle hlt

private lemma closureSet_closed (c : X → X → Bool)
    (p : I → Option (X × Bool))
    (hp : ∀ i a b, p i = some (a, b) → a ∈ closureSet c)
    (hreal : ∃ y : X, Realizes c p y) :
    ∃ y ∈ closureSet c, Realizes c p y := by
  have hf_ex : ∀ i : I, ∃ α : J, ∀ a b, p i = some (a, b) → a ∈ stage c α := by
    intro i
    cases hpi : p i with
    | none => exact ⟨Classical.choice nonempty_J, fun _ _ h => by simp at h⟩
    | some ab =>
      rcases Set.mem_iUnion.mp (hp i ab.1 ab.2 hpi) with ⟨α, hα⟩
      refine ⟨α, fun a b h => ?_⟩
      have hEq : ab = (a, b) := Option.some.inj h
      subst hEq
      exact hα
  let f : I → J := fun i => Classical.choose (hf_ex i)
  obtain ⟨γ, hγ⟩ := exists_gt_of_map f
  let S : Set X := ⋃ β : {β : J // β < γ}, stage c β.1
  have hmemS : ∀ i a b, p i = some (a, b) → a ∈ S := fun i a b hpi =>
    Set.mem_iUnion.mpr ⟨⟨f i, hγ i⟩, Classical.choose_spec (hf_ex i) a b hpi⟩
  have hp'_ex : ∀ i : I, ∃ q : Option (S × Bool), q.map (fun ab => (ab.1.1, ab.2)) = p i := by
    intro i
    cases hpi : p i with
    | none => exact ⟨none, rfl⟩
    | some ab => exact ⟨some (⟨ab.1, hmemS i ab.1 ab.2 hpi⟩, ab.2), rfl⟩
  let p' : I → Option (S × Bool) := fun i => Classical.choose (hp'_ex i)
  have hlift : liftType p' = p := funext fun i => Classical.choose_spec (hp'_ex i)
  have hreal' : ∃ y : X, Realizes c (liftType p') y := hlift.symm ▸ hreal
  refine ⟨Classical.choose hreal', ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨γ, ?_⟩
    rw [stage_eq]
    exact Or.inr ⟨⟨p', hreal'⟩, rfl⟩
  · rw [← hlift]
    exact Classical.choose_spec hreal'

private lemma nextElem_exists (c : X → X → Bool) (z : X) (hz : z ∉ closureSet c)
    (ξ : J) (rec : ∀ η : J, η < ξ → closureSet c) :
    ∃ y ∈ closureSet c,
      Realizes c (fun i => (enumPred ξ i).map fun η => ((rec η.1 η.2 : X), c (rec η.1 η.2) z)) y := by
  let p : I → Option (X × Bool) := fun i =>
    (enumPred ξ i).map fun η => ((rec η.1 η.2 : X), c (rec η.1 η.2) z)
  have hp : ∀ i a b, p i = some (a, b) → a ∈ closureSet c := by
    intro i a b hpi
    cases he : enumPred ξ i with
    | none => simp [p, he] at hpi
    | some η =>
      simp [p, he] at hpi
      rw [← hpi.1]
      exact (rec η.1 η.2).2
  have hreal : ∃ y : X, Realizes c p y := by
    refine ⟨z, fun i a b hpi => ?_⟩
    cases he : enumPred ξ i with
    | none => simp [p, he] at hpi
    | some η =>
      simp [p, he] at hpi
      refine ⟨?_, ?_⟩
      · intro hEq
        apply hz
        rw [← hEq, ← hpi.1]
        exact (rec η.1 η.2).2
      · rw [← hpi.1, ← hpi.2]
  exact closureSet_closed c p hp hreal

private noncomputable def nextElem (c : X → X → Bool) (z : X) (hz : z ∉ closureSet c)
    (ξ : J) (rec : ∀ η : J, η < ξ → closureSet c) : closureSet c :=
  ⟨Classical.choose (nextElem_exists c z hz ξ rec),
    (Classical.choose_spec (nextElem_exists c z hz ξ rec)).1⟩

private lemma nextElem_realizes (c : X → X → Bool) (z : X) (hz : z ∉ closureSet c)
    (ξ : J) (rec : ∀ η : J, η < ξ → closureSet c) :
    Realizes c (fun i => (enumPred ξ i).map fun η => ((rec η.1 η.2 : X), c (rec η.1 η.2) z))
      (nextElem c z hz ξ rec).1 :=
  (Classical.choose_spec (nextElem_exists c z hz ξ rec)).2

private lemma exists_homog_seq (c : X → X → Bool) (hch : (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2) :
    ∃ (z : X) (x : J → X),
      (∀ η ξ : J, η < ξ → x η ≠ x ξ ∧ c (x η) (x ξ) = c (x η) z) := by
  obtain ⟨z, hz⟩ := exists_not_mem_closureSet c hch
  let build : J → closureSet c :=
    WellFounded.fix (wellFounded_lt (α := J)) (nextElem c z hz)
  refine ⟨z, fun ξ => (build ξ).1, ?_⟩
  intro η ξ hηξ
  have hbuild_eq : build ξ = nextElem c z hz ξ (fun η' _ => build η') :=
    WellFounded.fix_eq (wellFounded_lt (α := J)) (nextElem c z hz) ξ
  have hreal_ξ : Realizes c
      (fun i => (enumPred ξ i).map fun η' => ((build η'.1 : X), c (build η'.1) z))
      (build ξ).1 := by
    rw [hbuild_eq]
    exact nextElem_realizes c z hz ξ (fun η' _ => build η')
  obtain ⟨i, hi⟩ := enumPred_surj ξ ⟨η, hηξ⟩
  have hpi : (enumPred ξ i).map (fun η' => ((build η'.1 : X), c (build η'.1) z)) =
      some ((build η).1, c (build η).1 z) := by
    simp [hi]
  exact hreal_ξ i (build η).1 (c (build η).1 z) hpi

private lemma exists_clique_of_mk_ge {β : Ordinal.{0}} (hβ : β ≤ ω_ 2) {G : SimpleGraph X} {S : Set X}
    (hG : G.IsClique S) (hS : (ℵ_ 2 : Cardinal.{0}) ≤ #S) :
    ∃ t : Set X, G.IsClique t ∧ OMA.S_erdos_1172.orderTypeOf t = β := by
  have hle : (ω_ 2 : Ordinal.{0}) ≤ OMA.S_erdos_1172.orderTypeOf S := by
    rw [← Cardinal.ord_aleph]
    exact (Cardinal.ord_le_ord.mpr hS).trans (Cardinal.ord_le_type ((· < ·) : S → S → Prop))
  obtain ⟨t, hts, ht⟩ := exists_subset_orderTypeOf_eq (hβ.trans hle)
  exact ⟨t, hG.subset hts, ht⟩

theorem erdos_rado_h1 : OMA.R_erdos_1172_R1.H1 := by
  classical
  intro hgch red blue hcompl
  have hch : (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2 := by
    simpa [Order.succ_eq_add_one, one_add_one_eq_two] using hgch 1
  let c : X → X → Bool := fun u v => decide (red.Adj u v)
  obtain ⟨z, x, hx⟩ := exists_homog_seq c hch
  have hx_inj : Function.Injective x := by
    intro η ξ hEq
    rcases lt_trichotomy η ξ with hlt | rfl | hgt
    · exact False.elim ((hx η ξ hlt).1 hEq)
    · rfl
    · exact False.elim ((hx ξ η hgt).1 hEq.symm)
  let R : Set J := {η | c (x η) z = true}
  let B : Set J := {η | c (x η) z = false}
  have hRB : (ℵ_ 2 : Cardinal.{0}) ≤ #R ∨ (ℵ_ 2 : Cardinal.{0}) ≤ #B := by
    by_contra h
    push Not at h
    have hunion : R ∪ B = Set.univ := by
      ext η
      simp only [Set.mem_union, Set.mem_univ, iff_true, R, B]
      cases hval : c (x η) z <;> simp [hval]
    have hle : (ℵ_ 2 : Cardinal.{0}) ≤ #R + #B := by
      calc (ℵ_ 2 : Cardinal.{0})
          = #J := (mk_omega_toType 2).symm
        _ = #(Set.univ : Set J) := (Cardinal.mk_univ).symm
        _ = #(R ∪ B : Set J) := by rw [hunion]
        _ ≤ #R + #B := Cardinal.mk_union_le R B
    have hlt : #R + #B < ℵ_ 2 :=
      Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 2) h.1 h.2
    exact not_lt_of_ge hle hlt
  rcases hRB with hR | hB
  · left
    have hclique : red.IsClique (x '' R) := by
      rintro _ ⟨η, hη, rfl⟩ _ ⟨ξ, hξ, rfl⟩ hne
      have hne' : η ≠ ξ := fun h => hne (congrArg x h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have htrue : c (x η) (x ξ) = true := (hx η ξ hlt).2.trans hη
        exact of_decide_eq_true htrue
      · have htrue : c (x ξ) (x η) = true := (hx ξ η hgt).2.trans hξ
        exact (red.adj_comm _ _).mp (of_decide_eq_true htrue)
    have hmk : (ℵ_ 2 : Cardinal.{0}) ≤ #(x '' R) := by
      rwa [Cardinal.mk_image_eq hx_inj]
    exact exists_clique_of_mk_ge le_rfl hclique hmk
  · right
    have hclique : blue.IsClique (x '' B) := by
      rintro _ ⟨η, hη, rfl⟩ _ ⟨ξ, hξ, rfl⟩ hne
      rw [← hcompl.compl_eq, SimpleGraph.compl_adj]
      refine ⟨hne, ?_⟩
      have hne' : η ≠ ξ := fun h => hne (congrArg x h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hfalse : c (x η) (x ξ) = false := (hx η ξ hlt).2.trans hη
        exact of_decide_eq_false hfalse
      · have hfalse : c (x ξ) (x η) = false := (hx ξ η hgt).2.trans hξ
        intro hadj
        exact of_decide_eq_false hfalse ((red.adj_comm _ _).mp hadj)
    have hmk : (ℵ_ 2 : Cardinal.{0}) ≤ #(x '' B) := by
      rwa [Cardinal.mk_image_eq hx_inj]
    have hlim : Order.IsSuccLimit (ω_ 2 : Ordinal.{0}) := Cardinal.isSuccLimit_omega 2
    have hlt := hlim.add_natCast_lt (Ordinal.omega_lt_omega.mpr (show (1 : Ordinal.{0}) < 2 from one_lt_two)) 2
    rw [Nat.cast_two] at hlt
    exact exists_clique_of_mk_ge hlt.le hclique hmk

end OMA.P_erdos_1172_R1_H1

theorem OMA.solution : OMA.R_erdos_1172_R1.H1 := OMA.P_erdos_1172_R1_H1.erdos_rado_h1
