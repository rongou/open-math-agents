import OMAStatements.S_mo_288011

namespace MO288011Disproof

open OMA.S_mo_288011
open FirstOrder
open scoped FirstOrder

noncomputable section

private def base : ZFSet.{0} := ZFSet.vonNeumann (Order.succ (ZFSet.rank ZFSet.omega))

private def pureStage : ℕ → ZFSet.{0}
  | 0 => base
  | n + 1 => ZFSet.powerset (pureStage n)

private def pureBound : ZFSet.{0} := ZFSet.iUnion pureStage

private theorem base_trans : base.IsTransitive := ZFSet.isTransitive_vonNeumann _

private theorem omega_mem_base : ZFSet.omega ∈ base :=
  ZFSet.mem_vonNeumann_succ _

private theorem pureStage_trans (n : ℕ) : (pureStage n).IsTransitive := by
  induction n with
  | zero => exact base_trans
  | succ n ih => exact ih.powerset

private theorem pureBound_trans : pureBound.IsTransitive :=
  ZFSet.IsTransitive.iUnion pureStage_trans

private theorem mem_pureBound {x : ZFSet.{0}} : x ∈ pureBound ↔ ∃ n, x ∈ pureStage n :=
  ZFSet.mem_iUnion

private theorem base_subset_pure : base ⊆ pureBound :=
  fun _ hx => mem_pureBound.2 ⟨0, hx⟩

-- Ambient membership in an atom includes the marker.
private def atoms : ZFSet.{0} :=
  ZFSet.sep (fun x => pureBound ∈ x) (ZFSet.powerset (insert pureBound pureBound))

private theorem atom_marker {x : ZFSet.{0}} (hx : x ∈ atoms) : pureBound ∈ x := by
  change x ∈ ZFSet.sep (fun y => pureBound ∈ y) (ZFSet.powerset (insert pureBound pureBound)) at hx
  exact (ZFSet.mem_sep.1 hx).2

private theorem atom_not_pure {x : ZFSet.{0}} (hx : x ∈ atoms) : x ∉ pureBound :=
  fun hp => ZFSet.mem_irrefl _ (pureBound_trans.mem_trans (atom_marker hx) hp)

private def Clean (x : ZFSet.{0}) : Prop := ¬ ∃ a ∈ atoms, x = ({a} : ZFSet.{0})

private theorem clean_of_pure {x : ZFSet.{0}} (hx : x ∈ pureBound) : Clean x := by
  rintro ⟨a, ha, rfl⟩
  exact atom_not_pure ha (pureBound_trans.mem_trans (ZFSet.mem_singleton.2 rfl) hx)

private def stage : ℕ → ZFSet.{0}
  | 0 => atoms ∪ base
  | n + 1 => atoms ∪ ZFSet.sep Clean (ZFSet.powerset (stage n))

private theorem mem_stage_zero {x : ZFSet.{0}} : x ∈ stage 0 ↔ x ∈ atoms ∨ x ∈ base :=
  ZFSet.mem_union

private theorem mem_stage_succ {n : ℕ} {x : ZFSet.{0}} :
    x ∈ stage (n + 1) ↔ x ∈ atoms ∨ (x ⊆ stage n ∧ Clean x) := by
  simp only [stage, ZFSet.mem_union, ZFSet.mem_sep, ZFSet.mem_powerset]

private theorem stage_step (n : ℕ) : stage n ⊆ stage (n + 1) := by
  induction n with
  | zero =>
      intro x hx
      rcases mem_stage_zero.1 hx with ha | hp
      · exact mem_stage_succ.2 (Or.inl ha)
      · refine mem_stage_succ.2 (Or.inr ⟨?_, clean_of_pure (base_subset_pure hp)⟩)
        intro y hy
        exact mem_stage_zero.2 (Or.inr (base_trans.mem_trans hy hp))
  | succ n ih =>
      intro x hx
      rcases mem_stage_succ.1 hx with ha | ⟨hs, hc⟩
      · exact mem_stage_succ.2 (Or.inl ha)
      · exact mem_stage_succ.2 (Or.inr ⟨fun _ hy => ih (hs hy), hc⟩)

private theorem stage_mono : Monotone stage := monotone_nat_of_le_succ stage_step

private theorem mem_pureStage_of_subset {n : ℕ} {x : ZFSet.{0}}
    (hx : x ∈ stage n) (hs : x ⊆ pureBound) : x ∈ pureStage n := by
  induction n generalizing x with
  | zero =>
      rcases mem_stage_zero.1 hx with ha | hp
      · exact (ZFSet.mem_irrefl _ (hs (atom_marker ha))).elim
      · exact hp
  | succ n ih =>
      rcases mem_stage_succ.1 hx with ha | ⟨hsub, _⟩
      · exact (ZFSet.mem_irrefl _ (hs (atom_marker ha))).elim
      · change x ∈ ZFSet.powerset (pureStage n)
        refine ZFSet.mem_powerset.2 (fun y hy => ?_)
        apply ih
        · exact hsub hy
        · exact pureBound_trans.subset_of_mem (hs hy)

private theorem marker_not_stage (n : ℕ) : pureBound ∉ stage n := by
  intro h
  exact ZFSet.mem_irrefl _ (mem_pureBound.2 ⟨n, mem_pureStage_of_subset h (fun _ hx => hx)⟩)

private def contents (x : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if x ∈ atoms then {x} else x

private theorem atom_contents {x : ZFSet.{0}} (h : x ∈ atoms) :
    contents x = ({x} : ZFSet.{0}) := by simp only [contents, if_pos h]

private theorem regular_contents {x : ZFSet.{0}} (h : x ∉ atoms) : contents x = x := by
  simp only [contents, if_neg h]

private theorem contents_subset_stage {n : ℕ} {x : ZFSet.{0}} (hx : x ∈ stage n) :
    contents x ⊆ stage n := by
  classical
  by_cases ha : x ∈ atoms
  · rw [atom_contents ha]
    intro y hy
    obtain rfl := ZFSet.mem_singleton.1 hy
    exact hx
  · rw [regular_contents ha]
    cases n with
    | zero =>
        have hp := (mem_stage_zero.1 hx).resolve_left ha
        exact fun _ hy => mem_stage_zero.2 (Or.inr (base_trans.mem_trans hy hp))
    | succ n =>
        have hs := ((mem_stage_succ.1 hx).resolve_left ha).1
        exact fun _ hy => stage_step n (hs hy)

private def carrierSet : ZFSet.{0} := ZFSet.iUnion stage

private abbrev Domain := {x : ZFSet.{0} // x ∈ carrierSet}

private theorem mem_carrier {x : ZFSet.{0}} : x ∈ carrierSet ↔ ∃ n, x ∈ stage n :=
  ZFSet.mem_iUnion

private theorem atom_mem_carrier {x : ZFSet.{0}} (hx : x ∈ atoms) : x ∈ carrierSet :=
  mem_carrier.2 ⟨0, mem_stage_zero.2 (Or.inl hx)⟩

private theorem clean_of_regular {x : ZFSet.{0}} (hx : x ∈ carrierSet) (ha : x ∉ atoms) :
    Clean x := by
  obtain ⟨n, hn⟩ := mem_carrier.1 hx
  cases n with
  | zero => exact clean_of_pure (base_subset_pure ((mem_stage_zero.1 hn).resolve_left ha))
  | succ n => exact ((mem_stage_succ.1 hn).resolve_left ha).2

private theorem contents_closed {x y : ZFSet.{0}} (hx : x ∈ carrierSet) (hy : y ∈ contents x) :
    y ∈ carrierSet := by
  obtain ⟨n, hn⟩ := mem_carrier.1 hx
  exact mem_carrier.2 ⟨n, contents_subset_stage hn hy⟩

private def modelMem (x y : Domain) : Prop := x.val ∈ contents y.val

private theorem model_ext {x y : Domain} (h : ∀ z : Domain, modelMem z x ↔ modelMem z y) :
    x = y := by
  classical
  have he : contents x.val = contents y.val := by
    apply ZFSet.ext
    intro z
    exact ⟨fun hz => (h ⟨z, contents_closed x.property hz⟩).1 hz,
      fun hz => (h ⟨z, contents_closed y.property hz⟩).2 hz⟩
  by_cases hx : x.val ∈ atoms <;> by_cases hy : y.val ∈ atoms
  · rw [atom_contents hx, atom_contents hy] at he
    exact Subtype.ext (ZFSet.singleton_inj.1 he)
  · rw [atom_contents hx, regular_contents hy] at he
    exact (clean_of_regular y.property hy ⟨x.val, hx, he.symm⟩).elim
  · rw [regular_contents hx, atom_contents hy] at he
    exact (clean_of_regular x.property hx ⟨y.val, hy, he⟩).elim
  · rw [regular_contents hx, regular_contents hy] at he
    exact Subtype.ext he

-- An ambient singleton of an atom is represented by the atom itself.
private theorem represent {n : ℕ} {s : ZFSet.{0}} (hs : s ⊆ stage n) :
    ∃ x : Domain, contents x.val = s := by
  classical
  by_cases hc : Clean s
  · have ha : s ∉ atoms := fun h => marker_not_stage n (hs (atom_marker h))
    exact ⟨⟨s, mem_carrier.2 ⟨n + 1, mem_stage_succ.2 (Or.inr ⟨hs, hc⟩)⟩⟩,
      regular_contents ha⟩
  · have he : ∃ a ∈ atoms, s = ({a} : ZFSet.{0}) := Classical.not_not.1 hc
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨⟨a, atom_mem_carrier ha⟩, atom_contents ha⟩

private theorem model_empty : ∃ e : Domain, ∀ z : Domain, ¬ modelMem z e := by
  have hs : (∅ : ZFSet.{0}) ⊆ stage 0 := fun z hz => (ZFSet.notMem_empty z hz).elim
  obtain ⟨e, he⟩ := represent hs
  refine ⟨e, fun z hz => ?_⟩
  change z.val ∈ contents e.val at hz
  rw [he] at hz
  exact ZFSet.notMem_empty z.val hz

private theorem model_pair (a b : Domain) :
    ∃ p : Domain, ∀ z : Domain, modelMem z p ↔ z = a ∨ z = b := by
  obtain ⟨m, hm⟩ := mem_carrier.1 a.property
  obtain ⟨n, hn⟩ := mem_carrier.1 b.property
  have hs : ({a.val, b.val} : ZFSet.{0}) ⊆ stage (max m n) := by
    intro z hz
    rcases ZFSet.mem_pair.1 hz with rfl | rfl
    · exact stage_mono (le_max_left m n) hm
    · exact stage_mono (le_max_right m n) hn
  obtain ⟨p, hp⟩ := represent hs
  refine ⟨p, fun z => ?_⟩
  change z.val ∈ contents p.val ↔ z = a ∨ z = b
  rw [hp, ZFSet.mem_pair]
  exact ⟨fun h => h.elim (fun ha => Or.inl (Subtype.ext ha)) (fun hb => Or.inr (Subtype.ext hb)),
    fun h => h.elim (fun ha => Or.inl (congrArg Subtype.val ha))
      (fun hb => Or.inr (congrArg Subtype.val hb))⟩

private theorem model_separate (a : Domain) (p : Domain → Prop) :
    ∃ b : Domain, ∀ z : Domain, modelMem z b ↔ modelMem z a ∧ p z := by
  obtain ⟨n, hn⟩ := mem_carrier.1 a.property
  let s := ZFSet.sep (fun x => ∃ hx : x ∈ carrierSet, p ⟨x, hx⟩) (contents a.val)
  have hs : s ⊆ stage n := fun _ hz => contents_subset_stage hn (ZFSet.mem_sep.1 hz).1
  obtain ⟨b, hb⟩ := represent hs
  refine ⟨b, fun z => ?_⟩
  change z.val ∈ contents b.val ↔ z.val ∈ contents a.val ∧ p z
  rw [hb, ZFSet.mem_sep]
  exact ⟨fun ⟨hz, _, hp⟩ => ⟨hz, hp⟩, fun ⟨hz, hp⟩ => ⟨hz, z.property, hp⟩⟩

private theorem model_union (a : Domain) :
    ∃ u : Domain, ∀ z : Domain, modelMem z u ↔ ∃ b : Domain, modelMem b a ∧ modelMem z b := by
  obtain ⟨n, hn⟩ := mem_carrier.1 a.property
  let s := ZFSet.sep (fun z => ∃ b ∈ contents a.val, z ∈ contents b) (stage n)
  have hs : s ⊆ stage n := ZFSet.sep_subset
  obtain ⟨u, hu⟩ := represent hs
  refine ⟨u, fun z => ?_⟩
  change z.val ∈ contents u.val ↔ ∃ b : Domain, b.val ∈ contents a.val ∧ z.val ∈ contents b.val
  rw [hu, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, b, hb, hz⟩
    exact ⟨⟨b, contents_closed a.property hb⟩, hb, hz⟩
  · rintro ⟨b, hb, hz⟩
    exact ⟨contents_subset_stage (contents_subset_stage hn hb) hz, b.val, hb, hz⟩

private theorem model_subset_iff (a b : Domain) :
    (∀ z : Domain, modelMem z a → modelMem z b) ↔ contents a.val ⊆ contents b.val := by
  exact ⟨fun h z hz => h ⟨z, contents_closed a.property hz⟩ hz, fun h _ hz => h hz⟩

private theorem mem_next_of_contents_subset {n : ℕ} (b : Domain)
    (h : contents b.val ⊆ stage n) : b.val ∈ stage (n + 1) := by
  classical
  by_cases ha : b.val ∈ atoms
  · exact mem_stage_succ.2 (Or.inl ha)
  · rw [regular_contents ha] at h
    exact mem_stage_succ.2 (Or.inr ⟨h, clean_of_regular b.property ha⟩)

private theorem model_power (a : Domain) :
    ∃ p : Domain, ∀ b : Domain, modelMem b p ↔ ∀ z : Domain, modelMem z b → modelMem z a := by
  obtain ⟨n, hn⟩ := mem_carrier.1 a.property
  let s := ZFSet.sep (fun b => contents b ⊆ contents a.val) (stage (n + 1))
  have hs : s ⊆ stage (n + 1) := ZFSet.sep_subset
  obtain ⟨p, hp⟩ := represent hs
  refine ⟨p, fun b => ?_⟩
  rw [model_subset_iff]
  change b.val ∈ contents p.val ↔ contents b.val ⊆ contents a.val
  rw [hp, ZFSet.mem_sep]
  exact ⟨And.right, fun h => ⟨mem_next_of_contents_subset b
    (fun _ hz => contents_subset_stage hn (h hz)), h⟩⟩

private def baseNode {x : ZFSet.{0}} (hx : x ∈ base) : Domain :=
  ⟨x, mem_carrier.2 ⟨0, mem_stage_zero.2 (Or.inr hx)⟩⟩

private theorem contents_of_pure {x : ZFSet.{0}} (hx : x ∈ pureBound) : contents x = x :=
  regular_contents (fun ha => atom_not_pure ha hx)

private theorem modelMem_baseNode {x : ZFSet.{0}} (hx : x ∈ base) (z : Domain) :
    modelMem z (baseNode hx) ↔ z.val ∈ x := by
  change z.val ∈ contents x ↔ z.val ∈ x
  rw [contents_of_pure (base_subset_pure hx)]

private theorem model_infinity :
    ∃ a : Domain, (∃ e : Domain, modelMem e a ∧ ∀ z : Domain, ¬ modelMem z e) ∧
      ∀ x : Domain, modelMem x a → ∃ y : Domain, modelMem y a ∧
        ∀ z : Domain, modelMem z y ↔ modelMem z x ∨ z = x := by
  have hzero := base_trans.mem_trans ZFSet.omega_zero omega_mem_base
  refine ⟨baseNode omega_mem_base, ⟨baseNode hzero, ?_, ?_⟩, ?_⟩
  · exact (modelMem_baseNode omega_mem_base _).2 ZFSet.omega_zero
  · exact fun z hz => ZFSet.notMem_empty z.val ((modelMem_baseNode hzero z).1 hz)
  · intro x hx
    have hxω := (modelMem_baseNode omega_mem_base x).1 hx
    have hyω := ZFSet.omega_succ hxω
    have hy := base_trans.mem_trans hyω omega_mem_base
    refine ⟨baseNode hy, (modelMem_baseNode omega_mem_base _).2 hyω, fun z => ?_⟩
    rw [modelMem_baseNode, ZFSet.mem_insert_iff]
    have hxp := base_subset_pure (base_trans.mem_trans hxω omega_mem_base)
    change z.val = x.val ∨ z.val ∈ x.val ↔ z.val ∈ contents x.val ∨ z = x
    rw [contents_of_pure hxp]
    exact ⟨fun h => h.elim (fun he => Or.inr (Subtype.ext he)) Or.inl,
      fun h => h.elim Or.inr (fun he => Or.inl (congrArg Subtype.val he))⟩

private instance : setLanguage.Structure Domain where
  funMap := fun f => Empty.elim f
  RelMap := by
    intro n r
    change MembershipSymbol n at r
    cases r
    exact fun xs => modelMem (xs 0) (xs 1)

private theorem realize_member {n : ℕ} (i j : Fin n) (v : Empty → Domain) (xs : Fin n → Domain) :
    (member i j).Realize v xs ↔ modelMem (xs i) (xs j) :=
  Language.BoundedFormula.realize_rel₂ (L := setLanguage) (R := MembershipSymbol.mem)
    (v := v) (xs := xs) (t₁ := .var (.inr i)) (t₂ := .var (.inr j))

private theorem realize_equal {n : ℕ} (i j : Fin n) (v : Empty → Domain) (xs : Fin n → Domain) :
    (equal i j).Realize v xs ↔ xs i = xs j :=
  Language.BoundedFormula.realize_bdEqual (L := setLanguage) (v := v) (xs := xs)
    (.var (.inr i)) (.var (.inr j))

private theorem realize_subset {n : ℕ} (i j : Fin n) (v : Empty → Domain) (xs : Fin n → Domain) :
    (subset i j).Realize v xs ↔ ∀ z : Domain, modelMem z (xs i) → modelMem z (xs j) := by
  simp only [subset, Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp,
    realize_member, Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_isEmpty {n : ℕ} (i : Fin n) (v : Empty → Domain) (xs : Fin n → Domain) :
    (isEmpty i).Realize v xs ↔ ∀ z : Domain, ¬ modelMem z (xs i) := by
  simp only [isEmpty, Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_not,
    realize_member, Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_unorderedPair {n : ℕ} (p a b : Fin n) (v : Empty → Domain)
    (xs : Fin n → Domain) :
    (unorderedPair p a b).Realize v xs ↔
      ∀ z : Domain, modelMem z (xs p) ↔ z = xs a ∨ z = xs b := by
  simp only [unorderedPair, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_iff, Language.BoundedFormula.realize_sup,
    realize_member, realize_equal, Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_successor {n : ℕ} (b a : Fin n) (v : Empty → Domain)
    (xs : Fin n → Domain) :
    (successor b a).Realize v xs ↔
      ∀ z : Domain, modelMem z (xs b) ↔ modelMem z (xs a) ∨ z = xs a := by
  simp only [successor, Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_iff,
    Language.BoundedFormula.realize_sup, realize_member, realize_equal,
    Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_extensionality : Domain ⊨ extensionality := by
  simp only [Language.Sentence.Realize, Language.Formula.Realize, extensionality,
    Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_iff,
    Language.BoundedFormula.realize_imp, realize_member, realize_equal]
  change ∀ a b : Domain, (∀ z : Domain, modelMem z a ↔ modelMem z b) → a = b
  exact fun _ _ h => model_ext h

private theorem realize_emptySet : Domain ⊨ emptySet := by
  simp only [Language.Sentence.Realize, Language.Formula.Realize, emptySet,
    Language.BoundedFormula.realize_ex, realize_isEmpty]
  exact model_empty

private theorem realize_pairing : Domain ⊨ pairing := by
  simp only [Language.Sentence.Realize, Language.Formula.Realize, pairing,
    Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_ex, realize_unorderedPair]
  exact model_pair

private theorem realize_union : Domain ⊨ OMA.S_mo_288011.union := by
  simp only [Language.Sentence.Realize, Language.Formula.Realize, OMA.S_mo_288011.union,
    Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_iff, Language.BoundedFormula.realize_inf, realize_member]
  exact model_union

private theorem realize_powerSet : Domain ⊨ powerSet := by
  simp only [Language.Sentence.Realize, Language.Formula.Realize, powerSet,
    Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_iff, realize_member, realize_subset]
  exact model_power

private theorem realize_infinity : Domain ⊨ infinity := by
  simp only [Language.Sentence.Realize, Language.Formula.Realize, infinity,
    Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_imp,
    realize_member, realize_isEmpty, realize_successor]
  exact model_infinity

private theorem formula_empty_env {n : ℕ} (φ : setLanguage.Formula (Fin n))
    (v : Fin n → Domain) (us : Fin 0 → Domain) :
    Language.BoundedFormula.Realize φ v us ↔ Language.Formula.Realize φ v := by
  have he : us = default := funext (fun i => Fin.elim0 i)
  subst us
  rfl

private theorem realize_relabel_inr {n m : ℕ} (φ : setLanguage.Formula (Fin n)) (g : Fin n → Fin m)
    (v : Empty → Domain) (xs : Fin m → Domain) :
    (Language.BoundedFormula.relabel (k := 0) (Sum.inr ∘ g) φ).Realize v xs ↔
      φ.Realize (xs ∘ g) := by
  simp only [Language.BoundedFormula.realize_relabel, formula_empty_env, Fin.castAdd_zero,
    Fin.cast_refl, Function.comp_id] <;> rfl

private theorem separation_args {n : ℕ} (p : Fin n → Domain) (a b z : Domain) :
    Fin.snoc (Fin.snoc (Fin.snoc p a) b) z ∘
      Fin.snoc (fun j : Fin n => j.castAdd 3) (Fin.last (n + 2)) = Fin.snoc p z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.snoc_last]
  · have hj : j.castAdd 3 = j.castSucc.castSucc.castSucc := Fin.ext rfl
    simp only [Function.comp_apply, Fin.snoc_castSucc, hj]

private theorem realize_separation (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) :
    Domain ⊨ separation n φ := by
  rw [Language.Sentence.Realize, separation, Language.BoundedFormula.realize_alls]
  have hi : (Fin.last n).castAdd 2 = (Fin.last n).castSucc.castSucc := Fin.ext rfl
  simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_iff, Language.BoundedFormula.realize_inf,
    realize_member, realize_relabel_inr, hi, Fin.snoc_castSucc, Fin.snoc_last, separation_args]
  exact fun p a => model_separate a (fun z => φ.Realize (Fin.snoc p z))

private instance : Domain ⊨ zermeloWithoutFoundation := by
  constructor
  intro σ hσ
  change σ = extensionality ∨ σ = emptySet ∨ σ = pairing ∨ σ = OMA.S_mo_288011.union ∨
    σ = powerSet ∨ σ = infinity ∨
      ∃ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))), σ = separation n φ at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | ⟨n, φ, rfl⟩
  · exact realize_extensionality
  · exact realize_emptySet
  · exact realize_pairing
  · exact realize_union
  · exact realize_powerSet
  · exact realize_infinity
  · exact realize_separation n φ

private instance : Nonempty Domain := ⟨baseNode omega_mem_base⟩

private def ModelWF (a : Domain) : Prop :=
  ∃ t : Domain, modelMem a t ∧
    (∀ s : Domain, modelMem s t → ∀ z : Domain, modelMem z s → modelMem z t) ∧
    ∀ s : Domain, ((∀ z : Domain, modelMem z s → modelMem z t) ∧
      ¬ (∀ z : Domain, ¬ modelMem z s)) →
      ∃ m : Domain, modelMem m s ∧ ∀ z : Domain, modelMem z s → ¬ modelMem z m

private theorem realize_hasMinimalMember {n : ℕ} (i : Fin n) (v : Empty → Domain)
    (xs : Fin n → Domain) :
    (hasMinimalMember i).Realize v xs ↔
      ∃ m : Domain, modelMem m (xs i) ∧ ∀ z : Domain, modelMem z (xs i) → ¬ modelMem z m := by
  simp only [hasMinimalMember, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_not,
    realize_member, Fin.snoc_last, Fin.snoc_castSucc]

private theorem realize_wellFoundedSet {n : ℕ} (i : Fin n) (v : Empty → Domain)
    (xs : Fin n → Domain) : (wellFoundedSet i).Realize v xs ↔ ModelWF (xs i) := by
  simp only [wellFoundedSet, ModelWF, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_not,
    realize_member, realize_subset, realize_isEmpty, realize_hasMinimalMember,
    Fin.snoc_last, Fin.snoc_castSucc, and_assoc]

private def GraphRel (f a b : Domain) : Prop :=
  ∃ p : Domain, modelMem p f ∧ ∃ s t : Domain,
    (∀ z : Domain, modelMem z s ↔ z = a ∨ z = a) ∧
    (∀ z : Domain, modelMem z t ↔ z = a ∨ z = b) ∧
    ∀ z : Domain, modelMem z p ↔ z = s ∨ z = t

private theorem realize_graphValue {n : ℕ} (f a b : Fin n) (v : Empty → Domain)
    (xs : Fin n → Domain) :
    (graphValue f a b).Realize v xs ↔ GraphRel (xs f) (xs a) (xs b) := by
  simp only [graphValue, GraphRel, orderedPair, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_inf, realize_member, realize_unorderedPair,
    Fin.snoc_last, Fin.snoc_castSucc, and_assoc]

private def GraphConditions (a b f : Domain) : Prop :=
  (∀ x : Domain, modelMem x a → ∃ y : Domain, modelMem y b ∧ GraphRel f x y ∧
    ∀ y' : Domain, GraphRel f x y' → y' = y) ∧
  ∀ y : Domain, modelMem y b → ∃ x : Domain, modelMem x a ∧ GraphRel f x y ∧
    ∀ x' : Domain, GraphRel f x' y → x' = x

private theorem realized_bijection {v : Empty → Domain} {xs : Fin 3 → Domain}
    (h : bijection.Realize v xs) : GraphConditions (xs 0) (xs 1) (xs 2) := by
  simp only [bijection, Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_ex,
    realize_member, realize_equal, realize_graphValue, and_assoc] at h
  exact h.2

private theorem modelMem_atom {z u : Domain} (hu : u.val ∈ atoms) : modelMem z u ↔ z = u := by
  change z.val ∈ contents u.val ↔ z = u
  rw [atom_contents hu, ZFSet.mem_singleton]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem no_atom_member {t u : Domain}
    (hmin : ∀ s : Domain, ((∀ z : Domain, modelMem z s → modelMem z t) ∧
      ¬ (∀ z : Domain, ¬ modelMem z s)) →
      ∃ m : Domain, modelMem m s ∧ ∀ z : Domain, modelMem z s → ¬ modelMem z m)
    (hut : modelMem u t) : u.val ∉ atoms := by
  intro ha
  have huu : modelMem u u := (modelMem_atom ha).2 rfl
  have hsub (z : Domain) (hz : modelMem z u) : modelMem z t := by
    have he : z = u := (modelMem_atom ha).1 hz
    rw [he]
    exact hut
  obtain ⟨m, hm, hn⟩ := hmin u ⟨hsub, fun h => h u huu⟩
  have he : m = u := (modelMem_atom ha).1 hm
  subst m
  exact hn u huu huu

private theorem pure_of_transitive_member (t : Domain)
    (htrans : ∀ s : Domain, modelMem s t → ∀ z : Domain, modelMem z s → modelMem z t)
    (hno : ∀ s : Domain, modelMem s t → s.val ∉ atoms)
    (n : ℕ) (x : Domain) (hx : x.val ∈ stage n) (hxt : modelMem x t) : x.val ∈ pureStage n := by
  induction n generalizing x with
  | zero => exact (mem_stage_zero.1 hx).resolve_left (hno x hxt)
  | succ n ih =>
      have hsub := ((mem_stage_succ.1 hx).resolve_left (hno x hxt)).1
      change x.val ∈ ZFSet.powerset (pureStage n)
      apply ZFSet.mem_powerset.2
      intro y hy
      have hyn : y ∈ stage n := hsub hy
      let w : Domain := ⟨y, mem_carrier.2 ⟨n, hyn⟩⟩
      have hwx : modelMem w x := by
        change y ∈ contents x.val
        rw [regular_contents (hno x hxt)]
        exact hy
      exact ih w hyn (htrans x hxt w hwx)

private theorem wf_members_pure {b : Domain} (hb : ModelWF b) (y : Domain)
    (hy : modelMem y b) : y.val ∈ pureBound := by
  obtain ⟨t, hbt, htrans, hmin⟩ := hb
  obtain ⟨n, hn⟩ := mem_carrier.1 y.property
  exact mem_pureBound.2 ⟨n, pure_of_transitive_member t htrans
    (fun _ hz => no_atom_member hmin hz) n y hn (htrans b hbt y hy)⟩

private abbrev Pure := {x : ZFSet.{0} // x ∈ pureBound}

private def setCode (s : Set Pure) : ZFSet.{0} :=
  ZFSet.sep (fun x => ∃ hx : x ∈ pureBound, (⟨x, hx⟩ : Pure) ∈ s) pureBound

private def atomCode (s : Set Pure) : ZFSet.{0} := insert pureBound (setCode s)

private theorem atomCode_mem_atoms (s : Set Pure) : atomCode s ∈ atoms := by
  change atomCode s ∈
    ZFSet.sep (fun x => pureBound ∈ x) (ZFSet.powerset (insert pureBound pureBound))
  apply ZFSet.mem_sep.2
  refine ⟨ZFSet.mem_powerset.2 ?_, ZFSet.mem_insert _ _⟩
  intro x hx
  rcases ZFSet.mem_insert_iff.1 hx with he | hs
  · exact ZFSet.mem_insert_iff.2 (Or.inl he)
  · exact ZFSet.mem_insert_iff.2 (Or.inr (ZFSet.mem_sep.1 hs).1)

private theorem mem_atomCode (s : Set Pure) (x : Pure) : x.val ∈ atomCode s ↔ x ∈ s := by
  have hne : x.val ≠ pureBound := by
    intro he
    have hx := x.property
    rw [he] at hx
    exact ZFSet.mem_irrefl _ hx
  simp only [atomCode, ZFSet.mem_insert_iff, hne, false_or, setCode, ZFSet.mem_sep]
  exact ⟨fun ⟨_, _, hm⟩ => hm, fun hm => ⟨x.property, x.property, hm⟩⟩

private theorem atomCode_injective : Function.Injective atomCode := by
  intro s r h
  apply Set.ext
  intro x
  rw [← mem_atomCode s x, ← mem_atomCode r x, h]

private theorem all_atoms_not_wf {a : Domain} (ha : contents a.val = atoms) : ¬ ModelWF a := by
  rintro ⟨t, hat, htrans, hmin⟩
  let u : Domain := ⟨atomCode ∅, atom_mem_carrier (atomCode_mem_atoms ∅)⟩
  have hua : modelMem u a := by
    change atomCode ∅ ∈ contents a.val
    rw [ha]
    exact atomCode_mem_atoms ∅
  exact no_atom_member hmin (htrans a hat u hua) (atomCode_mem_atoms ∅)

private theorem graph_contradiction {a b f : Domain} (ha : contents a.val = atoms)
    (hb : ModelWF b) (hg : GraphConditions a b f) : False := by
  classical
  let source (s : Set Pure) : Domain := ⟨atomCode s, atom_mem_carrier (atomCode_mem_atoms s)⟩
  have hsource (s : Set Pure) : modelMem (source s) a := by
    change atomCode s ∈ contents a.val
    rw [ha]
    exact atomCode_mem_atoms s
  have hvalues (s : Set Pure) : ∃ y : Domain, modelMem y b ∧ GraphRel f (source s) y := by
    obtain ⟨y, hy, hxy, _⟩ := hg.1 _ (hsource s)
    exact ⟨y, hy, hxy⟩
  let target (s : Set Pure) : Domain := Classical.choose (hvalues s)
  have htarget (s : Set Pure) : modelMem (target s) b ∧ GraphRel f (source s) (target s) :=
    Classical.choose_spec (hvalues s)
  let map (s : Set Pure) : Pure := ⟨(target s).val, wf_members_pure hb _ (htarget s).1⟩
  apply Function.cantor_injective map
  intro s r h
  have hval : (map s).val = (map r).val := congrArg (fun u : Pure => u.val) h
  have he : target s = target r := Subtype.ext hval
  obtain ⟨x, _, _, hunique⟩ := hg.2 (target s) (htarget s).1
  have hs : source s = x := hunique _ (htarget s).2
  have hr : GraphRel f (source r) (target s) := by
    rw [he]
    exact (htarget r).2
  have hrx : source r = x := hunique _ hr
  have hcode : atomCode s = atomCode r := congrArg (fun u : Domain => u.val) (hs.trans hrx.symm)
  exact atomCode_injective hcode

private theorem not_realize_copy : ¬ (Domain ⊨ everyIllFoundedSetHasWellFoundedCopy) := by
  intro h
  simp only [Language.Sentence.Realize, Language.Formula.Realize,
    everyIllFoundedSetHasWellFoundedCopy, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_not,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_inf,
    realize_wellFoundedSet] at h
  have hsub : atoms ⊆ stage 0 := fun _ hx => mem_stage_zero.2 (Or.inl hx)
  obtain ⟨a, ha⟩ := represent hsub
  obtain ⟨b, hb, f, hf⟩ := h a (all_atoms_not_wf ha)
  have hg := realized_bijection hf
  change GraphConditions a b f at hg
  exact graph_contradiction ha hb hg

theorem main_disproof : ¬ (zermeloWithoutFoundation ⊨ᵇ everyIllFoundedSetHasWellFoundedCopy) := by
  intro h
  exact not_realize_copy (Language.Theory.ModelsBoundedFormula.realize_sentence h Domain)

end

end MO288011Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288011.main) := MO288011Disproof.main_disproof
