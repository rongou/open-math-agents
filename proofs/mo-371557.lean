import OMAStatements.S_mo_371557

/-
Crux (replacement_support). For every finite set of labels s : Finset ℕ,
every n : ℕ, every φ : setLanguage.Formula (Fin n ⊕ Fin 2), every parameter
valuation p : Fin n → Model, and every a b : Model:
  (∀ i : Fin n, Built s (p i).1) →
  Built s a.1 →
  (∀ y : Model, φ.Realize (Sum.elim p ![a, y]) ↔ y = b) →
  Built s b.1.

The countermodel follows Emil Jeřábek's comment on MathOverflow 371557.
-/

namespace OMA.Counter371557

open FirstOrder FirstOrder.Language OMA.S_mo_371557
open scoped FirstOrder
noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

-- A raw membership of ∅ distinguishes ordinary set codes from atom codes.
private def atomCode (i : ℕ) : ZFSet.{0} := {(Ordinal.toZFSet ((i : Ordinal) + 1))}
private def nodeCode (x : ZFSet.{0}) : ZFSet.{0} := insert ∅ x

private theorem atomTag_ne (i : ℕ) : Ordinal.toZFSet ((i : Ordinal.{0}) + 1) ≠ ∅ := by
  rw [← Ordinal.toZFSet_zero]
  exact fun h => (Ordinal.add_one_ne_zero _ : (i : Ordinal.{0}) + 1 ≠ 0)
    (Ordinal.toZFSet_injective h)

private theorem atomCode_injective : Function.Injective atomCode := by
  intro i j h
  have h' : Ordinal.toZFSet ((i : Ordinal.{0}) + 1) ∈ atomCode j :=
    h ▸ ZFSet.mem_singleton.2 rfl
  have ht := Ordinal.toZFSet_injective (ZFSet.mem_singleton.1 h')
  simpa using ht

private theorem atomCode_not_tag (i : ℕ) : (∅ : ZFSet.{0}) ∉ atomCode i := by
  exact fun h => atomTag_ne i (ZFSet.mem_singleton.1 h).symm

private theorem atomCode_nonempty (i : ℕ) : atomCode i ≠ ∅ := by
  exact fun h => (ZFSet.eq_empty _).1 h _ (ZFSet.mem_singleton.2 rfl)

private theorem tag_mem_node (x : ZFSet.{0}) : (∅ : ZFSet.{0}) ∈ nodeCode x :=
  ZFSet.mem_insert _ _

-- Extensionality identifies the singleton of an atom with that atom.
private def Proper (x : ZFSet.{0}) : Prop := ∀ i, x ≠ {atomCode i}

private inductive Built (s : Finset ℕ) : ZFSet.{0} → Prop
  | atom {i : ℕ} : i ∈ s → Built s (atomCode i)
  | node (x : ZFSet.{0}) : Proper x → (∀ y ∈ x, Built s y) → Built s (nodeCode x)

private theorem Built.nonempty {s : Finset ℕ} {x : ZFSet.{0}} (h : Built s x) : x ≠ ∅ := by
  cases h with
  | atom hi => exact atomCode_nonempty _
  | node x _ _ => exact fun h => (ZFSet.eq_empty _).1 h _ (tag_mem_node x)

private theorem Built.mono {s t : Finset ℕ} {x : ZFSet.{0}} (h : Built s x)
    (hst : s ⊆ t) : Built t x := by
  induction h with
  | atom hi => exact .atom (hst hi)
  | node x hp _ ih => exact .node x hp ih

private def contents (x : ZFSet.{0}) : ZFSet.{0} :=
  if (∅ : ZFSet.{0}) ∈ x then x.sep (· ≠ ∅) else {x}

private theorem contents_atom (i : ℕ) : contents (atomCode i) = {atomCode i} := by
  simp [contents, atomCode_not_tag]

private theorem contents_node {x : ZFSet.{0}} (hx : (∅ : ZFSet.{0}) ∉ x) :
    contents (nodeCode x) = x := by
  simp only [contents, tag_mem_node, if_true]
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_sep, nodeCode, ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨rfl | hz, he⟩
    · exact (he rfl).elim
    · exact hz
  · exact fun hz => ⟨Or.inr hz, fun he => hx (he ▸ hz)⟩

private theorem Built.children {s : Finset ℕ} {x : ZFSet.{0}} (h : Built s x) :
    ∀ y ∈ contents x, Built s y := by
  cases h with
  | atom hi =>
    rw [contents_atom]
    intro y hy
    obtain rfl := ZFSet.mem_singleton.1 hy
    exact .atom hi
  | node x hp hx =>
    rw [contents_node (fun h => (hx _ h).nonempty rfl)]
    exact hx

private def mapSet (f : ZFSet.{0} → ZFSet.{0}) (x : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun y : x => f y.1

private theorem mem_mapSet {f : ZFSet.{0} → ZFSet.{0}} {x z : ZFSet.{0}} :
    z ∈ mapSet f x ↔ ∃ y ∈ x, f y = z := by
  simp [mapSet, Subtype.exists]

private def relabelCode (e : Equiv.Perm ℕ) : ZFSet.{0} → ZFSet.{0} :=
  ZFSet.mem_wf.fix fun x rec =>
    if (∅ : ZFSet.{0}) ∈ x then
      nodeCode (ZFSet.range fun y : (x.sep (· ≠ ∅) : ZFSet.{0}) =>
        rec y.1 (ZFSet.mem_sep.1 y.2).1)
    else atomCode (e (Function.invFun atomCode x))

private theorem permute_eq (e : Equiv.Perm ℕ) (x : ZFSet.{0}) :
    relabelCode e x = if (∅ : ZFSet.{0}) ∈ x then nodeCode (mapSet (relabelCode e) (x.sep (· ≠ ∅)))
      else atomCode (e (Function.invFun atomCode x)) := by
  exact ZFSet.mem_wf.fix_eq _ _

private theorem permute_atom (e : Equiv.Perm ℕ) (i : ℕ) :
    relabelCode e (atomCode i) = atomCode (e i) := by
  rw [permute_eq, if_neg (atomCode_not_tag _), Function.leftInverse_invFun atomCode_injective]

private theorem permute_node (e : Equiv.Perm ℕ) {x : ZFSet.{0}} (hx : (∅ : ZFSet.{0}) ∉ x) :
    relabelCode e (nodeCode x) = nodeCode (mapSet (relabelCode e) x) := by
  rw [permute_eq, if_pos (tag_mem_node _)]
  apply congrArg (fun y => nodeCode (mapSet (relabelCode e) y))
  simpa only [contents, tag_mem_node, if_true] using contents_node hx

private theorem Built.eq_atom_of_permute {s : Finset ℕ} {x : ZFSet.{0}} (h : Built s x)
    {e : Equiv.Perm ℕ} {i : ℕ} (he : relabelCode e x = atomCode i) :
    x = atomCode (e.symm i) := by
  cases h with
  | atom hj =>
    rw [permute_atom] at he
    rw [← atomCode_injective he, e.symm_apply_apply]
  | node x hp hx =>
    rw [permute_node e (fun hh => (hx _ hh).nonempty rfl)] at he
    exact (atomCode_not_tag _ (he ▸ tag_mem_node _)).elim

private theorem Proper.relabel {x : ZFSet.{0}} {s : Finset ℕ} (hp : Proper x)
    (hx : ∀ y ∈ x, Built s y) (e : Equiv.Perm ℕ) : Proper (mapSet (relabelCode e) x) := by
  intro i he
  have htag : atomCode i ∈ mapSet (relabelCode e) x := he.symm ▸ ZFSet.mem_singleton.2 rfl
  obtain ⟨z, hz, heq⟩ := mem_mapSet.1 htag
  have hmem : atomCode (e.symm i) ∈ x := (hx _ hz).eq_atom_of_permute heq ▸ hz
  apply hp (e.symm i)
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    have him : relabelCode e y ∈ mapSet (relabelCode e) x := mem_mapSet.2 ⟨y, hy, rfl⟩
    rw [he] at him
    exact ZFSet.mem_singleton.2 ((hx _ hy).eq_atom_of_permute (ZFSet.mem_singleton.1 him))
  · intro hy
    rwa [ZFSet.mem_singleton.1 hy]

private theorem Built.permute {s : Finset ℕ} {x : ZFSet.{0}} (h : Built s x)
    (e : Equiv.Perm ℕ) : Built (s.image e) (relabelCode e x) := by
  induction h with
  | atom hi =>
    rw [permute_atom]
    exact .atom (Finset.mem_image_of_mem e hi)
  | node x hp hx ih =>
    rw [permute_node e (fun hx' => (hx _ hx').nonempty rfl)]
    refine .node _ (hp.relabel hx e) ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_mapSet.1 hy
    exact ih z hz

private theorem Built.fix {s : Finset ℕ} {x : ZFSet.{0}} (h : Built s x)
    {e : Equiv.Perm ℕ} (he : ∀ i ∈ s, e i = i) : relabelCode e x = x := by
  induction h with
  | atom hi => rw [permute_atom, he _ hi]
  | node x hp hx ih =>
    rw [permute_node e (fun hx' => (hx _ hx').nonempty rfl)]
    apply congrArg nodeCode
    apply ZFSet.ext
    intro y
    simp only [mem_mapSet]
    exact ⟨fun ⟨z, hz, heq⟩ => (ih z hz).symm.trans heq ▸ hz,
      fun hy => ⟨y, hy, ih y hy⟩⟩

private theorem Built.permute_inv {s : Finset ℕ} {x : ZFSet.{0}} (h : Built s x)
    (e : Equiv.Perm ℕ) : relabelCode e.symm (relabelCode e x) = x := by
  induction h with
  | atom hi => simp [permute_atom]
  | node x hp hx ih =>
    have hn : (∅ : ZFSet.{0}) ∉ x := fun h => (hx _ h).nonempty rfl
    have hn' : (∅ : ZFSet.{0}) ∉ mapSet (relabelCode e) x := by
      intro h
      obtain ⟨z, hz, h⟩ := mem_mapSet.1 h
      exact ((hx _ hz).permute e).nonempty h
    rw [permute_node e hn, permute_node e.symm hn']
    apply congrArg nodeCode
    apply ZFSet.ext
    intro y
    simp only [mem_mapSet]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, heq⟩
      exact (ih z hz).symm.trans heq ▸ hz
    · exact fun hy => ⟨relabelCode e y, ⟨y, hy, rfl⟩, ih y hy⟩

private theorem Built.permute_contents {s : Finset ℕ} {x : ZFSet.{0}} (h : Built s x)
    (e : Equiv.Perm ℕ) : contents (relabelCode e x) = mapSet (relabelCode e) (contents x) := by
  cases h with
  | atom hi =>
    rw [permute_atom, contents_atom, contents_atom]
    ext y
    simp [mem_mapSet, permute_atom, eq_comm]
  | node x hp hx =>
    have hn : (∅ : ZFSet.{0}) ∉ x := fun h => (hx _ h).nonempty rfl
    have hn' : (∅ : ZFSet.{0}) ∉ mapSet (relabelCode e) x := by
      intro h
      obtain ⟨z, hz, h⟩ := mem_mapSet.1 h
      exact ((hx _ hz).permute e).nonempty h
    rw [permute_node e hn, contents_node hn', contents_node hn]

private inductive Occurs (i : ℕ) : ZFSet.{0} → Prop
  | atom : Occurs i (atomCode i)
  | down {x y : ZFSet.{0}} : (∅ : ZFSet.{0}) ∈ x → y ∈ contents x → Occurs i y → Occurs i x

private theorem Occurs.mem_support {s : Finset ℕ} {i : ℕ} {x : ZFSet.{0}} (h : Occurs i x)
    (hx : Built s x) : i ∈ s := by
  induction h with
  | atom =>
    generalize he : atomCode i = z at hx
    cases hx with
    | atom hi => rwa [atomCode_injective he]
    | node x hp hx => exact (atomCode_not_tag i (he ▸ tag_mem_node x)).elim
  | down _ hy _ ih => exact ih (hx.children _ hy)

private theorem Built.of_occurs {s t : Finset ℕ} {x : ZFSet.{0}} (h : Built t x)
    (hs : ∀ i, Occurs i x → i ∈ s) : Built s x := by
  induction h with
  | atom hi => exact .atom (hs _ .atom)
  | node x hp hx ih =>
    refine .node x hp (fun y hy => ih y hy fun i hi => hs i (.down (tag_mem_node _) ?_ hi))
    rwa [contents_node (fun h => (hx _ h).nonempty rfl)]

private theorem Occurs.permute {s : Finset ℕ} {i : ℕ} {x : ZFSet.{0}} (h : Occurs i x)
    (hx : Built s x) (e : Equiv.Perm ℕ) : Occurs (e i) (relabelCode e x) := by
  induction h with
  | atom => rw [permute_atom]; exact .atom
  | @down x y ht hy _ ih =>
    have ht' : (∅ : ZFSet.{0}) ∈ relabelCode e x := by
      rw [permute_eq, if_pos ht]
      exact tag_mem_node _
    refine .down ht' ?_ (ih (hx.children _ hy))
    rw [hx.permute_contents e]
    exact mem_mapSet.2 ⟨_, hy, rfl⟩

private theorem Built.of_fixed_swaps {s t : Finset ℕ} {x : ZFSet.{0}} (hx : Built t x)
    (h : ∀ a b : ℕ, a ∉ s → b ∉ s → relabelCode (Equiv.swap a b) x = x) : Built s x := by
  refine hx.of_occurs fun a ha => ?_
  by_contra has
  let b := (s ∪ t).sup id + 1
  have hb : b ∉ s ∪ t := by
    intro hb
    have hle := Finset.le_sup (f := id) hb
    change b ≤ (s ∪ t).sup id at hle
    omega
  have hbs : b ∉ s := fun hh => hb (Finset.mem_union_left t hh)
  have hbt : b ∉ t := fun hh => hb (Finset.mem_union_right s hh)
  have hh := ha.permute hx (Equiv.swap a b)
  rw [Equiv.swap_apply_left, h a b has hbs] at hh
  exact hbt (hh.mem_support hx)


private abbrev Model := {x : ZFSet.{0} // ∃ s, Built s x}

private def support (x : Model) : Finset ℕ := x.2.choose

private theorem supported (x : Model) : Built (support x) x.1 := x.2.choose_spec

private instance : Membership Model Model := ⟨fun y x => x.1 ∈ contents y.1⟩

private theorem model_mem (x y : Model) : x ∈ y ↔ x.1 ∈ contents y.1 := Iff.rfl

private theorem built_of_mem {x y : Model} {s : Finset ℕ} (hy : Built s y.1) (h : x ∈ y) :
    Built s x.1 := hy.children _ h

private def member (x : Model) (y : contents x.1) : Model :=
  ⟨y.1, ⟨support x, (supported x).children _ y.2⟩⟩

private def normalized (x : ZFSet.{0}) : ZFSet.{0} :=
  if h : ∃ i, x = {atomCode i} then atomCode h.choose else nodeCode x

private theorem normalized_built (x : ZFSet.{0}) {s : Finset ℕ} (hx : ∀ y ∈ x, Built s y) :
    Built s (normalized x) := by
  unfold normalized
  split
  · rename_i h
    apply hx
    exact (congrArg (fun z : ZFSet.{0} => atomCode h.choose ∈ z) h.choose_spec).mpr
      (ZFSet.mem_singleton.2 rfl)
  · rename_i h
    exact .node x (fun i hi => h ⟨i, hi⟩) hx

private def mkSet (x : ZFSet.{0}) {s : Finset ℕ} (hx : ∀ y ∈ x, Built s y) : Model :=
  ⟨normalized x, ⟨s, normalized_built x hx⟩⟩

private theorem mkSet_contents (x : ZFSet.{0}) {s : Finset ℕ} (hx : ∀ y ∈ x, Built s y) :
    contents (mkSet x hx).1 = x := by
  change contents (normalized x) = x
  by_cases h : ∃ i, x = {atomCode i}
  · rw [normalized, dif_pos h, contents_atom]
    exact h.choose_spec.symm
  · rw [normalized, dif_neg h, contents_node (fun hh => (hx _ hh).nonempty rfl)]

private theorem mkSet_built (x : ZFSet.{0}) {s : Finset ℕ} (hx : ∀ y ∈ x, Built s y) :
    Built s (mkSet x hx).1 := normalized_built x hx

private theorem mem_mkSet (y : Model) (x : ZFSet.{0}) {s : Finset ℕ}
    (hx : ∀ y ∈ x, Built s y) : y ∈ mkSet x hx ↔ y.1 ∈ x := by
  rw [model_mem, mkSet_contents]

private theorem Built.contents_injective {s t : Finset ℕ} {x y : ZFSet.{0}}
    (hx : Built s x) (hy : Built t y) (h : contents x = contents y) : x = y := by
  cases hx with
  | atom hi =>
    cases hy with
    | atom hj => simpa only [contents_atom, ZFSet.singleton_inj] using h
    | node y hp hy =>
      rw [contents_atom, contents_node (fun h => (hy _ h).nonempty rfl)] at h
      exact (hp _ h.symm).elim
  | node x hp hx =>
    rw [contents_node (fun h => (hx _ h).nonempty rfl)] at h
    cases hy with
    | atom hj =>
      rw [contents_atom] at h
      exact (hp _ h).elim
    | node y hq hy =>
      rw [contents_node (fun h => (hy _ h).nonempty rfl)] at h
      exact congrArg nodeCode h

private theorem model_ext {x y : Model} (h : ∀ z : Model, z ∈ x ↔ z ∈ y) : x = y := by
  apply Subtype.ext
  apply (supported x).contents_injective (supported y)
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact (h (member x ⟨z, hz⟩)).1 hz
  · intro hz
    exact (h (member y ⟨z, hz⟩)).2 hz

private def permModel (e : Equiv.Perm ℕ) (x : Model) : Model :=
  ⟨relabelCode e x.1, ⟨(support x).image e, (supported x).permute e⟩⟩

private def modelEquiv (e : Equiv.Perm ℕ) : Model ≃ Model where
  toFun := permModel e
  invFun := permModel e.symm
  left_inv x := Subtype.ext ((supported x).permute_inv e)
  right_inv x := Subtype.ext ((supported x).permute_inv e.symm)

private theorem permModel_mem (e : Equiv.Perm ℕ) (x y : Model) :
    permModel e x ∈ permModel e y ↔ x ∈ y := by
  change relabelCode e x.1 ∈ contents (relabelCode e y.1) ↔ x.1 ∈ contents y.1
  rw [(supported y).permute_contents, mem_mapSet]
  constructor
  · rintro ⟨z, hz, he⟩
    have hh := congrArg (relabelCode e.symm) he
    rw [((supported y).children _ hz).permute_inv e, (supported x).permute_inv e] at hh
    exact hh ▸ hz
  · exact fun h => ⟨x.1, h, rfl⟩

private instance : setLanguage.Structure Model where
  funMap f := Empty.elim f
  RelMap := fun {_} r => match r with
    | SetRelation.mem => fun v => v 0 ∈ v 1

private def modelAutomorphism (e : Equiv.Perm ℕ) : Model ≃[setLanguage] Model where
  toEquiv := modelEquiv e
  map_fun' f := Empty.elim f
  map_rel' r v := by
    cases r
    exact permModel_mem e (v 0) (v 1)

private def interp {n : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin 2))
    (p : Fin n → Model) (x y : Model) : Prop :=
  φ.Realize (Sum.elim p ![x, y])

private theorem replacement_support {n : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin 2))
    (s : Finset ℕ) (p : Fin n → Model) (a b : Model)
    (hp : ∀ i, Built s (p i).1) (ha : Built s a.1)
    (h : ∀ y : Model, interp φ p a y ↔ y = b) : Built s b.1 := by
  apply (supported b).of_fixed_swaps
  intro i j hi hj
  let e := Equiv.swap i j
  have hfix : ∀ k ∈ s, e k = k := fun k hk =>
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj)
  have hf : interp φ p a b := (h b).2 rfl
  let g := modelAutomorphism e
  have hr := (StrongHomClass.realize_formula g φ).2 hf
  have hv : g ∘ Sum.elim p ![a, b] = Sum.elim p ![a, g b] := by
    funext z
    cases z with
    | inl z => exact Subtype.ext ((hp z).fix hfix)
    | inr z =>
      fin_cases z
      · exact Subtype.ext (ha.fix hfix)
      · rfl
  rw [hv] at hr
  exact congrArg Subtype.val ((h (g b)).1 hr)

private def modelRange {α : Type*} [Small.{0} α] (f : α → Model)
    {s : Finset ℕ} (hf : ∀ i, Built s (f i).1) : Model :=
  mkSet (ZFSet.range fun i => (f i).1) (fun _ hz => by
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hz
    exact hf i)

private theorem mem_modelRange {α : Type*} [Small.{0} α] (f : α → Model)
    {s : Finset ℕ} (hf : ∀ i, Built s (f i).1) (x : Model) :
    x ∈ modelRange f hf ↔ ∃ i, f i = x := by
  unfold modelRange
  rw [mem_mkSet, ZFSet.mem_range]
  exact exists_congr (fun _ => Subtype.ext_iff.symm)

private def modelEmpty : Model :=
  mkSet ∅ (s := ∅) (fun _ h => (ZFSet.notMem_empty _ h).elim)

private instance : Nonempty Model := ⟨modelEmpty⟩

private theorem not_mem_modelEmpty (a : Model) : a ∉ modelEmpty :=
  fun h => ZFSet.notMem_empty _ ((mem_mkSet a _ _).1 h)

private def modelPair (a b : Model) : Model :=
  mkSet {a.1, b.1} (s := support a ∪ support b) (fun _ h => by
    rcases ZFSet.mem_insert_iff.1 h with h | h
    · subst h
      exact (supported a).mono Finset.subset_union_left
    · obtain rfl := ZFSet.mem_singleton.1 h
      exact (supported b).mono Finset.subset_union_right)

private theorem mem_modelPair (x a b : Model) : x ∈ modelPair a b ↔ x = a ∨ x = b := by
  unfold modelPair
  rw [mem_mkSet, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

private theorem exists_modelUnion (a : Model) :
    ∃ b : Model, ∀ x : Model, x ∈ b ↔ ∃ y : Model, y ∈ a ∧ x ∈ y := by
  let c := ZFSet.sUnion (mapSet contents (contents a.1))
  have hc : ∀ z ∈ c, Built (support a) z := by
    intro z hz
    obtain ⟨w, hw, hz⟩ := ZFSet.mem_sUnion.1 hz
    obtain ⟨y, hy, rfl⟩ := mem_mapSet.1 hw
    exact ((supported a).children _ hy).children _ hz
  refine ⟨mkSet c hc, fun x => ?_⟩
  rw [mem_mkSet, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨w, hw, hx⟩
    obtain ⟨y, hy, rfl⟩ := mem_mapSet.1 hw
    exact ⟨member a ⟨y, hy⟩, hy, hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨contents y.1, mem_mapSet.2 ⟨y.1, hy, rfl⟩, hx⟩

private theorem exists_modelPower (a : Model) :
    ∃ b : Model, ∀ x : Model, x ∈ b ↔ ∀ y : Model, y ∈ x → y ∈ a := by
  let B := (contents a.1).powerset
  let h (z : B) : ∀ y ∈ z.1, Built (support a) y :=
    fun y hy => (supported a).children y (ZFSet.mem_powerset.1 z.2 hy)
  let f (z : B) : Model := mkSet z.1 (h z)
  let hf (z : B) : Built (support a) (f z).1 := mkSet_built _ (h z)
  refine ⟨modelRange f hf, fun x => ?_⟩
  rw [mem_modelRange]
  constructor
  · rintro ⟨z, rfl⟩ y hy
    change y.1 ∈ contents a.1
    exact ZFSet.mem_powerset.1 z.2 ((mem_mkSet _ _ _).1 hy)
  · intro hx
    have hsub : contents x.1 ⊆ contents a.1 :=
      fun z hz => hx (member x ⟨z, hz⟩) hz
    let z : B := ⟨contents x.1, ZFSet.mem_powerset.2 hsub⟩
    refine ⟨z, model_ext fun y => ?_⟩
    exact mem_mkSet y z.1 (h z)

private def natCode (n : ℕ) : ZFSet.{0} :=
  nodeCode (ZFSet.range fun i : Fin n => natCode i)
termination_by n

private theorem natCode_tag (n : ℕ) : (∅ : ZFSet.{0}) ∈ natCode n := by
  rw [natCode]
  exact tag_mem_node _

private theorem natCode_contents (n : ℕ) :
    contents (natCode n) = ZFSet.range (fun i : Fin n => natCode i) := by
  nth_rw 1 [natCode]
  refine contents_node ?_
  intro h
  obtain ⟨i, hi⟩ := ZFSet.mem_range.1 h
  exact ZFSet.notMem_empty _ (hi ▸ natCode_tag i)

private theorem natCode_built (n : ℕ) : Built ∅ (natCode n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    nth_rw 1 [natCode]
    refine .node _ ?_ ?_
    · intro i hi
      have hm : atomCode i ∈ ZFSet.range (fun j : Fin n => natCode j) :=
        hi.symm ▸ ZFSet.mem_singleton.2 rfl
      obtain ⟨j, hj⟩ := ZFSet.mem_range.1 hm
      exact atomCode_not_tag i (hj ▸ natCode_tag j)
    · intro y hy
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hy
      exact ih i i.isLt

private def modelNat (n : ℕ) : Model := ⟨natCode n, ⟨∅, natCode_built n⟩⟩

private theorem modelNat_contents (n : ℕ) (x : Model) :
    x ∈ modelNat n ↔ ∃ i : Fin n, modelNat i = x := by
  rw [model_mem, modelNat, natCode_contents, ZFSet.mem_range]
  exact exists_congr (fun i => (Subtype.ext_iff (a1 := modelNat i) (a2 := x)).symm)

private theorem modelNat_zero (x : Model) : x ∉ modelNat 0 := by
  rw [modelNat_contents]
  rintro ⟨i, _⟩
  exact Fin.elim0 i

private theorem modelNat_succ (n : ℕ) (x : Model) :
    x ∈ modelNat (n + 1) ↔ x ∈ modelNat n ∨ x = modelNat n := by
  simp only [modelNat_contents]
  constructor
  · rintro ⟨i, rfl⟩
    exact Fin.lastCases (motive := fun i =>
      (∃ j : Fin n, modelNat j = modelNat i) ∨ modelNat i = modelNat n)
      (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨i.castSucc, rfl⟩
    · exact ⟨Fin.last n, rfl⟩

private def omegaModel : Model := modelRange modelNat natCode_built

private theorem modelNat_mem_omega (n : ℕ) : modelNat n ∈ omegaModel :=
  (mem_modelRange modelNat natCode_built _).2 ⟨n, rfl⟩

private theorem exists_modelInfinity :
    ∃ a : Model, (∃ e : Model, e ∈ a ∧ ∀ x : Model, x ∉ e) ∧
      (∀ x : Model, x ∈ a → ∃ y : Model, y ∈ a ∧
        ∀ z : Model, z ∈ y ↔ z ∈ x ∨ z = x) := by
  refine ⟨omegaModel, ⟨modelNat 0, modelNat_mem_omega 0, modelNat_zero⟩, ?_⟩
  intro x hx
  obtain ⟨n, rfl⟩ := (mem_modelRange modelNat natCode_built _).1 hx
  exact ⟨modelNat (n + 1), modelNat_mem_omega _, modelNat_succ n⟩

private theorem exists_modelSep (a : Model) (P : Model → Prop) :
    ∃ b : Model, ∀ x : Model, x ∈ b ↔ x ∈ a ∧ P x := by
  let c := (contents a.1).sep (fun z => ∃ x : Model, x.1 = z ∧ P x)
  have hc : ∀ z ∈ c, Built (support a) z :=
    fun z hz => (supported a).children z (ZFSet.mem_sep.1 hz).1
  refine ⟨mkSet c hc, fun x => ?_⟩
  rw [mem_mkSet, ZFSet.mem_sep, model_mem]
  exact and_congr_right fun _ =>
    ⟨fun ⟨y, hy, hp⟩ => (Subtype.ext hy : y = x) ▸ hp, fun h => ⟨x, rfl, h⟩⟩

private theorem exists_modelReplacement {n : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin 2))
    (p : Fin n → Model) (a : Model)
    (h : ∀ x : Model, x ∈ a → ∃ y : Model, interp φ p x y ∧
      ∀ z : Model, interp φ p x z → z = y) :
    ∃ b : Model, ∀ y : Model, y ∈ b ↔ ∃ x : Model, x ∈ a ∧ interp φ p x y := by
  let s := support a ∪ (Finset.univ.biUnion fun i => support (p i))
  have hp (i : Fin n) : Built s (p i).1 :=
    (supported _).mono fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)
  let f (x : contents a.1) : Model := (h (member a x) x.2).choose
  have hf (x : contents a.1) : ∀ y : Model, interp φ p (member a x) y ↔ y = f x := by
    intro y
    obtain ⟨h₁, h₂⟩ := (h (member a x) x.2).choose_spec
    exact ⟨h₂ y, fun hy => hy.symm ▸ h₁⟩
  have hs (x : contents a.1) : Built s (f x).1 :=
    replacement_support φ s p (member a x) (f x) hp
      (((supported a).children _ x.2).mono Finset.subset_union_left) (hf x)
  refine ⟨modelRange f hs, fun y => ?_⟩
  rw [mem_modelRange]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨member a x, x.2, (hf x _).2 rfl⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨⟨x.1, hx⟩, ((hf ⟨x.1, hx⟩ y).1 hy).symm⟩

private theorem realize_mem {α : Type} {k : ℕ} (v : α → Model) (w : Fin k → Model)
    (i j : Fin k) : (mem i j).Realize v w ↔ w i ∈ w j := Iff.rfl

private theorem realize_equal {α : Type} {k : ℕ} (v : α → Model) (w : Fin k → Model)
    (i j : Fin k) : (equal i j).Realize v w ↔ w i = w j := Iff.rfl

private theorem realize_args {n r k : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin r))
    (a : Fin r → Fin k) (v : Fin n → Model) (w : Fin k → Model) :
    (withArguments φ a).Realize v w ↔ φ.Realize (Sum.elim v (w ∘ a)) := by
  unfold withArguments
  rw [BoundedFormula.realize_relabel]
  unfold Formula.Realize
  have hh : Sum.elim v (w ∘ Fin.castAdd 0) ∘ Sum.map id a = Sum.elim v (w ∘ a) := by
    funext z
    cases z <;> rfl
  have hw : (w ∘ Fin.natAdd k : Fin 0 → Model) = default := Subsingleton.elim _ _
  rw [hh, hw]

private theorem realize_close {n : ℕ} (φ : setLanguage.Formula (Fin n)) :
    Model ⊨ closeParameters φ ↔ ∀ p : Fin n → Model, φ.Realize p := by
  change Formula.Realize
    (BoundedFormula.alls (BoundedFormula.relabel (β := Empty) Sum.inr φ))
    (default : Empty → Model) ↔ _
  exact BoundedFormula.realize_alls.trans
    (forall_congr' (fun _ => Formula.realize_relabel_sumInr φ))

private theorem model_extensionality : Model ⊨ extensionality := by
  simp only [extensionality, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_mem, realize_equal]
  exact fun _ _ => model_ext

private theorem model_empty : Model ⊨ emptySet := by
  simp only [emptySet, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_not, realize_mem]
  exact ⟨modelEmpty, not_mem_modelEmpty⟩

private theorem model_pairing : Model ⊨ pairing := by
  simp only [pairing, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    realize_mem, realize_equal]
  exact fun a b => ⟨modelPair a b, fun x => mem_modelPair x a b⟩

private theorem model_union : Model ⊨ union := by
  simp only [union, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_mem]
  exact exists_modelUnion

private theorem model_power : Model ⊨ powerSet := by
  simp only [powerSet, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp, realize_mem]
  exact exists_modelPower

private theorem model_infinity : Model ⊨ infinity := by
  simp only [infinity, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    realize_mem, realize_equal]
  exact exists_modelInfinity

private theorem comp_one {α β : Type*} (f : α → β) (a : α) :
    f ∘ ![a] = ![f a] := by
  funext i
  fin_cases i
  rfl

private theorem comp_two {α β : Type*} (f : α → β) (a b : α) :
    f ∘ ![a, b] = ![f a, f b] := by
  funext i
  fin_cases i <;> rfl

private theorem model_separation {n : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin 1)) :
    Model ⊨ separationInstance φ := by
  rw [separationInstance, realize_close]
  intro p
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_mem, realize_args, comp_one]
  exact fun a => exists_modelSep a (fun x => φ.Realize (Sum.elim p ![x]))

private theorem model_replacement {n : ℕ} (φ : setLanguage.Formula (Fin n ⊕ Fin 2)) :
    Model ⊨ replacementInstance φ := by
  rw [replacementInstance, realize_close]
  intro p
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_mem, realize_equal, realize_args, comp_two]
  exact exists_modelReplacement φ p

private instance : Model ⊨ zfWithoutRegularity := by
  apply (Theory.model_iff zfWithoutRegularity).2
  intro σ h
  rcases h with (h | h) | h
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact model_extensionality
    · exact model_empty
    · exact model_pairing
    · exact model_union
    · exact model_power
    · exact model_infinity
  · obtain ⟨n, φ, rfl⟩ := h
    exact model_separation φ
  · obtain ⟨n, φ, rfl⟩ := h
    exact model_replacement φ

private def atomModel (i : ℕ) : Model :=
  ⟨atomCode i, ⟨{i}, .atom (Finset.mem_singleton_self i)⟩⟩

private theorem atomModel_injective : Function.Injective atomModel :=
  fun _ _ h => atomCode_injective (congrArg Subtype.val h)

private theorem atomModel_self (i : ℕ) : atomModel i ∈ atomModel i := by
  change atomCode i ∈ contents (atomCode i)
  rw [contents_atom]
  exact ZFSet.mem_singleton.2 rfl

private theorem Built.atom_of_self {s : Finset ℕ} {x : ZFSet.{0}}
    (hx : Built s x) (hm : x ∈ contents x) : ∃ i ∈ s, x = atomCode i := by
  cases hx with
  | atom hi => exact ⟨_, hi, rfl⟩
  | node w hp hw =>
    rw [contents_node (fun h => (hw _ h).nonempty rfl)] at hm
    exact (ZFSet.mem_irrefl _ (ZFSet.mem_insert_of_mem ∅ hm)).elim

private theorem nat_ne_atom (n i : ℕ) : modelNat n ≠ atomModel i :=
  fun h => by
    have he : natCode n = atomCode i := congrArg Subtype.val h
    exact atomCode_not_tag i (he ▸ natCode_tag n)

private theorem natCode_mem {n m : ℕ} (h : n < m) : natCode n ∈ natCode m := by
  have hm : natCode m = nodeCode (ZFSet.range fun i : Fin m => natCode i) := by
    nth_rw 1 [natCode]
  rw [hm]
  exact ZFSet.mem_insert_of_mem ∅ (ZFSet.mem_range.2 ⟨⟨n, h⟩, rfl⟩)

private theorem modelNat_injective : Function.Injective modelNat := by
  intro n m h
  by_contra hn
  have hh : natCode n = natCode m := congrArg Subtype.val h
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · exact ZFSet.mem_irrefl _ (hh ▸ natCode_mem hlt)
  · exact ZFSet.mem_irrefl _ (hh.symm ▸ natCode_mem hlt)

-- A pair of an index and an atom can be represented by an unordered set.
private def Linked (u x a : Model) : Prop :=
  ∃ z : Model, z ∈ u ∧ x ∈ z ∧ a ∈ z

private def HasAtomAssignment (x u : Model) : Prop :=
  ∀ i : Model, i ∈ x → ∃ a : Model,
    a ∈ a ∧ Linked u i a ∧ (∀ j : Model, j ∈ x → Linked u j a → j = i)

private theorem finite_assignment (n : ℕ) : ∃ u : Model, HasAtomAssignment (modelNat n) u := by
  let s := Finset.range n
  let f (i : Fin n) := modelPair (modelNat i) (atomModel i)
  have hf (i : Fin n) : Built s (f i).1 := by
    change Built s (normalized {natCode i, atomCode i})
    apply normalized_built
    intro y hy
    rcases ZFSet.mem_insert_iff.1 hy with rfl | hy
    · exact (natCode_built i).mono (Finset.empty_subset _)
    · obtain rfl := ZFSet.mem_singleton.1 hy
      exact .atom (Finset.mem_range.2 i.isLt)
  let u := modelRange f hf
  refine ⟨u, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := (modelNat_contents n x).1 hx
  refine ⟨atomModel i, atomModel_self _, ⟨f i, (mem_modelRange f hf _).2 ⟨i, rfl⟩,
    (mem_modelPair _ _ _).2 (Or.inl rfl), (mem_modelPair _ _ _).2 (Or.inr rfl)⟩, ?_⟩
  intro y hy hy'
  obtain ⟨j, rfl⟩ := (modelNat_contents n y).1 hy
  obtain ⟨z, hz, hxz, haz⟩ := hy'
  obtain ⟨k, rfl⟩ := (mem_modelRange f hf _).1 hz
  have h₁ : (j : ℕ) = k := modelNat_injective
    (((mem_modelPair _ _ _).1 hxz).resolve_right (nat_ne_atom _ _))
  have h₂ : (i : ℕ) = k := atomModel_injective
    (((mem_modelPair _ _ _).1 haz).resolve_left (Ne.symm (nat_ne_atom _ _)))
  exact congrArg modelNat (h₁.trans h₂.symm)

private theorem assignment_bound (u : Model) (s : Finset ℕ) (hu : Built s u.1)
    (n : ℕ) (h : HasAtomAssignment (modelNat n) u) : n ≤ s.card := by
  have hi (i : Fin n) : modelNat i ∈ modelNat n :=
    (modelNat_contents n _).2 ⟨i, rfl⟩
  choose a ha hlink huniq using fun i : Fin n => h (modelNat i) (hi i)
  have hb (i : Fin n) : ∃ j ∈ s, (a i).1 = atomCode j := by
    obtain ⟨z, hz, _, haz⟩ := hlink i
    exact (built_of_mem (built_of_mem hu hz) haz).atom_of_self (ha i)
  choose label hlabel heq using hb
  let f (i : Fin n) : s := ⟨label i, hlabel i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hl : label i = label j := congrArg Subtype.val hij
    have har : a j = a i := Subtype.ext ((heq j).trans ((congrArg atomCode hl).symm.trans (heq i).symm))
    exact Fin.ext (modelNat_injective (huniq i (modelNat j) (hi j) (har ▸ hlink j)).symm)
  simpa using Fintype.card_le_of_injective f hf

private theorem collection_fails :
    ¬ (∀ a : Model, ∃ b : Model, ∀ x : Model, x ∈ a →
      (∃ y : Model, HasAtomAssignment x y) → ∃ y : Model, y ∈ b ∧ HasAtomAssignment x y) := by
  intro h
  obtain ⟨b, hb⟩ := h omegaModel
  let n := (support b).card + 1
  obtain ⟨y, hy, hy'⟩ := hb (modelNat n) (modelNat_mem_omega n) (finite_assignment n)
  have hh := assignment_bound y (support b) (built_of_mem (supported b) hy) n hy'
  exact Nat.not_succ_le_self _ hh

private def linkFormula {k : ℕ} (y i a : Fin k) :
    setLanguage.BoundedFormula (Fin 0) k :=
  ∃' (mem (Fin.last k) y.castSucc ⊓
    (mem i.castSucc (Fin.last k) ⊓ mem a.castSucc (Fin.last k)))

private theorem realize_link (k : ℕ) (p : Fin 0 → Model) (w : Fin k → Model)
    (y i a : Fin k) :
    (linkFormula y i a).Realize p w ↔ Linked (w y) (w i) (w a) := by
  simp only [linkFormula, Linked, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_mem, Fin.snoc_last, Fin.snoc_castSucc]

private def badBody : setLanguage.BoundedFormula (Fin 0) 2 :=
  ∀' (mem 2 0 ⟹ ∃' (mem 3 3 ⊓ (linkFormula 1 2 3 ⊓
    (∀' (mem 4 0 ⟹ linkFormula 1 4 3 ⟹ equal 4 2)))))

private def badFormula : setLanguage.Formula (Fin 0 ⊕ Fin 2) := badBody.toFormula

private theorem realize_bad (p : Fin 0 → Model) (x y : Model) :
    interp badFormula p x y ↔ HasAtomAssignment x y := by
  unfold interp badFormula
  rw [BoundedFormula.realize_toFormula]
  simp only [badBody, Sum.elim_inl, Sum.elim_inr, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_mem, realize_equal, realize_link]
  rfl

private theorem model_not_collection : ¬ Model ⊨ collectionInstance badFormula := by
  rw [collectionInstance, realize_close]
  intro h
  let p : Fin 0 → Model := default
  have hh := h p
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mem, realize_args, comp_two] at hh
  change (∀ a : Model, ∃ b : Model, ∀ x : Model, x ∈ a →
    (∃ y : Model, interp badFormula p x y) →
      ∃ y : Model, y ∈ b ∧ interp badFormula p x y) at hh
  simp only [realize_bad] at hh
  exact collection_fails hh

end

end OMA.Counter371557

open OMA.Counter371557 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371557.main) := by
  intro h
  exact model_not_collection ((h 0 badFormula).realize_sentence Model)
